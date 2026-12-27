import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s14393 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7231862348601457147924) (lf 155659) (lf 155659)) (lf 1089973376620322978) (lf 16040911015) (lf 783718697226534928)) (node (node (lf 11544002692) (lf 8117459195324550135844) (lf 11544002692) (lf 11544002692)) (lf 103916399599773) (lf 206716776947768) (lf 7895981168451274506268)) (node (node (lf 8043618171440365453450) (lf 7674728341350577111096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8781650092566125297806) (lf 3211559) (lf 8855446056262632734764)) (node (lf 31338833174537) (lf 138003407855819) (lf 113260637044752) (lf 860288695038050342))) (node (node (node (lf 4630683653) (lf 7453367392674450538516) (lf 4630683653) (lf 4630683653)) (lf 65424633258023) (lf 1126030764498567338) (lf 927837185984806928)) (node (node (lf 1204243) (lf 882798990016774186) (lf 1204243) (lf 1204243)) (lf 680003) (lf 16980599005) (lf 1134992876326420508)) (node (node (lf 188431) (lf 891816087560699964) (lf 188431) (lf 188431)) (lf 5436416017) (lf 3359055) (lf 1080959575597318190)) (node (lf 129204227498123) (lf 68725987057693) (lf 819750800632234030) (lf 860290895269298232))) (node (node (node (lf 10134560903) (lf 6936741473815424745508) (lf 10134560903) (lf 10134560903)) (lf 991289) (lf 17248952529) (lf 116553870278672)) (node (node (lf 954848892909928580) (lf 882808885621522480) (lf 954848892909928580) (lf 954848892909928580)) (lf 1035945575395639430) (lf 2056431) (lf 783718698971414568)) (node (lf 794657) (lf 133605361377491) (lf 3473761) (lf 9298239972726016966702)) (node (lf 59927477755949) (lf 778319) (lf 1135014320695902262) (lf 666607518889443336))) (node (node (node (lf 92368171745412) (lf 7231952429390097743908) (lf 92368171745412) (lf 92368171745412)) (lf 9224227824150620029098) (lf 1982676) (lf 1080981565829988368)) (node (node (lf 1220745) (lf 990907372917112880) (lf 1220745) (lf 1220745)) (lf 5436432453) (lf 17249050849) (lf 7822257251347178405932)) (node (lf 94569074278532) (lf 65426781003799) (lf 3539321) (lf 860285395295158292)) (node (lf 8781505959233624260750) (lf 1990887) (lf 117660831383638) (lf 936823494652854280)))) (node (node (node (node (lf 1335429) (lf 738671709997269012) (lf 1335429) (lf 1335429)) (lf 4094107699) (lf 1966310) (lf 783720896249823248)) (node (node (lf 5301985295) (lf 8117504231320823922724) (lf 5301985295) (lf 5301985295)) (lf 103916332482716) (lf 16980599027) (lf 774704905868115996)) (node (node (lf 12684861595) (lf 7674755362948341383224) (lf 12684861595) (lf 12684861595)) (lf 5436465225) (lf 3359031) (lf 819750794525327406)) (node (lf 31339370061833) (lf 9224371956933029675210) (lf 131952334995472) (lf 990896932522786854))) (node (node (node (lf 11074084997) (lf 891794097328144404) (lf 11074084997) (lf 11074084997)) (lf 101717107859607) (lf 7449731119) (lf 95665565057040)) (node (node (lf 10403094675) (lf 7674692304856976687146) (lf 10403094675) (lf 10403094675)) (lf 1728707) (lf 16980353213) (lf 6715389554328785485864)) (node (node (lf 1564833) (lf 990895279363031100) (lf 1564833) (lf 1564833)) (lf 62128917192777) (lf 3162451) (lf 927837188803641390)) (node (lf 8633859947400709554314) (lf 139103322218715) (lf 927848737299611694) (lf 105015709368376))) (node (node (node (lf 13355835527) (lf 801730896981262372) (lf 13355835527) (lf 13355835527)) (lf 1531963) (lf 2023667) (lf 131948912115728)) (node (node (lf 1499287) (lf 891820483057057840) (lf 1499287) (lf 1499287)) (lf 44535120437257) (lf 1958079) (lf 783720897994670124)) (node (lf 303139) (lf 51132995625029) (lf 3162467) (lf 8265069186607118663734)) (node (lf 12684992677) (lf 1827023) (lf 1080966176089964602) (lf 6936714436824497684488))) (node (node (node (lf 1663115) (lf 7231970443788607258660) (lf 1663115) (lf 1663115)) (lf 1548349) (lf 8121147447) (lf 1080987063388209168)) (node (node (lf 1515657) (lf 7748515314347014651954) (lf 1515657) (lf 1515657)) (lf 7315628107) (lf 3457297) (lf 954857684640268332)) (node (lf 100617059377319) (lf 16577650899) (lf 3416479) (lf 990896931314827284)) (node (lf 7583703087) (lf 1990851) (lf 131952335061104) (lf 7231970428395444469768)))) (node (node (node (node (lf 1335435) (lf 882786895388868628) (lf 1335435) (lf 1335435)) (lf 4094058517) (lf 1925227) (lf 954857684640038928)) (node (node (lf 13892706439) (lf 990882085223497764) (lf 13892706439) (lf 13892706439)) (lf 1564847) (lf 16846315739) (lf 7600842270470639566876)) (node (node (lf 14832378013) (lf 936849884811231288) (lf 14832378013) (lf 14832378013)) (lf 53331750412361) (lf 3440961) (lf 9297978763947629002798)) (node (lf 12416524453) (lf 1810525) (lf 107213658587176) (lf 105015708942384))) (node (node (node (lf 1613957) (lf 936830093601931284) (lf 1613957) (lf 1613957)) (lf 9076653869361651925142) (lf 16175194287) (lf 963870381587218448)) (node (node (lf 14161436819) (lf 846774590507466800) (lf 14161436819) (lf 14161436819)) (lf 13222035588) (lf 1007735) (lf 7822194198753371848744)) (node (node (lf 1826971) (lf 7748569368537659473990) (lf 1826971) (lf 1826971)) (lf 15034097870) (lf 3473751) (lf 8855401021365870575662)) (node (lf 26941055131685) (lf 139103322218653) (lf 1080959579020197934) (lf 990899682979577924))) (node (node (node (lf 7305658333200028598407) (lf 936838887815643172) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11585104750433446281242) (lf 16577880275) (lf 1008919572671741968)) (node (node (lf 14429642887) (lf 990899676335603760) (lf 14429642887) (lf 14429642887)) (lf 1663051) (lf 1056893) (lf 8264925065921484406828)) (node (lf 1368227) (lf 14295916741) (lf 3482023) (lf 113257751363656)) (node (lf 96218744414351) (lf 12987084341976450596896) (lf 131954482479176) (lf 747672308155727880))) (node (node (node (lf 13624500363) (lf 846766897147379748) (lf 13624500363) (lf 13624500363)) (lf 8389107771) (lf 16577781975) (lf 138546787581968)) (node (node (lf 6107389979) (lf 909824988512075826) (lf 6107389979) (lf 6107389979)) (lf 7315628101) (lf 3375389) (lf 7822347323339725979692)) (node (lf 8486322021408760414342) (lf 15101255893) (lf 3506559) (lf 105014366699556)) (node (lf 3288670225) (lf 7315693605) (lf 819740897712504848) (lf 7453367386077380771848)))) (node (node (node (node (lf 1409359877) (lf 7674647256766074994708) (lf 1409359877) (lf 1409359877)) (lf 3825508373) (lf 16040943787) (lf 94566053412880)) (node (node (lf 44533509398537) (lf 846767996659007526) (lf 44533509398537) (lf 44533509398537)) (lf 1441222253529661472) (lf 16846119099) (lf 783712105122873372)) (node (node (lf 8117414157133615939732) (lf 7674728343549600366652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 53331750412305) (lf 3547567) (lf 954858784151896110)) (node (lf 90068884532267570048622626) (lf 68725987057749) (lf 819749701120606252) (lf 860290894866645042))) (node (node (node (lf 2617319431) (lf 7231871364596804927524) (lf 2617319431) (lf 2617319431)) (lf 466999) (lf 1974385) (lf 100063611633680)) (node (node (lf 10537312403) (lf 882806686598234160) (lf 10537312403) (lf 10537312403)) (lf 127007486173319) (lf 2105591) (lf 774711502937882664)) (node (node (lf 8191210140627507527822) (lf 990906274479308880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 16107962577) (lf 3318163) (lf 8855446057362144362542)) (node (lf 59926403964965) (lf 1135030266232471708) (lf 1135002774548742190) (lf 1004423676739420234))) (node (node (node (lf 79791760605864921497911300) (lf 7674647265562168016932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 138001260109995) (lf 16309182643) (lf 1008922871206674448)) (node (node (lf 1237129) (lf 108858899480624) (lf 1237129) (lf 1237129)) (lf 981897982089117834) (lf 8657969249) (lf 7896026213243641315372)) (node (lf 95119098552453) (lf 14295802005) (lf 3408249) (lf 882810539452432392)) (node (lf 855780147877691534) (lf 942181) (lf 1080977171206242382) (lf 828737101985349640))) (node (node (node (lf 10470113412) (lf 7748515306650433257508) (lf 10470113412) (lf 10470113412)) (lf 1024061) (lf 206716776947830) (lf 6862963500321660567580)) (node (node (lf 14698127515) (lf 7231970454783723536440) (lf 14698127515) (lf 14698127515)) (lf 114912858300615) (lf 3227941) (lf 8043735273822407524396)) (node (lf 31338833174565) (lf 15034138836) (lf 107214061027344) (lf 882810541331480612)) (node (lf 3959873587) (lf 2023655) (lf 1008892084880637968) (lf 7674755336560062316552))))) (node (node (node (node (node (lf 1106053) (lf 7674584206371291693076) (lf 1106053) (lf 1106053)) (lf 1089971177395601554) (lf 16577781927) (lf 92363808899088)) (node (node (lf 1171471) (lf 891802893421166628) (lf 1171471) (lf 1171471)) (lf 139100906021037) (lf 8389615707) (lf 8043555121041219354652)) (node (node (lf 1286173) (lf 8117450199120411656248) (lf 1286173) (lf 1286173)) (lf 8781650092566125265038) (lf 3309863) (lf 1080958476622889004)) (node (lf 31339370061861) (lf 120410684874907) (lf 117660831105040) (lf 860290894061338662))) (node (node (node (lf 4630814725) (lf 7674728321559367811092) (lf 4630814725) (lf 4630814725)) (lf 11437512781245968695318) (lf 110016824881924623630630956) (lf 963865983540641808)) (node (node (lf 3422724115) (lf 936842186350526506) (lf 3422724115) (lf 3422724115)) (lf 1614019) (lf 16980598973) (lf 9298086840443081441308)) (node (node (lf 10551960966120767406094) (lf 8117477222917199183932) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 7584096337) (lf 3440975) (lf 95665565270062)) (node (lf 129205167055019) (lf 8389369941) (lf 837765199141748782) (lf 882810542673657912))) (node (node (node (lf 11208302727) (lf 7231889378995314442276) (lf 11208302727) (lf 11208302727)) (lf 8120639529) (lf 140753663541456) (lf 117653516124176)) (node (node (lf 5838921751) (lf 909830483788398640) (lf 5838921751) (lf 5838921751)) (lf 44535120453701) (lf 2056383) (lf 819747499211669544)) (node (lf 1319069) (lf 8929188018558074372242) (lf 3490145) (lf 1135002771931463726)) (node (lf 59927477723173) (lf 1843423) (lf 927843788759089210) (lf 6125057697579801018376))) (node (node (node (lf 1171595) (lf 7674674287159932289060) (lf 1171595) (lf 1171595)) (lf 9224227824150620029082) (lf 2064596) (lf 117655797940240)) (node (node (lf 1515669) (lf 7674674294856513683506) (lf 1515669) (lf 1515669)) (lf 7315529803) (lf 17248952545) (lf 8855274919476792344620)) (node (lf 1368103) (lf 12618104422856248672278) (lf 3187075) (lf 860288693830090772)) (node (lf 3288719405) (lf 1892547) (lf 1135024766928781398) (lf 74774038839304)))) (node (node (node (node (lf 1138823) (lf 801722100888240148) (lf 1138823) (lf 1138823)) (lf 3825623077) (lf 16108011688) (lf 819749693805658128)) (node (node (lf 11745222795) (lf 936838889694953508) (lf 11745222795) (lf 11745222795)) (lf 138551150198940) (lf 16980599019) (lf 9297933718055750565916)) (node (node (lf 14832345243) (lf 8117477220718175928376) (lf 14832345243) (lf 14832345243)) (lf 6510223439) (lf 3359035) (lf 7896026214343152943150)) (node (lf 11342766245) (lf 9224371956933029675162) (lf 131954482479120) (lf 105014501408806))) (node (node (node (lf 13221568645) (lf 8117477200926966628372) (lf 13221568645) (lf 13221568645)) (lf 135801968418983) (lf 16175194347) (lf 837769590141796368)) (node (node (lf 12013707411) (lf 846770195682263082) (lf 12013707411) (lf 12013707411)) (lf 5704851525) (lf 1153060609606779068) (lf 6862963506918730334248)) (node (node (lf 1269911) (lf 7674755369545411149892) (lf 1269911) (lf 1269911)) (lf 53331750363153) (lf 3293523) (lf 9298086850338686091310)) (node (lf 8633913990596238000266) (lf 123709890977949) (lf 954858789453594670) (lf 882810542942093372))) (node (node (node (lf 11208417415) (lf 828752495148138532) (lf 11208417415) (lf 11208417415)) (lf 33539064487979) (lf 2056435) (lf 8053653520)) (node (node (lf 1761431) (lf 909834881834975280) (lf 1761431) (lf 1761431)) (lf 12101424440460528091144) (lf 9445859000902036996286) (lf 7600842279266732589100)) (node (lf 319523) (lf 51132995624981) (lf 3178861) (lf 9298167921729048674362)) (node (lf 103365704237220) (lf 1843297) (lf 113262784528456) (lf 7231862342004387381256))) (node (node (node (lf 11476787339) (lf 7305757420083579682852) (lf 11476787339) (lf 11476787339)) (lf 499771) (lf 7986667575) (lf 123153356161040)) (node (node (lf 828750302433935496) (lf 8117450195821876772914) (lf 828750302433935496) (lf 828750302433935496)) (lf 6241787973) (lf 3522833) (lf 1008900880974020652)) (node (lf 100616656707719) (lf 16577650887) (lf 3359103) (lf 105013293449236)) (node (lf 3288703017) (lf 1990819) (lf 131954482544752) (lf 7305757404690416893960)))) (node (node (node (node (lf 1597587) (lf 909808493555744788) (lf 1597587) (lf 1597587)) (lf 3422855189) (lf 7315742795) (lf 963864884028997648)) (node (node (lf 13892968591) (lf 828753594659766310) (lf 13892968591) (lf 13892968591)) (lf 4094107697) (lf 16846315707) (lf 7895990175650529263644)) (node (node (lf 12684861589) (lf 990893080339775544) (lf 12684861589) (lf 12684861589)) (lf 62127843434569) (lf 3473729) (lf 837765193034842158)) (node (lf 11342749833) (lf 6510321755) (lf 107213658980392) (lf 107764957872176))) (node (node (node (lf 11074183301) (lf 990873289130475540) (lf 11074183301) (lf 11074183301)) (lf 9076653869361651826838) (lf 16040943823) (lf 981884780365135888)) (node (node (lf 7748434236364146507923) (lf 882803388063301680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 116561454579844) (lf 974959) (lf 7895981175048344272936)) (node (node (lf 1237135) (lf 936857581392625734) (lf 1237135) (lf 1237135)) (lf 16107839694) (lf 3490135) (lf 963865985822670894)) (node (lf 33538393350187) (lf 139103053717661) (lf 1080971124630487086) (lf 1004423676336767044))) (node (node (node (lf 1122313) (lf 990882084149395492) (lf 1122313) (lf 1122313)) (lf 103916399648939) (lf 16577880243) (lf 1080977167783411728)) (node (node (lf 14429905047) (lf 107759387836464) (lf 14429905047) (lf 14429905047)) (lf 6107553867) (lf 8658034801) (lf 8855220876281263800364)) (node (lf 1400995) (lf 1745107) (lf 3539313) (lf 1135020364117164104)) (node (lf 131403384971431) (lf 15101305041) (lf 13087211592) (lf 6789149491433807593480))) (node (node (node (lf 11611119755) (lf 7305793448880598712356) (lf 11611119755) (lf 11611119755)) (lf 8389107771) (lf 16577781943) (lf 6346436651858344083484)) (node (node (lf 10537361555) (lf 8117504239017405317170) (lf 10537361555) (lf 10537361555)) (lf 44535523139655) (lf 3490077) (lf 8265069181109560524844)) (node (lf 8486322024707295297670) (lf 1761493) (lf 94568939094032) (lf 860285396368900132)) (node (lf 7583703081) (lf 6778560549) (lf 85766739034128) (lf 7674728314962298044424)))) (node (node (node (node (lf 2483101701) (lf 7674674278363839266836) (lf 2483101701) (lf 2483101701)) (lf 4093943829) (lf 16846250187) (lf 1135001672419213328)) (node (node (lf 10035389081661512728584) (lf 7674728331454972461094) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 1441222253261226016) (lf 2072701) (lf 9297942725255005323292)) (node (node (lf 270359) (lf 8117450201319434911804) (lf 270359) (lf 270359)) (lf 62127843434513) (lf 3342661) (lf 963865983540854830)) (node (lf 90068884478223274941366282) (lf 53332555767837) (lf 878301994438541356) (lf 882810542271004722))) (node (node (node (lf 4764803079) (lf 8117315080136474017828) (lf 4764803079) (lf 4764803079)) (lf 8120639543) (lf 111225898279995991998988336) (lf 1135007169977434128)) (node (node (lf 117108525670547) (lf 891813885987192880) (lf 117108525670547) (lf 117108525670547)) (lf 1035945575865442498) (lf 2105583) (lf 9297933724652820332584)) (node (lf 270365) (lf 1728595) (lf 3375457) (lf 1008901982096457774)) (node (lf 59927477723179) (lf 794719) (lf 1135014320159031342) (lf 122609103372362))) (node (node (node (lf 9740205152082650513412) (lf 8117369123332002562084) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 138001260109979) (lf 16980533461) (lf 1080980466318344208)) (node (node (lf 1515671) (lf 936859778536783920) (lf 1515671) (lf 1515671)) (lf 1053955576127045770) (lf 1056881) (lf 8043600165833586163756)) (node (lf 94569275629730) (lf 1745045) (lf 3424633) (lf 860277698713649172)) (node (lf 1071961176664260774) (lf 942187) (lf 113262784872526) (lf 882780298319101960))) (node (node (node (lf 11543855236) (lf 8117450188125295378468) (lf 11543855236) (lf 11543855236)) (lf 8389107757) (lf 1693423836756623416) (lf 774704902646890524)) (node (node (lf 12550627475) (lf 7674692312553558081592) (lf 12550627475) (lf 12550627475)) (lf 114912858267791) (lf 3309861) (lf 8265096202707324796972)) (node (lf 22542605918217) (lf 104576584825608357357895706) (lf 100066497314832) (lf 990896932388569124)) (node (lf 102816619585683) (lf 1892551) (lf 85769960259600) (lf 936823496532164616))))) (node (node (node (node (node (lf 1138821) (lf 7748371182666264117268) (lf 1138821) (lf 1138821)) (lf 1089973376418857106) (lf 15503777959) (lf 1080956277062172688)) (node (node (lf 3154255887) (lf 8117477209723059650596) (lf 3154255887) (lf 3154255887)) (lf 139100906021021) (lf 8389615675) (lf 8264916049926136627228)) (node (node (lf 10478164998020239958042) (lf 882806689282687032) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 8781650092016033906830) (lf 3162411) (lf 9298239971626505338924)) (node (lf 26940786647049) (lf 138003407855771) (lf 123156241842192) (lf 882810541465698342))) (node (node (node (lf 1122437) (lf 8117450179329202356244) (lf 1122437) (lf 1122437)) (lf 101717107957927) (lf 1957999) (lf 1008901980485435408)) (node (node (lf 5570207763) (lf 93465736511530) (lf 5570207763) (lf 5570207763)) (lf 1630403) (lf 17249050845) (lf 9298122869240100470812)) (node (node (lf 1319067) (lf 909830486070214716) (lf 1319067) (lf 1319067)) (lf 6510223377) (lf 3457359) (lf 1135002771931070510)) (node (lf 6862972516324592599178) (lf 6241820701) (lf 95668450951214) (lf 891817741928415288))) (node (node (node (lf 13355786375) (lf 7674611236765148987428) (lf 13355786375) (lf 13355786375)) (lf 12416639145) (lf 1990771) (lf 119852807815184)) (node (node (lf 1237139) (lf 936852081955274800) (lf 1237139) (lf 1237139)) (lf 40136939708425) (lf 2023663) (lf 6715398563727063498796)) (node (lf 15100813469) (lf 8929206032956583854226) (lf 3514795) (lf 1008906378532159542)) (node (lf 11611234469) (lf 1827035) (lf 1008908582051905594) (lf 738665108900970504))) (node (node (node (lf 1269899) (lf 8117396144929766834212) (lf 1269899) (lf 1269899)) (lf 9224227824150619963546) (lf 2023543) (lf 1135024762163740688)) (node (node (lf 1319049) (lf 7674692309255023198258) (lf 1319049) (lf 1319049)) (lf 6241738821) (lf 3293449) (lf 9297996777246626889772)) (node (lf 88858040197222780681601030) (lf 12618104422856248573974) (lf 3219847) (lf 860290892853379092)) (node (lf 3288719401) (lf 1892515) (lf 1080987066810892384) (lf 801715507710803976)))) (node (node (node (node (lf 1204359) (lf 828743699055116308) (lf 1204359) (lf 1204359)) (lf 3825623061) (lf 1884328) (lf 94562832187408)) (node (node (lf 13892706443) (lf 8117513238520078680100) (lf 13892706443) (lf 13892706443)) (lf 1564859) (lf 16980599003) (lf 6715398554930970476572)) (node (node (lf 10805813397) (lf 909828287046959160) (lf 10805813397) (lf 10805813397)) (lf 7583965263) (lf 3350935) (lf 8264961095818015064110)) (node (lf 12416524455) (lf 9224371956933029609626) (lf 13087211536) (lf 882810541734133802))) (node (node (node (lf 1220741) (lf 909808495837659156) (lf 1220741) (lf 1220741)) (lf 7010591510958326464662) (lf 16175194343) (lf 100060390408208)) (node (node (lf 12013723795) (lf 936842188229836842) (lf 12013723795) (lf 12013723795)) (lf 97926681115941660810297348) (lf 1056887) (lf 774711499716657192)) (node (node (lf 1269903) (lf 8117504248913009967172) (lf 1269903) (lf 1269903)) (lf 62128917192721) (lf 3359063) (lf 8265096203806836424750)) (node (lf 8633913991695749628042) (lf 139103053766869) (lf 981880387217866798) (lf 909834889686761540))) (node (node (node (lf 13355901063) (lf 846766893926055972) (lf 13355901063) (lf 13355901063)) (lf 32439015923739) (lf 1990867) (lf 138546787188752)) (node (node (lf 12282159251) (lf 936856480001851440) (lf 12282159251) (lf 12282159251)) (lf 1477224663142154248) (lf 8658067577) (lf 7822203208151649861676)) (node (lf 352291) (lf 46734814781461) (lf 3244397) (lf 963883575726948424)) (node (lf 1433647) (lf 12987084341976450695248) (lf 117660831105096) (lf 7674584199774221926408))) (node (node (node (lf 11476885643) (lf 7453331372673524531236) (lf 11476885643) (lf 11476885643)) (lf 4094124077) (lf 16577880279) (lf 1135030259721961488)) (node (node (lf 1269787) (lf 882803390747803698) (lf 1269787) (lf 1269787)) (lf 7315529797) (lf 3293461) (lf 1080958476085690412)) (node (lf 8486322024707362447522) (lf 14430036119) (lf 3383707) (lf 860278799299035172)) (node (lf 3288702993) (lf 1089999768120737954) (lf 138551552344184) (lf 7674692286165279014920)))) (node (node (node (node (lf 7158066364012550996100) (lf 990873288056373268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4094107685) (lf 7315742763) (lf 1008900880973791248)) (node (node (lf 927837190347636870) (lf 936839987327270950) (lf 927837190347636870) (lf 927837190347636870)) (lf 8657510449) (lf 16846250203) (lf 8264925057125391384604)) (node (node (lf 14832345237) (lf 7305793462074738245692) (lf 14832345237) (lf 14832345237)) (lf 44535523123217) (lf 3506497) (lf 8264979110216524578862)) (node (lf 12416524425) (lf 6241869853) (lf 783720904101576748) (lf 114362027737136))) (node (node (node (lf 13221666949) (lf 747687701318516772) (lf 13221666949) (lf 13221666949)) (lf 9076653868811560468630) (lf 16040943791) (lf 1008906378532012048)) (node (node (lf 1220629) (lf 936846584397054000) (lf 1220629) (lf 1220629)) (lf 47834058006599) (lf 14093889000144529899614) (lf 8264916056523206393896)) (node (node (lf 1564823) (lf 8117504252211544850506) (lf 1564823) (lf 1564823)) (lf 131956429430990) (lf 3539287) (lf 9298122879135705120814)) (node (lf 59926672416811) (lf 1135030266232520916) (lf 95668451344430) (lf 107764958199876))) (node (node (node (lf 40134926016521) (lf 90167201628196) (lf 40134926016521) (lf 40134926016521)) (lf 103916399583387) (lf 16846315731) (lf 113257751363600)) (node (node (lf 10134659209) (lf 909835981346619440) (lf 10134659209) (lf 10134659209)) (lf 129207314800843) (lf 8658034785) (lf 783720901215895596)) (node (lf 1466531) (lf 1810645) (lf 3252619) (lf 1080987063388209224)) (node (lf 131403384971407) (lf 15101206689) (lf 138551552344136) (lf 6936723444023752441864))) (node (node (node (lf 11611119749) (lf 7453367401470543560740) (lf 11611119749) (lf 11611119749)) (lf 499757) (lf 16577650871) (lf 6420241642551826022428)) (node (node (lf 10537361547) (lf 936846586276347954) (lf 10537361547) (lf 10537361547)) (lf 100949364644900102929465358) (lf 3490079) (lf 8855364991469339918380)) (node (lf 1384489) (lf 1843415) (lf 107213926793232) (lf 860288694903832612)) (node (lf 7583703057) (lf 6912794663) (lf 927827290380009488) (lf 8117450172732132589576)))) (node (node (node (node (lf 4630585349) (lf 7674692292762348781588) (lf 4630585349) (lf 4630585349)) (lf 31339772796967) (lf 16846250155) (lf 819750793317302288)) (node (node (lf 10035389090458612408334) (lf 828755793683021866) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 565315) (lf 68727731888189) (lf 8264979100320919928860)) (node (node (lf 270351) (lf 882808888305942588) (lf 270351) (lf 270351)) (lf 6510223433) (lf 3424585) (lf 981880382318772270)) (node (lf 102815948431499) (lf 8389402717) (lf 837764099630121004) (lf 990896933328093234))) (node (node (node (lf 4765048839) (lf 747687705345048612) (lf 4765048839) (lf 4765048839)) (lf 8120639543) (lf 13577380161132323012656) (lf 102259413696528)) (node (node (lf 10537312389) (lf 936849882931986480) (lf 10537312389) (lf 10537312389)) (lf 963883583311200390) (lf 2105535) (lf 6715398561528040243240)) (node (lf 270353) (lf 50033618231379) (lf 3408225) (lf 9298167915131978907694)) (node (lf 33538393350181) (lf 778331) (lf 1008906383028650038) (lf 122610311331932))) (node (node (node (lf 11342520455) (lf 801730900873592868) (lf 11342520455) (lf 11342520455)) (lf 138001260044443) (lf 16913416404) (lf 981902372551442448)) (node (node (lf 10805747849) (lf 111057922768944) (lf 10805747849) (lf 10805747849)) (lf 1053962173196812426) (lf 1056865) (lf 8855256905078282829868)) (node (lf 774711505958748292) (lf 14832803989) (lf 3449251) (lf 860278798225293332)) (node (lf 1071961176664260750) (lf 106994141370981130044981282) (lf 1135020368882270286) (lf 891787497708060680))) (node (node (node (lf 11544002698) (lf 882795694166409252) (lf 11544002698) (lf 11544002698)) (lf 8389107741) (lf 206716307161144) (lf 7600833263271384809500)) (node (node (lf 12550627467) (lf 846777892263657528) (lf 12550627467) (lf 12550627467)) (lf 113813078204559) (lf 3326245) (lf 8855392013067104190508)) (node (lf 31339370061863) (lf 121510733439179) (lf 102265520603152) (lf 105014367191076)) (node (lf 133603213631667) (lf 1892519) (lf 1134992876326060048) (lf 738671705970737172))))) (node (node (node (node (node (lf 1204357) (lf 8117306064141126238228) (lf 1204357) (lf 1204357)) (lf 8929061901273685835922) (lf 16175128745) (lf 92367030124560)) (node (node (lf 5301739535) (lf 909817291930681380) (lf 5301739535) (lf 5301739535)) (lf 139100905906333) (lf 8255135803) (lf 8855211860285916020764)) (node (node (lf 10537361557) (lf 7674737348549831868472) (lf 10537361557) (lf 10537361557)) (lf 1712209) (lf 3195179) (lf 6863008546213539004462)) (node (lf 31338833158153) (lf 138003407790235) (lf 123158389325840) (lf 909832139229970470))) (node (node (node (lf 10000343173) (lf 882786898073387028) (lf 10000343173) (lf 10000343173)) (lf 135802102669491) (lf 7584211023) (lf 1080959575597105168)) (node (node (lf 10134659219) (lf 7231970447087142141994) (lf 10134659219) (lf 10134659219)) (lf 1663171) (lf 17249050813) (lf 6420241649148895789096)) (node (node (lf 1319055) (lf 936852083834486844) (lf 1319055) (lf 1319055)) (lf 7583965201) (lf 3490127) (lf 8265069182209072152622)) (node (lf 8633913991695816810658) (lf 8389369885) (lf 107214061240366) (lf 990896933730746424))) (node (node (node (lf 11208351879) (lf 765702103854563364) (lf 11208351879) (lf 11208351879)) (lf 12416630952) (lf 7718199347) (lf 123151745351696)) (node (node (lf 1237127) (lf 103361341259824) (lf 1237127) (lf 1237127)) (lf 44535120453641) (lf 1958111) (lf 6862972516317008347180)) (node (lf 1843361) (lf 1744981) (lf 3539297) (lf 100063611781174)) (node (lf 12684992683) (lf 1827031) (lf 1008913531397734458) (lf 6789140484234552836104))) (node (node (node (lf 1400971) (lf 828752498637864996) (lf 1400971) (lf 1400971)) (lf 9224227823600260169882) (lf 8121147479) (lf 119854821228560)) (node (node (lf 1515681) (lf 846774593728774194) (lf 1515681) (lf 1515681)) (lf 7315480645) (lf 3440913) (lf 927836086473392172)) (node (lf 88859811084653856798556166) (lf 14430134471) (lf 3391869) (lf 882810540257738772)) (node (lf 3288719377) (lf 1990891) (lf 123158389522528) (lf 7674674271766769500168)))) (node (node (node (node (lf 1204363) (lf 846758097833033748) (lf 1204363) (lf 1204363)) (lf 4094058533) (lf 1966248) (lf 927836086473162768)) (node (node (lf 11745222791) (lf 945846088949710884) (lf 11745222791) (lf 11745222791)) (lf 1564855) (lf 16980598971) (lf 783712101901647900)) (node (node (lf 12684894365) (lf 8117504242315940200504) (lf 12684894365) (lf 12684894365)) (lf 5436465169) (lf 3408193) (lf 819750797746552878)) (node (lf 11342766217) (lf 9224371956382669815962) (lf 878296495806578716) (lf 105015306240048))) (node (node (node (lf 1351813) (lf 8117504222524730900500) (lf 1351813) (lf 1351813)) (lf 9076653869361651925158) (lf 16175194319) (lf 927841584031383568)) (node (node (lf 12013756563) (lf 828760191729549360) (lf 12013756563) (lf 12013756563)) (lf 14228693186) (lf 1056879) (lf 7600833269868454576168)) (node (node (lf 1564827) (lf 936856481880997956) (lf 1564827) (lf 1564827)) (lf 132506252353743) (lf 3424599) (lf 8265105211006091182126)) (node (lf 1417261) (lf 139103053766813) (lf 1008901984982138926) (lf 1004413780731969604))) (node (node (node (lf 13356032135) (lf 882795691481890852) (lf 13356032135) (lf 13356032135)) (lf 67623924949035) (lf 1990835) (lf 963883575726948368)) (node (node (lf 12282159239) (lf 945863679390810160) (lf 12282159239) (lf 12282159239)) (lf 1477224663142137864) (lf 8658067553) (lf 7895990184446622285868)) (node (lf 1351843) (lf 51132995510293) (lf 3457393) (lf 1008919572671742024)) (node (lf 26941189349415) (lf 12987084341976450695200) (lf 119859854393416) (lf 738665112927502344))) (node (node (node (lf 13624369291) (lf 7674692301558441803812) (lf 13624369291) (lf 13624369291)) (lf 4094124061) (lf 16577880247) (lf 131949449314320)) (node (node (lf 3959660571) (lf 891810590002561074) (lf 3959660571) (lf 3959660571)) (lf 7315628113) (lf 3326229) (lf 1135001672419442732)) (node (lf 8486285992611741450374) (lf 9076798001593970114710) (lf 3441023) (lf 860280998322323492)) (node (lf 7583703085) (lf 7315693637) (lf 774704900767711248) (lf 846751503984590856)))) (node (node (node (node (lf 1089541) (lf 81371108605972) (lf 1089541) (lf 1089541)) (lf 4094107669) (lf 16040943819) (lf 1080958476085461008)) (node (node (lf 26939175854089) (lf 7674692302657953431590) (lf 26939175854089) (lf 26939175854089)) (lf 1441222253529727008) (lf 16846250171) (lf 8855220867485170778140)) (node (node (lf 14832607389) (lf 7453367414664683094076) (lf 14832607389) (lf 14832607389)) (lf 62128917192783) (lf 3522881) (lf 927837185985019950)) (node (lf 828755251310133384) (lf 6510321749) (lf 878297596391964716) (lf 860288695843356722))) (node (node (node (lf 13221798021) (lf 6789149506826970382372) (lf 13221798021) (lf 13221798021)) (lf 1515577) (lf 16040714415) (lf 1080963973643681808)) (node (node (lf 10182981046450943836164) (lf 97863783039024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 118211393151111) (lf 2105595) (lf 8855211866882985787432)) (node (node (lf 1564815) (lf 936859780415881290) (lf 1564815) (lf 1564815)) (lf 131956429430990) (lf 3359067) (lf 981880384332185646)) (node (lf 33538124898341) (lf 1008927827197329564) (lf 107214061633582) (lf 122608700719172))) (node (node (node (lf 9740061023700435124228) (lf 7231925407792333471780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 138001394393259) (lf 16846315699) (lf 1135020364117164048)) (node (node (lf 1237141) (lf 936857579513495600) (lf 1237141) (lf 1237141)) (lf 1053962173398212802) (lf 1056889) (lf 7600878308063751618604)) (node (lf 88255274378863047984037892) (lf 14832803989) (lf 3375481) (lf 860288693024784392)) (node (lf 131403384938639) (lf 9445746397716005126304) (lf 1008919577168183374) (lf 6936741458422261956616))) (node (node (node (lf 94568470102148) (lf 7674728330355460833316) (lf 94568470102148) (lf 94568470102148)) (lf 499741) (lf 1112522164304265398) (lf 6715389547731715719196)) (node (node (lf 12550643867) (lf 990889781804892210) (lf 12550643867) (lf 12550643867)) (lf 100949364644900102929432590) (lf 3178789) (lf 9298086849239174463532)) (node (lf 26940786663461) (lf 1843413) (lf 95668450738192) (lf 860290893927120932)) (node (lf 1466419) (lf 1958119) (lf 963856087935844368) (lf 882780301003620360)))) (node (node (node (node (lf 2483200005) (lf 846758101054357524) (lf 2483200005) (lf 2483200005)) (lf 30239992635415) (lf 15772246187) (lf 95662343831568)) (node (node (lf 82209907429036952849072136) (lf 846770192460939306) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 581699) (lf 14020102025499227422780) (lf 9297996768450533867548)) (node (node (lf 221207) (lf 7674737350748855124028) (lf 221207) (lf 221207)) (lf 7583965257) (lf 3539273) (lf 1008901980485648430)) (node (lf 129205167038635) (lf 6510321693) (lf 1080958479508570156) (lf 105015306715186))) (node (node (node (lf 9597689991) (lf 765702099828031524) (lf 9597689991) (lf 9597689991)) (lf 466985) (lf 16175194321) (lf 113254932742160)) (node (node (lf 14295474325) (lf 101162317971504) (lf 14295474325) (lf 14295474325)) (lf 1035941177349128326) (lf 2056439) (lf 6862972514117985091624)) (node (lf 6509830161) (lf 102158438020455122562727954) (lf 3440993) (lf 1080959576134516782)) (node (lf 59926672416805) (lf 778327) (lf 1080963977066709046) (lf 7231790284410349322248))) (node (node (node (lf 11342520453) (lf 6936804524210208047140) (lf 11342520453) (lf 11342520453)) (lf 7010609527555859234970) (lf 2064626) (lf 1008923970718318608)) (node (node (lf 1319061) (lf 114356457701424) (lf 1319061) (lf 1319061)) (lf 8634058124478159274122) (lf 17249050865) (lf 819749698234925100)) (node (lf 92370051022980) (lf 1761367) (lf 3506553) (lf 105013292957716)) (node (lf 1071961176664227982) (lf 1925351) (lf 1008923977362178134) (lf 909801896485978120))) (node (node (node (lf 94568470102148) (lf 7674737337554715590692) (lf 94568470102148) (lf 94568470102148)) (lf 8389107741) (lf 1693423836756623416) (lf 7822194192156302082076)) (node (node (lf 14698373275) (lf 7453367412465659838520) (lf 14698373275) (lf 14698373275)) (lf 8781650092566125297862) (lf 3162407) (lf 8855401020266358947884)) (node (lf 26940786663433) (lf 138003542139091) (lf 13086818320) (lf 860285396503117862)) (node (lf 837769598262853778) (lf 16040911047) (lf 774711497837576208) (lf 6936714443421567451156))))))
set_option maxRecDepth 524288 in
private def p14393 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x159e26c813f0acd27860128076939b10dc4e649df83b22776099823493b710740d549d985ea275e292854093ab02ac0ff453d932a14f424f49d3810e021439449d1855a077a4e7c1f91161273604981de939711ac111451b8a36148a4e3c4b90976271a4e4c02d00ed271e0b481df026608ca2b7c0930add271626184aa936305144d84493851a124a013c0270082005246dc8db1199270e1f384609383021c04e4567884e021c2b3499f89c2267a4dfc4df12b526f629d83d09377032c1b749b981e603d400a497d81ee25f24dbc4b9097e12aa236c46d099510a6169842905e9124e249812b08a7114c265494b8066252a4dac48d075212aa082c0ef04de04124d9c08503ce02724d8c4e3078526be0a084dd07a1141e1e385068a1f158c28749ad817a02e400a451b8a5e0cfa21ac1d903be10d40d544fd89fa146a4d5c13301d526a61bb846089e714542798104934f022417b49a5828e0f0a4d1c499071d14de064823089e300b403c437b8a6e13c2078c0f106f508b60fd822c93430ff40b7499f828a0ec41e1499d81f20e324cdc42705e9266620282c093070e741e6496192c225ae28a854307a10a6626d829892c3137414c4957884e0ad417b45538a2e154a4a0c02902bd0b3615a82cc8d8701040304571886207722b7c43703b915b61fd840c8a7b158c29e456b8a2a150c4c945698066057a020c03f008204e225ac1230969159e04e843b09d6154a2aec43103b51546016894083af0a440eb4545805a255a29cc28f13050f3e26a83ce8a4f122c4b04519854e25aa0ccc02500c105360a68198833705340cd43bd827a1b0a0b3c14b02cd05960a5816486f70ef41bd42f587820bd228bc5190a2d13ae28c84ea8247151409144f38a8a13ca286c5450a4d13f628684fc8a5714e4295454f8aa2153a292c5510a4914be2ae852e8a3b157428e45638ad2159a27ac56d09e914de2b685368a5b15b429645218ada1482285c56d0a1514262b6850887bb158c1ee45298ac614a225ac571096915262b784b489eb15ac25a43dd8a920f72091c4f502450d96242849e86c70efc1b1433f877e0d9217bc3c105ed0a86150833e932b0eec1e743cd87760f324c9c141132925b6146899292a30f144a8426382a6098a402c28d100905860a7816092cb13744b242d9854e0b620adc14f02b5254e153896c928b0a444a943d7875e25120edc29103b5078614881e082bf053c0af430587920c120d2c153034906a60a981a8834f054c0d34389878a0e22157c2a3055d0b7e15382de85af0a9c16b42ff87920bfa181c3c9060508be147822e84670a3c1194235851e08d2133c28d04cd0986146826084bf0a3412f417182a205c20b6c15102d905ce0a881728357054c0d541ff82aa07fa101c15504050b0615282c086df0f1c1b7422d851e08b2118c28f0461081e0aa820684030554100420582aa08120d6c15303590afe15282be85770a9415d42bd854a0af216dc2a705b50b7615382dc868b0aa41a2438f878a0e3a1c5c3c507150e361e2838c82af0a9c0ab43c387860f5a4bdc15312f5037614780dc86b300c41584035806a0d624cbc3e108bd14ce2a2853283af132c0eb8138855b023c0458014853b0a741564995877613741e7419d81fa06724c9c48f04c10d261a4887910020d2c43d43d187760f424c8c3c707860de24c7c3fd08192636216842b07d9262e14780c9045911e61dd84d5079e11e44c4c53f0ab715742ad4263854e107c1f6412b851a098a092c125025603aa4c3c9850807050c09581188803100c20084ca930b050c0754805891e098a1a4c985100a0d244034985869e0d34446496189be25821a1c2a90685139629c84e4930703241194981854a0fec15f497f82a20ff40b64265851a09924bec28d091e09924bdc41f00e206aa0efc29103bd25e639181e70c9525de0a781c902c113b629c84ec82c300bc0b0497586aa118a277c51b0a1a13ba4b9c037010125c62688296928301cc4a0804700290b6603482d892df0054079813882bb122c24483ec8103053c0ae407d80fa0014040416f82a205ba4b6c06905b5236e46f82e711b525ae20d82db05ae004424883ec8ff31fcc3fd82e70ff125a624683af0955259e28a85438a8a150a4b2c1410535258e01680a70029125e146849712c310ac265495f878a0a3424c84ca92bb1124230495b8862110a4acc48f0995255e03b8107021a04e22aac4ff0a9515362aa854c81bb11d4069823081ab037406a813892ab10bc22149538862077a4a8c48d0715253e033807681530a9c20f807105b5029e05480a70271077614881dc9283041c08680730272029c0a88079002a041c0868940929b0ba4465430187920c02282c5630a09159617488d08a0f032c09c41d985220762280c5010aca141a1acc35905670a8c15944ff8ac613fa158c2a30561252e0a7816092931504274c55109d1033606780cd0029031e06380c50029251624680f907151b0e04281e7013d16ce1208239047e1b0a0abc0f501f20b720a4c14902ad07f60a883e103fa05ca0cec4bd096e0674132458b928a16cc0f3858a861b0c344a387558eaa0c943244947863a0c841848650861b0c7c191830d0e9d25160f481f50af1250e0238941809604e249fc1e903ea18a249ec02d018120fe0dd81c1038620fa49dc141052d) (ReplayFast.packedGroup 6 0x1b2636481e70c19260e50486148dd71bac51d44cf899e260a1b2c27106c91b9613482790dca09dc345897d13dd295604a8138879b13541cb83cc94a707b430f47838abe0ad4061878294a3183c188860c915b01ac0d4477183ca259c35a4753863a0c2c3a946eb837e1baa379c3090112146e061851a8dd722b40d8888a8dcf156c4fa451b856a11ac28d46d184f2259a365c6cb063a0c2437946cb8dd60c2c37343cd8ee20f32357c6af03ca1b2a357c6b506161aba365c6cb06161b424cec1e30c490ebe1d7899c949f079c3654a0983ce1b42187c325061e1c9a304c4d507a11806504860103d607943044601941217fc0f18600941307c40f68a08949b030c1b14a31946210d250cca190c2d265626783991329146e28d82f687430e8413e8966949708f450d4a218c4e2882189c3230da21bac21b83130de5292613a8a28948f13641e84a4584ee28a2090c12105ed290e3138a210da524ce1888a288ff724cc3fd4a4184ee259a51fc1f50c1d252619584d51291153614284aa89f3153427c4933925e0b144994949827e0f444a4809a8ed30fd43b44a3983ea182a3e1c01f02911ade1ba861283e718140f986b68c4f07bc3134171809605c20bec18902fa1f0a443c1ef147118160f78604910b2214443887d05ca2242518c08b146128f60f68653061619a251dc88b036a211243fc7cd10fe21da12ac12d04aa07621b6c04d06da0b0251cc1ed0c91189e0f681e30c4d18160f681eb0c091b7e266847a8d6f1adc0f886168a03090411c86de82cf14040b34a3783ea183243fc2c510fd095612a806d08691e9e14b87a70a2128d628b82969467050450f4a3180ce0762517c2970a2228b62ad848094570ad419f4a298282289a4b3c99312ce24ea513c4dd12d624ea512c4370669288e0fa8618944307a40fa8608943f1dc41e84a1d82d21daa50dc46908fd2216442887b05d221d2442c2e705e2221250cc3190de907ce0fa81f30bfd1b4e30b81e70da51b9613c826b0dc91b8e13586e2942f019c03d4a1594261f3a0d3c1d3034d26ce07980b28aa305442a840578036015a25bc4c1096d0f3e26683ce895f0c542574525863214922b3c31b0acd248e05789228edf0a343b74429811210a24abc13d136505ae1898956819f033c0b5476b81921daa4f8c14513e124ee26e893a810300a404043d7878a0f5a509c02500f5029e05380c094230fdc1fc84ca844711a41114a0f80ce018c0ee4081832602023a4c3e308110ffe1ff82be863f012409c4233863a0c8418f866882d705ac11947458e920c543a249418326250202bc17b00ad248e098812f1237114c1024917922e0bc41738922922f246c1748916941b019c0d54105827604124fbc1ef03ea18524ccc4d513e90896227822492ff113c22f415f805e057a4acc113139115ae0a084dd0ad60a6a3d4c0ab04090ac62278204806f00dc15847a78ab611fa277c4ef016d1e7e1e283c905b11e7614384aa8ef7046c1e847778a1e127a3bac1cf02cd1dce0278998879f0eec1cc83cf0ee3262423d476f89be25623b5c24504651da601e8166871312341c44767883e0b723b0c0e701b604e23adc3b501f20ee2112c225040511d623a89f68513002c16d4209841227fc3ad8761041e0a223b0c76104361e623adc2090ece27fc3ad87710ede1dac3b44767841227fc3cd82130ecd003e007807a8ed70bc43b547718ed6084c3cf476f84260bc43ce475b851a045c254828a8513084c3b2420b8a2e1582104c9ff0ee6082c104875b04221dda104c9ff0412038c3ba420b8ef20a34144828b022e082a144c4a9041508263b9877b0eb600cc10e828d051e0a44104877702260a240e3876f0ee2073c3bec2410e1d1dee1068772842b002c03d40578292015c27d41ff800e003c03c403380660d643d38a0d051e0a441fe8173001a000c4bf818b03fe1dc43d482930eed082e3bd82f10ef907fe147829107fa05cc0068003042a082c0ff87990f530d6c08980c080af139402b47a7851e0a441fe81730016000c4bf818d0f4601e4147829112fe063450681150f4e0bc43d44a0d851e0a444bf818d031e04a2504c1e70d4d27e61f3845e83ff0a341478291040207fc1f0800d02e51e2e03381ac8f13045c0e5478784161e8a3c2c06914111e0e299833e8e9f27ac4a3874f061e191a3c0c00b00f11dfe02282c08edb113422e454d8a9a108a3aec28d05222812019c0330eba1db43bf87828edb1e044bb876c825304d409480ea8eff0a34147821113f21dfa019c78b0f021db401980350f0a0bc417387890f0e0454505c06900f1282620f81ac8f0327fc3bf82130eba082c3c04a07822a24f2502c0670349280e070819694030fec16049ff851a0a3c4fcc44f040100ae01582b08f03038c3c049d984f225c227ec4fd0291115e0a9815103b5114e22b84528a630f4c1984525827e021c4ec83d0895f021c298852d0a4a14ec17b84af13f10e2e07f8499071514f6267853c93fb11cc11a49fb89ba27e24e0c13f063227024fcc13f06560f424b1c06702a6258a4fbc0d306dd27d6233847a93e70a3407b813893e30eac1e149ef81ee099225bc4b7088527b621b80930605272e06189ca92fb019c0d44487850a25f2078c48701e127ae1858325063a18fa4f4c0f71009279e11c863893cb20144f1c44f08c1)) (q (ReplayFast.packedGroup 6 0xe442178237084a278c1dd80ed0bfa135c23e855f0a6613cc2fd45fd8c9618a431c86550de6198a2fdc5f30bee17d423d85f0862310bc296842f098212ec26b831109560e4423e855f0ac2150c28b899307ae17e2188c5fb062217f42f985f9126617d22fec13b074214d423486348623195c188866c8bf71a9c37782790623193431d85fd0622291a296c5fb0c7219ac4f58a4685a310bc212837706e60c4c29684d70c62158428b82d10dc624ec09d85f885a3135c35386ef0da60b4418883a10be514b633589eb09ba14b2378c13d09ae28ba377c5f504fa195a374c1e70dcb274c38787230e5228dc39946e389ae0a5c10586308c3b079c2da45a783ce169a0f4c1e90c391b6615b80508ca707d432946a582761a9236bc13b08d21a92351c27d0a69192636b86488cc31a8c33086228cd31b6433446a383ce1a8a36cc1f50db11a8e0fa87308cd31a8c334466183d2198236ec72f06e61cb236dc1e70e751b660f387388daf07a430f46d58daa24fc0f3873e8dab24fc33746d389aa18c42af85430d9f05041e8463188fe286c23386308d9b194432382b50cbd015e1f880568d4f1a9c0f384c68d4f09dc2fc46a584ee14d2351c1e90c491a86004801100f11a7e38f81e70c8d1a7600187808d3707fc102465383ce1c82310c4c109760a1c255860f876611822ccc4c109760ec43ce429789ae0a5a2bcc44f040514d626b87a6877713040e3812b083206b2185c53507760c2c3a844f584d609dc13c869e84ff09ac3a5827f0d3912761208746877713740a083bb098212ec212846708fe157c2ab85610a8613d428b8993052e0e44134849d09561d4a29ac30b0e9914be49d85110ab611f2296c14114520f442a3851713b20b460a08277098e1a8c35082d10d49148e48889010a370b9c48444f3827609dc27983d6898f09dc13c869a867f105c16d4313898212ec1aa84aa8613050416842f7856a0bdc29185210a5e14ec3bd8a2a85eb1324263812180ca018c09c40898112282409042318006001404a41e380920afa090c0890c01047623382b502420cfa044c1e3011207bc0f6866f098a189c50e8637086e08c44438469047a135c329842506ea09d43308309023908c604481e30c4e131450e843703da07bc3378637047a07bc1898574823b146c4fb811d146a14d20f1c089098a10c4216842b0d4e16642968245019208bc11881e30af20bd2296c375086227bc21781ed03c6183c26b861d0c42188c23489f70a5a155c4fa46a7886210bc044859903c61a9c52981ed0c4209d4120893288f311a423c46af837e22aa2bcc1ed0af11a9e0f686248c1f07b411e861c8c17081411a459b825a099a2ccc1e303da18a221ac00b011e10d22bac1ed0cd10f362188a24873f06d44204313947a292206ec15302a205544ef40d3898a033c06e80d307fe28ec1b742d186220ad42cc83d081130c4c36a808906ee0b44217808906e613141cf831313061b242cd83cd0ae916664eb89a68aeb0c4c2cc85748b370cac52845998c2e182a2bac61303ce1b3a044c31301121b5223dc46913ed0ebe234878314950226189808905a21b242178375075e090423d43af85a20e7c0448313085e1b241ba8575075d163e15a8315120d0ebe26283af0a6d15d611b824508f7135c305846908f6157c2998575149e079c4fb86ce8aeb183c4fb861287af04ec13b8296873f0c4c30042d18dba0c4c369408981120c4c36a40898626260c120839f07ae022416884d5085e0c4c0a086d10aea163c2cd83d10a7e14ec2ad852108f6266423485990db20d0436b460b8d8a079c305458f885e10ac18984c10dee1b94377457587ae13141e6c0c9048a08c41d7c44f0ae90e7e1eb84d5085e0c4c12081410d5e0f44516853e873711a41e642d187ae0224168824109aa0e6c37c867708d211ec2af8543072f0e5c4c9439b885a10ac26280c9048a08c411786f90b1e0bd622783ec85a30c4c12082d10df2079433a42d18ce61a9c1cd82770ee1022618986fb085610bc260842502821b34378808909aa09041cf86e306160f4429d852105ea0b441d786da8dc71b9449986e8873f19fc1cf86e287af1b7438187010dfa1be434387030dfa090436883d70e091b461cc86d08df30e6c371c2411481165e10586de8b2b0c242144575885a10ac18985750b2e079c2ca4597885a10ac1898575131a079c2cb46db8de20b4c37c43d78dfa0e5c4b382690dc603dc4f2434186820f5a36bc6c50dae1b6c18584288cf309dc13586788ddf24cc37740fd81fa06a22cdc42f0d9516662cd85991319032e0658378845f05440aa822e8deb262423e46e787ee102236ec4390626288230bc14109ba08f4257c3d10dce14fa256c087056a12bc17b833f0a4212b44de431388620c4c30b8a190626282421b84310dea021c21284c5143a0dd436e86ed0dfe28de18a851a94332824189843708621c0450c86170e0604fc26a83d10a7e156c2628a1d14961b724b7c0c712dd0c4e1898a09086e131451b8a23143a28e423484d3147e090450d855f0a6607d435b89f7818628aa189c31313ed291e11c8a44862707341898141148e14fc2ad84d9141213145118a4b143a28e251dc155055211641f64a09886207ca240c315010e146a23ec481095a11f22bac5750ae60fb24f7c1e314a51b5630c81e70da9) (q (ReplayFast.packedGroup 6 0xfec0f1804f1289056e0c8815a8893112c22484ca853706344c7411d827a135c08e829a85ef07d417b44b389b2149221ec4b30879149609f832d07a1148e26f84428a1b284420444d58ca61922263c0bd01720a44156813901ea26b2257c457002a0ab402181de83c305440f044ad819203aa22cc45903ea07b437e4481910e18340fa86ec88f719bc0f6870288f309d413586e088b3196c0f78610869f0d3c467404985820124180443b808a0182214c8d111c20d3440a43ff8f16072a14ac14105290f5e06482348777101c0ae43af814a028c47441a78832069a1d0c28513d10b8e17188fe8733105c16b42d1808a0ffa14cc2990aa60b421cbc153029e072a0c3c1870fa10d86409881505ca2042189c313119a0d843ed431386260d8416187dc86270c4c3f04361858e0b24464435f91be06e4451434193760de2058c45901610c4e16288d6862322e445d82c50fb10c2646988d9058a1f8a0dbc1b706110c3e17182ed11950c2e45081b9109d06de41f88a5036e2152184c89f118e06e442640cb819603aa17bc4db05350b4626d843a852b25ac4b24277914e1f5c16488a884a313744b040fd92da03f4402422f83ce1c940f4871a84470a1c4b4420b8b2e276208fc223023e09420fec3990a7907de012807883d3133409e824113b2047610589f481cf155c36f40d3827e182202bc4d5095d004e069805701ce07a421f84bb098a1dac0648147023a063c07583c300260ddc50341e981a6039c02b858b023b1314067822f0ed6032429b8147031e0bd40758377005a02ac4d680c0816302c41a240d380ae131407380cf045e0fdc21286e7087e10ac21780d3057e04743b58537147607a409e81e7052a09044e986db0e661ca439189eb056a12b417b8361126107a61bc8347085e04f40f381e903ee169c38f8717131a0c640fe8a2704d61c4a0fbc42f072e1c9c2c786dc83d31b6c39987290e4627ac15a8906823b0fdc02b84c501ce033c373842f057e034c21f8425023a09042178425023a07a4366874f120d07a6217874f0282289c1d0837904d209e423383130cc9047632586290caa19ac33184dd0611039e21280e7023a07a421783750dd2090408e81e9085e109407383750dd2022421281e709ae07dc2cc847d0abe1584299851707ae1a34347869308f61a420fbc1e7068209e437841e9823a039c04486d504820dd4330846703ea04f40f386a50a6a1a5c13c85990e810476073805703d210fc08e824103ce08e4387411d885e07dc04484c1097604f40f382d10a5a09a413b84ab023a0454310830f089e206c10888e285a304f40f3835f061609e451481170e1907de21782d1062107a636a82410ca61b541cb866881cf022425d839b01ce051c373843f085e0dd41e181e909ae18c42b0851707ae07dc2cc897483d30dd421784250bf9039e1cd805701ce10fc0f4439b8482279a0f4c42f08560d644a9874f0a45039e36a82410daa039c23481e886df078c1b7435f83ce0c3a1a0c7110e561c942408734823b1a3434a811d0d1d0c2e388873d0e4a0476234823d023907de26b85f30bea17c41d785f683d31b5426b86490cd205041198a1e822f11a411e853481a70fdc215842f01a5039e0f4863680af1b9c217843f0322065411b8089084a039c0398057048a0c2c2cc89b106ea042c08b86e903960eec0fb81e7027a1bc41a082790e210d0626b8a1b0aae158428485171396276439a430b81c60d6411b830a823b04fc08e430b885e10fc0f3830f05a20c2c1af837306821c2438f839b0e310d061a084690e1a0e5e37a89fa868310bc187813d023a14d436e82ab10ee086c411430b83ce10bc21f83f705760c2c384871f0c2e1c6a185c13d10fe0c2c386870b08ce0472185c4d7027a11a450d811d0a6a155c397820f0a12272a168c42f03ce0c3c21286db0c3a1b942db872909ba1494514898d05a609e439b83410e85015e04480e706b201cc373842f087e06440c68195046e12ec212824500ae16644f889b106ea042c08b85fd03960eec0fb84d70c62157c2ab855b0a1a142416883bf08ce272c2a4863b090618ca168c6430c46193c2ca865c80af10ac217808912a601cc11b81af09760b4402b862d0c5e18d4499826904d609e40e5862b0c7603dc18989e30775015e26b842508d2286c2af85430a1a0c2c1b980570c8e0e5c3204057928e0e8431286510cb2269c15587f9007621dc44d8057125d0c2e26b8a1b0abe150c214864702820c2c1e8442989ae286c2af853308d2251c1d0865113ee197a1d0c4d714650b4632586290cd619544f5814109ba0f44499853b04d209e42908671085225a433340e78dce064412280e705a1047626a832b143d039e06d80e705ea10bc11b842503ce04f41d083750dd211f42af85610a66143428b829704ee1a3c3488693062a04721d0c13d03ce10bc11b84c109760c441d0852d04d212ac26383910d2a11e4346452d8a6a14bc234870c898f135c11b8089098212ec0e584ab0626278c1c883bb01da13ca1d0c3a10d1e1a5434884c712650e8635284690e1a0e84388431183ce1b6c4f58699148e1c3a168c2d104d210bc11b842506220dd42fe84d70dc618c409d855f0be617dc2fa85f10a6611ea188c52d0a5e18d436b85f885a3036c07382f5087e08dc04484bb03960b4418883750786) (ReplayFast.packedGroup 6 0x267a0a8c4e11369037617487f4812703741408093059a0c5c19a40dd8502087c06e826103760c6418b858881bb087c140816502aa05440a984570aba076426284250982162409680dd04ce15f40a781530282070c2b981ef04da228c42881b90531070e2bd81c3047228a20e1c14f02a609a40e54165843e04fc1408165038607d41288281043e05940e181f502aa054c45a824b1145070e124814f02a60c5c0e182690396097a0e1c457098a03742df8a29047a17a20b2c281043e05940aa815102a6115c2ae81d90982166c2e441bb812605440a9855d0bb1059609f81f504a2024c0a7815304d205942e181bb039616720ddc14f02a6159c0dd81c31089087e16682810126175c18b85e5084e0f040aa815102a6115c0ec858504c213142608083025a037413385bd0b8a05540a8815303ea136c09e88b511462254126824f043e088425a431782a2054c2ae4261859a0a04049831704c2161218bc2cd0502024c196831b0bad098618b858084bf167c13685c882cb05540a9825f04c204b426081648127024c21b8164859b054c0a8828103b2115c093855d139a1a8425d8333029e054c1e1878900110a061408008854b06c435742a3873e21c2140c6a105020a8c2d78397050e16e41d182cc85470a041c882a3054a0e741c985b90b5a137c24c42a585020a1c1ce85b885030a042d1839704d20a1c2dc8577090a134409e877705490b361bb85aa85470a8c154c3eb08bd0a9613c815502a225c411b823913161682140c15502a60a0415242a38b620a8c15485af0b4a0ca428285b485530fac4d442a382aa054c134896d04d6168a14ec3670ee50a56095825f083a25f212cc06909e1095e142811883f30084277829c838f137414a418784b208120b5c1c704ad0276235809c823b05e40c340d384820472042c08507d2118204fc917124a24741728928813b0cf4526408587c6021404f840c810b034c2c681f906ee179c2e982cd09ba1b3c2a084e902820dcc2f085eb02d6021404e409f81a6163415183770bce174c16684dd0d9e1504274849b013e255c2db41f981a60a8c1bb85e7093616340fa81f103ce17ac2c9809f0b6d034e1b981f906ee0aa42e683d10b06034c29f855b08e90aa60fc83730bbd07e6151874909be07e41bb858708ce0d5409e82a904d209ac255848f0b8d0aa6120853483f307e418e83ac83f30a8c267857f01a6151c28b853b0a420e242e7849b0ad60aa40fc85908ad70e242e783930b4e09042b542a98afe165404f85cb0ba2021c15444cf864a15fa1d6c1410482015a1c4c3ad0711127e44e884b037222fa241c4cf08fb151c28b8279048224ea23ac24108f90f461958582859b0cac2c642a387d2117a042c58d0bb6021415142a985a6266a153c48309a2127a098c13109950a9607b825e854716542db409f813e0f2c2ca8330813f04fc26e832507a21504274853f0ab6147404f8053054626fc2f68a4b0b8209144e3895a85470a9c15189c103ce16ec26f801308850a8e15182a50b52172c0f38312813f0ef415382a909be26fc2d48443010e004c04f42a9854e0a9415485dd0baa17b452582cd0b8211d42f142a7854a0a9c17f459785ce24d21c4c2a705520e222cac437054a0a9c049830485ff10bc17f456584821ae22a7c14313e515260f8860c8703132c1c0851388a20d12285c045033114260f386c08a0b090451442cb85560b2a168c42f05a1134e0908a5487e70fcc26944ff8c0e07ac30c44fd939a0cfc05481da89a7008c27e829c8967218c0df891088f711ec0f78a2288db273405444698862004a21ec067039505ae043816b13ae12ca0b8c0c902e1004617c801087930f8420443c785f20afa15bc42f056e0c0a1e2c3c708d90b661f0840c84e7134c28885130ab6153c21e847e84b70b9c2b240e784e6039a0fcc1f1048625920bcc17902f61f620c3c187112507861ef840882cb054c0f0414d80660a3414782910f260b641e2878d04b627fc3cd83c90eb205fc0a681c90f56092c38386bf043a06443d1414d8f2600cc1e4875902fe00e44ff879b0f6a0f143c6841504b60b640d7877907e2006c0a484f70a0a13fc0a681f902c90f261e48793078a096c146829108d2142c0ca85090d7d142e3bc89ff0f0e1e6a284c3c513fe1e6c3c9825b051e0a440fc86bc88d30f244ff879b0f260f1412d878d05b20a3414881c903261eac12586be87931e4c019817712821de21e2c2d9038a1ed4104802d00ce0a4414687850f5a0ba42a487b085b31d743da87930f1a096c0da828f05221b1414686c713fe07e43cd425b8066073c3c6423b81920a3c265823504b6248a0cdc19b06b21eca0cdc3c507920b643dc82e70f79059e0338a12823f059c0cd40e7847607e4234848501ce1424285811e87570dcc231414581f205141d581188a1f0fec15d438f8752254214bc49f0a1e0a5a180c2ff071e0c0224cc48d095503fe07f84990255163e1fd877e871f04b417e838e8b1704b41c7456181fe268a248c491092a0fb22abc42f0601154e0d7807c8a93045403c440580e21d9a008c04f0809003e003800e80130024008807a8a7b250c0b94405880a0afa12bc25713b51366218894509b2076a297c3df081914b622982008a4b20cc41382e5105911560e3807c88a3115422884ca89b3022c0d5444b9302)))) (q (q (ReplayFast.packedGroup 6 0x12c3f582c30fd1012e16382c91229004600881af02c100e613384aa803b077c042813300d608b40d54011835e016c0d98067007207040088a130f9100460d7804f00b606cc008801d007207040da8869139a0b1443583fb03c6134a01cc1af0366019c02d8a15035e013c02d81b300ce04ac0da8011003a21f44e682c51106112c1fd8981066e078c1b68003086a0f541e08076803b013c00889cd035e06cc0da805b003a070443482e7015221b200ec1af009e00444e684810366019c509844b03d606d402d81cd107a21f43e7801d0072220c3b4850309ca07b402c4011835e04ac0d981b500ce016c02781b903a2074c0ab804b10e221a402187c9058a21ac00882e710d9012e0ab81af009e0a440d981d1009606c40e9812b036a019c02d81b9038221f41fe80430f9e0b14441829d0ee6223c1b5834d08b211041c9807d083a283407b83bb0495055e02d8275035e013c0d981d3110e04ac22083fd10e206d4434807d05ce21b420f897b02ae0eec131412b8366019c0d78a13025504c60068280825709440d9806700b6013c0d78225139a09ec21884b7088606f417b844b09be101c098812b0f92069404c863e84f7016c0d7848104f607043e482c705e621aa13dc05b0f9e0b1c179888284a3016c43781c1111508960d9805b009e074c0bb844309be06f40f581310f9221bc04c864b0c0605a40c6862d047a217a098c1c10f9e222c04c8130837b016c0de87cf11160b2426541bd83821f2443782c9072d05de1fe8408824f04b409381188257107c16f81770706107c4bd8177147604aa0d9c05b03660a8a0d8c05b101207043ff404b80ce012c4e4417780ce107c4bd82b705bd04c613d864c80b706fc0de81b11156013c0d7805b02620a944e681670fde0b141648921124e0fec15f844b06da078c0018435066e253c1ea83c08263019c14881b903a2074c02187ef054a0ff403382c512420db41d6813080b706fc0de81b11156013c0e681af044a273444c817702ce1fbc240844b12421da428184e500b5089614881d100ce08940258131903e086414d88fc8087009402189e1028604c2025c067075a04340258250844b01dc4e48007103e086410988fd044a239a17bc1eb05ed13a60a1850689b7247c3f682c51231134e04481de88b311641b8833889970d6443e439786b221a2179c3fb081106d60188a1681f70fac125404f84ea013c0d78871036a210418d886d06b203ea0d9c1b30382211a0d2c86d05e621aa027c1bf036206f402781af115625f403383df034a103420481950fde27bc1ef84cb124e0d64220891d072e0b14490836b0582000c50b44cb85920a961ac891c81f70b9c434404f835e0a9426584db09a6065c07d8067034a25f43e48a4313de013c4378359088221a41cb82c509d221aa027c2c9058e21a4027886a81f706fc3f781af00ce06944be8a4313de03ec4938359088224741cb82c5124213a61b5877281f70b24163891d1242013e018804f01f5136e0d78167054903ee4be806707be03ec0d242a589960a941514265896e0992152c4cb05490a5606c81fb824201ea0b9c0e501b204e207dc1b9002a05cc07d81fb0529134e0d7860089970a4c26581bd0382219a267c26d0271132e42f81bf11f9131e316823d0c9512d602e814304da04621e1c9eb078512be25c84c5088512661c58784892f079c32143c3873608e43a241c38dd6070a0f2c61f03ca180a101c3c304050e161c2812e871b0a641c6449584ba06b2187c8db061e237417088d28927049c4d54491851e032409c42d585aa12542c5830488eb012c0238138814f029c235c10702710d761ae8a06833701b409c404d83360132156c19b0559115e0cd852c8263066c09844538336134a1c0c19b070111460cd85128893066c2a7442783361d8211dc19b047510960cd891a8803066c286426183360982090c19b02410fb60cd845087d7066c22443e9833614f21f1c19b0d85029e0cd80a681ab066c06a43dd833628421e8c19b0edd0f0e0cd84528783066c4f9425183360942013c19b004d0eee0cd84928083066c02041d78336075a1d6c19b0a890e7e0cd8526873b066c200424d833609321cbc19b092d0e4e0cd84ca8273066c09c43918336013415f43898086063c4d0433d87ea0f720bdc3e108c1016e00d803902f6016a0cdc33d03360d544c843658282119c105435f8016018210ac00304290cf63cf8359067a1eec17287b6867b0bc417487ae866b093c221432d88d62932194c4e3055310bc197844280130aa400486a0863f084c417404d809a0c7a18dc071083e06a212bc0f704ad0c6616e841b09550c5e048801483fb04fc0fe42f783da180a150c49b13f1029605282a0859b0f941fe83fb00a2005215bc9530ac10ab612585270811082e120820a810b02144e84299810a1242140c085095d09b604289b884cf02141dd4261810a131a12fc085135909460428962804f0214013424f810a2632126c0850aa10576042815c819b021406640c7810a031a00ac0850029092e04283ec826302141488a0f12de2782097c12f026105e60bb81788493024415b4221827a0bda0b5c06702d5024e04281cd01260ab210fc4d106c9076626b8a4a8303047441a884b03021f120e1c35f10a100260dc8287001106ee48b88c683730e5c0044165865e) (q (ReplayFast.packedGroup 6 0x65c051c2d908c1026603e81430206004c21f8441024a124c0948985095a13a409a816d01a216cc14e88af117e203445c831101460fbc0fc83470369012e11283eb03c21182024c0110d91004e159840702d6002400982b7051207240df80490132050c0398115017e041c4d8825f06f209241e180e708d2110c25e83910526012a073c3130f2a013204cc0490566004c15b828902d606fc0e2855d0736072407384690886148c27180eb13aa0a4c04c8277112e23940e7821d0ef903ae0e4819d09e1039e02482b300260a240df840706260db406f81e309e101261598013056e0a240b581bf039200bc2038009033603ac23485230526012c505804881330264195827f01ce09dc0e787d480930eac02440eb880e00240cd8493037e00bc189836d01d6051c50581788303137c01c41798aae0f0c46d401382d60acc15b81c9038a05e400984df03020024092819b04ca13d215bc16102d50ace0af816b832e0a242d9818102d50a96054853882d7065c249816b0a5e254c217856d06050a262578538833701d403980c7130901ae035819a84b70c74190861483c30d5401c41bd824227220ccc2bb057a0f7c1444039801200e2009c55d0886004c0cc41a18112110a07fc3690701020e184825b1196020c46a40d182c2065a048c0d1012101c603880fe8123024436c408b8eba022c506418f837a0684178818e837b241448982e51219069622d824a8343240c17488fe831307840d04079831201e20d0c5090c05062603481a10841060e0c181890f9906060c0811502ed060612c816a80930124287414989f205220b5c1a5120a0b8c48040b3816605aa0bec11500f9019e0a9802d00ce1d7406383ac82db0fec0de411d830205b408e817c840b0f7412540ad815a0812151c8e504262072057c4a307b902b605680ae853b07cc4a28600852f016416b42818436084c458427d9096203410988ae80b3105c02c427b867e09ea0d8c28f036103fe27e80fe84f714641c940ff880a03fc3c2427587c2102a130c0c90c1509560a1826083a309d433c4135826a07420dbc011036d094e21982d48167058c059423986a61db2118c1f1038d080635881ed83e218420f5c095027106960d282ed0a35069648682e1122105de0d2817683cb204442782131165078e17a8121097a110a0f0c1f103c90016002835e83bf09ec2064199833222f20edc7e7030a218a0d2c1a505d60bbc48241c1899a0a5a0dfc23909390696488890105e2243a0ccc8bf05da22e20c7c2e7121505e647e88fb05da23e20bbc91312060bb448740af815e04e20b8c469061d039e39e870d0e76039c38a416f834a0e4a0b6c11d10961f1c0bf8836823b04740bc818503061f4a0b5c47502dd05a61bf83b482cf09f45144157898212aa065c16302da02ce019839c811f0fac22e40438022010a045c41d0725010e02188d2810b0fe423b4083858a1f7a02dc8c511820b84461404f888610ac4a9830e8087004418540318022127a010c0210ff9007607082a280230074302801d131e00740d78601052200442ae816b0062138c1ee840c806300740d786010a5e13644e68331003a06bc300855d0022094c0218431088612e40188246808706bc008801d0c0210c40048a0f12b2013c4a283fd008605c44c2807c809f023c0cc8492806327744a2401d803a06bc04480cb052202cc008803106ee013c0c681db02d6118c2538400809f06bc044817700b500c60c5802f009d007606581af011200740c681df011604cc0ed801104aa00244ac824502ae020c01880850565020e0d780cb011200740c681df011e27344c080b3032a0644041415784a608041f38a0c810706bc19b830d037e1202027ca1703b50076059804f035e11ec0ab8089019600240b38053031e00940ef89cd03b612040f08083066e0c344a4801d073612ca0b3c0b302ae05dc0cb405b80b6065a0abc1af010200440c581fc8197189c059c0b30196063c0d781670ab9032e05982910196138c0d7808901b30ddc0da40cb8166101c0f580cb031a09144e68331139a25140f1835901b21d3c0ab40cb816606bc0088089141e25640f58407032e124c0b4857106b200440b581af0112283c4ac82910aa6043c4c280cb06da07b422081c1072507b64f6874f096606fc0f684c683830dcc1f5847681b31d3c0df40b3816600ac0d7801101b2154c089810f004a020410481fa816700440d7828106b207ac0598147065e01f4089810904120a74031823100f502ce0f5828106b206bc00881c1016600cc10481630547038c0cb40b3860e09a403e810f02260424059829c850327bc0d780890886138c0e081eb050206bc044844309be27e44be429d8922109c0f7c1ef032d0a0618e81c284f7263c4fe42518fca23bc16288ec845b128c200422587d6117a101c359041101fe06b807e83fb25dc0cb41ef87fa0fa20f5c9770021074e41482c50f8106fe3fd81bf10fd0746056820280ff048403f41cd87da0d0a0e0c1ed133906f602682c0836b0fac23041b3873a0fa2098c131033106c605483928263002c09840b3892608dc514408586a202cc0424131800604c20d2c3c508e2092a0abc01104d207b42638a290c8d04fe4768213104d04ae09f81fd09620f3a054c47308de092a02dc16703b5016620d8392809f07bc2ba404b89b6) (ReplayFast.packedGroup 6 0x1b422e4073817226ca01fc03f00e60ecc0974073807e01cc03a84090792022c143808d032a050c0b6840300960462046c287007e02344c38287037200fc045808d00ea12d2046c3c902d9022e01f840e80db129425083eb0409018614780e30196004a01fc4df04460a1c0288061066200fc01c852307660abc1cc8170807f01440308331137e028c1d9815f007d0186030806d07660abc045804d02bd022e030806d07660abc21784df041206d2036c42f09be088c14381b9095605740ac83fb024e0c12030c4df04460a1c0dc811502ae12ac01c815d07f6018403a8159060a028c05d808c80c300d4030811500a20cc44df803e80c315a4026c19100c100fe1ac8143050e06e426f84ab02ba00e44c7803f0026038c06d8073023201d4025c12d01e60b3201fc02b0712137c143806d032a091c025828f02860324039803f027208ec4db846f0c1d012e03684df04460a1c02884c5099210c40ab842f0766091c0648143021601d4039804b013e0134058834080db01b4143842b02ae0ecc21881cb087a06b44f183a080db137c143806d0a4600e408a8203076606a2036c06d0766137c1118051081a0f841fc83fd07f6004c0038345068101b626f8223050e06e406089b7073e263c0098005054a0b74047405180a20ddc051405180da267c1ac805107aa025c094808a812f267c05580ec8117022c0b2899f07aa01b41ac80d909c20854055809b0946042404b409b86b20ec41bb80ab0012138425581570916026a036c99f0116036402883d509c20ec41438599023226dc036803902be072a06cc08b0862138414880d881f70fc40a440c3891e153204dc17b01f5022e4cf809b001201441ea84e107620d64055808b04460a1c2cc8075023212ac0ac812d04da0c1415c815c81570ec406180c081170ddc1d8816b02ae026c028899f09c20f5408c89b7011615bc007805102d605141d884e1095612241a2815906b201444cf83d50762046407b8a4306c206ec0558478828f12ac0bd815c824714940ce882505d22082076c3d5004a0a52069c02507c5030e028809d92ee082204dc333133d025e0d9845301b6004a028c051050e13841d8859901820d6c0da408f8b66063a028c1130762030406b8050810f0e4c133808e805300a40c9843a80ab0b6422f405380aa19f404e867f03921a1433d81d500a6021c16582b5012d021e28f84eb0bde015433e80870cf60754029813d0135015633d85ef0642027433f81c90d0a0154343867b05560cbc1ba80530bde030c15787f30b1e27b41de867481870aac273851d059d01562f781cf0d12090402a405380a602762f783770cf61a1419581c680ab07d402a409786ea1a0202ac2730441014e344867f0bde0724342867b00aa19cc02981d90d16076c340809d028e025c33b828f019206f425640978d02030c11e84d7077e17bc09e81c9012e1a1204ec3bf0bde04f40e48685046e0914344867709ae030c04bc0d3012e27d42af853302460cb404e80ed06760e3c34141db83920dd434241d983921a141ba86890d0207a42f741c9879607240e3c1c70ce617bc11882430d11071e0ec81c704821a220ecc9af0a7e156c26e85ef03ce19d434481d90cee2874232824108fd075618a85ee839f0c9c2f741c98d0a0c942f7403d87ea00f20e2c92f12560ba449641ab85e2165a0abc4bb02ad06a621f81b483170fec1e341538dea265204ac393044e115a030c18b0326004a006c153018e06ac0d480930891001e003800d00c100fe01f8094823f125c38d403d839e00f408f41bf84ea1182097c3c908c101be182806f037e04ba036c06d025e107424a407f805a01fa045c12f04ba022a0dfc38705b9030625e89c48133030442c809910dd067e4488833042623da066c19f0395027e00480cd013e08d206ec7f701ba1fc20cec2f105ce20aa088c07d022207ea0cdc20f1015060e40782811099014603e802d00a105e60c181da81d702e40754135883204d20b5c4a70459029e01680a682b301a418c414d801e01f42438206826f11b418d413583aa22b2094c245095903ae0b18033049902be11980ae81cf023418140c18546086c1078818815f1d5419383230c8d02ae214834b069d02a610882811091027e23a822903d502661088802811b023418b409187ae091a041c23f0ac9014608681fa8097044408584528027004c02580090132020c0cd80d706ea0cbc287844106ee10fc039825f00a204dc0da4083809602640098083017e0de4004807304be0244198408380960264004819a8097004c21f809901060a3c025898b0156110421280090a7202a40cf84bf04b21082041c04b013202bc0cb815901060ddc0ff80c08107012c057812903fa039c075837906ae09640df809f0526020a094c04b02520de41ab8259031d04a602580e786e607fc49e40d186e60212025c0af03fa004c220843f0252012c057c09905b2034405780d701be05ac14187a9131616cc2b681350522039a09ac135029a1e943ab8791058a06220b6c35b08c105ae05780d105160a3409ac0df01ae039a057c013025203442208135015e1032068c09902d615a4068416b802614bc04c843f0926251409a840d07f20f440af83fe826b004c0948125887e110411240eb8d3a2802073c12109e1034621e84f0813301f404c80bf1296))) (q (ReplayFast.packedGroup 6 0x128c0ae83fd00bd0036001803f001a02240a7400d807e009c0068487001e0ac2006c00d028600fc4e18a0d091e03dc1428119094a003c2bc8491008a04d411380ea804f00fc1d0806712ba00340a18063000600fc02484a709460424018802704f900c611b80310105009e06d802680cf270c5064027811e0242006c0b9140e035c08989b7020e044c05e80b90286018c001803f0012043404f825f004e024c08d860100ce121c4e1800c80cf28141588235018a024408e40638006057a02ec9870806049c02e405f946210d40998255024d014645b88550426205a025c4a7094603aa001c04b0dce002400181090096017c1fb84c500a203341bc405f87ee131408f86e7013610bc065404b8096091400184a3094e03fc07580d1028d012e0018109022600fc0a1804b00be124407884a3094e03ac07f80848043018c010884e80c7008c00f88108097000c089803f0096017e031849300be01ea025c03f0112000c084828502c2050c0288491009628c42188437079a069c18688bd03861402025c49102420522001c03f019e05840a1800902ae26dc0018107009601ac033849101aa07740a4406b820e02f405c814300c6024c12f80270165012e0718003819e03840678143023203cc07b82b1136e00fc0b08051000603b405783390131000e0a180cf024e100c02e8373023203cc07b82b102ae00fc0b0800900a228340d281dd036e012c0018a0100d6137c521804880d726dc0ab806f0d960cc404c404b81ea012a006c14300d60032070c181025d033e01f8161007e05f40a180e1008a129425080ef0216003c00480cf089e0534103824b142e068c0128148819f129425483b3007e033a070c03f02fa003c25284a9076609140ad8579019f051c0448049830601240cd87fc8167033c0a4408f83ae02ca018c0310a6e16ca02cc61503e21ad2022c4ad01920094088402980ca284a005c43f0882002c02c8359011e23440088413005221ec07080450fea061421c80dd81f6126c094408f85d20162014c029011e013404b405980160fec1ac88cb02d621d402c8175030a142c06e416b809a103202cc05900160d64465801107f610fc22080090872038407d841102cb03fc12540e18036007c06e80e10245016624d8032801711040c582f90016143c1b58058818f0dac058404580ca002401280c703ee02ec022833080cb018c032812080b3016416d416388820566077840c81f303e405d814306020d0416082fd01e102ee1bb805108c50176004805f00ba02ea022c00905f6011405d415588d2110a0a8c0eb091a04b20a7c1bf0277137c0a341258276014a019c0330249029e01980a680d700cc03540d38066034a03ac03300e9021e0198086829300cc0f7411180660442030c03300c1051e01981b4816700cc059414580660732056c033015904e6019827a80b300cc02c412d80660a5a095c03302dd04a60198224824300cc0b9411f806613a208dc03308e9045e01982ac822b00cc228410d80660482082c03307d903fe01983ea81e300cc28340d580660352077c03307b9009e0198026808300cc02040ed80660e7a075c0330725036601984df091a0f72066c03300120e7c0d240cb82660dba062c1b70d561aa413589ce818307c430d40bb8066050c267409581d613c201cc0330322101c004897f089e057426f824f00720252058c2f9033101e603c893705ca24e204ec43d03ed00ce1ac809d016200cc4ff875f04221e3a058c09d006627fc10480b10175027604e803313fe1d941048799016208343d040bb85261d8c1088796813b00cc04e40b183220a3c123403b80760fd40bf877481570a7c19e40a98022152435640a7889e0554156845e813f00cc053407f806601fa03cc2ed035501ce062807280ef00b403b810d006611aa036c07900f9018607f81cc809309a40544037806e027c34f4037806e01242f9805101561932024c03703ce1a3c02880ab0e4900de26a818908d2138c221832f00920024055806d03ce018438b871d0e4a0e54169803700721c4c082837b01e101b609d84d5031211a427180ab0c9a00240248037007218f4137806d06ee270a036c00909aa062423484e304ce25e40d881170c5900e614682830072033403640ab813e1a7c05580b10c82062426a83a309c609e4268846912f209041ba811f08ce27d4105855f0ab2046c299856306c60aa422182a7043e0cec2988645071618f2058c49b06ea08bc4bc406183ce1c8c0f3804909ae0904030872500a202c4347871301de13cc1d283770e31018626a818908d2090409e81e709c601844ec87130a22257c2ad84650dbd02c614181508157027c1bb869e813f062426a846912f2027c058864d079602aa058c09f0482012426a8523007e0c1c52285f2813f090402484d503ce027c3928523007e0c1c522868e815725e434f8141013e09044ec83650a2a047c2a1899506e6190204fc1e7048209e41b2812b023e0dcc38c406184e2121424d8979027a079c12081c107461c641b8822e806b004410040338066252c4bb814f097a0d6c2318147007e07fc1ae40338066130c25e829101c200d4030840e8067038c01981631405026e373844d049d004e1ac8012806f00dc0264097881e263c009407f81be01fa047c1910ad9023626f81f2811700440f6407586aa) (q (ReplayFast.packedGroup 6 0x16003800b07ee0f9400a83e100ea0ff40078359001202bc014807d03fe00144e680e7005e072c00c807106a6278a004c0090005001e005800d132d000e00583fd0005001618689530051000e00280128003000412380030192077a001c001048e0044113800105b2001c0e580090176000c271843f01d607fc0c340118002057a004c01d00020b640018331000e000426f815f0022072a001c0090005004600a80110536123c4e6878a800f007c000800701c6056c00b401f803e137c25589b7091e000416c829b001a091c0ff8260803f137c2508010803b000402a401b8016265c1fc83f70095006624c8404802f25fc024401587be002a008c0ef0015003e1fd800b881200042064007800e002c008800f0d721aec00885ff027a005c00a8058802f02ec03e401588fa2652007c00f048607c400a8011002e016400e86b6802f003c12180150da2002e0088083006a002c183801100321ae435d801b002e014a00dc0110d760dcc00d86b2803300d4008800f002a07c400c83730c2500660088019003b119c00880bb00a60494351401b817600661b28058802f059c1bb8058802b0044060400f83e213fa005c1f300160684271801104b602a2005c00b046e07cc0d0808d09c6003c00881f10182016430c814100ae054c30983730115003e00886b9001608dc35a86f5135d002e30080890262002c0f981a109c6023400881790d721aec24186b4801702044b980968007117c26f83348003007400080030016003c00a801700660bc4176831f11e5005e00685530002003c011800b06b2101c0ba8017003e00c2007c00b003a00040018359009a006400782f1100d00661ac804d0002002c00180330035003e1ac804d0032000400580030302003c1788865041a216a00cc015031a000400583ef00060d64026840700120bc400f88850036214c41d885b00621104019801102960d4c0b2801901da2234208854b018e111c055888080170074000800306b2013400284070012007c005889110aa008444282eb031a01a427e888b088200cc0b280ed018e009401b400b86b2007c0138347003a0004001804d000a05d400a819f00a20bac172801107e6002c109825111ea23c4220803305f2031c0a84027803a000c1ac804d0062118c2348181001e0142010c8671012083410b885d10e2003c4bf401f897610fc217802a80370bc417688888033002421c849b09be05942088422801700040018359000a101c09181d3106201a405882f908820dac09c4007801a01f2000c00706b20134000887d016a005409f4001803611a40188353080e001c00d846900620d1c1ac804d000a002c0004017801210e424d81a5082203ea00ac00312fe003c0c0400b81420ebc2bc8027014d0006005800702ea00041f880150f8613ec27684f70a52007c00b800306b2084c05b810300fa00e447488eb072a0292005c00702ea000400a801f080e002421c83db088a03ec150824a8003005c0c6801b08d2005400380b500060d640268005080e05d4004887b0f96221441c82ef003221dc220800b02ca03fc4398411083e210c01d803d0a060004276852b007e0d2401680b707b20e9c010403f801208e41a9800d03fe0102016c87b016a21e41a480a5072a02da010c0090872092c13184111086108c2aa803a802f0d6400d8469002a001c001804d080e05d400484390042126c26f8267001a06040b2806d001e104400b80fb10c2083442b40218066001c0018359009a05dc01082ef043221ea010c359009a21dc003800306b2086401981768037001c1ac804d00360d6400380b5009a0084469884f002a000c0ba8439093600340c080fb08aa1054450401b816a25fc0f24015800e000c1ac804d035e0044021884f11a6005414d82191171005646881371299001e1ac804d000e00540d78011008620440168a16800f0d640268007100100561ac801d104e0d64002801d0f7e006c0018825002a11a42038175001210e417788230882059420880dc803b0d640268006802b0d640268811000f005400e400386aa000c1e984e306b20ca4015400386b2101c0018331000e137c0154007866212bc1bc83b90eb6047c11c80ca8007011c1bc8407001210bc0228441007e03ac095836b000e094c00183b4808f101c004829904ce0ed2022c42f06f212bc25b89550492137c1dc83b501f20d9c1be82fe808301840a28115071a0da41c2403f86f20da4082811702d203aa015c155009d00a603c81c4804b220c43e82c50f9d005606f80d7021a025406b80df021a002403f8077008e097a003c33104a60eda002c029000a03a4003802b06aa064c1ad843d00ba07da003c00500560d4c03281f7004a00240878109000601044bf80730029001616c845f01ca10341fc842d01b20f440068007000a0404069402b814600ac01f895d09c60024043843f134900ae01f832909c6064c015800907a6110c0aa84af12b610ac1278463089e003425483a9013a04b407e81d100b500fe231895d080e002426f8117010e11341688340806304ec2314027844e08ac0cb400f801a003c141807c801f113c34d800d80c6050c00683b3017e116c0078257004e128c09380ad0091009e013800309be103a013c00302b1003e001803f011207cc046844302c600341d9803f0006023406186010012) (ReplayFast.packedGroup 0 0xd800300020ddc0974003800a0ce4000c0010005)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14393 : (runProg 6 (evenMask 217) (s14393,get4 s14393 0) p14393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h26 h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u124 := (R u122 (R u116 (R u108 Z3111 108) 116) 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s14393 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z7043,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1283 u90 90),(R u113 Z2633 113),(R Z4769 u72 72)⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),Z7261,(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,Z1534,(R (R (R Z3097 u44 44) u52 52) u58 58),Z5082⟩,⟨⟨Z669,Z7645,Z669,Z669⟩,Z2027,Z3500,Z5412⟩,⟨Z978,Z2338,(R Z4018 u72 72),Z6246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7129,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1356,(R Z2750 u118 118),(R Z4805 u72 72)⟩,⟨⟨Z406,(R Z7401 u88 88),Z406,Z406⟩,(R u49 (R u1 Z1679 1) 49),(R u122 Z3209 122),(R Z5156 u100 100)⟩,⟨⟨(R u15 Z735 15),(R Z7703 u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u38 Z2043 38),Z3680,(R Z5470 u100 100)⟩,⟨Z1059,Z2364,Z4318,Z6450⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7191,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 (R u26 Z1407 26) 32),(R u116 Z2902 116),(R (R Z4861 u72 72) u100 100)⟩,⟨⟨(R Z510 u90 90),(R Z7512 u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,(R Z1815 u100 100),(R u127 Z3254 127),(R Z5212 u100 100)⟩,⟨(R u32 (R u15 Z768 15) 32),Z2121,Z3761,Z5507⟩,⟨Z1091,(R u63 (R u15 Z2421 15) 63),Z4468,(R Z6746 u118 118)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z7228,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1495,(R (R u122 (R (R Z3015 u90 90) u114 114) 122) u124 124),(R Z4891 u72 72)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z7553 u88 88),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u38 Z1925 38),(R u127 Z3293 127),Z5356⟩,⟨(R (R Z915 u90 90) u114 114),Z2205,Z3864,Z6118⟩,⟨Z1181,(R u113 Z2531 113),(R Z4688 u124 124),(R Z6799 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7051 u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z1289 26),(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u124 124),(R Z4784 u72 72)⟩,⟨⟨(R u15 Z320 15),Z7274,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1547 u90 90) u96 96),(R u127 Z3151 127),(R Z5086 u124 124)⟩,⟨⟨(R u70 Z705 70),Z7660,(R u70 Z705 70),(R u70 Z705 70)⟩,(R u38 Z2031 38),Z3572,(R Z5433 u100 100)⟩,⟨Z987,Z2342,(R Z4038 u72 72),Z6278⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7143 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1375,(R u63 Z2826 63),(R (R Z4811 u72 72) u124 124)⟩,⟨⟨(R u65 Z437 65),Z7437,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u122 Z3222 122),Z5195⟩,⟨⟨(R u79 Z745 79),(R Z7728 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2047,Z3697,(R Z5486 u124 124)⟩,⟨Z1072,Z2377,Z4340,(R Z6486 u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7202 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1447,(R u122 (R u113 Z2940 113) 122),(R (R Z4865 u72 72) u100 100)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7522 u88 88),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1831,(R u127 Z3261 127),(R Z5317 u100 100)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2141,Z3765,Z5628⟩,⟨(R u70 Z1119 70),(R u127 (R u79 Z2447 79) 127),Z4502,Z6753⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z7238,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1500,(R u63 Z3025 63),(R Z4898 u72 72)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z7591,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u38 Z1932 38),Z3395,(R Z5375 u100 100)⟩,⟨Z948,(R u108 Z2218 108),Z3875,Z6154⟩,⟨(R u32 Z1191 32),(R u113 Z2537 113),(R Z4722 u124 124),Z6829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7085 u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u26 Z1294 26),Z2700,(R Z4792 u72 72)⟩,⟨⟨(R u79 Z344 79),(R Z7288 u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3162 127),Z5094⟩,⟨⟨(R u70 Z712 70),(R Z7671 u118 118),(R u70 Z712 70),(R u70 Z712 70)⟩,Z2035,Z3616,Z5442⟩,⟨(R u116 Z1011 116),Z2348,(R Z4216 u100 100),(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z7156 u118 118),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1390,(R u127 Z2841 127),(R Z4832 u72 72)⟩,⟨⟨(R u65 Z452 65),(R Z7490 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),(R u63 Z3237 63),Z5201⟩,⟨⟨(R u79 Z750 79),Z7776,(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R (R Z2078 u72 72) u100 100) u102 102),Z3721,Z5496⟩,⟨Z1077,Z2390,Z4358,Z6554⟩⟩,⟨⟨⟨Z139,(R Z7208 u88 88),Z139,Z139⟩,(R Z1470 u31 31),(R u113 Z2952 113),(R Z4879 u72 72)⟩,⟨⟨(R u79 Z556 79),(R Z7527 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1871,(R u63 (R u32 Z3268 32) 63),Z5323⟩,⟨(R u113 (R u65 Z853 65) 113),(R u108 Z2164 108),Z3830,(R (R Z5766 u100 100) u124 124)⟩,⟨Z1167,(R Z2479 u44 44),(R Z4580 u100 100),(R Z6765 u88 88)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7246 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1504 32),(R u127 Z3061 127),(R (R Z4903 u72 72) u124 124)⟩,⟨⟨(R u15 Z634 15),(R Z7610 u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1941 38),Z3451,Z5390⟩,⟨Z967,(R u108 Z2269 108),Z3885,(R Z6178 u88 88)⟩,⟨(R u32 Z1199 32),(R u49 Z2548 49),(R Z4755 u72 72),Z6840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7100,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z1302 26),(R u113 Z2739 113),(R (R Z4797 u72 72) u124 124)⟩,⟨⟨Z372,(R Z7351 u118 118),Z372,Z372⟩,(R u32 (R Z1630 u31 31) 32),(R u127 Z3166 127),(R Z5100 u124 124)⟩,⟨⟨Z720,Z7690,Z720,Z720⟩,Z2039,Z3620,(R Z5466 u100 100)⟩,⟨Z1045,Z2360,Z4262,Z6406⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7178,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 (R u26 Z1395 26) 32),Z2859,(R (R Z4836 u72 72) u124 124)⟩,⟨⟨(R u76 Z486 76),(R Z7502 u88 88),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1810,(R u127 Z3249 127),(R Z5206 u124 124)⟩,⟨⟨(R u79 Z757 79),(R Z7828 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R (R Z2082 u72 72) u100 100) u102 102),Z3756,Z5503⟩,⟨Z1083,(R Z2400 u102 102),Z4366,Z6616⟩⟩,⟨⟨⟨Z164,Z7220,Z164,Z164⟩,Z1491,(R u113 Z2958 113),(R Z4885 u72 72)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z7537 u88 88) u118 118),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R Z1919 u102 102),(R u63 Z3272 63),Z5346⟩,⟨Z902,(R u108 Z2177 108),Z3859,Z5990⟩,⟨(R Z1176 u88 88),(R u49 Z2511 49),Z4638,(R Z6794 u88 88)⟩⟩,⟨⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z7251,(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,(R u32 (R u26 Z1513 26) 32),(R (R (R Z3092 u44 44) u52 52) u58 58),Z5076⟩,⟨⟨(R u79 Z648 79),Z7633,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2004,Z3491,Z5398⟩,⟨Z972,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z3992 u72 72),Z6194⟩,⟨(R u26 Z1236 26),(R u116 (R u113 Z2622 113) 116),(R Z4764 u72 72),Z6856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7046,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1285 u90 90),(R u113 Z2635 113),(R (R Z4774 u72 72) u100 100)⟩,⟨⟨Z300,(R Z7263 u118 118),Z300,Z300⟩,Z1535,(R u63 Z3127 63),Z5083⟩,⟨⟨Z671,Z7648,Z671,Z671⟩,Z2028,Z3505,(R Z5415 u124 124)⟩,⟨Z981,Z2339,(R Z4028 u72 72),Z6250⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1364 u31 31),Z2775,(R Z4807 u72 72)⟩,⟨⟨(R u1 Z414 1),(R Z7404 u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1695 65) 113),(R u122 Z3210 122),Z5171⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z7708,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R u38 Z2044 38),Z3683,(R (R Z5471 u100 100) u124 124)⟩,⟨Z1064,(R u38 Z2365 38),Z4322,Z6454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7192,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1412 32),(R (R Z2909 u88 88) u118 118),(R (R Z4862 u72 72) u100 100)⟩,⟨⟨(R u15 Z531 15),(R Z7514 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1819,(R u127 Z3256 127),(R Z5245 u124 124)⟩,⟨(R u79 (R u76 Z785 76) 79),Z2133,Z3762,(R Z5508 u124 124)⟩,⟨Z1094,(R u127 (R u79 Z2437 79) 127),Z4482,Z6748⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z7231,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1496,(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u124 124),(R (R Z4892 u72 72) u124 124)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z7571,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u38 Z1927 38),(R u127 Z3298 127),Z5360⟩,⟨Z917,(R Z2212 u44 44),Z3866,Z6122⟩,⟨(R u32 Z1184 32),(R u113 Z2532 113),Z4692,(R (R Z6804 u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7082 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u26 Z1290 26),(R (R u116 (R Z2695 u114 114) 116) u124 124),(R Z4786 u72 72)⟩,⟨⟨(R u79 Z340 79),(R Z7276 u118 118),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1549 u90 90) u96 96),(R u127 Z3152 127),Z5087⟩,⟨⟨(R u70 Z706 70),Z7663,(R u70 Z706 70),(R u70 Z706 70)⟩,(R u38 Z2032 38),Z3589,Z5437⟩,⟨(R u116 Z1000 116),Z2344,(R Z4040 u72 72),(R Z6286 u118 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7148,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1382,(R u127 Z2834 127),(R Z4826 u72 72)⟩,⟨⟨(R u65 Z440 65),(R Z7442 u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u38 Z1723 38),(R Z3227 u118 118),Z5196⟩,⟨⟨(R u79 Z747 79),Z7741,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2048,Z3704,Z5487⟩,⟨Z1074,Z2378,Z4342,Z6494⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7203 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1452,(R u122 (R u113 Z2943 113) 122),(R (R (R Z4866 u72 72) u100 100) u124 124)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7523 u88 88),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1840 u44 44),(R u127 Z3263 127),Z5319⟩,⟨(R u49 (R u1 Z827 1) 49),Z2143,Z3810,Z5704⟩,⟨(R (R Z1124 u88 88) u118 118),Z2454,(R Z4560 u100 100),Z6754⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7239,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 (R u26 Z1501 26) 32),(R u63 Z3037 63),(R (R Z4899 u72 72) u124 124)⟩,⟨⟨(R u76 Z612 76),Z7593,(R u76 Z612 76),(R u76 Z612 76)⟩,(R u38 Z1935 38),Z3399,(R Z5378 u100 100)⟩,⟨Z951,(R u108 Z2223 108),Z3880,(R Z6162 u118 118)⟩,⟨(R u32 Z1193 32),(R u113 Z2538 113),(R Z4724 u124 124),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7087 u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z1296 26),(R u49 Z2706 49),(R Z4793 u72 72)⟩,⟨⟨(R u79 Z346 79),(R Z7308 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1617 32),(R u127 Z3163 127),Z5096⟩,⟨⟨(R u70 Z714 70),(R Z7683 u118 118),(R u70 Z714 70),(R u70 Z714 70)⟩,Z2036,Z3617,(R Z5444 u100 100)⟩,⟨(R u116 Z1012 116),(R u38 Z2350 38),(R Z4248 u124 124),(R Z6362 u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7168 u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1392,(R u127 Z2846 127),(R Z4833 u72 72)⟩,⟨⟨Z455,(R Z7491 u88 88),Z455,Z455⟩,(R (R Z1762 u100 100) u114 114),(R u63 Z3241 63),Z5202⟩,⟨⟨(R u79 Z751 79),(R Z7780 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R (R Z2079 u72 72) u100 100) u102 102),Z3722,(R Z5497 u124 124)⟩,⟨Z1078,Z2393,Z4360,Z6556⟩⟩,⟨⟨⟨Z141,(R Z7211 u88 88),Z141,Z141⟩,Z1478,(R u113 Z2953 113),(R Z4880 u72 72)⟩,⟨⟨(R u79 Z557 79),(R (R Z7529 u88 88) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u38 Z1873 38),(R u63 Z3269 63),Z5324⟩,⟨(R u113 (R u65 Z856 65) 113),(R u122 (R u108 Z2165 108) 122),Z3832,(R Z5767 u100 100)⟩,⟨Z1168,(R u108 Z2491 108),(R (R Z4584 u100 100) u124 124),Z6767⟩⟩,⟨⟨⟨(R u70 Z281 70),Z7248,(R u70 Z281 70),(R u70 Z281 70)⟩,(R u26 Z1507 26),(R u127 Z3062 127),Z5057⟩,⟨⟨(R u79 Z645 79),Z7614,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1978,Z3456,Z5393⟩,⟨Z969,(R u108 (R u76 Z2272 76) 108),(R Z3986 u72 72),Z6182⟩,⟨(R u32 Z1200 32),(R u49 Z2551 49),(R (R Z4758 u72 72) u100 100),Z6841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7111,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z1305 26),(R u113 Z2743 113),(R Z4798 u72 72)⟩,⟨⟨(R Z375 u6 6),Z7355,(R Z375 u6 6),(R Z375 u6 6)⟩,(R u32 (R Z1631 u31 31) 32),Z3177,Z5101⟩,⟨⟨(R u15 Z727 15),Z7693,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2040,Z3641,(R Z5467 u100 100)⟩,⟨Z1046,Z2361,Z4264,Z6410⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7184,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u26 Z1398 26),Z2883,(R Z4837 u72 72)⟩,⟨⟨Z492,(R Z7503 u88 88),Z492,Z492⟩,(R Z1812 u100 100),(R u127 Z3250 127),Z5207⟩,⟨(R u32 (R u15 Z761 15) 32),Z2083,Z3758,(R Z5504 u124 124)⟩,⟨Z1085,(R u63 (R u15 Z2411 15) 63),Z4368,(R Z6624 u118 118)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z7223,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1492,(R u122 Z2997 122),(R Z4886 u72 72)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z7539 u88 88),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R Z1920 u102 102),(R u63 (R u32 Z3273 32) 63),Z5347⟩,⟨(R (R Z912 u90 90) u114 114),(R u122 (R u108 Z2178 108) 122),Z3860,Z6102⟩,⟨(R Z1177 u88 88),(R u49 Z2518 49),(R Z4644 u124 124),(R Z6796 u88 88)⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z7253,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,(R u32 Z1515 32),(R (R Z3094 u44 44) u58 58),(R Z5078 u100 100)⟩,⟨⟨(R u79 Z656 79),Z7636,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2010,Z3495,Z5399⟩,⟨Z973,Z2319,(R Z3998 u72 72),Z6218⟩,⟨Z1273,(R u116 (R u113 Z2623 113) 116),(R (R Z4766 u72 72) u124 124),(R Z6867 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7047,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1286 u90 90),(R u113 Z2636 113),(R Z4781 u72 72)⟩,⟨⟨(R u15 Z308 15),Z7268,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1536,(R u63 Z3128 63),Z5084⟩,⟨⟨(R Z695 u6 6),(R Z7650 u118 118),(R Z695 u6 6),(R Z695 u6 6)⟩,Z2029,Z3517,Z5416⟩,⟨Z982,Z2340,(R Z4034 u72 72),Z6254⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z7133,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1369,Z2806,(R Z4809 u72 72)⟩,⟨⟨(R u1 Z415 1),(R (R Z7409 u88 88) u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u122 Z3215 122),Z5182⟩,⟨⟨(R u79 Z742 79),(R Z7710 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u38 Z2045 38),Z3684,(R Z5472 u100 100)⟩,⟨Z1070,(R u38 Z2366 38),(R Z4330 u100 100),Z6458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7195,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u76 Z1428 76),Z2912,(R (R Z4863 u72 72) u100 100)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7515 u88 88),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1822,(R u127 Z3257 127),Z5314⟩,⟨(R u79 Z788 79),Z2134,Z3763,(R Z5613 u100 100)⟩,⟨(R u70 Z1108 70),(R u127 (R u79 Z2443 79) 127),Z4498,(R Z6750 u88 88)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z7234,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1497,Z3018,(R Z4893 u72 72)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z7581,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R u38 Z1929 38),Z3357,Z5362⟩,⟨Z938,(R Z2214 u44 44),Z3868,Z6126⟩,⟨(R u32 Z1187 32),(R u113 Z2533 113),Z4710,(R Z6816 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7083 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z1291 26),(R (R u116 (R (R Z2697 u100 100) u114 114) 116) u124 124),(R (R Z4789 u72 72) u100 100)⟩,⟨⟨(R u79 Z341 79),Z7279,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3153 127),Z5089⟩,⟨⟨(R u70 Z708 70),(R Z7665 u118 118),(R u70 Z708 70),(R u70 Z708 70)⟩,(R u38 Z2033 38),Z3613,Z5439⟩,⟨(R u116 Z1005 116),Z2345,(R (R Z4044 u72 72) u124 124),Z6310⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z7150 u118 118),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1388,(R u127 Z2837 127),(R (R Z4828 u72 72) u100 100)⟩,⟨⟨(R u65 Z446 65),(R Z7472 u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1736,(R u63 Z3233 63),(R Z5198 u100 100)⟩,⟨⟨(R u79 Z748 79),Z7750,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2050,Z3716,Z5490⟩,⟨Z1075,Z2380,Z4350,Z6538⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7204 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1464,(R u122 (R u113 Z2946 113) 122),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u79 Z550 79),(R Z7524 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1843 u44 44) u52 52),(R u63 Z3265 63),Z5320⟩,⟨(R u49 (R u1 Z830 1) 49),Z2145,Z3813,(R Z5762 u100 100)⟩,⟨Z1129,(R Z2475 u44 44),(R Z4568 u100 100),Z6757⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7240,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1502 32),(R u127 Z3056 127),(R Z4900 u72 72)⟩,⟨⟨Z618,(R Z7595 u118 118),Z618,Z618⟩,(R u38 Z1936 38),Z3418,(R Z5379 u100 100)⟩,⟨Z965,(R u108 Z2224 108),Z3881,Z6170⟩,⟨(R u32 Z1196 32),(R (R u113 Z2540 113) u114 114),(R Z4732 u124 124),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7091 u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u26 Z1299 26),(R u49 Z2707 49),(R Z4795 u72 72)⟩,⟨⟨(R Z349 u72 72),(R Z7313 u88 88),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u32 Z1624 32),(R u127 Z3164 127),Z5098⟩,⟨⟨(R u70 Z715 70),Z7688,(R u70 Z715 70),(R u70 Z715 70)⟩,Z2037,Z3618,Z5450⟩,⟨(R u116 Z1016 116),(R u38 Z2357 38),Z4254,(R Z6374 u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7174 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1393,(R u127 Z2847 127),(R Z4834 u72 72)⟩,⟨⟨Z459,(R Z7494 u88 88),Z459,Z459⟩,Z1770,(R u63 (R Z3247 u31 31) 63),Z5204⟩,⟨⟨(R u79 Z752 79),Z7799,(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R Z2080 u72 72) u102 102),Z3724,Z5498⟩,⟨Z1080,(R Z2395 u102 102),(R Z4362 u124 124),(R Z6562 u118 118)⟩⟩,⟨⟨⟨Z160,(R (R Z7213 u88 88) u118 118),Z160,Z160⟩,Z1481,(R u113 Z2955 113),(R (R Z4881 u72 72) u124 124)⟩,⟨⟨(R u76 Z593 76),(R Z7531 u88 88),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1911,(R u63 Z3270 63),(R Z5325 u124 124)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u122 (R u108 Z2174 108) 122),Z3854,(R Z5783 u100 100)⟩,⟨Z1171,(R u108 Z2498 108),(R Z4588 u100 100),Z6768⟩⟩,⟨⟨⟨(R u70 Z290 70),Z7249,(R u70 Z290 70),(R u70 Z290 70)⟩,(R u32 (R u26 Z1511 26) 32),(R u127 Z3063 127),Z5073⟩,⟨⟨(R u79 Z646 79),(R Z7616 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2001,Z3465,Z5394⟩,⟨Z970,(R u108 (R u76 Z2275 76) 108),(R Z3988 u72 72),Z6186⟩,⟨(R u32 Z1202 32),(R u49 Z2610 49),(R Z4760 u72 72),Z6844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7121,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1343,(R u113 Z2744 113),(R Z4800 u72 72)⟩,⟨⟨(R Z377 u6 6),(R Z7399 u88 88),(R Z377 u6 6),(R Z377 u6 6)⟩,(R u49 (R u1 Z1669 1) 49),Z3187,Z5134⟩,⟨⟨(R u15 Z728 15),(R Z7695 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u38 Z2041 38),Z3654,(R Z5468 u100 100)⟩,⟨Z1057,(R u38 Z2362 38),Z4266,Z6434⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7186 u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1401 32),(R Z2884 u52 52),(R (R Z4839 u72 72) u100 100)⟩,⟨⟨(R u76 Z496 76),(R Z7505 u88 88),(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1813 u100 100),(R u127 Z3252 127),Z5209⟩,⟨(R u32 (R u15 Z766 15) 32),Z2084,Z3759,Z5505⟩,⟨Z1087,(R u63 (R u15 Z2417 15) 63),Z4454,(R Z6696 u118 118)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z7225 u118 118),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1493,(R (R u122 (R Z3012 u114 114) 122) u124 124),(R Z4889 u72 72)⟩,⟨⟨(R u76 Z602 76),(R (R Z7544 u88 88) u118 118),(R u76 Z602 76),(R u76 Z602 76)⟩,(R Z1922 u102 102),(R u63 (R u32 Z3274 32) 63),Z5349⟩,⟨(R Z913 u114 114),(R u122 Z2181 122),Z3861,Z6106⟩,⟨(R Z1179 u88 88),(R u49 Z2524 49),Z4648,(R Z6797 u88 88)⟩⟩,⟨⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R Z7255 u118 118),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,(R u32 Z1516 32),(R (R (R Z3095 u44 44) u52 52) u58 58),Z5080⟩,⟨⟨(R u79 Z658 79),(R Z7641 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2016,Z3496,Z5400⟩,⟨Z975,Z2326,(R Z4002 u72 72),(R Z6226 u118 118)⟩,⟨Z1274,(R u116 (R u113 Z2624 113) 116),(R Z4767 u72 72),(R Z7039 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7049,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1287,(R u116 Z2680 116),(R (R Z4782 u72 72) u124 124)⟩,⟨⟨(R u15 Z309 15),(R Z7270 u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1546,(R u63 Z3140 63),Z5085⟩,⟨⟨(R u70 Z702 70),Z7653,(R u70 Z702 70),(R u70 Z702 70)⟩,Z2030,Z3519,Z5431⟩,⟨Z984,Z2341,(R Z4036 u72 72),Z6262⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7135 u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1371,(R u63 Z2814 63),(R Z4810 u72 72)⟩,⟨⟨(R u65 Z434 65),Z7434,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u122 Z3216 122),Z5193⟩,⟨⟨(R u79 Z744 79),(R Z7716 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u38 Z2046 38),Z3686,Z5484⟩,⟨Z1071,(R u38 Z2368 38),(R Z4332 u100 100),Z6478⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7200 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),(R u49 Z2932 49),(R (R Z4864 u72 72) u100 100)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z7520 u88 88) u118 118),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1825,(R u127 Z3260 127),Z5315⟩,⟨(R u79 (R u76 Z791 76) 79),Z2136,Z3764,(R (R Z5615 u100 100) u124 124)⟩,⟨(R u70 Z1110 70),(R u127 (R u79 Z2446 79) 127),Z4500,Z6752⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z7236 u118 118),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1499,(R u63 Z3024 63),(R (R Z4896 u72 72) u124 124)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z7586 u118 118),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,(R u38 Z1930 38),Z3394,(R Z5374 u100 100)⟩,⟨Z940,(R u108 Z2217 108),Z3874,Z6130⟩,⟨(R u32 Z1190 32),(R u113 Z2534 113),(R Z4716 u124 124),Z6822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7084 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u26 Z1293 26),(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u124 124),(R Z4791 u72 72)⟩,⟨⟨(R u79 Z343 79),(R Z7281 u118 118),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3154 127),(R Z5092 u100 100)⟩,⟨⟨(R u70 Z711 70),Z7669,(R u70 Z711 70),(R u70 Z711 70)⟩,(R u38 Z2034 38),Z3615,(R Z5441 u124 124)⟩,⟨(R u116 Z1006 116),Z2347,Z4128,(R Z6350 u88 88)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z7154,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1389,(R u127 Z2840 127),(R Z4830 u72 72)⟩,⟨⟨(R u65 Z449 65),(R Z7489 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),(R u63 Z3234 63),Z5200⟩,⟨⟨(R u79 Z749 79),(R Z7752 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2064,Z3719,Z5495⟩,⟨Z1076,Z2384,Z4354,Z6540⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7205 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1465,(R u122 (R u113 Z2947 113) 122),(R Z4877 u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z7525 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1844 u44 44) u52 52),(R u63 Z3267 63),Z5321⟩,⟨(R u113 (R u65 Z847 65) 113),Z2154,Z3829,(R Z5764 u100 100)⟩,⟨Z1130,(R Z2477 u44 44),(R Z4572 u100 100),(R Z6762 u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7241,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1503 32),(R u127 Z3057 127),(R (R Z4901 u72 72) u124 124)⟩,⟨⟨(R u15 Z621 15),(R Z7603 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1938 38),Z3420,(R Z5381 u100 100)⟩,⟨Z966,Z2241,Z3883,Z6174⟩,⟨(R u32 Z1197 32),(R u49 Z2547 49),(R Z4752 u72 72),(R Z6837 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7093 u88 88) u118 118),Z35,Z35⟩,(R u26 Z1300 26),(R u113 Z2738 113),(R Z4796 u72 72)⟩,⟨⟨Z359,Z7346,Z359,Z359⟩,(R u32 (R Z1629 u31 31) 32),(R u127 Z3165 127),Z5099⟩,⟨⟨(R u70 Z717 70),Z7689,(R u70 Z717 70),(R u70 Z717 70)⟩,Z2038,Z3619,(R Z5465 u100 100)⟩,⟨(R Z1017 u88 88),(R u38 Z2359 38),Z4256,Z6402⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7176,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1394,(R u127 Z2852 127),(R Z4835 u72 72)⟩,⟨⟨(R Z481 u12 12),(R (R Z7499 u88 88) u118 118),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1809,(R u127 Z3248 127),Z5205⟩,⟨⟨(R u79 Z754 79),(R Z7801 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R Z2081 u72 72) u100 100),Z3733,(R Z5501 u124 124)⟩,⟨Z1081,(R Z2396 u102 102),(R Z4364 u124 124),(R Z6564 u118 118)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7217,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1482,(R u113 Z2956 113),(R Z4882 u72 72)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z7532 u88 88),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R Z1918 u102 102),(R u63 (R u32 Z3271 32) 63),Z5344⟩,⟨Z887,(R u108 Z2175 108),Z3858,Z5982⟩,⟨Z1174,Z2504,Z4634,Z6782⟩⟩,⟨⟨⟨(R (R u70 Z294 70) u72 72),Z7250,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,(R u32 (R u26 Z1512 26) 32),(R Z3068 u124 124),Z5075⟩,⟨⟨(R u79 Z647 79),(R Z7628 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2002,Z3488,Z5396⟩,⟨Z971,(R u108 (R u76 Z2281 76) 108),(R Z3990 u72 72),Z6190⟩,⟨Z1235,(R u116 (R u113 Z2621 113) 116),(R Z4762 u72 72),(R Z6846 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7126 u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1355,(R u113 Z2745 113),(R (R Z4803 u72 72) u100 100)⟩,⟨⟨Z378,(R Z7400 u88 88),Z378,Z378⟩,(R u49 (R u1 Z1675 1) 49),(R Z3200 u58 58),Z5137⟩,⟨⟨(R u15 Z731 15),Z7698,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u38 Z2042 38),Z3660,(R Z5469 u100 100)⟩,⟨Z1058,(R u38 Z2363 38),Z4302,(R Z6442 u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7188 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 (R u26 Z1405 26) 32),(R u116 Z2891 116),(R (R Z4860 u72 72) u100 100)⟩,⟨⟨(R u76 Z498 76),(R (R Z7510 u88 88) u118 118),(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1814 u100 100),(R u127 Z3253 127),Z5210⟩,⟨(R u15 Z767 15),Z2108,Z3760,(R Z5506 u124 124)⟩,⟨Z1089,(R u63 (R u15 Z2420 15) 63),Z4458,Z6738⟩⟩,⟨⟨⟨(R u76 Z181 76),Z7227,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1494,(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u124 124),(R Z4890 u72 72)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z7550 u88 88) u118 118),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1923,(R u127 Z3292 127),(R Z5350 u124 124)⟩,⟨(R (R Z914 u90 90) u114 114),Z2189,Z3863,(R Z6114 u88 88)⟩,⟨(R Z1180 u88 88),(R u113 Z2530 113),Z4680,(R Z6798 u88 88)⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u102 102),Z7258,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,(R u26 Z1519 26),(R (R Z3096 u44 44) u52 52),Z5081⟩,⟨⟨(R u79 Z660 79),Z7644,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2024,Z3498,Z5405⟩,⟨Z976,Z2327,(R (R Z4012 u72 72) u100 100),Z6242⟩,⟨(R Z1282 u90 90),(R u113 Z2632 113),(R Z4768 u72 72),Z7042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14393 ok14393)
