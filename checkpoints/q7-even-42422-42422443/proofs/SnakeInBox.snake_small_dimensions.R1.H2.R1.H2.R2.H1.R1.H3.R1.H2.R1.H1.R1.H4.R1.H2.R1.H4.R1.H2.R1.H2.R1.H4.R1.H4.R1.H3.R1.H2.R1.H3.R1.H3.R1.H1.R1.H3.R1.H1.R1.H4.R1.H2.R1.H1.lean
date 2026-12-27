import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s33142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 1098976173398753330) (lf 57349)) (node (lf 417827) (lf 12214255660) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 860285396368900132) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 1098986069003108360) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 138549404860440) (lf 9003002010946742485066) (lf 5033271307)) (node (lf 1581231) (lf 8855301948771138011194) (lf 1581231) (lf 1581231)) (node (lf 64327135158293) (lf 93465468461098) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 846753702739410956) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 783705505637187600) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 138552827412566) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1098986069003329604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280076) (lf 1080966172666970136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 765688908842614796) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 81367618715656) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 6936741474914936373286) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335431) (lf 3211625) (lf 990900775847247928) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1135017065582231596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832672909) (lf 1004418176631062564) (lf 14832672909) (lf 14832672909)) (node (lf 13724918087124272316500) (lf 120953259130888) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 24740957888517) (lf 981890282822516800) (lf 24740957888517) (lf 24740957888517)) (node (lf 11289920815357025861650) (lf 9150485886046581620800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215151126) (lf 1098976173398679602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619388) (lf 9003001976861882023948) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 122604941836296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 765702100364902436) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730829) (lf 14630469656) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821732469624815622) (lf 945832893937762316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 909817289648668680) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 9002893904764476096550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 7969876248729490063420) (lf 4630814725)) (node (lf 58827831877675) (lf 102266258800686) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302198289) (lf 122606687027238) (lf 5302198289) (lf 5302198289)) (node (lf 16712130775) (lf 7969732107153134878732) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 16644333688) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 13422461000) (lf 16443138197) (lf 16443138197)) (node (lf 48934106603593) (lf 12818645048) (lf 48934106603593) (lf 48934106603593)) (node (lf 1056891) (lf 765693304271880212) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 131951059927056) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685107357) (lf 107758515421192) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 1098993770618060882) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 8117369123332002562084) (lf 3490073) (lf 3490073))) (node (node (lf 778255) (lf 9150404801462079504412) (lf 778255) (lf 778255)) (node (lf 4899528773) (lf 1004393986301149204) (lf 4899528773) (lf 4899528773)) (node (lf 2072805) (lf 909820588183601160) (lf 2072805) (lf 2072805)) (node (lf 3293509) (lf 9002857878166480322602) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 9003002003250161090620) (lf 4765048839)) (node (lf 1351112876580225036) (lf 864791189650931766) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 120410953375891) (lf 105014769418282) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621024313) (lf 765688909446594572) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 2214731789) (lf 7379400270195359711248) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407757334) (lf 131955220676686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776136) (lf 891820484734795844) (lf 16644776136) (lf 16644776136)) (node (lf 2056415) (lf 990873288056438804) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 360472) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 122610311200776) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 738667307118723080) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 846766896878944292) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627507527822) (lf 981870486714220572) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028745) (lf 945860935041040404) (lf 7047028745) (lf 7047028745)) (node (lf 8855513644349823500462) (lf 118753161838600) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293521) (lf 990885383489945642) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548869) (lf 3539291) (lf 972880879511109688) (lf 548869)) (node (lf 1466531) (lf 12482723884) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 1004406082002976804) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 990900775847247880) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 9003002015344788996178) (lf 9597722763)) (node (lf 16174817455) (lf 9298059835337991585850) (lf 16174817455) (lf 16174817455)) (node (lf 64327403610181) (lf 1004410480989077554) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 7969876222341210996748) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 7379517363785671557136) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 136355548954736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 1004418178912763974) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 8117513229723985657876) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186389) (lf 981890277923356696) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940559313576148996) (lf 122604942196748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 909808493555515400) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 846767993437749286) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3342697) (lf 990902974870536248) (lf 1335443)) (node (lf 12282290311) (lf 14362001452) (lf 12282290311) (lf 12282290311)) (node (lf 1695823) (lf 990882084351082532) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 6124985642184786214924) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887652997285959254020) (lf 13423370312) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550824083) (lf 1080969471202066496) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 107764957872184) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025498824769596) (lf 6936714443421567451156) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5838921751) (lf 9150485859658302554128) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 105014366601224) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 111057654505546) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 7748398213060121411620) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939724) (lf 16912449560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 990868890211549196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925291) (lf 90166933094408) (lf 1925291) (lf 1925291)) (node (lf 3350935) (lf 9002812842170206535722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 7453376421863937851452) (lf 11074183301)) (node (lf 129205167055019) (lf 109962840309806) (lf 129205167055019) (lf 129205167055019)) (node (lf 184723188547600) (lf 1004410480183771174) (lf 184723188547600) (lf 184723188547600)) (node (lf 16577781975) (lf 6567788564747913576460) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 783705503086870544) (lf 13892722831) (lf 13892722831)) (node (lf 16443023509) (lf 9150566955237920948296) (lf 16443023509) (lf 16443023509)) (node (lf 48934106505241) (lf 134155384815672) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007727) (lf 765693307493105684) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 819740897712504856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980123837) (lf 122608834625544) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 118754235899992) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 882795691481956388) (lf 3440925) (lf 3440925))) (node (node (lf 1319055) (lf 9150422815860589019164) (lf 1319055) (lf 1319055)) (node (lf 7047028807) (lf 105013293023252) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 846774590507466760) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 9002893906963499352106) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 8117513256112264724548) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 9150485880549023481910) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 9002812825677532119052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805715085) (lf 8043483056850111528976) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 1117010363385823316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 1004413780731969604) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 7305757411287486660628) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 819750793317302296) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 134153237331976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 882782497342062600) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 8117450188125295378468) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 1134992876326518812) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 990873288258060308) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657395039200723048) (lf 882808885621522440) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227987) (lf 990889780730855474) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 891820483057057848) (lf 155659)) (node (lf 10773348923200854310916) (lf 105558753935404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509461643) (lf 891817740586237988) (lf 129206509461643) (lf 129206509461643)) (node (lf 2007157) (lf 990902974870536200) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 11678277678) (lf 1098999263142936668) (lf 13624270987)) (node (lf 1974417) (lf 117660227125306) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 972875382422962226) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 9002902897670079692812) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 9297978747454954586128) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 122605479125012) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567303803656110108) (lf 1004423676470984774) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3195139) (lf 972858890352525332) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 13422362648) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495621) (lf 1004410478438940684) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044900) (lf 81370839941128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 972868784883171366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1098993765584617528) (lf 1409359877)) (node (lf 127005338427527) (lf 16107044908) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 122606553202724) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 7969660049559096819724) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720901) (lf 688163) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 119859653066816) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 115461539381304) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050869) (lf 9002749779680795328532) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642887) (lf 8043708236831480463376) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 105014769303560) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 972892974609006674) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 9002776810074652622884) (lf 3293453) (lf 3293453))) (node (node (lf 270351) (lf 900805692213264412) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 122604942589964) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 882796790993436680) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 972870983906426922) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539321) (lf 909830485801779260) (lf 1105927)) (node (lf 1053937981793255562) (lf 131953073193006) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 1004418176765280294) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 9002758782482003574796) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 900799095143333904) (lf 13892706439) (lf 13892706439)) (node (lf 134152365310100) (lf 9298276015816687157320) (lf 134152365310100) (lf 134152365310100)) (node (lf 66526426865689) (lf 1004413780195098684) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457138689183988937637950) (lf 801722104512135188) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 1116978477548142616) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 115461539381256) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 120953259155548) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 990882084149461028) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 8855301932278463594524) (lf 1269903) (lf 1269903)) (node (lf 5973286981) (lf 1004406080929234964) (lf 5973286981) (lf 5973286981)) (node (lf 16175194343) (lf 945853783786012680) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 8117477213021594533930) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852274697) (lf 79167186206736) (lf 972885278631592004) (lf 40133852274697)) (node (lf 11745452175) (lf 1116992771199762486) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 909832139498405930) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284696) (lf 909804095509299212) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812111379) (lf 837748699420786704) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 16107044948) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825607806998102042) (lf 972885278027612228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105473) (lf 846758100785922068) (lf 2105473) (lf 2105473))) (node (node (lf 18143888187405) (lf 1116988373152940056) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231151776) (lf 1004384090159480844) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547813) (lf 972854491231649800) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 7969939285930133831716) (lf 3326247) (lf 3326247))) (node (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 14497161412) (lf 122605479460884) (lf 14497161412) (lf 14497161412)) (node (lf 7852679251) (lf 990895278289027080) (lf 7852679251) (lf 7852679251)) (node (lf 3408215) (lf 9002857882564526833714) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 990899676335603768) (lf 1204357)) (node (lf 1876133) (lf 109956800512044) (lf 1876133) (lf 1876133)) (node (lf 13624713357) (lf 909817291058266148) (lf 13624713357) (lf 13624713357)) (node (lf 66528306045013) (lf 115455700910088) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 138550948364346) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 97863514972210) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 8117540246923703418892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 9297996761853464100880) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 120959097626716) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 1099000917913403462) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 6567788577942053109796) (lf 3293443) (lf 3293443))) (node (node (lf 121508719763613) (lf 688152) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687948871) (lf 909832137485139980) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860028488) (lf 90163711868936) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522871) (lf 8117414160427787976742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 120953259130936) (lf 2483134469)) (node (lf 1400875) (lf 6863008546213539004462) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 860280998456541222) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 738667308461096972) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 14362894422) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685041813) (lf 7896134315027861192776) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061571222) (lf 118753631862840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549853) (lf 7453232284685629177876) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759285257) (lf 1116971880478834704) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 14965735432) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 1004423677276291154) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 1134992876326191132) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 1099000914021089292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2072811) (lf 801734195516096520) (lf 2072811) (lf 2072811)) (node (lf 3178821) (lf 7453331375972059414570) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 8117540273311982485564) (lf 4764803079)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 105014501376038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621122617) (lf 7453250294686092181516) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9346855575561) (lf 1080943082922508304) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 1117005965339295822) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 105015977771068) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105567) (lf 891794094777892884) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 105557411594264) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 122610042732552) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 134153237332072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 7305757420083579682852) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 109961632350236) (lf 1564823) (lf 1564823)) (node (lf 48933166948361) (lf 891794096455729172) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 107756703383560) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 8117513241818613563434) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143287027277830) (lf 10939924496) (lf 1098986069003403332) (lf 9740205143287027277830)) (node (lf 96218744414351) (lf 136351656640566) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 990896932791222314) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477912) (lf 76972793724940) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5570453523) (lf 1116971880478507024) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058732695606) (lf 1135039055815114836) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003407855771) (lf 107764958167108) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 8117450179329202356244) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 864793387331960856) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 860278797688422412) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 738671705165299720) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 9002983975657512042532) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 900815587817930796) (lf 1335331) (lf 1335331)) (node (lf 58829979607051) (lf 1004393987374891044) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255332403) (lf 945863679390810120) (lf 8255332403) (lf 8255332403)) (node (lf 3178841) (lf 9002920932959310135346) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 882808885621522488) (lf 90117)) (node (lf 1351843) (lf 1116992771199516716) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 1004400584444756004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 909835981346619400) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 864780749122306076) (lf 8117540285406610391122) (lf 2885804043)) (node (lf 1433745) (lf 9150449853951027707962) (lf 1433745) (lf 1433745)) (node (lf 51133264076869) (lf 105015306289202) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255266875) (lf 9002857861673805905932) (lf 8255266875) (lf 8255266875))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 131956025983066) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1099000917779185732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 8117477200926966628372) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663780156267462668) (lf 1116994970222805016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1004396184787566604) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 846758097832804360) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 7453250308979743342630) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3228009) (lf 108858631045176) (lf 1204363)) (node (lf 12282355879) (lf 13825065004) (lf 12282355879) (lf 12282355879)) (node (lf 1613965) (lf 972867685841567780) (lf 1613965) (lf 1613965)) (node (lf 13724936101522781798484) (lf 1098999263142838280) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 80999653353768227677749252) (lf 12886237248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 9298059838636526469184) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215052822) (lf 1099000916571226162) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 1098955282677825548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 900799095949033488) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 105013292728328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 990902975072010314) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 6936741473815424745508) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 1135026961187029016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 1004418175020449804) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958123) (lf 945846087204503560) (lf 1958123) (lf 1958123)) (node (lf 3473723) (lf 9002956955159259398182) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8117450201319434911804) (lf 10000375941)) (node (lf 58827026554891) (lf 105564793733166) (lf 58827026554891) (lf 58827026554891)) (node (lf 7583948817) (lf 860290894061338662) (lf 7583948817) (lf 7583948817)) (node (lf 16712130743) (lf 8117306059743079727116) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 16912769148) (lf 9731956875) (lf 9731956875)) (node (lf 12684927125) (lf 1117002666804412488) (lf 12684927125) (lf 12684927125)) (node (lf 66526426882133) (lf 14966128696) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056879) (lf 6936741465019331723284) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 136349106503696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 122608700391432) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 1099000918718709842) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 801730900605157412) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614215221262) (lf 7379535384781250838556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 860280997248581652) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573144292) (lf 945849385739436040) (lf 138554573144292) (lf 138554573144292)) (node (lf 3342661) (lf 7453367404769078444074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 1098981670956892220) (lf 11208351879)) (node (lf 1351112876580175884) (lf 105565330604086) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 133605092909203) (lf 122606955462698) (lf 133605092909203) (lf 133605092909203)) (node (lf 66527500640313) (lf 9002776796880513089548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214731785) (lf 7600761199080276983824) (lf 2214731785) (lf 2214731785)) (node (lf 135801968418983) (lf 136353267253326) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 1004411581708681284) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 81370840236052) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 131948911886360) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 12818645000) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 765688905285599240) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 9002857874867945439268) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 10469670940) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 1004418175557320724) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 120952453529608) (lf 1974385) (lf 1974385)) (node (lf 3342673) (lf 9003001993354556440618) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 990895278289027128) (lf 90119)) (node (lf 1351717) (lf 1080966172666970156) (lf 1351717) (lf 1351717)) (node (lf 15772377291) (lf 882810541331480612) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 108858631045128) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 100060054863916) (lf 1098993765584797778) (lf 10403029131)) (node (lf 16174669969) (lf 113262180548666) (lf 16174669969) (lf 16174669969)) (node (lf 48933972254741) (lf 1004411580500721714) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 8117450174931155845132) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 100065222246416) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 138554572243056) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 972886377539240006) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563659344281792) (lf 945837292588253204) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506572230805) (lf 12885426200) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 1004406080392364044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 945837291111350280) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277107) (lf 882796790993584166) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1098989367538040888) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1117010363385823276) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1004423674189283364) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 666609714423037964) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720907) (lf 113255335444515) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308986035) (lf 1116998268757901376) (lf 16308986035) (lf 16308986035)) (node (lf 135804250415303) (lf 122608700391480) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599029) (lf 7748371182666264117268) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 9298059812248247402512) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 122606552645640) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 122609103339594) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 7969759141945038684196) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 819740897712635932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 1004423672578670604) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 1098968476816801800) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 846770192461004842) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8117459208518689669180) (lf 13221666949)) (node (lf 129204361715851) (lf 113261375242286) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513271052682723344) (lf 891817740720455718) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577781943) (lf 747674507715854348) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 819734300642705424) (lf 11745222795) (lf 11745222795)) (node (lf 103366039732372) (lf 131954818023496) (lf 103366039732372) (lf 103366039732372)) (node (lf 66526426882073) (lf 882810542942093372) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007711) (lf 9002776801278559600660) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 864776894657298456) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 111063492804616) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 122610042863704) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 891802890870915108) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 7379562406379015110684) (lf 1564833) (lf 1564833)) (node (lf 4899528713) (lf 122605479067668) (lf 4899528713) (lf 4899528713)) (node (lf 7449960495) (lf 882803388063301640) (lf 7449960495) (lf 7449960495)) (node (lf 3260743) (lf 7453376411968333201450) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 945863680867319876) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 8043708257722201391158) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 882798991828877354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 846753699786588172) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87970662170764) (lf 85771570872336) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220161174) (lf 14630469716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 67626072694859) (lf 945863686705791044) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958111) (lf 7453331363877431509012) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 837765192095219736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559201) (lf 134148203995144) (lf 12953559201) (lf 12953559201)) (node (lf 1876165) (lf 891789696731021320) (lf 1876165) (lf 1876165)) (node (lf 3227943) (lf 882795693897973796) (lf 3227943) (lf 3227943))) (node (node (lf 2214797329) (lf 117658213859356) (lf 2214797329) (lf 2214797329)) (node (lf 13490503876) (lf 1004423673115541524) (lf 13490503876) (lf 13490503876)) (node (lf 1974511) (lf 891816085010481160) (lf 1974511) (lf 1974511)) (node (lf 3277139) (lf 1098976173398360114) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 909834881834975288) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 12885426220) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 891802892548751396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415253) (lf 111057654333448) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476885643) (lf 837769590745808950) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 119859250413626) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 990896933328093234) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 7969939272735994298380) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 7084387473004291375120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 122608834625599) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567320846287667228) (lf 108864469794886) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 1117002666804314136) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543813) (lf 891817738975625228) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 1098959680723648520) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 990883183661088806) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 990910671452045368) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 16643981356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 1098983323445657636) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549861) (lf 8117234002149041668108) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940485) (lf 1335380) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 131954281152576) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 115455096930360) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 747678905762365460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 113259361976336) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 122606955347976) (lf 35738221912093) (lf 35738221912093)) (node (lf 827459) (lf 1004421478253002834) (lf 827459) (lf 827459)) (node (lf 3326221) (lf 801730897383931940) (lf 3326221) (lf 3326221))) (node (node (lf 778273) (lf 10469343260) (lf 778273) (lf 778273)) (node (lf 127008023044231) (lf 1098955282677489676) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 945847186716147720) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 990885382684344362) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 7969939299124273365052) (lf 1006706695)) (node (lf 1053944578863022218) (lf 136351119769646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 972882534013272102) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 765688906225369100) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 79170474541072) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675118133396) (lf 963883575726997582) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 66526426767385) (lf 945860937725395004) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105595) (lf 9002812830075578630164) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 95660598984728) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 115455096930312) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 122610311299164) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 90166933258276) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 9150449837458353291292) (lf 1564827) (lf 1564827)) (node (lf 7047028805) (lf 882810540257738772) (lf 7047028805) (lf 7047028805)) (node (lf 16175194319) (lf 990889780730806280) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 909820590197129258) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 79169333690384) (lf 9002983993249698086980) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 117659958689846) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 1004413778987139114) (lf 64327403610195) (lf 64327403610195)) (node (lf 140754200477940) (lf 945832893065134092) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 864770297587662864) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 16643981396) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 1004421477313478724) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 9002857866071852417044) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129505521677) (lf 837769590141796376) (lf 51129505521677) (lf 51129505521677)) (node (lf 565315) (lf 860277698176778252) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 990868890009567240) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 8117513238520078680100) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 138548935098396) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1098983322371915796) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 103361072824328) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 882803390479368242) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 107759119401016) (lf 1335429)) (node (lf 1368103) (lf 981894675969933356) (lf 1368103) (lf 1368103)) (node (lf 1810635) (lf 1004413778584485924) (lf 1810635) (lf 1810635)) (node (lf 68727329300565) (lf 1098993765584617480) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1155085) (lf 12482723875) (lf 1155085) (lf 1155085)) (node (lf 11289668611578869858322) (lf 9298276008120105762874) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 48934106587207) (lf 122607492726834) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 972854492306014220) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 7379562399781945344016) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 14966128703) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 945866978798223434) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 747687701855387684) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 136347495596056) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834057990151) (lf 909804096918732812) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 846766893925957640) (lf 1925227) (lf 1925227)) (node (lf 3178809) (lf 846767996390572070) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 1098999263142838328) (lf 4630618117)) (node (lf 32438747504683) (lf 7084369475098456277038) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998018190) (lf 860285396503117862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 14631067738) (lf 1140973575) (lf 1140973575)) (node (lf 16443220147) (lf 8043708267617806041160) (lf 16443220147) (lf 16443220147)) (node (lf 9076798002144061472918) (lf 122610042732600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549821) (lf 7748380189865518874644) (lf 16980549821) (lf 16980549821))) (node (node (lf 48929945329673) (lf 117657408552976) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559227) (lf 105015977410568) (lf 12953559227) (lf 12953559227)) (node (lf 876579) (lf 115461539561554) (lf 876579) (lf 876579)) (node (lf 3293461) (lf 7453286336677250744356) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 95667980976156) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 860277698713649172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517093) (lf 93462246801416) (lf 16980517093) (lf 16980517093)) (node (lf 3195205) (lf 7969840210036866383914) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 972880880585080892) (lf 2617368583)) (node (lf 33538124898317) (lf 8855274924974350483510) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 1098983323579875366) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077785) (lf 7748398199865981878284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973577) (lf 1116971880478343184) (lf 1140973577) (lf 1140973577)) (node (lf 31339772796951) (lf 8043744299713359953998) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564376776) (lf 122608163815484) (lf 14564376776) (lf 14564376776)) (node (lf 2105535) (lf 909808493555810324) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 109955994976280) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 120952453586952) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 134148204068959) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 7453331372673524531236) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 9150485866255372320796) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 1004411578487455764) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 108856349229064) (lf 16040911055) (lf 16040911055)) (node (lf 3178833) (lf 8117540263416377835562) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205143287027277828) (lf 4496654360) (lf 972886378143219782) (lf 9740205143287027277828)) (node (lf 131403384971431) (lf 138550679928886) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 990885382885965866) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200461528) (lf 1098955282677432332) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10134659219) (lf 1134986279256424464) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262908952) (lf 119861129461846) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224371956933029675210) (lf 107759119622212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 882786897804951572) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 102260219002904) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 747674510333100044) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 747678904554258440) (lf 7047274567) (lf 7047274567)) (node (lf 3522861) (lf 990882084955062308) (lf 3522861) (lf 3522861))) (node (node (lf 303139) (lf 837769590141796396) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 860280998322323492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 972885277557686280) (lf 7718199347) (lf 7718199347)) (node (lf 3211609) (lf 9002956961756329164850) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 891816085010481208) (lf 155653)) (node (lf 1368227) (lf 900822184887795756) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 122606552809508) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 945864778902454280) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033287691) (lf 927831143905607708) (lf 9002984000946279481426) (lf 5033287691)) (node (lf 1974447) (lf 8043681238323460374586) (lf 1974447) (lf 1974447)) (node (lf 64327672078421) (lf 122607492333618) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 7453367388276404027404) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 6863008529720864587792) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 136354072559706) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 909835982755938374) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 9002920916466635718676) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736230924) (lf 1135009369000722456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910847266882) (lf 1004400582834143244) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781959) (lf 882786895388639240) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 9002776811174164250662) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1098987168514752568) (lf 1335435)) (node (lf 11745419399) (lf 688172) (lf 11745419399) (lf 11745419399)) (node (lf 1810573) (lf 1004421475165995044) (lf 1810573) (lf 1810573)) (node (lf 13724936103172250566740) (lf 134148204068872) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9887580933094851559428) (lf 1135012670153392192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 113262583201856) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 105015977410616) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227422780) (lf 6567779561946705330196) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3691175955) (lf 8043681215233716191248) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 81370235961352) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1004423676739420234) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 7231889378995314442276) (lf 3227913) (lf 3227913))) (node (node (lf 8117288054694580748428) (lf 16107044888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 972854491702034444) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056427) (lf 972867685371379720) (lf 2056427) (lf 2056427)) (node (lf 3506491) (lf 6936777505910978658346) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 882808888037507132) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 9150449847353957941294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583899665) (lf 1004406082137194534) (lf 7583899665) (lf 7583899665)) (node (lf 16577880279) (lf 738667311682322444) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1135043456478969976) (lf 9731956871) (lf 9731956871)) (node (lf 16443220133) (lf 117661166649416) (lf 16443220133) (lf 16443220133)) (node (lf 48934106603545) (lf 134153237332024) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056863) (lf 7453250299084138692628) (lf 1056863) (lf 1056863))) (node (node (lf 84628054144109948558278664) (lf 138548129792016) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 108864469516296) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 990910671653404760) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 9002812838871671652388) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 1004396185324437524) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 990885382684229640) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 7969876238833885413418) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 891820485338775620) (lf 13355835527)) (node (lf 1433647) (lf 900819986669961270) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 860290894329774122) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943320) (lf 6936777489418304241676) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035172900632860393480) (lf 702640712344371216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 138552290541646) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 909834889686761540) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 1098959680723943444) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 136347495268376) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 6980100104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 76969572139016) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 7748515306650433257508) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 1080949679992766492) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125765) (lf 972858889748545556) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211049) (lf 6979780616) (lf 7584211049) (lf 7584211049)) (node (lf 3162451) (lf 1098971775352242218) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 103361072824376) (lf 155655)) (node (lf 1315075282931302404) (lf 1116994970222805036) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14698504331) (lf 882795693293994020) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 1098987168514752520) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 105564055535660) (lf 990910672257384536) (lf 11476770955)) (node (lf 1581201) (lf 981886979388637242) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 1004413779524010034) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 882782499758440460) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 8855256889685120040976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 138555109113976) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 1004421477447696454) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1116998268757737496) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 882810539720867852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 972858889278226440) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309875) (lf 891803990382542886) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3408241) (lf 972892974139195448) (lf 1089541)) (node (lf 15503515783) (lf 14630469676) (lf 15503515783) (lf 15503515783)) (node (lf 5302214671) (lf 105014367158308) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028069) (lf 6936642381429482881036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940491) (lf 13825761358) (lf 9731940491) (lf 9731940491)) (node (lf 16308920467) (lf 1135012667535818816) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 122608834625592) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599005) (lf 7969732111551181389844) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 927820693713305616) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 105014500835336) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 1098989367538212938) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8117333094534983532580) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615890572) (lf 837755296490553372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007083520135) (lf 105012756545548) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 91263223513096) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 882798990016839722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 891816087292264508) (lf 13221798021)) (node (lf 837765199679471754) (lf 11677630510) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 184725470248976) (lf 1004411579695415334) (lf 184725470248976) (lf 184725470248976)) (node (lf 16577650871) (lf 6936723446222775697420) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 837748699420622864) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513444) (lf 136352864600136) (lf 134153036513444) (lf 134153036513444)) (node (lf 66526426865737) (lf 1004410481660166204) (lf 66526426865737) (lf 66526426865737)) (node (lf 974943) (lf 6936777493816350752788) (lf 974943) (lf 974943))) (node (node (lf 1946378259) (lf 85767544340504) (lf 1946378259) (lf 1946378259)) (node (lf 16980091037) (lf 111057050353672) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1099000919121363032) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 909817289648832548) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 864776895999770652) (lf 1826977) (lf 1826977)) (node (lf 57730333745223) (lf 860290892853379092) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 891810587452260360) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 9002902914162754109482) (lf 3293511) (lf 3293511)))) (node (node (node (lf 891803995751956615) (lf 89620667195420) (lf 9002956971651933814852) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 113261912113206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 1004410480452206634) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 882782497342423052) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 9150287701274697891856) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 1080983764853276756) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961242) (lf 945863680263340100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 7969840197942238478356) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 864786790262095896) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 134155384815624) (lf 17248559293) (lf 17248559293)) (node (lf 1876133) (lf 909804095508938760) (lf 1876133) (lf 1876133)) (node (lf 3260711) (lf 9002893903664964468772) (lf 3260711) (lf 3260711))) (node (node (lf 4362346521) (lf 119857237147676) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303684) (lf 105013293416468) (lf 118760746303684) (lf 118760746303684)) (node (lf 2105585) (lf 945859281344233480) (lf 2105585) (lf 2105585)) (node (lf 3342675) (lf 8117414167024857743410) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 945863679390810168) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1080969471201902636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832722117) (lf 1004411579561197604) (lf 14832722117) (lf 14832722117)) (node (lf 68727597867109) (lf 1098989367538040840) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624369291) (lf 864791194952532022) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1004423675128807474) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 8117513225325939146764) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981044251920580612) (lf 837748701165731856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393243) (lf 122609103093823) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 108858631249990) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 9003001981259928535060) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 13825064984) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026930679425286276) (lf 891789698409218060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 765702099425329160) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473719) (lf 1098969576328593446) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 118754235842616) (lf 4630585349)) (node (lf 1368229) (lf 16912449580) (lf 1368229) (lf 1368229)) (node (lf 1071978770998051014) (lf 1098968476817285156) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 9002677717688710758412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537279629) (lf 1597524) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 136352327729216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 122609640030264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050845) (lf 6936723450620822208532) (lf 17249050845) (lf 17249050845))) (node (node (lf 963870385950048390) (lf 981863889644453904) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311917) (lf 105015306240008) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 990907379560972370) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 6936777502612443775012) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 1080949679992438812) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 1098983321835044876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980517099) (lf 990883183660941320) (lf 16980517099) (lf 16980517099)) (node (lf 3522881) (lf 1098971775351849002) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 8117513251714218213436) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 138550143057966) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 1004421475300212774) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393785) (lf 6936741460621285212172) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7600842263877932630150) (lf 981863889643962384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134153036398740) (lf 981897974504915022) (lf 134153036398740) (lf 134153036398740)) (node (lf 12691900403601495457864) (lf 1004418178241675324) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105591) (lf 846758097833099284) (lf 2105591) (lf 2105591))) (node (node (lf 3959644171) (lf 100059182366744) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 122609640030216) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1098999268176199772) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 1098968476816965668) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 900805693018800156) (lf 1826971) (lf 1826971)) (node (lf 4899512329) (lf 882786897200971796) (lf 4899512329) (lf 4899512329)) (node (lf 16175194287) (lf 1098976173398310920) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 9002920928561263624234) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 990899677141106756) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 119858981978166) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 945860936517435434) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 972854491232010252) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570207763) (lf 900799095143497744) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 16912449620) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 990899676537126980) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 900819985864507416) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 738667311078342668) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 76972793364488) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 9002956954059747770404) (lf 3375405) (lf 3375405))) (node (node (lf 12953329809) (lf 9150666010240467468316) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 1098959680724262932) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 1098981670956531720) (lf 7986896947) (lf 7986896947)) (node (lf 3473751) (lf 9002893911361545863218) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1098986069003108408) (lf 1138823)) (node (lf 30239724199943) (lf 13422362668) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663117) (lf 945860936114782244) (lf 1663117) (lf 1663117)) (node (lf 13724936103172250681444) (lf 990910671452045320) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740957888523) (lf 12483584058) (lf 24740957888523) (lf 24740957888523)) (node (lf 11289920815357227327522) (lf 900825484228100160) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 65426781003847) (lf 1098976173398417458) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329235005) (lf 9002983962463372509196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771907383428) (lf 105562780467216) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 105012755791880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 1004418179181199434) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326211) (lf 6936723459416915230756) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 138546787287064) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848834) (lf 1004413776973873164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 882795691481792520) (lf 7449960523) (lf 7449960523)) (node (lf 3277113) (lf 7748515307749944885286) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 134148204068920) (lf 2483200005)) (node (lf 25841543503883) (lf 9150404811357684154414) (lf 25841543503883) (lf 25841543503883)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 7231862344203410636812) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (node (lf 12013838485) (lf 113263120072776) (lf 12013838485) (lf 12013838485)) (node (lf 9076798001593970114710) (lf 120959097602104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980353213) (lf 747678908983590932) (lf 16980353213) (lf 16980353213))) (node (node (lf 48932092846101) (lf 119856431841296) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557187741) (lf 122608163454984) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 115455701016658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 7748434241857140441124) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 7084369465202851627036) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 1004392886789505044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974501) (lf 846770192460890120) (lf 1974501) (lf 1974501)) (node (lf 3227973) (lf 8117414162626811232298) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 9002983988851651575868) (lf 4764852231)) (node (lf 33538124849165) (lf 9150422830154240180278) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 1098969576328912934) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 7969759128750899150860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143082815497) (lf 1134986279256260624) (lf 18143082815497) (lf 18143082815497)) (node (lf 30239992635415) (lf 117661569302606) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644776150) (lf 1099000917242314812) (lf 16644776150) (lf 16644776150)) (node (lf 2056439) (lf 945837291111645204) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 113254932512792) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 120959097602056) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 134155384815720) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 7969840206738331500580) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 9298059818845317169180) (lf 1564815) (lf 1564815)) (node (lf 7047159881) (lf 909808494965243924) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 111055640920072) (lf 16040911023) (lf 16040911023)) (node (lf 3211601) (lf 972870984980430890) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 10939432984) (lf 9003002008747719229510) (lf 1138699)) (node (lf 131403384971407) (lf 7379562422871689527354) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1004423674591936554) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 7969840193544191967244) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 6715398548333900709904) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695576) (lf 131955757547606) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8191345281055680184474) (lf 122608700686404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 981886979388424216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1004393985764278284) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 765693303332175880) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 9003001990056021557284) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 864791188308672556) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 765702102982148132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 990899676335603720) (lf 16577896691) (lf 16577896691)) (node (lf 3227993) (lf 9002983983354093436978) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 945859281344233528) (lf 286725)) (node (lf 1400995) (lf 102260219002924) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 860290893927120932) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 972886377069330440) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 10940022812) (lf 990907373722501202) (lf 5033517067)) (node (lf 12953444497) (lf 109963645616186) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076821) (lf 882810542271004722) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 7748515293456293724172) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 7084369458605781860368) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 1004413780866187334) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018049) (lf 7969939277134040809492) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 900825483422728216) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868501719538221060) (lf 105012756152332) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781927) (lf 891794094777597960) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 9002812839971183280166) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3309929) (lf 972888576092618808) (lf 1597579)) (node (lf 15503581351) (lf 136347495596076) (lf 15503581351) (lf 15503581351)) (node (lf 120959836651660) (lf 990896932388569124) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104933028083) (lf 6051198665889813790732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652990688889487364) (lf 13423108168) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308953267) (lf 12885590080) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 122608163455032) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020088513050675216444) (lf 738671706507608084) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3691175943) (lf 109960827043856) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026797) (lf 122605478772744) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 111063493050442) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 7453250307880231714852) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615939732) (lf 16643981336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113812943986823) (lf 1004421473555382284) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925323) (lf 990882084149297160) (lf 1925323) (lf 1925323)) (node (lf 3522875) (lf 7453286339975785627690) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 9002893916859104002108) (lf 13221601413)) (node (lf 102816082649227) (lf 7600959373956556062766) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470298184) (lf 882810541465698342) (lf 184725470298184) (lf 184725470298184)) (node (lf 16577880247) (lf 9002749775282748817420) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 79167790186512) (lf 11745239183) (lf 11745239183)) (node (lf 16443220117) (lf 119860189937736) (lf 16443220117) (lf 16443220117)) (node (lf 66526426882121) (lf 134148203995192) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 8117333085738890510356) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 9298275985030361579536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559197) (lf 108858027065352) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 1004423677678944344) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 846766893926121508) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 8855274910680699322396) (lf 1319063) (lf 1319063)) (node (lf 5973286983) (lf 1004400583371014164) (lf 5973286983) (lf 5973286983)) (node (lf 7584211023) (lf 1098971775351734280) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 8117450191423830261802) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 7969939303522319876164) (lf 11208417415)) (node (lf 25841409253391) (lf 109963377180726) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1004406082405629994) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943288) (lf 7231925394598193938444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 7895909104260166680592) (lf 9731956877) (lf 9731956877)) (node (lf 855784546461073558) (lf 14362001492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 67626206978123) (lf 909834883244310596) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 7231970434992514236436) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 138546786959384) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 14966128648) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 846753699786227720) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 7969876235535350530084) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1116978477548601372) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 1004421474092253204) (lf 118760746303684) (lf 118760746303684)) (node (lf 8657969257) (lf 134148203675656) (lf 8657969257) (lf 8657969257)) (node (lf 3195219) (lf 882803388063350834) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 548871) (lf 3293533) (lf 1098981670956531768) (lf 548871)) (node (lf 1315106069726666786) (lf 900825483422728236) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 129207314800843) (lf 1004410480049553444) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 945866977925742600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 1335340) (lf 9003002018643323879512) (lf 11476787339)) (node (lf 1974465) (lf 12482936890) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 1004418177570586674) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 9150404794865009737744) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 9298276037806919712880) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846287716436) (lf 990900776048754758) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3187075) (lf 8117540251321749930004) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 109956800512024) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369576645) (lf 882782499154460684) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 990873288056143880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326259) (lf 909818389160460326) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3441009) (lf 990907372917112888) (lf 872488965)) (node (lf 127005875364007) (lf 1117012562409111596) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 90166933577764) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 7748299120674179547148) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246859) (lf 13826023502) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 117660629778496) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 122609103093816) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598973) (lf 8117306064141126238228) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282159239) (lf 7896134284241535614992) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 122606686879752) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 1099000918181838922) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 765702103586127908) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 864776894657429532) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 76972794044428) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 846767993437601800) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 909820588183715882) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882795696851353733) (lf 3506553) (lf 8117477222917199183932) (lf 882795696851353733)) (node (lf 1053944579064422562) (lf 8043744282121173909550) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 1004413778718703654) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 7231871351402665394188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 864770297587499024) (lf 11745222791) (lf 11745222791)) (node (lf 134153036513428) (lf 138551887888456) (lf 134153036513428) (lf 134153036513428)) (node (lf 48933972287513) (lf 1004411581171810364) (lf 48933972287513) (lf 48933972287513)) (node (lf 909407) (lf 7231925398996240449556) (lf 909407) (lf 909407))) (node (node (lf 1946378251) (lf 10469212184) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898730652) (lf 122609103093768) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 120959097700444) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 972867685371543588) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 105563585773596) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 846758100181942292) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 909824986230177800) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 7969903260431649685546) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271621) (lf 119857706909763) (lf 8117540277710028996676) (lf 13745036271621)) (node (lf 11745452199) (lf 12214501430) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076883) (lf 891817740988891178) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283609) (lf 891789696731381772) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1543675923) (lf 819734300642869264) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1117012562409111636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1004418178778546244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 8117414150532183326740) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15944730714125) (lf 11677319192) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559265) (lf 666609717040283660) (lf 17248559265) (lf 17248559265)) (node (lf 16443547845) (lf 945832893064773640) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 891802893152731172) (lf 3309863) (lf 3309863))) (node (node (lf 4362346513) (lf 131951865233436) (lf 4362346513) (lf 4362346513)) (node (lf 14497161414) (lf 81370840555540) (lf 14497161414) (lf 14497161414)) (node (lf 1990771) (lf 972880879511109640) (lf 1990771) (lf 1990771)) (node (lf 3375445) (lf 846774593460338738) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 972885277557686328) (lf 1138821)) (node (lf 1351813) (lf 1116998268757737516) (lf 1351813) (lf 1351813)) (node (lf 1663173) (lf 909832139095752740) (lf 1663173) (lf 1663173)) (node (lf 68727597867093) (lf 990907372917112840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 1135007172595253302) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 136351925076026) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400518164) (lf 105015306682418) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046450943836164) (lf 102264245534736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 118760074371160) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 122608834904134) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1098959680724336660) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 119852807913496) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1004411577950584844) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 801730896981164040) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506487) (lf 7231970444888118886438) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1098997064119550008) (lf 1409392645)) (node (lf 1360036) (lf 1117024657037197356) (lf 1360036) (lf 1360036)) (node (lf 999912930287337614) (lf 1099000915631702052) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 6567779557548658819084) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 14362632278) (lf 10537246853) (lf 10537246853)) (node (lf 12685041829) (lf 138551351017536) (lf 12685041829) (lf 12685041829)) (node (lf 8191327264458147414166) (lf 118760074313784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050813) (lf 7231871355800711905300) (lf 17249050813) (lf 17249050813))) (node (node (lf 31337759301641) (lf 9664364560) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311901) (lf 12818251784) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 990907373118521426) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 7231925407792333471780) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 1116978477548273692) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 1098955282677751820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974507) (lf 1098969576328445960) (lf 1974507) (lf 1974507)) (node (lf 3547567) (lf 7231970447087142141994) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 9002956967253887303740) (lf 2617319431)) (node (lf 33538124898341) (lf 7084387493895012302902) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222141603906) (lf 1004423674323501094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 7231889365801174908940) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 9663873040) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 13825114190) (lf 1499191) (lf 1499191)) (node (lf 12691900403601361141784) (lf 1004423675799896124) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105583) (lf 882786895388934164) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 102258474057752) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 118753631862792) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1099000919389798492) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 7231970443788607258660) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 8043681221830785957916) (lf 1237135) (lf 1237135)) (node (lf 57730333745221) (lf 1004410478975811604) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943823) (lf 103358120001544) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 7969939289228668715050) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205143286557491204) (lf 864780748316999696) (lf 9003002007648207601732) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 131953610063926) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 972870984376451114) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708437720) (lf 990868890009927692) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3422773267) (lf 9664036880) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 1117024657037197396) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 1004423676336767044) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 7969876226739257507860) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 12214255640) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 1004392886252634124) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1098955282677071880) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 8117540260117842952228) (lf 3391789) (lf 3391789))) (node (node (lf 105563922071696) (lf 819750793317302316) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033081278475) (lf 1099000914557960212) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332435) (lf 891820483057057800) (lf 8255332435) (lf 8255332435)) (node (lf 3490135) (lf 9002902918560800620594) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 972886377069330488) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1117002666804314156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810629) (lf 945846088077295652) (lf 1810629) (lf 1810629)) (node (lf 13724936103172250681428) (lf 118754235842568) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 24740957921293) (lf 1135009371618508858) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920813158002606098) (lf 109964048269376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038939215151174) (lf 1098983324385181746) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020102025499227619420) (lf 990868890815528972) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1237015) (lf 9150449830861283524624) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 76972189384712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 972888576562495562) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730837) (lf 14362001432) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217785703672605851654) (lf 945860934504169484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266891) (lf 891802890870751240) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 882796793409601574) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 7748515319844572790844) (lf 4630683653)) (node (lf 58827026571307) (lf 7084387489496965791790) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583948873) (lf 105014500982822) (lf 7583948873) (lf 7583948873)) (node (lf 16712130791) (lf 7748371178268217606156) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 16107462768) (lf 5301739535) (lf 5301739535)) (node (lf 16443138213) (lf 963880277192114248) (lf 16443138213) (lf 16443138213)) (node (lf 1777753) (lf 122610311200824) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 9002758786880050085908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338296188937) (lf 9150566924451595370512) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472891) (lf 107764957872136) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 122609640210514) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 7969795170742057713700) (lf 3424537) (lf 3424537))) (node (node (lf 516111) (lf 100066027552796) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 860278798225293332) (lf 1646665) (lf 1646665)) (node (lf 2072817) (lf 891806189405683720) (lf 2072817) (lf 2072817)) (node (lf 3260741) (lf 846770195413827626) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 990895279094595644) (lf 4764917767)) (node (lf 1351112876580225060) (lf 7379562420672666271798) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 133605361377491) (lf 1099000915765919782) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 8117333081340843999244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140957193) (lf 702640709660016656) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 119860592590926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 891820491177246788) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056431) (lf 972858889278521364) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 5637505048) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 120952655151112) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 666609712007053320) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8117414159328276348964) (lf 3227941) (lf 3227941))) (node (node (lf 1826959) (lf 113260167282716) (lf 1826959) (lf 1826959)) (node (lf 5973286921) (lf 1004413777510744084) (lf 5973286921) (lf 5973286921)) (node (lf 16040714415) (lf 115454224302088) (lf 16040714415) (lf 16040714415)) (node (lf 3244369) (lf 9002983978956046925866) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2885787659) (lf 1335320) (lf 1098987168515031110) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 105565599039546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 105014769811498) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 8117414146134136815628) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 6862972500923845558288) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1098986074036666436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 8117459186528457113620) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 12482723864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 860280996711710732) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 801722100888010760) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 1098968476817358884) (lf 3408175) (lf 3408175))) (node (node (lf 352291) (lf 900819985864507436) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1004396186398179364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 107759119400968) (lf 16846332147) (lf 16846332147)) (node (lf 3277145) (lf 9003001997752602951730) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p33142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c36429870c8fcb214c3f246d190d61b4240ec8690da1206e43386d09033218c368453d903214f240bc8170a79205640a853c8eb3207429e4757903614f20e1c75703851d563ac81c28ea31d540e1471d8ea2070a009c71d00251c6638c80128e2b1c5400947118e22004a386c70d00250c1e1a9830686130d4c18444f18a4213c2276c52109d9127e291849e8943148c25044a38a46128a1fec37707f910061bb840087f70ddc1fd445b86f2116a8a4c20722b144fe1ad9148a2670d64899513586b644d2894c0b5225108c61c0913e819f033c11850ff8c1a43fa867c373219d43c61a990f0a1d30dd487450b986b642e213fc35f04fd10f6295843c849b081c1264251840e0942127c207049d13ee29384fa88270dfc20944378a5610da21ac52b086910ee295843a85d30d7417442ed86ba0bb2177c35d05dd11961c0846486470d6c191431d86b60c7218dc35b063508ce102823284a7081c1294279811e09e2236c38108d9119e1c0846687770df41dd44bd8a5212f225dc529097512e629484b885cf0d7417342eb86ba0baa15ac209056909561038254877b0df41de43b986fa0ee21dac37d07690ede1be83b688d70e0423544b58a5212d225bc529096d0dc61ac8370a2bf174c85045038a4e140a27fc52709fd13f629384fc8a03149c280515386fa454a89cc3812271448e1039122a19314a486450d786ba435a39fc84b0e7d1d4e3a981c2a2bb00fc1c547f790261fda3c9c84b0f25456e310838b0f8220fa7d0c0f313913aee75d8fa0a2b309c40478250a2af1cec41f51558b6a16ec2ac515380d616241de468784121a3434382b4a2a3033c065802a87170dcc1c54f9d9f3a11cc24684891de93e767ce848108fa3bda7cecf07092a419a234c38108d13aee8a88ebb092a3e728a8c48108fa3ada8a7c1e9065205440bf514d890241a28a5c495090241aa3a7c7b70e9d4526346831c89871344261899ea28f17442e785589093212c424514584de093a8a1cefd20e611d483651419e2a41dc23f908893930dcc01f811522220e2a234c60d08d126de50689d313920c9c4db4fa38a5219241d484ba9f433afc7d1847f1f4111a60858468945f26344c1832712c928365178a170652283218fc35b063d44fe080846aa27b14a426e513b856a00ac1238165064144e6293852908c9161e2c385830ddd0a7e100829e945f0cb41998a82945728ac2288a2ea26f0e040808468a26b1a3418f50ed8e0243b2899c70306e144c61c08468a25f15ec02c859500ee44b6413872990221ca2895c0bd04d944a60f883450a364492190c35b0641449e1ad868d064144960ae81a8a24716cc04b8252a243157c2ca511f8bba17642ac438786e60e1a88ec943013e27c288dc4d31589446626584c91599445e88b8141027638aa88bce75027238c249fc3db0abe0e2a476c93f11da142c4a351158dba1b4c33c51138dea1a8a3e0c8110f811cee408873aa2231f0c39ec7a90e7937f670b8e2308fa37f2887d10f092611ec70d510f9c2e1204711510d8a8e152434c510b8a82150c34c42318dc61b7c118827ea21317241ab80bd04d5441e37b8364a20b43cc37f86eea2070df4295852907791e1e4298786a203032407550ff821611b216fc35505bd43f639187baa1f700d41c450f986fa019406983bc856300ac85182b105d543de3d5877d90ca1df287ac1cb03ba03aa3a3c85b0e8d43ce34486870ab116ae2d585e0887314ac0698438a1e31a140ab8306a1df0d6c34a90ed8b9e1bba0d6c52706b61a5c37741ab835607140d650eb892a03cc08b42138ac2084a874c57f00c20e82872c07521bf1d74391c8550e451c6e81a8de121be1c6a33dc1fb0eb6084a33bc67b0daa19da86fc0350066437c80b471b8e360dcc872471b8e3643962b590168e3737841ed90e50f821c6c3b1856d0ab63d3c873c1fb042543962ad8388a1c7037c053421583f6095c10a50e18172061c0c881e0a1bf15cc7a750dd82da047286dc7c10e3643663b190988e2f1c5c41e8622a1af193409982eaa1ab1d6c84c47d18fa2214c3dc50d387a640d2108c03b03fe09642b38210a1a3067408e50cf8ac600fc24a838ca19b120407a8116a197159410a50c98c9a04cc25c50c7822e43163b0873990561ce2861c66b109f1d04409884e804f16a42ac802704a5430604680b8a17f188429b8594a17b3b541628ee4a1770b1415b8ed2a1731a5418e50b7811a09bc12850b581fa03ec0f050b38f0e214c41c47678afa42d42ca90b30ecd42c62bd90b1001110e62ef84388ee314ac21c471f8e3e1dc23e6c8110f991f1642987d08e1f1c3c3e250b5800e00042be821ea167214c40f477390a61dca858c7cd0b2a1c6c41350af8f8e1f4a17dc79b05f51fae38b87ea8013002400090ad8af60e7a410c5950e271c4c410478b8e2e1e2a3e3c7130f8d42ae3ea88430fd10e561bd83948ed321543b450a990a61d9a853c57d0b291cd64198734a14b04b4098802aa14704bc095802aa143149c2028438837f06fc0db868106121a943cf886510ad0d9e1a8836684f3081413c824ca13f071c0e781a8a13b07240e881a8a137123c23b9030a13307ec1085097840a15241578232a12b1b6c369815d063d424e031806703c1389e8499095005e00cc7135095a12635e401c8d5ea12700c401b803d1ac1) (ReplayFast.packedGroup 6 0x3164339865d165a04e44c6483998b22de44d582c3177e00dc1628c5b056e30ec61f855d0cba20e4246849518a6311c0268573072a0f945968c4b0272218a4d5cb79187e0d6c0e581d306ba0d64621923f142e0b245df81a302ea26ac4d689af05e60cac4db862f1371285e6218c5b16f248fc61f86db0dd23164339865d142e259291fc25b247d285e1ae83591407285c1788a02a47f30e491ec35b06be462241cc5f301e648f414f878d0f0e1cec41c811505ee188291ec2f305e204548ab8620a47701fc054475f8e5e1d7a91cc08d0499431608a90c5042548de1e7857b00b20e8291ac115246743148735231878615ec890522f86be0d64149522d894a44da915c20b046d48a636d86e90ce5489e2f98620a44b1804118522386a61a0440c52218f221eaa90fcacb157a110c493521d88c612f28cbc60b232d486e34086a4a43307243b852178e1a1cdc08a5215839e140a909c0b503e206a2908c077241f437c873520d82d21a5c27f520b81860314015520982a2481e3408306a40b0ce411d918aa2e30cc48b85203a14600ac15282eaa403142c2848af4a2370bd4090863905c1446626584d115cd131e88c89a71322131c4cf5119a232446c57f51ff82f205ec7184a858d022a128fec13309790416084810503c147ee0ae8320a3f307c405a80c501d5102e0af840b0a0105260388148a3ef088c13f51f585e2269a8d6c2510bae46b2303c5bf0c0e47a48f9c1f10a3602d4075834d213947a6584894308862b8a8f3c5df01a610ea0adc15b22c303348b051cf8252473a8d8c327047645ba303d1e9236210e420d8607068a057489a919b035609bc15e82368c0f170421c84090b4e106c20b837f01a6177c1af852b224609fc1028227044a088c11a90f30ab2479c35b86ef0c0e191430291f302b247d40d281c7021947d60c990b4a3e700ac0278189032604d40f051e78356046408d802aa36347a42df91b123cd47c618491eb06cd47be18491eb8f421eb28f4d1eb23d147b604691e2a3d7107421c51e98b7e02d48f3c293069707cc1a59132a3cb46d41c451e38b5209423bac5c9064e08ec13087750ef21df43d8826b0362441a8cdc34523351b0e11d832704c21dd43bc877d0f6209ac3618366a3c3057489a51df8d0a47028eec0570441476e33f86a48f4b1e940bf51d982560b9a8ebc1b7060d475609984baa3a71e6436841bf847606fa8e0c23b2212470418451d1847644228e7c63b05bd473620681670a01472620291c8a39704a431d90aca3931b4c36b91c78a0247160e88770a3871d3c0c047a58e9a1e928e0c7a10efd45c60a8868122e206023abc0570afa1d5a8dfc74f0d4546f602180b8a377074428051b9814e46de39987c2a36b16548d9c7130f7546c60f89100a35f427407551ad8b661dc28b1c68b22c546ae1d38436a3530e8c1f351a786ce06043a687b2a34b45dc1c551a389c212d28d0c15902b600aa0a4c1210291467e0af81a8a33b180489b519b82ba449a8ccc6450ddd465e30386eea32b1734135519383e644928c8c595231f1c4c3ae518d8be6205286ac70d21a945ae19b916aa31705443408308a31316a412751878ade0e528c2c6f723070d9c352883d0f59460611d8308a2ff057c8b1517d83e202d4880517b852a0c1a8bcd0e722ef1d943e15175a1460bb28b9c6970a051d4e31d812909450ace348816105660c8a3a3c7470ea545c6352874f8e9e21828b7c1570d0a0c228b6c23904d545ae37b8366a2d3057c28051678b120eea8b2c1d101d513be0a9850b0cfe13ba8b1c4050a0145862048098a2b3101421c41bf8d021a940df88570efa09aa8a2c405228705a434b8500a2770e8c21b512f822205fa895c1e9220f1bf41b350fb86ce098c3bc87b0a1db1a2c28048378f6a20da875c7410f6543862e6826ca1971fac3df50bb816a069285bc08f012e1dc23abc7190ead42b60e1881c927f174c21d486b8ac6456a434c3a30975219e104913a90cb010c87042b186ba0ac2431c3cf225d216e7ce9142804f081c0134859806a24fa344c68921d92156102914490a70d5c895484b86a2441a421c37321f520ce1ba90ac902700f486542158aca0852109c1fb0425204601f90ea900f0b0c85d47b7840e42da14dc201053508360fd820c86d30d441b4426b86ae09aa122c1ff0489100e1bb8402873b0dd41ce43a186ea0e82170c35505c108860fe8220843f07f410f426d86ae09b21ffc37707fd09a61ab8268841f07ec10742a184020a8214ec20105390d961a8836486c70d441b1438986e60e221c2c37307090e361b9838c88b30de422c439f86ea0e7a22bc37908ad11761bc845c89df148427747558f6e1d523dac7b70f691e9e3db87a68f331edc3cc477b8f6e1dea3a1c7b70e85070e40981c28e9b204c3a647a99026201a3a0c8130e81004e3d480128ecb1ea43b247338f521cca395c7a90e551e3e3d4878e8e33204438c480f9022203a3f0c8110fc11cc64088730906320cc418478390661e0a3bcc8330ef11fce42587f2907b216c42c480390b6200a3d0c85b0f411dde42d87769033219440c471d90ca1c723cfc8650f3d1e464328790905720ac41e480d905620323ffc82b0ffd1e76415879c9017210c40547df90861f7a3eac8430fa91cbe421872e8ff721543fd47dd90aa1f7240ac8531029)) (q (ReplayFast.packedGroup 6 0x28be1ad83590cba28bc5a88be1164617c423e803507b6456a5a8c65d007e125409c8b510be20f4c8ad4c2d8c220d6c36d86e906b20af415b8bd3199632a467c8673167e197409c8a2e973f2e7c2ae856319f12e7e10782150abe35642af82bf1859085660582bf19fd083e105926f173e08541078bed135e34ec23f80f50082330487387630e76045409c8b6298a703b493f4a6185ea0bdc5304bb580ae0f5493c4b9f841e33e2039c057027201ca10ac20f19f2010410a88419896210210ac041058226bc10a8b9f176a11f46294215857249a42a785ef01fe0b044d780431a2634d46ac8623042a319434e90d118f1085610a8cd8a4a30bcc17b8968842b010410a876324971f041c64d3586b60d7c92b4d138086344c021847d091e434469a4d139a8211dc8688d5499bf015c03b420f841e0104637c2130ec61f046084c4788fa2e4e32e862096ff0f1441cc21b046d083e5c688390426083c01e8bd3131a0ae49354839967e1d7438987630e520f142be835f06b2015c01983e1249520ce2728400878b20cc5c983c5008200cc9468b3e878b20e45c992711066344c2b09241078a31bc1e482130eb61d8c3ae870f0e521f043898389249a4a3463443c5972620cc12c83c508462dfa1e2c8331a261584109875b0ec61d7438787290f821c4c1e28b3f18230f4c1c443c59066344c2b08839248249341e28cde972730444198d130ac22e4c623803321321d6c3b1875d0e1e1ca4389924c988f20cc6898561250e494462387cea50f344c6088b93079215ec419856121321d8c3ae87c10e260e242c985e3167e0d7c1ac842321ea0a4a5c9c8331a26158441c9241041e1d6c3b1870f0e621f049288b451066344c2b0883924820f1466f8423172645de06f9254982320cc6898561107249048bb803321321d6c3b1875d0e1e1ca43898c11249b0f849265177907249c45984c11a4e231ba5ccc05922ed2dfe41c92711a2649045c98b7f2512304420b8b990856021c943528f80ea44b42c9528da51a108c58e528d907249c44198259166149963318594a4a320e468988330066494401c8041000249049468cdf171a10749328ce4a51b20e468988330066494401c80012482108c20b8b93173249961e4917788560e7a693c13d0229344e41c92411a261bb40ee8b6322ee108c20e8cf9087a349c1ea83eb08562af28bbcb63175a45dc297928ca2ef2eb4949883316c600cc932928f18fe1684693841719f242648bb83c4a52720cc41c825924e231fa946c8392482344c02c8833041614b493784171a4e0f2c2158081215e0e7a932cbad10662d8c019909910724904689875b0ec61f143e083c519f2105c693842b01020ffa1e2c83300660f141c44833a4ca20cc9468b29005e2dca932d28d1066499494952958faa208a92cd259006a00bc5c65259967e00ec58e48339066496494692938846302a948c57b0b254a3e9388838906720e4419928d24e22fea946c235107120ce41c823510654a2e39687c507fd4a2658e83cf1725304658e8059172520ce92c8839248230b46088c0b16e6105c03f8c17079210ac2d083ff0fa61f1c419805916514a1e2d08833215f42bc1ff5285802a0e5292cc83924b208d461652598abe20e4920925907121eec38987c30e561ee4387823518222ca4926c0590af649321e2c83924820f6c1e28d12a507439c940d17707114996020926494bf297c17a8aa0a4ff03d41ad835d135e0ad43018d40980303cc07a8c01135e307293ed0fd071549ee03f808118d249246725279806a0e2c87e8074a4ef03cc5e45275806a1f0c3dd872b0e2601dc17a9120a4e71cac03b49fd85ea0bdc4fe527186b60d741af9179849e45e4126526fa4de15842af8c0aa4df33e42b38c2ca4db0b5493482cca4d731a412b8ccaa4d30d6c1ae926781fe0ad2427c84f028d499601a8b28a4c715a435c8634a4c320ac3104fa1892a3e8292fc04124be439a908c03d0272484292fc75d0e2648c292ed1a521cd496e02c813900ed49661e183db1689495e0468254a4ab01fc05352538eca4262928d2410af62d12927c7650425493641980750886164a925c0750b26035c2f18292a4930d6c1af92478b66025c12a52458066084a921d18f0b2546462d083fe8f2f15743cb48cf8ac2464410948cb91960bcc46750c581e643123cbc5f30f2d49061ae835f247f16240358232a47300f409c90c4a2f3151c00e823298b7066c35f4c598082159c629d1790719312e3b290e6988f1d941074c438ca2138261fc14100ed30ee0408c398ec61cc40544bbf8af60e725bcc0870b421002596c0810151068635e81a1069d1e5e32d848d0c411d063cb8741028d285e3b0882b0c3925b651d82f512d920e641c82369373180431a49af86b60d744d6c10b0c1a0ad24d5c20d130b1d7c05348399072263461c8c3f06b61b6c1ae86e906b231644c28bbf05920af41618c5b0ce630ec621865d0602297454182f1145d261641c898d187230fc1ad835d06b226ac4d682bf058a30ec6218301165a04e44b9895705e60cd4517862f130926b662c8839131a30e461f835b0db61ba41af8c5b0ce61974596813912e2259411d8982935720e44c68c39187e0d6c1af8359165a04e44bc896d047625624c6c35b06be48e241ccc3f0db61ba41ac89ab05860b145df8c5b1072) (ReplayFast.packedGroup 6 0xe66497838b07321ee222ac5a708250fde030857f073d0e6602d85290106330c9528d3f06f2149c2958aeb15ce2b5c458845508a60e6468b915316ce04e411b839b85922fc21ccc5270a560e6c1cc870d102a01f41fb859b082634aa497c529077e253426d8d4a902317c44c490cc80b7016c67e842300b633f440884171a5520465b38bb100b633f449781df039a03ac06f8b1b1262204264dc5290a4e119c89c801f0a92440a498c50509ca24c469f4b1b8a4e24f2498cd53176207340ea92a917e206940bb88e4925f35744978bf109264acc6a9492f9aba4aa469f84791023107c6a948098a52149c295892f08a224c202dcd5d253e016c6a588058db21b9c953405b80b60104618803f17e235742b1894d070a1efc4158cc30cbe18842f982bd1935016e041852900b6194489e91191a95017602e870c80b7357402d85f10ac60e3493087be80b74ad46ae8563071a1efc41587b90f0e1f0c0418b1b0a52147c2938d3f070243fc64d92af0be61cf42b18373102203cc311862103ca054c93782a1053e142c27683310242201440487930f4e1d5488d805b23154a7e24a847d253e2fc295cc2c918611c5e38b87bea56f037c215893093c3026c0e681d50a4e043c0bb81a509ca11ec4f052b58a4e2baa959c4952563107c67e52afa5522fc208ac1150f854aae293852b12fb025c2d9841291ab037c47248d3803a02e2041d2ab03be073429380831a7e4abc5d880eb16ce037c46a845111a5020e04192af1761020e29391390a9e14ac29484670046104c69583770a92007c8818d1725522fc42348c9b040203b44be80830d3614740b680370102044c39b870d00b22d9a957c42512f94a7e9548d3e929b0f645b3408392fa253420f8425135233f45d886b900764aa46ae8d3f0ac617c423e8082929b2fc44be841f084a33f45d889a90a361af494c8cdb02ea25328abc5290a4e4a7a4c4d1570c4525f66a986e10db225f44c486bf069a149c4a789a10a122662956c2eb05da0a9c4d1c22b0ab126266a992ad0a4e26824becd530a4e25f44c48997929e268428589a8931314a4317862b2272137469f8d4b08de26624becd530dc21b6429481cd03aa149c9578cdb06e206a40d382c125520c7c69f897d0c5e137420e8d4b1a5611bc272899692fb149c956898912fa0cac4d152af8a4e0d344d092ad9352141c4cc519581824652955c529133d4a6e293825d19b61ae494d47fb8ff61eea94cc49508fe35749528d3ea5271cbc39252899a960f845ac52879762157c9439299174e4aac9579289255a0e2c3e187bb0e261cac5d885290a562c84958915325262e5a958cb21176214a42958b7d0afa015c2c9807700ea132c2218adca5134a645d392ab255e4a245d852af88e24aa45d152ad806a2c82944c3732512209c3e0885916414aae5d8929916e200fc943855f174e122c1c587bb0e264a245d3866317114aa6294852725454a6636c86e72532010401f8b7716e20b24953c67322794a665d8928725314a963009138a547040423352a18ca2137294fc38121fd4a7635e929b833e147294cc55f07121eec3899289252f194489e52938f761c4c3e1872b0f721c3c926528d972e454c5be52898abe14a42959231172e454c5be857d0b2a4a1e1ed8b20a4ff170c2d38426a4e31a5c0b48320a3071bdc33f9182a4df17e434082a0a2cf01ac8b3526b868644d2934c7050cf1495e8d98592a4970f5c2af9264a2cb07148b2523385fe094a8fec061043d20ce0408832a1b314e422d4d4184ba350222cc73121b10e8622c800d0741469e32d84d4a1a309bc8f150c78ac242626a0c175218e426269dc4e11a261c143774d3582be140a689c4e10c82136a669c57d00ae087a63cc57b079e01641cf4b998af60f3c5cc4c758afa4772632c57b079e1652629c7690e21045639e8114986719348fe4c2d87e20ed2613c039006635a260ec6fb06ca2f0c33441a186b60d640d04c178aca17cc873829f0f0e1d6a605d16b180f1c743d54c0183d2469a5fdd233022d2f8607c8be097e7159c020909897c317ec22d4bcd827601da5e1c7b510a11d66150878f0eb120fe33488510f6a0da2041c623249620fa02dc1fd0106016c0094bbb80862e7e080811c96e7153c31a4b29860225ca4d7c4e508b5085629b829e841f0d6c1ae89af041e2e7c10a8c0b16e630745e18c330582180c15d8bbb056a11fc00c8023179a02e41e280d7176a2ca25e6c1cb03a610940d34bc3841e08545b98bc3131a2fea5e1c20f042a302c5cf8b7317860d6c1ae82b501da26bc60e847d0be22f325e1c9af183a11f42f8854f1a6a2fec5e18bcd884a10746138c17010e1684272845b215610025e1c9af183a11f42f8800518022eec15c8c0717861efc41586230d3a10946134bc3983a090e23e838c842b0afc15e8b9f041e26bc121821517e635046ac8c5308fe33145b48b5187a604e44e44243985a2e7c1214a2f8ce6283632e89b6848748f430889af06b61b6c3748359057a0adc1218bc318ea3184632803f145e43343398c7f0cba2832517c7390f7e433a121ca2f179232c401f84950be203d41b983c503fa330459b857d10b2015c3dc90a90e1a2054121821e945f28bc5e68cd3092a03d466c8b3b16a20f6c4e44a2f8c221b6c3748673145e34ec5f68b6308fe03d409c83d51391))) (q (q (ReplayFast.packedGroup 6 0x29c1db83bf2242164c37c8c73191a049c642865d194532366a1865d1969049e10081e70f0e03e42fd8013053e0a8440a80bb06aa049c31c868302a216748564c739a3a34bc64685fb08fa188a623c0a9247601f40408c7317e316a412940838a4e1ae428e816d015202040414bb199de303c64480f90bf608d4655829f05b23122588c75f083e24c604d805b03be1b640e686e71822303c1648d030ce632ac5a180eb0cba037c47c475f883e4aa402d85270ac200e449886b90a3a05b458887c3182233a404080a90ebe24b2588c0391457158492949318072016c2b0841f1262436c12149318072016c2b081fb0cae107c6748cef1a7e32241bb808101f217ec496875b0f0e1c3440a82a10b36168417f8c6d10aa312402b8b428487016c36c85290dce090c1c4867111d30efc26d48e58afa15ec3fbcbf922a6305232bc2c122ae107c32b82bd0e87303c61b8c2108fa289232bc2c1083e016c2b0803921321d8441587630f82455c36c86e70ce6090c32b46538be2311a121c653071224c412146578ac214a42938d0319de32ac2f8865d14561882329c3d70711090e6798d4d048634ca29dc2b7058a2f1c5fb82012319139e06e84e7083e2f5a273c0dd17be020402d803b0abe0fd41c487c30e66149c273851d02da029406f8b2689cf0fd42af803b07121eec3898cc30b2a194435c8bf70cb644f45f343f587b62c9a092c6b90a39037602d85290a3e14ac47488e517d62f7c5888bf706ee02042ae8bb117ae00ec247838d0f721f0c3dd90a90f8a1cac399871317e212fc66183f5080214ec2ce859f09ce2f6c8a98bc1164e015c1ed80dd0e1a448403b8221024a194c32e86570e86051a273cbf717d62f5c247855d00760e343dc87c5010212fc1fa849f88560ff21faccc3091e157401d838d0f7e20ac3dc870f06ee2c44294851f0a4e13942738be3070243fc5e382010be6489c3298657102a16741fa881d0fee345c24f84a10786017c1cf4d178a5214ac56e4cc38a5214ac2be857b1782454c5ed4bf197ee2fac5eb848f00b61b643738be70ce2196c5794bb197ee016c36c86e717622f9c338865b1ab92ec65d88be309ca026c0ef81cd0a4e2fc459380eb07c2354a55dc5270a560f242158aba97e3026c0ef81cd0a4e14ac1f28bdb164e03ac95b4bb186f602041bb85290a4e43fc5e3913908ce08042a480ed003e440c5938bdb005e10ac02c87110f8e31e2472c8e90136077c0e6852b11ca2c6c9548bf11a2e330c94083e501d62ec447488e516362fc468b8cc32502462c23c926ea50314a426d526f8136077c0e683e51a3203ac5b688098856037c404518b91d2239466d8bf099874aa436c86e70a4e19c4661918b09ca11bc577518b9a8635762428af29987149c6a68d3308f2330a68bc8e511d22fc495492971a2d354e06f89249a2f149c6a98d4d1a8611bc68b4d5380b6196c699847919b5352e6a5865d0cb632ea6a5cd4d0cc633225f8d2a91a3a34bc23c809b03be07345f841738ca248c206ec03b02e6037405247438e861b421d0c5390a6a0e8269fc5290a5615f42bd883b9892454c67148218c42208441d4d2b8a5214ac62a91531a19345e2728aea99fb14a42958c5f22a63462661c4e515dd239647488e4926314a41df84de91cb355c9548d391a4a026c0ef81cd0a56330c67b804b0ad60e544988d4707ca03ac472493188e624c2661c09b0706109a618c5290a5615f42bd894d98ae454c68848e991d2253458d4b678b52170a58dc09b084d2536952894d19862c6c69c89310136077c29481cd0a4e03ac5b080df186224f2498c09b03be0734075893116c12c6e2b7804b072a0efc952809b03be07345b38b1b01d624c45aa4b1b8102026c0ef8529039a14ac67e842b1a12454c62880eb16aa015c01780df00ea2c6c39285090e5e029267ec1cd03aa149c2958adf0a12141c4ef8ae50d7606a25b3c4e519b611bc5b380df16b12d9e04d8b6699b7139495a4cc38136077c0e68d1d1a4234942378bf181d624c45a7494d81364a940ef81cd01d62fc468e8b4f129a037c49b85291863114449d4bf18136077c0e680eb0ade012c1ca83e5254a14ac5f88d3911cb2d844728d1097e3026c0ef81cd01d615bc025839507ca4a94295894d09ca2ec65aa8d091313037c2158932929b253404d81df039a03ac2938989013e24f24c4c09b039a075429382c7035227b2474d2a50136077c0e681d50a4e2fac5ef81a517c613944c48bb1164e03ac06f88e897632f7c5f592a517c6139404d809f16cf077c0e6852701d624f24c4c4e5129b149c516492d8ac20e6e01c9098873313945f040838592306a02dc39b1a96016c9528d3f01061b6437383991aa611bc33c88e687330e6495848e795e614a488c439b80b60e6467e92a51a7e077c29481cd0a56136c1f28b671a2e0e6c6a98421082a2ec40758d2b11cb037c215880912590e6e1cc8cfd0846141402d8b670736336c9528d3f03be14a40e681d50a4e2ec40d480eb01be05ec47388e908a223921cdc05b07360b1c5f8493181be24da497c52915cd0e6e0418b670272330a1ccc39b1862159c020805b254a34fc1cc84771aa64a645f8892f084a2ec494d88b1a50242621cdc05b07324a641cd439980b622c41cc803f00824ae45f848b18ace30c402d808319860b245f8813916cd) (ReplayFast.packedGroup 6 0xa7c3c4878b0ed21d84110800121cd1d7e49883f52552009c4d787590ebe33ba4d7c3f52552009c0ed86e70a4e14ac20f841708462eac1608b9d16fa2e5c5d1842b170a0bbc2728b8905b229aa498c3f52552009c3a189311746108c67749318a5614a48a98743004e149c3af823f172e2e445d58417173a10ac2728ade8ebf016c20e842319d2338c2128cf709ca2aec89e83e68e871d0c02d4759a50e2e421fac05b004e2dc43ac83bf07ea2f5c120c56b04811d660138b7100b600145de874308462f5a3a1c5610a7b01049414241808e0e52002c241084a0012145c3cd078633ca120c02716e2016c0ed86d90dce2e2411a82ed16fa0b243398bb9048219745cb82c917724aa45d18049051629c416c82bd17090a2e23e847317222e9c2b9824387ca0e52120cb8900b64aa45d186d90dce19cc5dc865d0486126c1204243a5522e8c2948ae908e6090689e8ba6847f4a1c20f8b90824f051c8758364800b009c0028b71083a2f7c0938bc5047e090c043824084872fdc02d86e10db207340ea86e7056e069c5e8832117960dc4517424180b62fdc2ae8bc50b4207fc1bb8cc303b61b6429486e70a562f1c2f9853d0faa0ffc2158bdb22a62f041778bcb0ce6197416c8a78847f009c5b88127178a2fac37081d5057e0b145e3832317a20c04293841d17be108c9528bd717c611dc2728a8c824f01142b686e103aa16a40468253047e0c7c15f8126847f16a4046825323c60d0c1a085c305164302093c5a90dc21b640e681d5034e1afc86080078522170a002c56d0dc21b640ea82c3000a16a415e82c9063e1afc12782850b8500160028243000e0b0c0ea86e10642016c36c86e705920af433986bf08462e0c5c58bb9170a09045c4400788462eaa002c2c300b60dcc2af83d3250e049c20e8007000a00d416482bd047e349463e8c3119ae355c64a85a10be60c043ac423f8abe1d0c9548c8d08ee0e143dc87e5047e19742f889af195d1d0e5b686578abe123c1c287bf0f7620ac38990be84870b0c0ea86e10642016c36c86e718da33dc66682c9057a340c33986bf191232ac120c69d0602197454d41278586016c12183d3250e1ee43df87bb083a1f94415871305920af40938c31197e355c32e9120824f157c09392a9047e3234247865d0be2188c34e8ca6847f34bc6a18ca309ca11dc5f041278abe448491885370afa33f4247915a804f016c293852b004e4aac515841b0b4e105c209807d047e049c1208bff18fa31b4161824318ce1f0c0bd87330152029406f875e84830904293852b0b4e104c03e841708364aac02d865704861f0c3dd87330e261d0c052816d0a4e14ac2d3841311ff008c00b811c8e870f4c2af8b2b05861d7c16487431672166432e8b6c8caf303c67b82c3199a096c0bd923b0e661f0c02d86571261090620b841b0136016c0ef81cd03aa03ac12087330f86090c6078cf70586037c66681a904b605ec46f424181be0902476c25b0a7705ec05442418136077c0e680eb0a4e14ac2d3841300fa105c20d805b0a524954052825b02da195c1208c0f07a630443dc87c30f761c3c3958713249a01d460a805722a62fe2120c05b0dc21b64373852705860b2466e8cd70d7e19cc653865d11d908fe04d86eb0dc2077c0e681d519862f145de8bd707a60dcc2af803b07121ee43e18733164e03ac06f9255014a2ccc29d82b7046a08fc120832304fe23fa622c50b15d530968d99120976308d46264b118be21882515c039004e28ac12c805b0ac2105c9558c6f18d928ae01c805b0ac228ac3e18c11162128ae01c8a2b00b52cce5f5817b17a12c4629380270a56169c209807d082e00e402d856108b234fc01c8561014e1d0c588924321312c4629589e78882288a3a1c52b0ca7110c51143f788560fda273c3db1085090e2af8c1081bb0f6c93a408393ce027c49c402789ce037420f8083024e016c20f865725521b840ea86e70e86194c161856d05920af412182350c1e0c7c3dc87bf0f7642a44158713004e33246518c5f16da0b6463a40278db21b9c339805b083e195c9548027227a352a013c05b004e1d7c1ed91210a6e15f4310847d18a11d7e59e825b1665009e02d86eb0a521b9c29585a9004e094c2ba858b003a16541df83b68ca7149c94e87430ca64aa4610805b083e195c604825b17fe1d7c1218c370f7e11f42f8882b0c42194432d913d18491d7e2d486e103aa1ae42b482c10b860c7c142824e8ca71d0c02d841f0cae1b840ea852704b2097432986b90ad20b0428e819f1822319c18f87bb07a616a442a87130b8631142f1857d0b25194e12e874300b6107c32b92a90a4e090c329929d19b9194e3df882b00b6107c32b92a90ebe33543298ca68ebf149c94e4743883e4aa42938ce906ee02043a18c0f04ba4a74666474399de082c15e823519122ec46248b43040203e43c680570e31195e2b0865681070374273841f00b61d7c09380830caf157c2ae8c0f0592340a093c03b005e2d0a041c0dd09ce1d7c58887c3024e1ccc041841f25521d0a093c75f16221f0c39980832552107c32b87b90f0e2ec43dd87130f7e20ac04d86e103be1b640e681d50a4e0b0c2b6831f06e208d40758c4702da14743998c470dce1b84307837300b61bac0ef85290a3e14ac34d85b90b7e0a4c13f8253004e01f400e85750b16)) (q (ReplayFast.packedGroup 6 0x1c4c1d08c5502e644f23cbc4e521b220ca229c79718a2108416d85270a56114c627842b15aa139441d4453965e043c0ef81cd03aa105420c8c57034a2df4075817711a90fe602c8375017614a4293852b085622ac5698ad518f2114c3e787c700260fe440b479787423154952880487430b6c1e687f7074231243cb842111ca2cba3cbc5290a56009c1fa8b7d255210646288c4f093610ac55c43a185b60f3405d855f11c61e5c00283f517f207ec5358375093611c41c587b90e1e1f941d088150be217ec62f82c118791e5e471855f0fee0b6c1e6852908420e2c3df882b0f2e314424d8abe8f2f14a4293879691c700fc020800517f11e5e1c090ff254a30f43cb8c5e8fef1fdc16d8397097e0f9a41dc41f18ad1fde3fb842316f91fde41d8c4f05b6009c21087f690770b6c25f8397107610541f3483b85b60e5c25f88e316fa20ec01348e388320f9a41dc2db097e0e5c21083e7021e315c0e681d508322df40d2880982ee278a3fbc52b08562b5a3a1d2a124bd108621087430fee340c246880519e51fde24a848b100a35323a1c7f708420b6c9528cef0abe00fc2458d33196a1d0c5aa47f788420b6c23f847519e60e5c29483eb09b51d0e89e81390ca2218a2b8c48708f634ca210c2db084215c43a1848d083e20146a34743883e355a2b8c6d90a521b9c249848715363532210d2a50842107c0ef81cd16c234e4211841717563494075880888434a9408781df039a0754295850508f62d54211841701d62e8c0d28d1d0856037c0bb88e285b710843fb80050ae2156c16d874317610b6e21087f70ae2157c41d804d0aba33f42ad800508462c9c20f8a2f082e344468392a513c20b6a574c0df014915c62b88c4d084208d43fb48e58276263a2b8c4210fee001457485290a56326c16d837911ca33f42b8874316da005402683b710760efc5a84b6d88421fdc00288e519fa15c43a18c9b05b60de45748b2710760f6c5a8c8590f761c4c5a8913d15d20f6c05d865122412d465748d2b02760fc44c74b2795d20e541f28d2b11cf04ec4cc474399360b6c3a1847f1a562c9c41d48e599360b6c21087f7000a120464d82db06f22394328865b11cd239630884210fee2ba405d86d90dce2bcc33888e50b2a209c3e0885910762d262b98b27809a090a472c52911d11fde294852b0fed108647283f508424aa416d4a8d902a19ea210c37911ca10840138a2f15d22c9c3b187c110b22a32593d24515d12a36211883b8a5214ac41d442187ea2ba4294852b25520b6c2109153151a2d245938ce29693009c2118a2e951b33f423c847d151910861fa92a905b631342108cfd08e611f46958c4907ca4a02210c3f525520b6c0138a2f00862ba42108c49164f0f6c4984421989a15bc210839518ae0f942378d2a91cb14a42958b491a56239459382db090211fc23d8cfd151a454c62483e50ade4a141db4b278a52149c9528467227233f400f8549092612548818a8d9a22107c67148e5951a03d40798b2705b618344724a8d95d248e45464b4995d200cc2b0813b0e864314472915705b603d491a4b338ac248e400692108e87123423a8742964f14a429380ed01ea11b416d4b138d76170a55dc03d21cd27261df8394933b03d423a8d2692f71204310495f8f0e080440a82a10b3648ca472c5290a562392408c1790d3a20423a1c74319f9239e89e8d2a8e874a9416d40bb8af615f405d8d2b0e86009c517895f05b6239c23784711862108469f48e78afa15ec54680bb1a56198c37386d90cf2239c4cd495f8e864aa41fa48e59916454c61e4743817615ec2be8d2b151a04f437386d90cf2198c4d340bb8afa15ec546852d0a5202ec8ab8ae9100a1d0c16d80f509b6257c69f897b24720afc472497b87ca27224afc0f508fe2d4216dc5290a5631448a98d08817715f42bd8a8d1576330c16d80bb00622d2205dc57d0af62a3455d8cc315d204e405d88e505b61b8436c81d50dce44f433989c9058a18bc18f8ccf133a257c197897a939315ec9528d0908fe11ec69f841f18610b6e2be852d0aea14a4293852b22a60ed48818c3d165e0efc1f2801f01e604e469f89c908fe119c62840bb9576330c2be857b151a14b42ba85290a56439c3b187290176454c5978139164d02ee2be857b151a14b4873875d0e261d843ce87630e521cec3ad87871576330c29b85290a3e2c4c64580f305420a7c16d8ae90272044c89e84db02a219441df859905fa01ec90886fd065207a405d8c0706cd2c9e294852b076a440c1df805100ed2ba6294852b1692454c5974abb821e1d0e00288e50a52201426d83bf0e852a6e33984dc951b14a42958cad22a63102535d2a918a128be294852b251928ae8548720935f010492e48e58a5214ac472493187ea0014013805b25521d0c6108b77083a108c2128c1b181e30ac2af8477070a1ee43f283990582300a3dbc08d04a11e262d487b6847f009c11f8baa8ebf1cac3e7474387ea4aa42b4802700b61d7c3a18931047e2e445d18bab0096105c1ca8b9d09ca1da42158789172d24c632884231a7e15842ca88290eca439c0198b428ed3149c2958ade8ebf016c2b0853d12620fd49548569004e016c3af87690096107c20b842317560e545ce8ba30f130f945d3846f19b51da62b092a91a7e33bc6248cab058232242fd80f905b2) (q (ReplayFast.packedGroup 6 0x6d28bfc1210c723482631c16504a11d4663187509a8f14346a350bf946642fc51245518aa217823c6c7290f1945ae2d185c2a2c705741a082a3063d456e102820905d106d60da8146a273488c340833110ae1a8a881c50d0f4b2e2c19881510f49126e2ed849aa1ff0aac18f412785e2049a87bc22321ed43162c790c4a1fb010c08e50f7854e0ba2874c6d70dca18a433950db897212d409883b894070e041be84b493fb27f450150d984120e043068558a18f0a9c17550c585e62f82861d0a5097542fe2688960a0cb03540f04f6f8a2a1402671c4bb19c612d26fbc08f04a1369689885029abb140c6a9c1cf0979351e351874f8e9e05fa6a0c0f50e8534fe19b89b2987b054461e4d2b8222060a693c15f0a2e140228cc51922d1348642786689a2f0c2c1274d118546435a250c1290941341e02c92370ebf1d7c03a4c27984e31b267ec451094122ae0f888aa99c704b423542ef839e0bba391c0750e231c8c3884cdd8a0213ec0b1913099b718dc2514ccfa2a60faa664c79305c1330e2bd88ce995f01645fd9290995b42d409a4ca7887e2a92651c3a30bc1323608381e0991710fc5114c8982d205842354c8588d612e2639c033174e0f3c02c90e498df04cc17648b1808222c2636c57f23f9200e40187ac88b300e422c925498cf054c8e191da830b0c2c1684183830606bc0c241b5836a05fa631c79305bd317e281851c98ab0c2c1a74c31811630c2628cc5107be0f446ce4c519b4a0f547b34c4f82d20c8a626c63921860522624c05717bd305637d81ed1829311e4d284d115e131063908074987b18e409090ac91a700544694c31831a02e2613c76f0f9a43a260dca1f05ee283a60ad11b24420d92608c2f312a9302636b86e50c6219ca5ffc31104a52fee896807497f301645ef4bf7804602e23b5c72f0ed52f8631c866a97bf00d403a90fd10852f6e0ae831e905f21244174bd18f82139a13dc27b0bc12f2e01a83db00ae334c515ca2b00e92f1e0f881a2978b17cc07982a09783495c1c44bbd822e004405448fb81e6084246fc27b049d155646f88f1066223ea158c55505612dc63228b70972715745c948e383de238a408c47b102123b603f88ec829307ac0a446578986195a589c56916252ee62be924a96ef00ec1c64a2f8ace2dda097c12f145d2ec6199912a974f00cc8634b978082309a5c8c64524392e2e19892088817145c2054b8983d245aa5c2c51522c52e0e28b917e90b30dcc42c481383f6204a5bec10f00092dde020838889cf157c2734b718aae1554852802b075612ea5b6c1f1235d2d4620480cd086d2d3e32691d485bf18e416f4b3d964e2b1a599ca9b243d2cbe0af84fe964f24f42208ade95731a3c55c4b2180d20eda57fc1cf038e069255cc15f08be145c27f4a9b953611042228ae0953724cc21f894094d701940f04a2f84520bb24f0caa508822a7a497cacf15ea133c4d448e386c643dc42948d591c624bc46a83c91bfd24be49788e387aa238a497c8d51bed239e1e58f6e91cb03cc3a148e387c20f2c83248d587a60f0470548ab8a5603240f0483b83da051a40bc20506fa162487947f78a462bfa32bc9a7098a2bfa24dc5d70ab1108636f877087f3023412943cd8dfe19c21e1c1f306e10e6617991f48517197432b42118be60a7a0b9c17304224a941458399174e34cc20f80271a8e278420b8d208733084495283990786107c69c43c385b60f341e1810f12610f0e16d8173079a126c1cb852907ea10841f78abe87330b6c1cc846f093624ba1ccc28b254a2e8c013842111ce2d52145c423042305cc16d828b126210840b982db05160e5c1f68ac082e714a40b988e9126105ce1cc821102e6303c2b092a519de108407a803d07862e446a08ccd0d760fe43a1c03d17f50fe6293816d02ee147467b43c3842205cc1cc8c0f007a4a9467780f50842158416d841d19d22d0c95283f919dd0e661e1839902e6108416d83cf0e8610ac20b8c1b166632ba3a1c52b15ad0f0e16d8399079e24c21d0c03321cd0e661cc802708462c821ccd2a516aa108c20f841716422d844f08b4e82e708d40b94211874208443a1839905b60f0c2af87f7000a108401f80f510760e2c3e1873d167a205c59047f787421d0c1cc82db0fee0b6c1e1855f084200fc07a838b0f861cf43b290e71812205c5bb43a184220e6416283a105b60f0c498883b806a0b6c1e1855f084249f492d43a185b60f0c2af8b211656009c01b90e708424692108c74307320b6c1e1855f01760e840208b89004e108407a838b1a821f0c3dd8ca70eca1c4c108859318c6178c229c5690b522c4a1d0c39905b60f0c2af845316ee0014210803f0741114e16d80270842114a40bc175022d114e1e180bb0abe009c01b84528e870e649528ba3196a009c01b82db0786157c210838b0f861cac01b925b16a90e6616d83c30abe4a940b983990e86108401f838b0f861d9411a90e718411d0e2af8529000a0fd4954874318410e6640b82db0786157c3fb8421007e03d41c587b90f861f9439e8765022e439c20e842507311fde1e189308733306c61587f707320aec601481785b60f0c002803f0abe10841d0c38b0f761c4c05d83a08fef30ac0bc8c0888a70e2c3dd871307434a5c2ca417382e6001411b417388420b6c2298c490786238c2af838b0f76) (ReplayFast.packedGroup 6 0x13847034949929225424e3c7a30f064652376c6ed0dd626d6082846690fb21f44da8327138d252617b894897c307c4075497783da26421ccc399255e0bdc4bb4a979836256a53ccf0908fa3be22a8c0590aa129de2b38c4894a7158422c4a0ba42226444cc84cd134d26fe37e83689163159c458482f83da05123d8ca7705e226922a5c0ff02390d8e1028203046d04ee8f985c105060a442a585a30dca453c09d42e19566329c54f413b82760a345298ab50506168c148854b0b821ec452989bf06c6093c09d828d0b8a284c4c58a4314c6273c53f863902420bd411d832d1f560b8410d82370586282a170c2e10f2a09a23d8ca5302760a3455a829102760a342e2882f1316298c17a87b09417262c2d186df257a2a9c211841702224594763850124e926fe35e8c46905f20bc4c547b19566298c54f86f90b1e1ec2417c4d3153d1ec65f0882f0bd104ee8f9813a8c3300e446744c38c32271419389b2836b1094075413b8dca168c14182910a961704261914f036a0a3409d43638dda1b7c37586d706861afc63182ab057e08242ac8587046d04ee3728a5306c61ec441887ad0eee1eac3be83bf0b461b7c36b85c51466269c4f892af066626fc1a18c63188e1afc6eb82c1141604ec76a4a538dae1b9451bc62f0ce5282e95986e506c6269c4f88a79255e1ebc090873f028e044457949bf94a628cc58489f1152e1bf42f4823b0eea09a412f80a10afa233a261c6e50522130c25f81b5051a1b5c2e2867906c61ec44188b09159a1bf41ee85e8906f1bf42f48837220d21f619983291415186619983291411130e37285a305060a442a585c1229e06d443e85a30dbe1b5c37286190d7e19cc1a184c305860ae411b82050b06489c2ac8015173e183a30cc62b0c5e186243ec6d70dca1ae428a86731466269c58489f115e62c1495786fd23a91866460849b254d130e2708a5314662c244f88acd152e1dd46c6926e836b4acc2e082830522152c2d186e50df628dc8a781b50c320c941a186bd06ce1eac3cf84bf0b461b7c1f883ef0846105c65191650986140495646198dca168c14182910a96170451b914f036a12fc32885c10b461b7c36b8c4707de1afc2c08ca30c564464261887d0ab106d651b91f506861af414892b30506168c32892bd082e1b7c21191650a021bec19283670f561e7c3d7873f0f66093c06b89bf256e3c4495682f7022218640da8edf1cea3ec416184591e9d47d651b82830522194495985a30dbe1b5c62386bf0c224af4211841722ca14044dfc6fb107e25dc53789bf140247d453a483f8df6194431c8399107d4af61f583f119461372623c6b9083e311c1f852bba232130c4cc41b58ca2168c36f84dd19460fac211841722ca140478892ad256e04440da883b0a12048453a52b792de25844d091b112fd4ab65128a8f15d646c45264f11938a27b44d991b11375311e2d186df0dae1afc20f84dd19460faa51bc6fb25661b9451b836906ce0bdc788894f243e4ada51bc65105221bec2e287b11062311c14885c10506152c2d186e5146e453e8ad90c5038e075c075913f815a02cc85150c5a2b64ab24d1d15b026631bc86389a288b3096422c4a3785223c443d788490506168c51b90c50666310c80490350686093c7d8913f0b1e2a5411d8a50a27f292411d8a869e230bdc179897698c744fc63191349b1b05dc78883e11b1906d637d914f05ee06d295cc2591eed27d60e381d701d50d8e9598363255e487c4db910716110d8e1b183690dfa27d2623cc47242217a42c78990a56f0ccc1948956a29f1d344bf914f129d431637d89bf13b243144f74a378df6280450e90c5146127d64fa8333146d4ad62c785e8a56707b40f4894ea5634ac4195833713894ac654c832913e51d3e34081510e9d270633f81530a1613b23a7c74f0d4925464e082f112a14abe1cc8a78a54f2c24571843f1599260e4c182f114b9328e2c08ca28293134c0a4406180c20882897c50d225d4a867d185588e7b1cf4414521d817e02f452547958f061e52646cc8d0055247e0cb81f6921f042c23549078546487418f48db91b6232e46582f705ea241a46dc91f11b60bc4487529f876201b24f0c9e11239484690884d309a22b0294ec2a70c1d357636f86e51ab925264a582f3129125e64bc82f312e54a6e4c8843f1329323637686eb0206323294cc4e10e35152e1be854aa52f273c53f8331156d4a3625283ea8a970dfc2a59287819210da942c6fb15650316062806ca0f700cc872820c9c0f41ec1f083c91c0d41ee70f83cb20f54a0e0979202a4fb49f41eb83e31bd149f682283d91be549d65538509156149be70e83e12119497e5a784c6a4bb16041da525b93220bdc5665255825e0ac2861ca032185494e4c581e5139d15462af8bde8a97152c2a852278dda1b7c37586d7244d492e045808903c148ee00a801701a948e603283b8a46b16b4128523381260782913c5870465488e23f8858a4430adc191521f854649ac90ec1cf05d5484657984cf159948261ed8d70a3fb197484751f585ee47528c5c2f709a2462a61ec3551879476e2d6824ea3ab0ccc088850903691c7e38f8cd2909f213c33551b38dbe1b5c21286be97b70d041558bdaa35f30b41f3518d88be183a0dac1e5036a0d928c5c11103da0cdc286884b036b1ebc3d9873f0e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x450c6804c1f807a1494290808707fa304e62587d897fb339c2a185410a4a1484080922d08d633848a18bbf07f21f2463587d516eb021c1fe4adb8a8630d467a85410a4a14842498bd5046248b46708bbf0f921f7c3ea844915a6339c8a1882d07fa2e3c04383f918d52b4e20e8b8f0bd3037c5a044f38a4a1484001803907fa2e3c20e8ce685171f8c2f484f3051520d62028ad2851715b461a855b0a4a148441a87b90e1e1f145df828b07e60ff403e80870a7a14942ad856d106a1ee43878bbf176e150429085231846304c60f8bfd094a094c128914308722b6a41aca2f070a123c614428b8ada30d4145853d18250a2e2ad8c35176e15b41458b75196620d460f8041198e10745d04c1fa5de307c62e90cb070932ce20e8ba496eb14f460c428b8ab630d45db809b0076331c5ba828b106a109a145cd37051632ca5bacd45051632e241ac4a50a8614fc2329131003e10141de44f38bd21f8c61a85430ab620d45ba803b176e331c1c487b90e1e1f145df882d0ada307c6098c19184613cc252846496eb20d42128b749ab71f2438787d50f720ff40018388985f12945734bb78a46122432d83850ff613525bac56d16e920d661a853c905b14942908bb68bd317a43f1481397422dbc5ca922d174917a661a855b0d9e149429081b903661b145b28d5b1aa2123c42187bd0f721f0c3df87bb01be1f143b2880d0fba2ebc2878511088e30bc2f4869d106a20b43a68777083a05f4694881307fa021c1304d5b8ab630d401a8cc71a7a150c696823117de12546804d2d8a4a14842798d2910861ee43e283fd010210945d74d018a422baa663c47d198d30be2b68c2e998f0e2c8658c5d8a42148c2f884568f7b149422487bd070930d661a83d507a62d9261accfb17eb0f845a04b6b87f6168463549c9803e44c23f1cb6b198e27245fa8139186a34046ad8d2d0fc61cac62e80009a5b30d46808d5b0a4a112462ec0df260d2efe2928523177d2afe2528abe976f02041fe49c9986a340462e8d2d26121f6c292856b084627245db844901be2daa984c5250a421f141fe8081260f108c5db49c9986a340402589c8a5430dec1c792a09ab74c1c5b54c5d986a105c6804c3598ba30d49848b6a98bb2dac6ad8cc709ce037411a8c5ca61314f4983c3e11ab54c162be83e118ea0bd42ca53038bf60a7a980c66307c6166297fc02f00e903762be80570f72037485491dca16f174c85b91e28ea303c407780f30ea1491e8ed92470ee14bf61ae86430ddd31362698c4ca5f301ac97c52fb8c8219ca849d09304654be62c483b8a5ef192425d52f58c12181437752f38c8a1bbc30484bca5e311e47b252ef891e4bb623e8f728f7b1f7c3de52eb8bfe17f437752e983ce0ce404f8180a1c3046408d9150997703048704cb7997632dc0f052e78c7e18f42ac52e58dfe4b8e6898672a5c316a41fc52df8e0e4b6a8aac70522aa18f43138672a5bb190466dc3a310d2075c21d44cb8246132c66d52c98526034c2ef92c8a5b70d1c1e150eba1d626fa03dc3a323cd01e632084ba800301ec0008078a5b30d048fd52d58a8e153c96a52d7823602dc0d552d588d6007c1dc52d38b0a1bba523c5c70b92291a968c427259f15ac1ca52cd8ae60e52845c477091e422a965c20504fd4b2621c912304fd4b1e239902ea58b01941db52c383de0d9a5b9c56916e6170a8f8d1f10869395e72b9078a58314fc2a385c2a57f0ed48f8c3bb00ca1dc23d0c1e70672027c63341b18b4a170a0d7c32704761bf42e481af04d606c40db91f0835f1dfc3be87a10f560c240d79106a57b05cc02d52b1839e075c04c511986fa446294bd2b1252d4ade5818b0b0a1627ba942cacf153e0cdc4ec4073806201ca13dc5ad04f52eee0ce8bbaa3c31be494250c78c8e431a87bc64721ed237e2d688de97b71a445ed45198d161462637c64d18dd2e460968b9088171a4c2054345868a4782959c2cb0d760b4288cc5810ab126ae01c89aa8caf195c579911913314abe1d18b4e9e53216c7ce848b08e23c32792cf611d0209647df4e5ba246109a71fc5831cb63ca412d8e3f08fa391a72dc25d04ae396c23e8e628a7b159c29e45838b063c9272bd08b08fe3c5a2c1c25704ba395a008c177022e0044052427b8b0609ea956c561079e01647884a2b805e28aa651cde107c240d2261c4c3194549d631784e0871b123c1c65191810e464223ac475090e4222784c48d090a11cc7844a1590fa2852792cf2504b638f27ddce7d1eba09647dd4d6384ae358a794cf311e4a11f4794526f891e11dc70d5253869244ca6cac25b1b29469603f817701493abe7b98eaf09023df25f9cbf30ace01048d2522788e23dd27bfc5631efd3b7676b8ee508fa3b72908c2d50a960b328fac70f07ed12c62588502a06347d424a847f206147d680e8481202936168fa8d851b1611f46c951f5a3ea125423f8e1aa3eb38042408df88c4717c431151f38fa20ffa8eacac5098a26428a7d14f1be60f4c6f4514f87c20f5482250e580ae3c4601990e521cd16ae21785aa991b0824646490f8c1a243a4d5c07f04b226aa651cca3139d311e62389cb141e0cb453e4ec7894a136a6c6d2b324a527f64fe8958994f1df48ca4ca394fe0cb45094c47988e0ccc1948a04988f26c419389c29837080c10b802a982327f4608896492a3) (ReplayFast.packedGroup 6 0x2fbc224c04b0729111e1df83e516ca33ec69e80350ac6331a1fdc2f521ae29d21fcc01b00520472121c5210a462bea001c24309e6000c2878bf50006109412184f30a1e33d420e8ce70fc61494290871f07f2166c2a783fb09aa30a43e943f9848613cc001850f0fc6109467a871f08f233b42498bd502021074673828b0a4a0fe46358b750fa61f1c3ee87db0892111c67080d70bc6135425285c30c12119c28c91cd23791c7e121800309e6143c20e842505161f8c38f8cf519ce149429083f918d62dd43eb87d3101a1f745a3471f884a33d420e8ce70aba1494290859b0a9e16942d483fb18d61f5c3e987eb101a1f1c3ee8c5d0a221f6c2248ced02da338406b84a5245a11945ea8c1f239a30342f4c0450171143e20e84250fc6157414585250a420f4c2f483850f7a1ee43e187bf0f76035c38787e50eca20343ee87db18ba111c2f1871f1a46341468d85110a1e12940b6869b0b8606c42a78465169a473492280b9008a306238fc3d30a4a1f8c2ae85e9070a1eec3ee84470bc61efc40687b90f8a0a2c29083fb16ea166c1fc85c318f61a6c28745e987a61574247849508fa348c5f48d370bd21f6c687922d0a9e0fe45af8c7b10861f445ba45e98a4a14846ad400389e6090c3f1855d0a4a14842f484270f961fb41e987e70e3e2efc3e4870f0faa1ee41c4800300760ff45cd47e78fc615741e9847d0fce12fc2928397094a1fe42f184470fba1eec1c4884300762c7a3fcc7e30aba0f4c23e87e7092a0a2c3fc8cb916de204c080854f08ce14542e147f98fc612541458c2317ba170c080851508cd1f9e5d08cb91a351f2e12185e90f961fb23edc3c9177d1f2e2f484f30fc6157429183d3070a1ee438787e5177e317438f87cb185e2e823e5c3d3070a1eec3ee87b90f8a4c2238fcb95197234122f4c4f304861f8c2f4871f0fc60f4c2ae83850f761f7420d8abf07a614943f1855d070a1eec3ee84470bc61efc40685a7051614843f3850e8e3f1f8c12184f30bd2106c2d3828b0a4a148c5c78cf50e3e33845a090cb0fb61f9462e8ced094a20d4680471f8a4a14841e48bbf0f961f2440687df168d17a620d871f17ea106c38f8cf508f233b42498bd502022e3c29285230bd211243ed870f177e33842528467080a2b7238fc55d07a6123c5d4803b07121eec3ee8abe89e7090c3f184f30e3e106c5a987f919e2123c6a247f98aba0f745db848519e91c7e2ae871f07ba2edc3f6cb8f19ce20b43e987dd21962d02279c55d084a10743f683dd176e33d424284f3008a010c606880117a91fb62ae85250a4233c468f8d4507a6123c680838522861ee43e283fd16ea01f45f88c7689e7157429283dd176e1fb46738cf50ff21ff43e287df10162dd422484f318d6035c8604b5384861f8c2ae8b5319e22e941e987bd01be2d5a5a9c41b0b4e090c3f1855d0516149429083dd176e1fb467a87fd0fbe202c5a3c4470a1e178c3f3c69b0b851c7e6788ba51a3e0f4c65c4243a616108c20f841704862e9468f882d0fa61f748658b5684870a2c3f187e70e3e1f6c38787c5048620b45d4849316a5090e2918d23169a124c91b8bdd1a0a012c121471f85161f9c3f18abf09261c7c3e987c716a6432c592804b072a0efc1f28bbf168d2d4e2918b1f16de48dc025824317291c7e292852126122e6c58f8b6f07fa2dd41f0804b00fa2e041ca83e5172a2efc8f190d10f9e099438f8b7a957f2ea48658b5e8fcf0a2c3f18abf18ba1f9c3f487dd0faa202c5a99309a19620b45a64b538a4a2c7c1f09308957f14942918b5317422c7c1f08abf172a2efc3e587c9101a1f7c3ea9309888e178c9844b538a462d4c4168d1b169a0f8486587db0e1e48dc55f8d0496a71f5c3e9880d0fba432c5a98b5f0a4214440b68177164a012c5cf50cb8a4a432a55fc3e5157d432e1f090ca87f3149429083f90f6e450c21c8adea18305b4860530b8846107c20b83dd0fc6149498584851752348c41687d30fba112406f8b5ea6170f7414587e30a4a1fb43fc87fd0f8a1f7c4058449088e178c984882d01be2d32984c5250a422ea45cd850f07f61a6c2cd85c2a60f16942d384faa5df0e8c57351a78b4e1562865c0df089132e601d882d0fa20e22611c489092a11f46114cb38bd61bba611c54f0b4e346c6828d1f245a2f725bac5250a422dd25fec5250a42148c57d83a315bd20062ae848d007a1fb46258800851715ac1454b6b9a920f7c5b24adb8eca4912569c705104b190433847ff803e0472279c52109e51fb629191a689e7121428844578a42145c563428b88ae0a2c279841b19cd13ce2b68c0d0ab613cc4168425171d13ce3ec8765084a2e3c01c90e688af0a2c67d828b08ae1f8a26ac479092633b49168bd488af33d461a855b0a4a1484291856d181a115c678865b090a13543fc88010ffa1ffc3e287650fbe202c41284490a2213cc5c7809f125913ce2928521083a339c1fd85350b29115e61a8cf50ada30342a0855b0a4a14842918ad319da17c423c84570fda1f9c3f487650fba1f5440584490a2213cc56d8b8f083a308c5b58ce695b7027c84c4ad395b62ff42a18c350a4a148c5698bbf19c2129441a846495a730d429287c90fbe2b4c2244bfd97fa109a614c7c7177e33825fecce715b630d42b68c0d0a82156c5fe8bd51846307c6354c2387f2)) (q (ReplayFast.packedGroup 6 0xc22384cd15ae1f8c6a48485083e3542338c4731a7913ce0b1802a899b111c1f883c088af1ff46a444158a2e2e7a1e0c52507822af4223800316d50f061f4844700060a2c3f186cf0a3e06cc266838109e6117c1e088a71582126c1e384af075e1f6c2ac840f0ee207440ee85010dde10545658457170a2b3c30b8acd0e0e2a7c9428836882b147c3448705159e185c56643c7893610d421d840f03ae4bdc2ac43c1899a0fa4279845f0702111c145841507820e54202801b093610d21e0c3c719e20f0468543c7878e0f44670441587d2101427983af099a0fa422f8381051610541ca801b09361f6c3b881d1083e1402279c447000635242918ac507be000c5b244d589aa33c41ea8b5689ab0f7c1e88b40899b148c266800305161f8c26a8ae68843073c0eb84210a0513361f48447096e133437284d38dbe10bc90a84b8899b0fa426681d72141133622384b707d212e436e90a108630744218850287d3111c001828b0a4a1484362852307d22bec56f90c914ea133425b8bfd158e19c426987f909720324320893d160a13cc4d046718a42111c1f4852315f6149456f84b717fa000c37286d70ce21d923fcc521088e0fa42918afb0a4a2b7c25b83af099a22ec45e800305161dc426984b90c8a19aa269c521117a22ec2918afb0a4a2b7c1d78bfd158e147c0ec84b3220a26842698b04896f12dc25a81d70dca10ea266c52107d2111c14587e3099a2c1a3b2c521160a2b1c4d084d389a63522279c2f518991336290852315f62bac30b8b050c8212d44d08bfd158e133c698847d090233c42248be4882b111c0018d4907a233ea1f4c44705161f8c29285210a462bec56f83e9158e1d941d883af095e1fe420a81dd0192033449e8445160613cc00c846b0a42147c26692f50e0a2c12279c5211176148c57d83810a3e00ac231855915d61a24583861715a62c1220ac5250a422b7c3fc877107d2111c001828b0fc6105457544cd8a422bac28f8617099a2c1c58b870125e910562798d49082a1ff62448cfa8ff314842918afb0eca12bc1f48ac7088e000c36b8aeb0a4219c46a484cd16091d9629083e9158e111c4d08aeb099e342c1e58b5687d3111c14585210a4a2b7c5fe852315f622ec1c08b510eca42941c883e88ecb4bdc43486e50c8a10d4335c4070ab1111e00187e30a4a148429184bf0eca1ff42238afb15be1fe42528435250e10dc36b85d3127a07245818445158e13644d08b050c2e19ac58387eb15611fe63b285250a42111c56f852315f61ff4001828b0fc61f2c5fe84d59a7a11f424084d48f9710d421b86e50f4b075c25e44478eca000c3f187cb0f4a1fe42238435086e1b7c0e885028ff31f2c3b28801086a1d943e58801116a14543fc48018f4a0efc3fe80030fc60f9467d8b650ac6123c6968d508ff30e043d287cb0ffa0a2c3f185230ff222dc580849b0c2e43a43fb47f98702117c26c849b1182185c46147a58f961d9414585230f4a20041c08835157e2c0446187f8957f1f2c3b28abf0a2a22d255fcec7100120d62918771086a07442528b85160120063d287cb0eca0a2c41a87dd06fa20043b887e703a2230c345850290031f2c3b287a50fae200428a8ace90031d9436f85030f961e9441a87dd07621f5c55f84450a2a25144618800957f1d943e585d30f4a1f5c28a8b0a906b1f5c291851516011e9626d8765163e213c14587fd0f962afc3ee837d0f4a1f9c44e887f106a145c44347a58eca1f2c58f87dd09560df442787fd051606cc36f8d350f4a229c4ec8a870936183c4c882950222440a3d2c28b0ffa1f2c3b28abf0a0a2c7c42787dd06fa12ac36f8d350f4a140c1d88445168e200444e8887106a21fa400c16302ce07141be880100551e962e986df036622fc54a89ef09361e944d24b478dbe06cc43c88eb122e126c46b87a58c1e04443d24b1f85161d943e5838109b6129422f8435250e174c24d88a710f2111445f4abf8fae3b1c45ac435086e1b7c8dd47d789f613f436f91c48f971ff4001828b0fc614942918add0f962b9430b8ae309b222d43eb48358a1a20d245ac5250a462b743f187fd0f962b9430b8ae309b22af400188b5094a2afc38f4835822220d255fc5250a462b743f187fd0f962b9430b8ae3132a1364001828b072a012c28b89df02222fba45ac5050a4a1ff43e58ae5132a1d940d986c50a2e277c088884f10262a2a427c16922e520d60d986c510270cc43a747cb8ffa1d94001828b0fc61454292851913be1a2c28081c50a46149456e84bf132a04443eb84d915c61f2c17b92531549202e45988b515ea1f9c345849b08be145427d47fd8a422bac2928ad705161d943f687fd086a0df445987e68ffb174c36f86e505161d943f687fd11662b0445a8af10936111422f89371aba140c30780c9076207140b38c8d100302cc88047fd8a4a148456b88b315d622d41d187e71aba1fe622f849a8fdb148c57347eb86920dc23d2c2950f491f9e21a8771094a0ebc0e887db0a051f766ae84348fb71a3c34985588f7b174c3b847658f7a101420d80030eca1f8a3ebc52509e62b5a3b2cd510a4a1d9456b47cb8d9a06cc0de86c5109d1ef620d80031aa214843f18aeb0ecb123c20b8cfa8e3f34541e08cfa8cd71b340d986c505ee19ac5e189be8a1f032421d44f39aa2123c24984d599f6) (ReplayFast.packedGroup 6 0x1c2458382df15610e0600186110d9a1b1433483dd0ccd0b7e3698845108e1e4441e86a1064a0cdc19589ed152642548b1829505be29d2121c1d90486077436b80030a4222f445d8b050cde1c1496e8b03158e1a7c222893d019219c4335877083bb0e04001860103b21b5c36a85210a462bec14583a3158e077425c81d713421dc41e3852115d6133c5ab43c78a4201c426a893d083227d20eec3810a42076436a86d7000618042918afb03ba0a2a1c0c1d90da61b5c0018601080a0dfe21a84310ee1077633781dc85171e9421d41dd874613820ecc0030d9606cc0ec858d096e14140ee85430bfe18042fe828b0f960e8c6808d35109e108421884b90ee2202c2e98ac113c62a3c5788331088a24dc8c2828d154d0a2e0ec8521080a2baa0eec58d03b21c7c14581dd1166115c24d84050fcd07762c681d9000607742b7869f23522b020eec58d0e3e0a2c0ec851f11660772145c38106fe0df43ee41dd89360a2c1e387db0ab2103c3b881dd0d261bba38fc1d91a0112de0ec8521096e2baa34fc0030ade135225bc58d03b2000c20287d7116a0e0430083a3075e12944598ac10d3e12dc8e3469f8006175c3b284d48b1b07643f6445d8fb61564207850083b31c7c32881d9000614842918afb107e11742c689eb09a619962ff8601165d16362918b010a3e143458c858d0ba64bac269458d8a46148457d86cb037206cc57e8b010c2210148a287d7152218041988635109615bc58d445d83b2148c41f8b010a422bec38f86510006184436686cb03661b1428292630d3e17bc2ff860110ba215c424879f10d227ac202841f084a140c42781d11522457c19891710e9e2e2c57e845d091611fc3328d1b0b1a163c65c48698bfe14842918b8315f520b60b4884f08d220b2425d1c3222520fe0ec80030d7214842918afb0d16101466e86010fad20d60b4882d8d2e0c7a38fc1d90a461c7c4cf48018d421fde43087b506cd1c7e0ec87f70006148c38f89eb116e22e42908afb0c221b2c28f81b903661b14318862f0c524b7c580849b155e200441681ad15221a8442b88610f3e1ed4183884b052a0bc453992fd05d208ac3ed482d8dba2e0a400c52316020cd4514471f8a46184436581b903661b143178b01099a0ce451443e9866e13320ecc1d903ae077406483e90e3e000c290851f117a22ec49e8b050c821ff456384451606174c97586ef0ad216942ac83af0a9a105c21a47fd8c821364434471f87d2148438f84d113411c7e29083e90e3e2b1c1d180030c221b3429081b3037a1b144d087e914ea0bd46908111107e12c44f647e99866243c86b471f87d20764001856903ba147c0018521019224f42228b030ba64bac32885bf0c691a4e36e84af086112de2b487da87d312dc0ec81d1170a077428f800325d60fa4269c5690c690fa625b8405086a0ebc1d1837d03b207445c281dd0a3e000c97586cb037206cc3628641035a1bbc349876509a615a41f4855889a70ebc1be84050c2212943eb85170e3e134a25bc1d903ae000c37285db0bae10cc25d84bd0702180425b84d90eca153445384d2896f1b940ec81d7086612f40018601097607445c286350ade10561f584e083b312dc0ec83a30fd1076625b90a103b2138425b86df03b21fa4252842f109e1f5c69a85df0bae0df433880030c221b2c0dc81b30d8a145438f84150c521d9238fc8c310fe221c38f889c882b1b140d981b90d96000c3088415159e26444ec871f150d1fe63d88ab2882b000c3189119082a0f4c5fa47e9880a10da3f1c5450aae18d2266c50d09991c7e2868331099b46fc89744b7896e13343b8871f086d1d962b783950036156238fc5d70006148445d85692231133625b80030a420dfc26683a3117610ec24d86898ade0faa338c5db075e10ea2a6c71f07a60f2467044cd83b212dc27080030a4222ec266843b075e111a269c6310ab1133645d837f0c62126a25bc1d9000618443668521036606f43628601096e18a427044b7897e13641d189a1160a24fc6198b0314ea0bd46908669022221444f687b5137e12c696d8ab0882b000c30086030bde105222ec5210a46339c6768b8f01f21174855882c882b14842918d29193234f407c845d0fd21f545ba882d190247b45d741d980061484291841503b2175c2ef84b10bde180c30084b7074610bc56389a1099e347c6988c9101f211743f487d516ea20b463b87b7174912c63728a03000613342b4849a83b3105400185210a3e1dc421d81d907460ebc25884d5158d133629088ba89630dfc2b78395003619aa223c37f0ad2469a20ac4152141076697586010bfa076425c4415800615a400184470c021b9450185d70bb610542ac44578ad2000a223c6e509a612da20ac6df082a073c20284b1086d105600d86e510d20e541f4c4d5114d0f0636b86d519b50a2e2a4854d075e0f1a001c44700061f8c20a8457099a0f0429192ef0516133422385230d110a2e26683e9088e0a2c29183810ce213341e0852325dd19c6573845f11660f1a20ac447099a0f0420a86708d1312dc57346718a464bbc1f744158ce21f8c145844707d2133434483c1000610546a4848d17dd1056202837b0a46012c0808415116a0e8c1d388b700561f6c8e6441580961052338c7e3000619c422380031a911a2626683c1088e0e941f744cd8a4a))) (q (q (ReplayFast.packedGroup 6 0x222c672823b249231a214cc3c519f20de46438ca9167e0a640798bd3059233fc32e855d07c2094a22bcb8d24f649641e28cf90afa0de46438ca905b22cfc02b82210ede07f41ad86db06ba1ba4449871901e62f4c1648cff0ce6197452e437986f232a220cc3c506ba0d7c1ac8ca908320de464382d9147627dc1938ccb05862cfc654835d06be2f4c09c896886f30f141ad835d135a083c15f82bd19d649ec67f8bd306f203d42408037167e07f402b8139242d1066654835b06ba0d7c1ac8a39147e0bc44b5436586c23042183c1ed03de235a129c57d05b2165440f90a90f0e0884006829e813b2d8402d809d19ee139c3dd87130f861cac3dc90a90e1e157c1298c2b000a00c425a8365249a01dc16d9305197d027604e82531856001401884b5060e016c05d8365083208d46928c57197e0ddc0fe813900ee1c84854870d043e021c13291ed18f902761298c2b000a00c425a830706ca077c0e68bab01d6037c03a8cbf0e421c9c09c8871118e1ce44398113013a1c321e0c04d2599094e1e08cf708462d845d584571aae15941298d25255631f422cc0df08b113368dc884284a7115c6ab8565175602041bb84b50072094c0fd90990eb61c34183802688af115c25ac5290a56015c02c894c88af2eac22b8d25255631f403f92a51a720de425a830701f213345f5445797560ddc04084b5060e115a266c2c1192912d601c825303f61c5439790e288af009c5d5425384a60f0467b425384a60d9602d83e116c1094e12992a51a720de40fd8423175600e412c825d18fa335c95585a9162634942f1805b257a009c04085610176164c183881f099a1c32129c25318fa09641b28baa878f47cc517436598fa107469285a106ee355c1b2856503f62d8401984b4878314f41ea8b6084a7355c9558d25078e0f041298bab010216a401e830706ca15940fd867b255634941bb87870e1a115c42a8c57099b015c5b0445785fe0c2c1508c9484a7355c1e08307078e4aac692837706ca15940468253192a133422b895e899b00f42b2867a84a7023401e92ab1a4a0ddc1b2856503f60c2c129859b096b2a3422bc0bb00b510862b288410c450f0602d80271756108c67b83c10a790f1e6ab856519ae09745d5808d23da43441328c5700b602ec1e08cbf0cba1d9c46743c1877e0f4c1208cf6860f03d4079830686cb17cc2f88307992a455c69c41dd81ea12042f8845a83b3010401f8ea4838315845d3918f18c906f632084b483730d7c2ee86ee8367177414940038a4a07640ee852315ba06f426c86410382000c36581b903661b144ca8ad713be18443178ae50cf213343838337154906f6291852503b22b740ee81c113be115c00186cd036606f43628ae315ae0c1c1b289950a4a2b5c571852315ba184436681b3037a1b1408883c709a20f045f28a6d0582435a183c6110c06265418383c687f714548e643e982ce13ca0eec1d903ba07641f492f908ae0e54026823687d30764292899503b214941f48abd0382277c22b8ad70a9a04441ca804b17b20f2c59243e983b214940e089df0a462b7400186110d9a06cc0de86c507d218042fe8c33096a2b5c536899509b22b8c17a83c687d3076429281c113be115c001836507dd0f1e08884d11a410f0617a82f115c62a9432087070cf10d96291852515ba184436681b3037a1b1425f84d915ae18d457189950222348417a82f714da2a9432690d7243e0d241608a8b179e0cb4511430785ea435c53641c183b214942908adf0a2e070400181d90a4a148456f830715160d941a081aa86cb1a5c0af82c705820c7a183c5230a4a076456e88ad0006148456f866508ae22bc20585590c92057c365851f037206cc3628307058e06a40e581f3154a0d9457286b10d1616fc3778ae11446447c0d78a4a86cb000c30886cb03661b141958800860f18440d281ab15fe07cc19286bb132a2a9457286a110ae21843cf87b5060e0d9414a82f105d629b2121c7db088e14020e0c09b00060764292852115be19940af8457115e22b42918add0366070420580af016e1564511841d0a3245a427e914308c22a2c129863500564b7c0678aa50d86292a0eec525186a2af20ecc0030ad20f1c0ec83e90782090c0ee86d70da6000c8e4840517061acc3b8863507f607440648707086210845858acf088a2512218cac115e2111449b4421878e07641f483c109aa1b4c00186110d9606e40d986c50842043c16082c71a8e0c7c94b4421878e07641f483c109aa10c421044d593b212de4f7844511d510c61e381d907d20f0400186110d9606e40d986c5099a04449428be507ba2fba210c991134a111446b43e9848607740ec86d30006184436581b903661b14291845723922e0c35989eb0c6a2c045738707155e0fa44cf43fb8e0a1c0431a43c78486076436b86d3000619bc202843506fe129426e428b89c213741d1828a848714842918afb04860f1c53a8381a1ae0b7e48790c88487076412182df0702310a1e3c52103b2090c16f865103ba000c1798ab10e06134a1c0c5210a462bec36b86d507460a2c4d0890f07f50b7e121865103ba076400186110d9a14840d986c50a462bec16f8ac707460f0425f86690d12214431a87b506d21c0c55842df84860e04426883103b2000c30886cf0d9614840de86c505be4ad458142df8e02) (ReplayFast.packedGroup 6 0x421fcc36112910bbe0f2912e85bb191c92a42b1879e341a10ec64705610526246847480370bd40a4401385e23052003c01b0026224405a8891000e42745f08012800f224428d800683f3055c8ef4155a42602d48b240bd81921dc200dc5bf000d004e0038891069612d41328292800f12d41048203004a07e4103801b0fc6223c1fc8881017a0bbc352800701720b74451889d09c61bdc43a823b11321a043d587ad1f4a3c8c72a877d0f3e20f401c9195240a0c24350886d110a06dc07b8155182e1014135821d1f72172c00945458a8a154c2e146a58a8a154c2e182910fc6228c35482070406220425a888f0d4a08ec79185531f7e15842a285c304123e941fc868111320bbc28281f90dee21e43d587ad0f3e1ddc41e91b10612098435080f702aa026c01c8c17213a439c10e915f0eb621bc38646a98fc6223c25a86a5047622041fc88a30dee21e43d5877d232a22b2352c0bd11390bbe05e889d11020fe444784b5040615142a98207047622647918fbd0b86107c2f18fb70ace3efc2be83d324ae28ba16ec2dd110d02f600380bd07f21bdc104820706360c7433e815d0d52220443a87ad107a221c35282dd8a1622ea05ec209040e0c6c0a5815d05de1aa444083f9111e1f8c25a8357004a081400d88a1112a220c290850b000e21dc05c8b25013e02f472682dd1cc9001e2a28553000d22061fc888f0fc60824103833506722234042888287f3223c3f18209040e22941fc83270666227c042888887f3082410384b5111e220411d889f063605741fc48818fc622941048205040e3e047d28fab05b2225c5b588c505ee220243cd2c310f121d637b92c3171221d25b5c209040a288a3eac7d523212d96291863710310bbe1048205040e0c7418d86dd05dd226625a8205040e08ec1978f808fc7080c10482cd11321f8a5b0c1c706e122fe0f9919e91334b7c448c20907f3080c1fc82ca896b224414288bf050621e444884b5088622b2446c88d114a0cbc44c4b5f803615141ca4b5786564b0a25ac0d30bbe12d2597c2591b791b0637a86a08d5305a459745d98bb209fa353c6a90d821a9a49fc6dd0daa0cec49f831e8f47055c342830904c21de43d14b53894a459a3dbc31f063616c43db4b518cda19bc377498d959e27642858ac692bf18fc2c5485b9f3a216c4af898c969b12242399068968f1214241846f20d92d06284850d160d2cfe0f481e712392cbe10482070d2e0c8a592c1e903ce21da58fd16503452c6e0f690eb10752c662b1838a946f1c1433947fb89b619da1bdc37b0ff522a637f8a368ff71fec4544b178dbe1afa589c7070e0a0a4a57fc35102a6302a571c23906352b861a081f1016a44923a3c64305d902f605e874725d10cf619e83c295a7410c23e9054959b1b7435f47118336109a1bec71100ed0dee1bd837d07d52b167458e9508fa3a82457c15d115d2afe18d831d038a1b4c1b847fb86f60df446a46cb866e1b2a26bc4d70ff60e1a546d05708e2411a539cf551f6a096473d46a38cfe1bdc3514a5da3d62e2a51fc09f180128ee0ea86ee947321247444a238c860ba2501c717070902160ae831a80bb021402e401380261f6420149fd83f600e404090d493ef10a48c846cd85460ba417386dd0d9926be06e84e68aff13945bc40618afe01824c6cf1308fe42124b5c2c5059206aa4afc4bf1e5106fe19781be929b136c68984bc927f07141b848c19ace358c6b048bd85460b3245cd08320de11f484748b78ba610d2459d26b0d1a0b0435f48af86421b4c96d48a78546115a0acc1590232069a449c61709a245fa445c1f3068e069a0c2c18505a913de37784f70ecd21fe35a86ad0ddd21ce20d877090e318c433b48698b4616943774861a496419242ec6d30c1d214637f8678909b1b9436b867888230334208462d8c4e18b42ac46898e0e1a22425cefd090a3be2424c4d51d2611f474e424d84a209342d8831e908f00ec1c448458c8212e2418c081014d04b61be83a9025a20c2420c0890ee120fe2b1855f207920c625c84630ab1202e01d87ed8abe15f45e047dd8fba1f9c78982c320b91f9e16482c51dd91f767bc8f5d058e3ab2208c4110ee11f5e2b389ae84a717cc12947b587b6309427347a58d2a0c8a3c8c57d24c91e3e02b8c3e8f17162486b82328edb44b42ca45b3812e16cc1284767a5ea11aa3a7c32922551c7e2858c668e33093406692468a77020429d4715891e2dda384c52923311c068cb82b4896712cc1de46cf95e22b5c22189368d9b073c18f46cb8dee054c2858c008d8b0ca4895815123dd1b0e20d84388d671a4487f469f80ae1a4e2af83db24f1023e126808f24651a2632186788cf740c476e466b921e30ca334ce951fb209647b940f981f24c0a333c78f1051199665681e08c4746dc052458d88aa109a2a6c90f244a0b321b2c36513f914962b38561203513ce2af8f7e89ab11c42448e96896b081c96544578c860baa20cc2a505cd0de68d081a28533314c10f421196fe0f141bc8c8719f22cfc654857d00ae0b64110876d0f16084414d829d01e617cc5e982c919fd084620c898d18d20f1467c857d06f2321c65482d9167e015c110876d0f160a641808ccb058a084467f4419878a33e42be8379190e32a416c8b3f00ae08843b7841903fa0d745c6925924f6115c14c871906ee)) (q (ReplayFast.packedGroup 6 0x31d416c8113057e323a089c00502722d8401880770e4e1ce4013809d0a4e03d4089816d024906be29483bf0782136c0d7447f800a2df41fa8027013a107c5a143f582e602ec9528529007e157c1fa8b550a3e11fc26d84dd077e13a21fac55f007e02ec2948b6107b60fd429584dd0ca2448441387290f8201dc42c813908fe32d2295c1df03b607340ea8cb71a660374911451f807e2ce45aa8b5917721cf44ce44f18d661562258d0df096108fe013809d084a08fa274c651236a0e2a1fac05b07c62d8405d852907ea231495d876c896300cc66f449d81ba2162237c67508dd11463e287e50f2d049e86787b90f0e03cc2f988fb0ac6433c09387bf05ea4982216c141132d0b6e0ef81db039a075422841af99e60f8c5a1415381ea00fc08b9111070d04a606f84cc824f433c01f8114804f049c01381290a5218bc26e402782a611bc0ed81df039a075465b82db02a610b401381290db207340d7446f8a52195a228ccb716b204e45f3442d804e2bca16dc0271331070e5ba8ad6835f0bdc3f58aa682a7049c3178128817f016c4d792bc804f02fc0d78127254a04a40ef81cd0a5616fc0e1815319de108c20b8ba31a3a10ac684802701d615c41f28b3282a704a409386bb254a070c66a80bf0a0a1b640e681d50922054c5f141c388f604a42df81270386108c0ef81cd0a5603ac54d8930838711ec23b8129024e1aec05f85050db207340ea8ccd17ae054e1b888b30985049e29485270a56049c22a84170046119c0a981c31a8611dc68141c388f226820a9c1290b7e049c295841d03be073456b8b7501d624da094c0bf02a604a457a41538a4e2d040a9850713e5054e2938b4113d9049e05f852702a6049c0e182db168216fc58142db8a4e27b20e1c5070a1227cc2df89ee835f070c2848768824f054c293852b035e142456f843f158e049c21582db08f211bc23b8d191a9a0f9468141279a5e049c247842319d106be0a980bf0a52149c0e1843f13d627b44ec845105b610ac6978d1d255206ba16dc2db090a123c0d792a91a6634241f28cee85b7350c64d8d18838714ac4ef41af89260fd20a9c0bf02a6278c0948af50b7e2bc4512852715d613a40e18aa703d206ba0e1c52b15ae110c1468936835f14ac56b852915ce147c1a88bb10f6610b40e181231331054e37086d90a0a02fc0948af50d7e0c942df86eb03be14a428f85270a562c5451283490686278c56b8aeb15ce2bc45538a8f02a6171c5d881e90dfa1a1436288370f661eac0d782390f52206452684f1093a0b6a094c0bf13c6149c6224127973a05dc01340bf824e1d6495288e9017e15c45f3846f17c502fe2938129017e2baa094c4b1069a2bd205fc7590962076c0e686e705760bac1a083470a0a075409381a5016a0c94294851f0a5624dc5538a8f15ae2b9c537899903d60d4437b92c302ae02fc0948c0691d3049c258875905764a94162852900b60fd495e80bb227a194457d88e914e92bee0ed86e705d6300c6108c0508f60b645374a75807a233a3acc805024e1b6429486e70cea195c6a68be70926016c6a58af2824f049c258852715d6066c954810f164e139428280270eb2105c5ce49a1891e33ba093d2a9021e12c419281db0a521b9c293834d068e0ae41758b850a0e2bec55889a114ea1bdc0f684c50246049a5c2cb8f156e26a453d82f119692c9e0138ba289632e1428281cd03aa069c954810f0352484c36c8b2719aa12c45cd8a25172a2bd2258c6d90a4e28b4583833509612e6e295850715ca2514220842319de123c4988d42964f2e140ea850524262e3c0e681a9034e149c5938aeb09ca107451286d919a22e561978335151e0cf45534b27971e043c293852b0a0e11e423b8b27084624c46814b8f8a52149c5808b0708a22bd25c2c505039a07540d381a9242614ac2df842315362e125c6c44315ad1d660e681d5034a1d640878026970b1b8436c810f004e24c462d875885b709fc10d82da96c3015c02c82da927f183c2ac44a18c761282483c93f120e0bac3698b60970317b46594b7b8b6e16f42ac4b778b7217044524b7588862bc25b7c6310c5215625abc03f070d1b2610a822084d709ac3649180969b0eec46a49c78476271c90249a38a2e057c4d14b25944a25842628a2894d7145c057840d084d28ee0348a6a8f43142c3d04a2f917606924d1c1f121752526068802a91cf322489a445b81ea116a471c6e50dae19ca2ccc0ad01d5165e2cc852d0b2d23160188bcc8c5b1604969437b86f618b23b2c37b0ec9090e1bd824288bb0dec22e47db86f61f6a1f4c37b07d10de61bd837891770dec8d048ad86f64552452c37b25cd228e1bd90e091430dec8ba489f86f644fa44ec37b218922661bd89a2912f0dec60d489586f64a0a24dc37b093522461bd920a911f0dec901488d86f6447a444c37b228d219e1bd8866910f0dec882488586f643ca441c37b214522061bd90a480570dec015455986f6156243cc5cd11c521de4738da890eb0f4c423486f89fe1632436c03b070d1f8e32084d924d11e2e0e98a3a8e2b13741f746a98dee2d5a352c48516991a8606488728baf01ac3c542dd8aae0b7210ec557043912ce2c284b28b971a2c7b745538ac61c52279c56709e510662b08aba825704ac20c44118bae104223ac37b04ca12d48a84011806e) (q (ReplayFast.packedGroup 6 0x5744ba430d831a0c341a74aa3806632ba209c8c5069d025604a83e9082529f61f08d9e94bf0f241e58da8896703a447c80050965264e2d08087085642bc1fb45b18b62093a4c3c2b7189d25d64ba8aa3065e29f24bac335064e2a22179ca5f132625d4179898694d3182c1664a5f94be0bc417b8a6898cf07ac4754c658b4e1dc25fecbe105d51d0609087412235242648d8929002624225f5cbfd17d5317602592ce97ff48841a74b9181262ffa5b8cb71025a2e4262dc6f31615315e608832298ab121c78a4b8191662e02607d20116822baa532c2f514c92f3632688948fbb3d9c3ee847d1ee10fd61ad823f07ea303a047cbcd011d314e37385c2862716c41894c4f8d2e313a626c6e70d31311632e8f3098870adc191816502c2225a61fc5c10b722f825e9c01d17a530e691f90d722cd0c4e189824e986f10243b84c359d36197474e4c2f93461a62615c1f1034930a623f8528984b33742324c2397c208fa610c6dd061e0baa60fcb6f0ce5306e32188a8983312fc92f4c1789221d9a60ac767092a4502608c5a5181f1a442ac4c0d8e1219242ac4c0ba5c61382602c3a90b15300e2838ab09783298c5e08ab486f70dec471469585660c8c34a855898030acc191869708c92ff688b8d5f027a35c25fcc7db23192fd6747865d1d192fbe082913097d7445c6b24be99cea196c73c4be7a3ce25f25f2cbe50922124c80e4be5a032125481d4be3891e3b82245c495092641ba243c48b091a121c83b4be18c96191c2ac4bdd8fb62f661f4850097af12ac8a94bd58b5215625e9c02302692f3e11f832309d2193a188c31101262fc25e6c31103c12f0e35786b7047d2f0617a898a974b04ec8b54a819bae400c1ec900893a327441968a80947b2e9451e90630cbe416a51ec65d0cc641724b8ca3d05e225c25dfc65d208d2ef61088b3b07b633625dccbbd177237ca5decbb9079641325dcc3c907c237aa5dbc70516de2ebe452867297573a6c9048e88975304644484ba5a01e403432d90089227244c197892084a719742ae825297470fac25683f091fb232417a88fc97430c8434a84f08117022c05c4b9d86ea0ddc82441539c5639b4739867b02a52e6e2b68b6696572cac7404b9597f240123f3c14102721f9a5c7c21b078a13a417186e70ab12e1615a82ce9703086c1e281e1110614a2278c007043213c25bec65d1fbd2d460e881c9034d2ab636e86d30ce527a64f48b51139527a619a833313b927364e68335066627a24e6caad067227325bac2a900552d864958335123511be452846e96b31ac42954b559eb610ac7ac4b5186722a8a5a1c55f17812ce602b857d251d2cae32e8e82964f11fc11940098abe10ac0048388962b49a433b856911492bee722865d1c8d2aee07f802a91f303a407381e091e707440eb810c8b5f1f6c2d748ef91e623bc17988f8932f265c47b4a9b98aa0b4253cc881097929d61f484fe9477007c23649e7813200aa4dac7db09f5268601b873b0e622ef24cec1030269083661c820c932f279c50e46e38dc614024c2c565157524c62d48d16906300e4418492d815a00aa483c43f16151cde21f89de8b5f16bc20944f989f21e2a220cae508822512228c7db0a01045e07a8177006e114439b8116881b0fa4206809891d338e47a881771d4d23160b288b382c200aa443c89101d521fe938890e90d3037c6fa486585460cec483486387ca2d4a430c50d0d4d2166446882188ea09fa402c26f0b651fae033806303c104a601a81288f2f1574853476d98de11a23b4c56322b91d9e3b387691e1a123c77a476988ee11e477e476794f23c523acc68d067e1afa39ec5d30ee210e46fb47398c82136433c4005800a28ea316c0050c591c060028b808ddf00145a846eb800a2182373c00510d113de00284f68dc300143b346d9800a21fa332c0050cc9023e002808e8d8b001438041b9800a06e2359c005136919d600292f28b0f00149254571800a4bd2295c00525d514a600290928a4f001497e451f800a34ea274c005232d0416002810489630014432447f800a161a237c005110d0fd600290ee85b7001485a423f800a1bba0f0c00503c1077e4528674839b10e48d641af800a28ec1dc4173800a081435586b10b72161c2ac416f8aba208205fc03101be469205dc0f102de045a04ec53507fd016e29c83fe804f26144964005804e016c00281af0a7a2d0a02dc3bf25020efc01386d90a521b9c0e68b58804f009c02d8804804f0014013809d01764a2429e841f19e502ee37386d908de016e02d810f047d016e02d8027013a02fc20f80ba817f14a41df84db251102ee002853d000a05cc5eb813905b5016e1ef800502e6050416d400580b6001459581730176009c04e841f181e1ed405f865d186d076e1ea853c83ab00cc46741cd8cf2131a0d7c027083e02720b9c005180a2ce40ef81db0a5207340ea8173196e06bc26e42db80b64af42589244835f19440198027013a016c05d88cf083e0f6c65541738db214a437384bf0cf2195a092c5631f41044e2f982d911f642cc5c94005800a14a40898b7d09ba195c5f382db1a9a2d64018805b0aba352c431899b1a1a120464d8d328227001437386d90ce5001602d800516fa0fd4013809d0226107c655411396fa00141fa81af02e611fc5b08031254a04e403b87212152) (ReplayFast.packedGroup 6 0x17ac7ae85bf046e0fac1f880af084a326408c84dd0756225a64ccc9903a6072c0d34c998ada0fac1f88c9919520b3a64cc4e9193227f27aec3eb077e0a442f185bf0b6e08dc7988135252d13c680c90391bc63cb47c94135842e022c2f4802311a60d6c27886cd1e520ea409a4c43878a0844660880b170d2466621834e9227244c19a89189eb70e6463784dc9937326c1f8491992420c9c48c4f59a3f62e8436e858a85cb0b943f64f31a01a375c8018f891e5b00d43f64f2983ee3ca2795c1e711ad3c8e01a80411b3133fe80c853d1ea1259e7a3853d200524be25f828f046e3c8c505867724d219044b38cff058a18bc764927d066a24ba67fccff153d3ca62c385e89e4712fc1f84f0da0360f8c6ec4ef99bce36042408dde9def15c42324ef5a0ba410423e90529dbb0b3493382d49d9347545604ec7a00622c47a3495d88862572590d2f916413ab65f990028497092c13f44f989f20782496c0b312593a6e5f082ec9d0f3a6c82d825b1fb92c8663783b5164216141764e738abe39ca5e8ccd317a21dba739c0dd108539962ef8e649c3f39cc70f83d31bf539ce1f083d520e13996069827e9cbf010c07d8119015e00aa2ecc2490bb1397611f862d0c9d1ffe00a87fe8edb2f8417442e5806a00fc6c042798eda26b207dd0fd11fe03f407d88f92379023e1b6836b062645e48ed8279047e0b940474e559c72096c7904e4d82060ad2721ccdf046118961c880b3009d130626089988c3f121496345318c4a14c430f4e418dea1e8208ac1150f8600349394be997d239ea3dac57d0f6937be13992349b4b126c05e4d718a1624f2063c0c71bed358e38383c29abb07d438383709ab7126c21a48b3863a0c7c12388b28653278c5538329151d120e24183869a13153c6844d5782ee26826a8c88d04fd176623a85d89a9b1a746a5cb0b128a110c5724d49960213144d44d479366054450445fb9ee217ec79f4d439a863db26a2c4731d0d350e7b384731ec934fe2448473207d1e2e3c581a29a7b1bd457a4d3b8d621aac6114d398bda16f46544a15874a101c2ac418f8332063c0f049d187d2140a34ac1610d2927364e68a248cd7065c0c681e0820f19ac26e41038206041a43ec87d13a2285269bc617208d34d660288849a6727f460ac5d10b152f0637486db0cf11d9e60a876709262f0268cc5690dce1aac2e14cf79a322bc2117c22f12bd13e627c8cf69a631bfc3394a298e0628a2697d29b134934b624d850e9497110c5254d2986ba190c3734d258dfe2eba691c6ff0d7d308e1ae8c2293cf22ec4f34d219d3205d47874d1f82761b6268ed13110b5049e24a81269a37190c4254d19934a131457e4d158dca1b7c307849a9a1f11dc842473793b21cdc4f740b18dfe02c2684c5430b85316e2218a8a98ab126c21d4c178dba1b7c2c5481383ca04442868812974b4174776849320b12a8e61f888f82762f0a004c3c9001104a61ea812882e717040b9405d86ea0172290c1e90a411bce379888e86f3001c1bc448d879e2a8a245c48d09152dee1488ba4817700dc05d4b5789222d5a2ccc0c30b312266326889895ff1a446844a3f8df2316a3acc7030eb127f61b18b7a8633182c18c447f843611fa291c52323950a660fe8298899b00d4266489386ee27f2290c52115fd223e17a88928ea30d543a8486f866628fa425d15b111d16be20d85af10dd121e444858a8907120c60b438798aa121c4254115807e04541c34c55a0de41cc2498ef6982f122462a4bfd97fa08141734bc188f6305c83648a1a2b622821ccc399178134364d482f114f5342e1788a6e820f041c0f04d0985560c72683c00711213416301831e9a070aa418d4d0195ea2a3c1958aa699ff262c2648aae838307046f84cfb8ae226d267cc881097109560498254825b00a40964c15a28230548a687668383417c7af81c1209533de08286e0981b303411f495792ae256267accf1142502c645281df0d5608fa055c0ab016200aa3c5c15f0f15259e50e896712c133ce1518c6294531a2c11f4967899228a24abc9670656255a678cd3f146933be08c811b005531361e48e0c8f17074c3c5815d189933b60f880b501d533ae6f783e120b533a644f82ec99cf3d3c81a8e75004f00e401344139176104a456c8ad0c7e22a22e7c5cf0ba22dbc471447f878a11fa516c507145933962ae8b3899c337a480181391dcd337e1d483ab17b9336e1f484fc8dc7074c3714cd79c86096c7964cd584ba095c72f411788f6045a441d0091e9e097473a4317862e4622436c1cf0132220a311c03b0c4621b2668c8bb0cc93336234885a86330c6408382b4999740146eb8f47255a4032663ce6b1e8e09647d54cbf9f7a39fc12c8f5e99731a5c6d24cb79f7632dc72e82571c8132de12d825d1e552d568048e7504b63ec2225cb55089532d62b48ca8985702d48b28c2a99673dec12c8fe0995f0b6c08e4c19897e0fbc60c4c2f985e0d3a44fc89f13e932b685b91e3195700741de4ca98a5618d264dcba309b932661d484dc992b0f448694c918c92162a647c559180b19246024c8d9fb64ae474c4165813222ec0b2834e990f3eb473682591e91280e2798a02990309647e24c7d8a3a163263dcec91fca124c7f04c7798ee0f841ea901a98ef37641e98de498d70d3c1518322954715845514c6993d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15747b544f98952129c27c4cd1a08631647af4cab929210ea64dc3e9100130de0158949186d2f4e5e983d307aa3892291c1510a4532661458405046132262688baa885f10bc2f04c7d823622045d14c699146068a3a9ca7b0ea62c021bcc1f306f1310e49b89450a0e24f2618caf3180727c42868b0c97ef046c6684a8d94e23032484cd3f1519234648488d084ab06a4892825497e7347c35a898e951316a41038589247e304461142d388d22a241694be5a2ce432491f4ad5894a11a20d1c1d10392068a49acad5126a110c57643d187a2387a5f1cf6117e641125e9ce0107c241e25dec44315492eae46b8995088626925b0cb61047d2526066894880c7018c21d4b178dae2c5a566c6d70b150f7e36a8acc875f0ebc64843dd9ee211f47bc43d187be0f441ee8dfe974706540c581e096eb1ab436c862d0bc12d8623f85e0968f062c08d81e1168302644404ad3910a1afa55cc4f30aca158483c4aab9aa613f254ecf631162411a538c6df1a69274e53889d315392a262b891368c13422c54444718c1211c254ed2f11ed92a26835847920f129c67be92ed1ed129a6848907508fa421a4bacad320c122e67af88b120851a969378df908f23802304cb470c12123c4ba4609968e343c839431da4e2243c18e447191721a9483b847121110c7618e831b0c1232220afc15f09f9281e6018ab6940b4a5c9388b4113db27cc28389ec90b30aa442c49e98dba1b9460649d3891e11dc7ba49bd93de23ac22189de931f1b7437286e9181925d623c906690ff21fc4d64107820e435a4afc32d06722a224abce5722963c2c23e8efa925f278c04f893690031f6c28147f5a52600023d1c7a319e91fc632f87b58cc63a8a3d1c7a3156e0ce44e747a3866a0ccc4f9478b88162ae42ac4783935a1a5c4874673807e00d46c1463d869e0ae462745cf80322fda278c56d046d0f6617a8a5687af12ac72e432b84761e8a193cbab064e35d41eb8d68864f0f641f18e8c83a7104465541cb9c8e22c474740a994e20bc4555406f894e13da022c06f0e0a01145118643137a19ca022c06f0ca201141088327245218a437488a906b6072c0e9835906c6173c11b82c5059202a43829297034e10943c540a984220f1466c8bbd01510c9e1e28b370f6a3302022c04500de1c1404282c5046d01160378705008a0216339863d0c7e27f2022c06f0e0a0a441b185cf115a0a3c31480450b6e27f458a895f0c5a19f404284db075e054c1d689e1229e299c1788990810b01bc1b185cf12be0e5c45687e3074a054c037829106c622b449784f1050a08dc15f832b064e48745098a431316298c5528aaf06720cbc09085cd0c76128c4e78a7f0fea02143c1916c89e3184411b820b059213c4183860b8dee2002278ca13154e262c48e8a63155e3384090863b09461fc43bb883d04c61a9c06f84911b050eb64cb833513c10cae19a8975131d054e6868ab6826b25d44b0404598ee0a3c037829106c622b42f18135008a255c0a98b6111e9011663b806f0c620a441b185cf125e178c30586ef09b616945db895f075e265c1428045046d04d614781350bc6054c037829106c622b44a285e302a6255c1488327923a0cd447b413580de0fc414883630c62173c37785a5176e22b414789bd0bc6255c1f583ad18ee397c21282cb09e20a148f6832b026a28d455b8327153104d604281348657274c28389e9066a0cac6788085141127a65098ab1065e49c453f49d3954e273419a832b010a281a4dec2bf046d263e4b08335135125d650982f11401255e80690031bae0f6c798494b93620cc4502486d826221b2489ca691db921b6068929e90172f9476b8be31dc91bae92d8a9e80df08dc03786eb051e15b449783630b6e21b46378be109be0ba470f82bf101521b617984e11c3d0fe604f83f9137a252c17a89d290170af466687b79586263c17b8a9c8dd701bc49785e309c2182a022c5bf23da01142b683630bc63cc44ba89e918d247ec6088f590f6e02bc1d98b748c1731dc6f08f91202e3cb481a415398ee054a191c2e905ce2f840eb85a710d90b960eb886c80df0a3c0378f5b07e1093e1d38411112d02a67398b3a80df0b9411b806f05860b1415b82170ada0a3c1f885ed0bd602a426e415397a6093c63e40a98b6e16fc2f183bf18860fac1f8829106c62e8c1d584a5123e104c33d834f021a05b4015815300fa02a449b824f81be37644058dac8153406c5e9862280df0fc426e83f107d60b94142828f046e15b42f183bf1886093c2db85bf1e62085c2f685eb05220d8c1d583a9181a247c69c89fd0c160b3c375816d023200ac03e891312ae23dc054806f1bb200ec6b240a998620c8c05480df0e6637643e1883f071130c66f2901b1cf220fc09449138522178c4898bd3186231f66b28e6d006a0c8a618c0df04b636ea191c3231c952f4e6f280df1cf11bae2df88ff0dd5093e2db85ed0bd60d8c12784dd123f0ea46088c0c864715f419146eb8b6e0fac1b183a30752303463e868f13f90c8e73c8b431cd90b96148828f1932247c2f685eb077e178c142823723da0b0c2df8323069e0b94375823685cb0f1410882e519811bae0578291008a30c416182b707d6001464d88970dd604341d2857113f90c8e0228c31056e0d6c1a083231e5217a436e8ba305d22f4a64cc28f0bda) (ReplayFast.packedGroup 6 0x15c04f927889030bd4595809f121510be52d8c5b12090836037820d07224842106c06f01220b541ac80fb04190cc64d98a3506622822106c06f01220a0424083bf085e12b421385b308aa30c4106853d0962321a256c2d5012201bc1df841b09ba23fc7b591e31a9626f48f48339041a259c29e8bbe89030b5416680ff06b216e42e0870309021ab426e87ff11322c9a240d133038e1c0c1ac8759162e0f7c240442f81220b541668295050201bc9608d09136612b421385a7046e28cc1df8e1f07d60b8c56a842f1932352c512850d0c2e274c4589076895b26cc087841b09ba147447f8f6b23c628c45d58d4b24e228940f2910318b623c2240c89d0d89115666a8cd7197d065646b8c5b130105e60e781d71681041e5f082e4812301bc0fb8091020e05e42f484dd095a3d6c2c34179812201bc2e790fd05a9041e048842307d5024603783bf06c613740ca856d042e024420f83e5082e05e45cf810683972c5c8b5410789ba0b3c4879143135a041c63741798f9630cc24c8363046a0a4c1328179057a072c1cc845505171b3c4de850d1a9505e61cc8455137a02567b2817b02f238aa048c4dd251a12040ca856d084e169c2e183df162e085c26e806f03ee0d8c14583eb07560ea42568095110a16bc35f80910db60782240c06f032a106c10b856d09ba0d8c11a829307d631bc03d83ab0752129425583991936147430382bd0cf61b3a1bcce331d42120474a41c3855621620cac06f24220e4416a88ff021e13741498f3100f60de41df823721a209d40e18399032a259a379c87f0b524362303c5b90b821ab449f437989ba0a4c03d841f077e0b54798810f0732259c367819585263cc425f823707d6086c13784a51c7e0652083c64d020e04bc1bc41c38c0e0e644b38cff1bee05ec4d981c313e1181e1668223054647dc7328b1723d24a5c4b387d71d5a2f8c32e8a9c86f308ac5ee41cb8b72170458b83df0b16221449f41c384ba0832037c4dd00de07cc0e581c3084a108c05781591ede225a0e1c1cb0ada01bc0f983630696085c2e182350b4e070c84e909f084e3dec1f2806c8387072c2b6806f0696170c2d384dd042e08d47b58c6f25b61bc40d88b9b25b20a04282841f07d60eac1bc810f0c0e47a46a586f30e82185c57881c312022454434c5c9037d1d0673d900f04b63ed2379c6870c2e1bcc3a085c9037e316c46b82f512091d063a0890d05ea235a3a0c869065e2a52379ca51149623f2343c99905ea29ba303ca331a9628045128bab0de607ac47b45839b2a366a0e5c06f09ba0d8c1a58d0905aa0a0408d81cb015e47b44578bcd1db9072e037834b1a124b0426e8363039615ac20f83e50f16464c0838edc89632efc12e8bf48397137403782d502360a041a5816d077e0d8c70f83eb10ca2f341d1918900fa072c8f48d4b041a14f464385831a6e1f5a106cafb1caa259a0e5c4f31466352c51286170396069c6d581291ed906560ca83071425069e01c820c832b28048f48741175501be0ca84dd00de0d8c96b80af1102108c14984b105aa0b3c2b683eb034e0eac1d481c900563da415685b90ab112c61af8363114612c2037c4dd032a06ac03782bd21ae15b408c909d25ae12641df8363052608d45a3826500f629c42dc8b1707be0d1460288210ab2448c30784a50732181c7258f8d1b5a26247c74607984e408c7378ddb19a6015c06f8a2a88ab40846138f9280df0b340ca81ab0232427496b84dd06c60a4c798807b08aa105c03782931e621a1c34d81ab021e12fc1df836307d608dc1d584a5043609bc7bd886703c617bc303839912ce29cc6438e3f1405181e1b28607146228043a0895d118d11564f3823680df1c2c26e829300f60d7c0ca81ab02324b5c1df8363082e31f46a6845504e601ba6a6d1e91a9635341cc89670d3a29ca6a6ce9319fd31f61b2896719fe353478541958a363424212841b09ba065463e83630526228c5a34c7d83462d1e7b48292832b0d8c16a82cd24da0a4c0ca81191e62228c15a8b47048e31f27bdc8bb03513dce1d283ea9ee329c426e4455a246025c2d9920d08aa00ac1d391e693cf09bc11289e6834f06ac05b81a711763dbe1d583ea951b0d642dc8b170e062a327b5d13b0746072421a86d706e13da62b68235173645ac13f4f659daa402c0bb8e6a9ebf426c80e4f5da1ae1372749ccd515f5311621c829285cb0b9417547d795f61f5c2c18bbf977e411257dcafb188a096c7498f62988b31147974af78912489a56cc5a918c6462236cc6b50d5a0f5c36c493995ee24e42218ad89eb70d7c1494f5984460a4a6fbce6d0fae38e213ec27d1bed335666a8cbe9e63088c6374f2d8cba1e5a794c2e511393c2e7aa88b12039263e36a898e9d5b3ab47a34e938cba3d82739c56b07e137f660883208d4b1a946fe4e5f97c2227272bd03b2066196c81c4b27964e08da723c22b05d938c611582369c3f0fac91f82369bf338c474e84811d25354e57f82a919e134fe23c848520a534e687c915304fd2e9667c92b1097120264049058940b33ec50288099dda2e944048e7c9a6b412c8278fbd13263e62687c3a50bb610d2502ca05139933ee55c86ce8dc715243718cfa90d321a47414d0d8ee210dc2ed83ba99eb18340858cf19292338624d877095733c3c8478481210513ce55c84f31eda)) (q (ReplayFast.packedGroup 6 0xf746a14a3d999a0b42424c8491a8928ae57b8d42945318b41dd4a0580ae375a501c06b046d28061e08971059927b68058fed1f324184129905e93d30ccc39b49498c5e17044a449e7883a46cc3b849c3a00e403c23e9002934f0814035802a931328d428689b2930343a4604849a92e315bc2244967800e37f24afcdaf1bea375c1298dc892bb393c1298e6692970aec62b4949800e2214691493f931e12f248acad916cd0cbe48a895f13ba0cbc4e1491592962882060ca9f157a29244ec8ac701822b3a486d16704fe399492e47178ac61c5a481c6dd0da63462290c66323f910fe8b38236818303042904307887e29b20f5c307120607ac48e410d83ae04344a4490583ca3caa481c307131503960dd80e48ba3174460249018c2e28d21c2c55f070923f61d18d5a91e724745de8ab283c7078c0d28d8c91e32c3458084cb135122ce19a9184913b173c87e43d78b4a0f5c37348099a96185c36747cb8dce2d8203cc17900f11dae23f823285cb190c172474198b62a5237cc6d515991bc64d6822b21b11b1611f858b0fb51a5664d851c86af303c1ab46098c1229a2343c27f11e6208230fcef11d523b0c6c18e2d0ac2116230ac04b2421177603f80811fa112c65b584b0890712fc24145ad800e31a2117c5dd045d00a60148694821311a408443a18aca0e821d7c0d12355056e057815a8497176c1d740cb8196092a13ec5ad04f915361048aba8a47081c5ea4165803a059228cc35b179d12ce2a18b708963190c60f44ad84122e3a121c569048512061a18cf2885b1ba4259435f82d232e2084c10918010d5e4f689e286570aac45941958d8a3a0a037c7cb0a32105c1c88423032a15b42568363046a0d7c1408841090204745cf80fd09fa01bc32b90bf151a3dac1ab406f895a12040ca87cb0722047407e8417173e13f41af85190ada0a0442082bd157e08d48ec81cb06c601bc3819133151a0caa037c4ad090206543e58391023a03f420b8b9f09fa0d7c28c856d0502210415e8abf046a4764037835907de072c2118d09036210b436785231ed61bc472e442d8df210b4819854d206d10b61988e87096219742168e9c8a47278c5128615147a1a1c5f4817b1cad1206256835f0a3215b4140884100de1f2c1f78235082e0e44211819506c60b3c2408657217e2a3466f8f6b121e0d5e1ab87410c3e1b3a240c5190f9612b41af856d050221040378359046a072c20b8391084606541b184810b721c0c89983df0eb228a4546860706571afc0f181c90cfa1dc432989bd065647a2240c841039606c424088090a46194a240c2cf06c6471c6a98cf51012120455c8df91862310c198842d01be3be2240c99913c62fac0ba817b1e1d0d7e3e58417052610e41af8519046a0e442118195095a01bc0fb8481057a04745cf91d905b609c444e865307321b3c3a090330a9b11e481644818f96105c1498439113a14643e582cf032a105c1498439046a15b425681cb0722108c03784810b721dac36d890f0a9a20223b5c2cf06c62084303810b073240b481990271cea045c76f44818a321f2c1678195082e0a4c21c806f046a15b425681cb0722108c5cd8821021628121abd0bf06ae30c44d381411ae637c412d8dc4885b3a1c12d8b7c86af198c32f9091085a38920cac5190ada12b40378363042e1dac96d81f306961b540ac92c11a122e6c2e183570902169c205846b0f96108c678909f0972195c32986cf23d2352c37c8617065e065481b476b80de1dac457c42307e11dae28c829304ca08d42b684ad039601bc0b6909d213e06ac5a3827f057a16e41a2912317e22ff403e8771113a0e6473a90351bc21dac7c845198f960e4428c92108a9b26f467d86cf02f637e228cc7cb095a108c1b1854d0a3122768f48c890d9d1dae06f802f19a61dac05246f9a0b234fc82e454d8696342437c45198f9615ac256806f0396105c211909d0ee206ac08c909f07220d8c14989e7104216a45b38e5f07be14642a684b90cae219632983991105216691f83ee908346243ac8b668faf024461b47cb80de0fc2298c82b0a611be696d81f323261b541ab8edc8db7450c34591cd17e11b167e082591ec5181e5f08f288a4726f419c8d4a832b065417a842e896327c419c8b0c895b01bc20f83f0890330448fd4357a5ae225409780af1ef508364b88a4481230e9c655406f841a15b4048806f0962120430384ac8657000c5d5832b0df20d5c48189331216245c2e480c118790d5e2218a4b243a316c56e8a6d06ae1724291432b9282027c19544ad8ada2e6c9608d091a96170c2d38653137a0ce41df8235095a0f9469a850d0d9d181e1b187030d7e08d47b8432b94a22a54581832d065512b611a821707d6109c46985cf01160ef45d08c6f21fa2e12240c4b1041a15b4048835906c6107c30384b1041a194c8f4806f137a109420f8091077e2e6c6a58a3f067214141408235095a2cac04f8903128212042e48865037e245a329ca310ca623da303c5b90e0613744f4870306b20a045ba83ea896301bc1068607096118564a18b0d0f422c12303c56d084a10742f481cb108112c6106856d01220d8c25881cb0b5e105c2d385c30e061afc7b988848b5f109c1f284348963024420d8f6b09b9120619c84ad1656120404f88d6895b0ce43a08dd71f12400c73586150c2e) (ReplayFast.packedGroup 6 0x3f4c06b856113fd014e86f8000801f49143ad870f0ec61ca42b080330eba1c4c92687610f3a1e1c1f08003010a20e400785750a6e15dc2bc805300ea01dc06b80df01c6036c149823717663a441b08e7b247e04dc16b82f9053a0a7c33082ff01ee462485683051cc5014e0068051053e0a8416b82ff046646247c282591ca1003e1f080ef107249143ad870f0ec61ca42b080330eba1c4c92687c10f0e000c04281d50b26028c2f385e501e212d47888001001e00340298055022a0d4c17f9189048a0a7c2f785f50bf2206c36887f30f4e132c09f8259108e3f347c2916f06123f242c485d7149e052c20f856b08ba454a09fc77b06a609841818a73027e1d52122c35304020a5c88d8639102a1e6434186d0822b0a6c1508355223618e42fc91d281df0c9412e82571cc646248f18ad9012629a429e8ac8814720e405183e10ac200cc042924503aa1d6c3b1875d0e1e1ca43e08713249a164c2f280f1000203bc11d8e631f9a3e1442385d71f923ed48b3814107ca3f7a078d2450eb61c3c3b187290ac200cc3ae8713249a0f8406f82370f6a3a4429e85d71d1e0f948b340efa48a1d8c394875b0f0e15847888001001a014c14d826d0f2a446a051c3e110721584042823923120bfc92281d50eb61d8c3ae87870e521c4c2c985e504d21e043bf87930eee098406f92ff0002003488d829a811f21041494085810a08dc800808f04de3ea413280851e8a15846ea8feb05020a0c11180a31cd203bc12c839b0eb61d743b98713048a14d41f085950ca20a62051cdd501463b4c04280f10599028e0428f4508321d8c3e084e70145023e6ea81151cd240040428f45248a1d8c39487c11fd60b34191808f01ae4ab47fb85d722ce0d141df8ffd02820002047c08f05250d160428f45200215842eb9167077e0f945664323a00202147a292450eba1c4c3b187c1022a39a42b085e326023ff406f92ad1fee0f8442385d722ce0f947fa408fa00202147a292450ec61cc408a8e69193e0cec191808f1f5202147a2803922ed0c8e0428f4504b246247d44115810a045416641e98c8634c208ac08505a203c60cd8c9f01f503be040807f1ff220147d44085846a02147348feb1f0e375480089af0147108c7fa4097892200c408a8b56810b3fac0428fa9012e096c7f888071baa04e406f900107c20004392872b0e5e1f0c05f8fff083e139c7fa40979fd60c8c05182351baa40047c389af1fea03bc403809705260994669876f0e52037c0394097868e26cc20f809681df3fac2b683231baa400411a8f87135e3fd40518217010a3fc4167841f1ffe072c0bd89b302322084149834b010a2afc1678ff1200237540518217064615b410185c322d6169c06f83e10ca6155447a83af023230da051c217064602147d4809b1fd6080c6508c9d046a0a341418dd520023e1c05182cf01de26cc0f88119110d03be7f8817b1ffe107c4d78ff48147015c01780d700fe07fc1928807027201cc43d896312b2254c390872504ce1c3439780ef01e2028c0f48c0722550c8e1a28085013615b41018217046a0c8a1a2c28f14560a447f588ef01be375214cc0df11dd025e0bb8ffe810b16a40428ff1172215b404b91e317e20a149358b66812f375411a8f8700ae40042be80851fe2201c2d48b91005e15b41018c9f00fa008c04b8ff906ee116c132828504e62f4414c8b671fea03d420f86b70d5e43b41a2445b812e3fe40118235010a3fc440385a9172215b41018c9f23120c4c93585c3008a17b42f5841f1ffe140408b834588b63fea042cdd50b5215b47f58203064a08d4800876d068a01f4568891505220a3c2f6808501be236a568c2351f0e3754017826519a62f443b78ff5083e1cc47ff817b15d10d1611a8f87200237542d491490ada478c5f88def04ca0a0c1428bd116ce3fd420f8417068a3ffc3b8817b13792b364238ff48f9f312c3e74ac984ae09747e491ed1d1d0e0625f83810cad2aee5059298844b08941494a798526299e13a823694bb080c14982351aa11c8e39181e0947300e461d839a942f159450b90e694571c1404244d589aa28e24edcc5920dd26de8988470928f263467f47b597d21ed474e492983562aec4d94921988e449c9424911880a109c8e38d0f071e1f6a460ca5d17111ec62b2856720390c1e14882e1052234bc17887b1060e299a424c64114f113ae11a804488db24a404f89da88b715c4606846c8807167c275845b2156100a031d23f00c608ca086c1d10219004e4888921128e004c46e44d589aa2124747458f8b1e26da2c1c8c10b060974597485d8daa217243ec0b501f5093647f824c835307c40d48119023628aa2c7c58f10f92aee55d91ff1a412aee7768e7d02ee41621e6c00716ee0f3254ec4f3153a2aec29e8f1d00ae366a55dd14f153a2f7c29e8d9a953b2a747ab4aa1816a2a3254fd2c116ce259a4c4c989144929461d58a50953b3e5c8728de8951b07c458f4a718d6e1abc2dc8c0c94db0d3c534d2c10ad615145b38c568b5716042d54a5b94b60f846264a5ba0fe0f2c7124a1f93b62a8456486cb15a127fe1f090e492b7287c4ff8a0f0026256a228c5cb25821142528c8810189292e26e928d09c11c8e2548bee86eb0dd402c8722947728ec1de4605895e1614302864e948b2fec2ca4a2b833e341c5d143dd9456))) (q (q (ReplayFast.packedGroup 6 0x27d421383e509ba24fc1a1890f15b1025604a8f651cee05d477044cd931e229426f4255840e48f412a84dd16ee347a12ad23d1a3e1ad42d482070dca192426641b5850607c42d491ed0baa09542d49149036917561a091888b47005c9684579a47a2d64301827315b115de2bb856916ce48f45ac817308a60a0c11b82bf122915de2b48b7a8aab15ac20b8da48a771bd443445319c8a3cbc12d8f24899b17044428c0c8997168c2f044a9991628c2236cacf120e2b9222dc5db086a162411b441596a210940d143f78ad2170a1e7c6cf1a96141c6218adf08862c0a16bc14915710a761ed855f05ad003e0078efd053a364c11a8f171d7e26bc772439b84de24c217ec9f725f10a76758800f1dfa132c29e400f9b26003c20b8f04801f3c5c17e8eb1001e2e9c3b18731084612a471a400f9e2e0bf4758846d084638d414e825904ba3b2c77985a904de345c00742fd9e2e108c71a8ee5005e0a7420b82351e0a3afc040805707360f3c78983e30cc605043c787210e4e1c94854879d0e5e31d466982fd05b209941b0880705263bcc06b833301490f3e5a48f01079e0276040802f01be0274620439b884638d411a8ebf1e2e3b941cd8f01082a107c1f283e11e2a38d401783f7100e3bcc0d5817b1361105678b8f130cee198c0a0896487ef0b6463a876f0e522d243c78f12873708d475f84171e0a0f3c1cd8ef3100e0b6463a876f0f9a0fda1cdc3cf082e3c1411a8ebf23ea00bc396853b083e3c5216bcbdf0016133214ec2d71c6a0a741428f171b260f842f685eb046a3ac42b0839b1e02162491f92450ec61f046c982d1095a15ac4218efc87373c5c6c983e105ae38d42f19291103e1c3c63c842b08290b5e78b8d93005e0a442f183e101be0e6c75f80570afa01d4390872b215220a41108597051e0b5c32888db1dc90e6e22d8f171b26178c23680df091a3c042c4839a89970f4c78b439b9e2e0e6c1f08d9287370e6c04d820b04b209747658ef304de3c5c4988d930bae32b4007439b8ac20e6c3b187310f82211c77e84171e0a12a641880df1b2512762b087cf07ed121e16c808488db3afc105883888bb0f8429e445b846a3ac220ac41d1e090fb61e886d911a90e7e06f8c48868b037c67243238c8a2fe218fc1d103920692181d219145d0a662368a1e84ff435c2568c6e848b15a40358589077612ac1dc9241040a19bc37385590bfe180c38485df0bad02763e2870f00b210ac04e839e8433459c73292c512190676440893e832316f424389fc830f454c1744005800a2272046c3ed166500160c3819d057a0b0c16483630ada00144518285046a072c13f92e124d62e6a002c043083a15b4211800502320b0c1648363046a19dc022821900de0d2c6848cf11665001608c8191030e0d8c0d08043015e00ac0468423000902360d081870322010c1b18119015e00ac3f5808d0433108c1224005800a4b7c20a408d830e0af416182c9008602341b181910342228c0f0888104320c7c08c802b0fd60a6447192e104fd0b6e4798d4b066a194a150c2a11ebe40ea150c2a1205e11f480c42a1a13611e480a429986c606840c381910086023445181e11102137210ccaad09b902361b188a3011a086436f8298843302341b188a304320a6611a827e8433023400e81910342061c1b188a303c20af416486e50dae09dc2ea92db05d22fdc10c84a90c1e29720d0c2db0342108c1088299078a0a841a28cc485430a8416d842304220a641ae835908fa48a45dd839919610a8616d8323084608442b1819d05420a641ad8359245248bc06b830316c62cec5068b368647108c1088299078a33146ac849d16d10b6e04d8423041e08441508299078a48bc06b82db16ba35546498cbd1a9e0f5412942db878a0b6c191834596d226bc6ac4323878a158c2478303166a2d8c1e9825286072ed41e242db878a331459b8cc1091e1a7a150c3c504360a76211804485330b245bf4297945a28d213ec43504fa10da134c26f046d09160228292829708dc1e0804481ef1c0c07b413fa01a375c3498a051f1104de5df9002822b331c75640f783ea0dc2058c84d016103c67a48a531f59032e2ac888d019503be42d8ac281c717c44bd40a384ba00e421580810a761cb439887c50ec60ffc297909880c7479c0314077a19e015629887be80a7370403b80531e4e028c15e8055077e28047e183db1fa501560298f2700aa3e0c0518faf057a3e9c1648fd504a63f4a051c0a31f5d02ae24a876881473b1402a8f8300ae014c79380d700e61c84854878701463f5415f8fa705b203cc36440a39d8a01547c180d700e61cac41480551f063f4c1f08f2c80ef01547c180531e4e035c16282b705863ebc7ea8fa71d8a0b64039878d11f5015602982351e4d014e7e98faf00aa3b1406b8dc107c2014a02acfaf00ee3f0c02a8f8301ae3f4c0518dc101563f3c15c92ad1f960f941418c38815700cc2b080d707c605049078000814737047d78fd300ee3f0c02580551f06082c06b9245255a1d8c7e587290b1201ac1f0800102823f3c1f283b912e245f490840779fa601dc6e08e590ace028c4238adb0f85028e1e98fd280ef3f4c07480e71b820f5406b80771d8a3ebc029c4190272014a03bcdc100aa3e0c06b8c7105b601dc9568fca80ef010c102806b134e02ac47f40559b82) (ReplayFast.packedGroup 6 0x2aa436589e483cf12440f3427384e6245213ec62b0c661562136ca1519c1099e91f90c922a508f64a5834e84230efc5a6420fa3ce16cc13e41e7891e003a0c1cd83030638b42118ee71de20f6c0f3853d1d51079e11a8ed5135e3ad20c1c1831d523bc411a8eb500ae3b5401783e101be01d4390872b215220a463a8f2d05b2003c15f8ecc8307082c04d861f018e179c0f3800f1de20f840c1856b082e3bac04e8ee9041e2d9c20f8b171dde1dc459986cf07ca1214776420f8bce3bc41f0802f0136178c2f685eb0f7a09b48a9826f0b1209fc91f41e781be3bc41f081830ad61584105802f0136187c0f38ee9013a105c77541e781563bc40d08eb51672178c4818b670af21ac43168522834316a400390d10b1221540498559182234120c1cef108ba3b9a089c443232103960f381830e921d2c39f873501ca0512054c0a914c22662054c0a9133502ae0558b7e81c71d8441580e28157044c1e080aa8227044c21180aa822743d4917811306c60d741ac8b8703420e62089d0f5245e044c01790f506c60f1402b8003077e07f410d835d06b2178c06f80750e421cac91e90a9105208dc0d081eb11b633046308345167231d4669859700fe099c66285330e1a0b243a88bc8834302ac1e2821b0dd249a491483e50c520642089c0ab02260f941ae835917820e6459b4113a47a2d1459883bf078a264c5a58417015702ac5b1811316fd04962af91e4822702ac11e8211166e0b0c59183c5058a0adc5b48b35092a044a055cb7f09d602ac917809b21e902ae11e8b7f09d648bc108820f01562eb464b8cc103420b145f68d5902720492055c0d7078a015c01a83db0c8e01d4390872b21521f0c63a83c5058a0b0c0558487198902ae055865d179108f65bf8211078a0d6c1ae8359247a13ac91780d70bf208f45b18b3b166e2cc42af857d04b6083c58e8b3503420b641808b2314ae25cc07983d305ee0a6c3338594847b0844275922f01ae17e491e8373078a07f401a80570c1e33046308ca507b62f2c12d823d00ea083c5c387211906068493b870c8c1f084491e84eb245e035c307835d06b20e62307c3c50ca248a416482bf0c8e183c660464780ae00d42af857d07b62912307c3c506b60d7466c864718fd17e691e83c506b60d741ac85f90c1e336463f8cc106ca48a416482bf0c8f2fb464b813905b22ca2307c3c500ae157c1ed8bde8bf30f141ad835d06b22cec59b8b3106ca48a415f8b3505b20c044fd45f58abe21d2251c569162a2224377447b89b20fba1f1c05707c6196c97f912d0f2d04961ea812487170e2c3dd87130f7e20ac310853722410b5e1ed87ec806f00dc018803f1ad1052616b8149092611ec842448b870e122c2418491211d01b6036889686eb1c5c58c426d9c5a3bc41a28eb4837720d45f341b787aa210a0a7ccc90f01051e12d89b2814325fc4e285f505222a540a38d5d14fe2ec43d5877d029e02840dd8a5905e240240db8a990c5e1bfc2fc860f150d06de5d887ad107a06da0ddc97f05222a546ae8a7f17621eac3be814f01421eb441e864310a22a640dbc677151e1844430414f837604840918a59152231bc798821b148205362e4826c8143357453f80a1077e0a4454a897f09b612fc5d887ab0efa1ecc3a687af0e7e0794547811110760bc452c8c6f1e62086c1158a410b9209b40db817f05de14144a48a98814312fc1488a9517621ecc3a687af0fe61cfc4bf81e51136035c54385f909b22a645478a91022214341778123105e46140c1814f029a1b1c05083750945051e146897f138a07941488a9514fe0d3c5d8862f0dfe1ebc39f85f9150e306c52c812105e2051c307c4bf0992209454845f98c5e0a4454a897f0cee12fc26c8a8f152204440918b1b05e2306c52c4147828e044454745f5864a3574261409d80b20272206c025081912ce2a784b289032dac24045798d7615e2065c02501950246323929c8043008404843238aae0c8a0b0c1611a05179e2d49148818f0a4406345e586b6247a0b2c01702c9070e10481c28657001c195440d803a1032259c5570965024600a80908bb7145436d45a3841233d2191c549064503ee0d080fa8aef15a469d454b9c7222c4736453f880a02f2240c64311290fb610d83c50a521fac68d43cd8b9e16321bcc87714be29f2155c2ab20460f2c6f242ab87920f846ed428786f20a1c007847b1d2d0a1e23c84931c5d094623c8d8a82eb3abc0ba8eb108f63dd20bac47909263aaa075d2e12246168c5f840c78b52031c0ba857701ae0a1c128853f0ad615b42e083f107a233b40759285153a43441378855003a22f41194251840e16a45b3828702ea0a0c56c9189055615645bd85b3225212041288023002e47b491e8577079a176c20f8bf307da0fc42a58d1d1581176e1e689f501ee024c2e5802300fa005c2ed86571f464b422edc0d70bb60e648049037206a378444190331cea157401782bd1dbe2044235902c8bb724a41b282bd19cd17561998cca850f16a41468b910aee0a0c12891891a2e005c011926b06822e6c08e8a9a84ab4a9c17082f71a5d03ae14381f523da03aa0bac28302e906d69708e5a830b129451d41758b5209440ba9189173606d42bb88ff030905d612a8175231215dc34683431a4505d612a84e10b52094404985b321da46248f682070b82)) (q (ReplayFast.packedGroup 6 0x464413291ed1f61159e01a85668e2f015c1f0807509a21cac3e184e70acf108c80b44d190720f8405380571cea00bc06f808100ea1c94395872f0f8602942fa901709a2107c81944d182ee05ec03e82c32011029e1f0902700ae107473a802f01be01d439587c30bea105c80b405380a63d3c1f8903501ae031c7d8842314a639d2029c053115e39d2029c3f11bc20efc06b809b005e08d47c8805700ea1c9439780c7082e014c05380a516aa1c2420f807d02ee40ca0c4c18903260782246c6fb0dee2c3a0d2ccef03490f8e70a842b1c1901b611a806c87b3199c358848709ed099e8a984af04cd0df636e8cdc86ab30144c783f4867f1a0c2608c8e852f0a5c51242d787b21e3a10ac6cf09a247a20edd0a90f0e08548ee41a180ae0df2089c35506a20d4c52b407d80fa38ac08984231dad01f66c0807d1dc5023e21c808e80fb037c0898ed70ad601f475382370ac2076c2468ed908b2068476082850bd617b4544918883b7178c0d0c07d1d4e158411b81131dae15ac1f084591d82031c134918916ce0a4c20b841f067e1d640d0871680fb044c76b83e101be08d4759807d07c63b7c20b8b490e2d01f60898ed7046a3acc06f83e100ae4bfc39090a919a60994392872f005e026c00790bd083e0b14770809511da0294760807d23c5044e6c083d51dc6157c0ed81131c56037c3ca41139dc6157c6c083d510861ee43e290a903b60b5c2b3841d0f2a3b040898eda8f2b08d46248eb28acf36048f6878904ca334c75942d785ae076e75381db1b010b5e6c08ee3006a0b5c11a8eb2825301fc2b3825902511ca6358823e8b0b2e6421587d50f9101061f08728807700ec01a80411ac112a62548a1c84ff31bc115827e830f435c1de8585030d0f664bc82f707b11e3e4c18a828f1b048c67e408d8b8216e4046871d8c5e18061b18d24811b180428d834b069a001c96b808d025e22ec4259213015e427c86382ed1c8e27f47ac408d811a0f7a300c34b07310836106925112d909ae0a8823b04d50dee2e085b906f515360f387071815149e7f18ea104b23df2285c4791621029e06b8053014d1086293876b046d06f60de860119c507761b18c36807b00f40ee43cb91d635c44a241dd930a1d8c39d875b0fca10840ee850b219902761e5809c899312944da4043808608a409990d7099215321c6c563071914be0408a39165a14bc945414d8efa1e7c8eb814c8d2712fc9578a0a887b1ae435d8693213a1aac358808d0ae233b421e83c3052510f635586b1011a08fc2b4843c8d271aac358808d047e15c42b480b506960a4c21ec62b096902363c686b90d761c7484e85bf0bfa1b9400385690d5618bc2dc84f7131e137421e84170876023221ec62f0d761ae438e81ab0ad2001c2dc898f09ba0b242fe86ab09ee30fc3c6909d0d2616fc372843d069621923c6c71d0d761ae45b6471d816a108c20e85bf0bfa1b9435d80070ad21aac31785b909ee263c21a84dd01191a4e31786bb000e15a42dc898f0cad12d613284b51119000e00190ac8cdb000c89c463380061c7230fc003103914ae001881889f318ac319849a8917226426e44838b721adc0c481930d5e1a4c61f861e870f23dc50e844514610d162df8b3283cf01bc270411f89060e1c24581e71e1d030625f86771415022e56789d90a1a2b02044c3631456022431385b50d5602aa044c363011216dc58a4089945615a4382829106c619b4212852b084610743c6888913fa02ac142828f09d647b43c782370b1208b470f88b711aa136c3368363011202dc91d81f709f2030449f40898f2a07dc05c808b011213241a280c1823e2aac060479586c602bc01580d5110221242308665063a44323c7ce3113f91e36515866d0bff17fc2b8466f87ca461a27bc5690d6216e42c38558897b190433784f709791dee8b5853316e51dce35c853309a51dbe0cd80fa8717158c1c54099a2ca02620a7c14f10a51da65bb88a880a701fc04080528e6b145c39a475f9bb222c46cc4755a3ce0a4a394c42b0e511d4614282328e6b1fa426d446f850629321bdc37b08dd1cb668589988e5331e402c875e8e4f09dc1494723813a39da38bced9013a3b6a380d02b013a40920a4c70102923c2400743f986ca0fe446d4709858608da128d10f001e09446c7470182922ae400784791e0d128e35d86c4815702ac25146ef81563932374c0ab11551b9e0558cae816302ac05846e1815621f236dc0ab14e106a605581a88db302ac51446d181561f2a364c0ab15450f5e05583d68d8b02ac65a46b381561b1227cc0ab09f11a7e0558bf28d2702ac5b042d381560b4a341c0ab1ded19d60558e5c820702ac081418f8156063a335c0ab18a5199e05589028ccb02ac33546618156347a32dc0ab17851926055888e8c8f02ac606462d815632a230fc0ab185111be055846e8c1f02ac3f545f9815623e20d7c0ab035d05ce05581728b0f02ac316457181561c02299c0ab0ddd14ae05586e689ef02ac27b452981561b8228fc0ab0cc913a605586b2899f02ac33a44c98156161a260c0ab0ae1121e055852a88bb02ac29443c58156147a1b9c0ab09d104160558104847f02ac11f41e1815607821aecec906ba133c2648ae686bb13044cf435b9246286404f89d486b318241f086a4868b02ac391430183ea1c2a14dcaed15f2) (q (ReplayFast.packedGroup 6 0x7fc0ba8251050e41ec78882590ac231ea0ffcaa715ea460c575413f83524842062c3eb084645944fa841f052202442e185a7077e031c11b80c5027606a43d38357252e34d209dc9190e1230aa04cc2910122151468485c30b4e369401886770f7a2ab414692c1018e0f941dc915303a6005400f91f90ffe280c2a691311b1a082c04c8325069e2ffc1af91650a3a026c3b38a25154e0a6c69e90fa81330b3c15a92710a3a0d5c3b389cd154e1cb48054031851a0a4404885451a124b041df80c70ad2199c223916b0a660a0c1f883ef083e108c1c8916501321204121923f046e0b14164896b057e2e841ab929720163ef46f8904f1fda3e640c187e703fe00c41bb808701e60682048c09101930d8c3b4409181920a3404840c98ace0a448be8c2b02aa0a0c1b182c3090608da048c5b90b82031c04883f107de0d8c20b8423072227d404c813b0cae01041cc8e9b0192454a09dc39106464a82048c4dd012204ec1b18690812313742dc85c1000e1e7409f82ad0f820ea42ac888501220e62156c00714960c74156413f827e1e7400384dd0b72170486b8c6f063a1f041d488170122156218eca4b0f6a243a09fc79d018e04fc525831d135a0ab61c88518827f159c26e879d000e16e42e080c70f820f941d483ab05420c042ac888508de2174132923f027e02cc05682ad005504fe06b916506422bcc194813f026d1f062dc85c107d624fc21189f48f7b136433b47b5852215ac2118417083e459422847a78642305c4b3479d800e1aac35885690b7204ec32384dc8f3321fc28ccb9f059d0c060038ad2804b45941a78c6b0f4a0ae415486251122221c0128301005617dc28c47978cae01023cac01d17e208623c7cd311a2619da1dbc3c1046d0ed61da83b70a9227223c6c2e307bd15de2b485770b8509b61368c54830f061c35f477387d6150e2b58417087210d42a186ad22d5150e471806e8397150c68480ef03951d662b6866a8eab0a0452641b78c9e19aa06ece8f1aee3a8c73d8e5101ba06da2a3c8a50cf113be46c88dd118e233429d88c8855f2e2440184ee840b0f941c78c150ab1074e2a381d2819345944fa806b040a0324136854f043a2ff40119161055e237c61b46db87820fbc2b98a2b0b6e122c1e083bf0db6105c380828f07310ba617482a71a651c0673d87011bcd1ca60f789268dc725d466841279c9e394471481271c911b6e21184ea8c8b11c462e81488ba73a3c4ae8e8c82e71ac40b9403d88f200f2262c4c50f19155e2e981dc8967155c371440d802e1032191c6450965099e5eb826686030a441804021803e00820b2c5430645009601281648bef005452843d78a9e0f5a03bc49500ed100e2fb84028d23170436d41a983522f1a195c69106551b8e2a186e28e370a8c1734717869e0c3c16846ed8a6618d22ffc5fd0bfd0f2e1e5898d088a4ada20cd24308311b9e35c8d090cce1dca116c34f112a1bbc16741918a9208b40c846bd890e111a35ac28104651ab61a4829281330094011801711220262246c367220e12320f0c1f703c11a8e36e82b905d518fe31f8c148d3f01ac1dc403b80762e5c6ce802f1c79198637f8b77047d16ee21380ef0a3909ae3be879f04d516d604484e087730ee426c83bc8a9b190c450404f816e013a298c6f70fee1a8a291cf250a62095c12e8e608a3726f40888baa81c7038c4c244678cba330a1c5c65d0715118e35d83630eaa44cc0e484f9087505ce2438172886f1aac39442ed838e075c84f86e684e7159422c4027804e26ac7df41df9cca48e2077c5b50b8216e435686bd000e1ad40778c23187e04bc0ef90f70969077e0ef86bd000e03bc61f841b0b7e0b8c35a86ad052644cc0e381c905da343436841df8b8216e435e800701de04cc72f40ef8a36107c212841b0a2a16fc2e085b905c6061c35e86b50d5a1ae42919133038a071c0e485b5050215342dd800703be2ccc3b884370dca446491f823707a203bc36c846309724584487827281df007c43687ff08ce03bc42d8a6488c71b6425c8463112d16ee1e889908b6b1af42df85c10b720b8c00386b50d722ebc03745238b8216e40c386bd000e1ae46928398895b1fe4222890b123a0bc446b42e38ace12b435c86770b72061c35e80f70d72148c2b6866107320b3417182368a47061c35e80f7000e19845f08398830f061c35e80070d6a1ae42dc85c1175e148c03785230acf1ae435a85b90d7a001c2e08baf083e0fc434f84dc8a471ae435a85b90d7a001c2e08baf09a3138450580408183030402044ad8d6a1ae46054187830e16d42dd86bd000e1ab42b8898f115a13720c3c0410b6a16ec35e80070d5a15c44c788ad0cad029e26380408127010464a8f0c80a70db425640419bc240d40538f9109a239d406f804100a60fc41f780931f62294c11a8f4e8127105c47b85890e36148c2d4806b040a08d413790d10bce2154441923f0126425c0c38bfd21ae42dc3b881c7083e114422986ed1a2901062688e7501be00bc65180a71f2208d47a785610ace3ec44028269018e409c47a80411106407c4988c388acf116473a44d1814e3e4411a8f4f0ac222bc120901700661e247d884e70f721f0c3dd870f0f8a1cac389924d203e4be42149191083a409a053c0a707c213442b387170846405c3f684e708861ee485487c519a6) (ReplayFast.packedGroup 6 0x215470d802304622f6c08e41f980721594873875b0ec21f1441581f91c163824701865d0102233c29a853708022e4c283861c83f300e42b290e70eb61f1438784671c263884040842b07fe0ff429a84e309ca0e7470c8499254507be20b84230ad635dc6b08d651ada15940f784491aea0efc1f2865d1ad610ac858846683df108c6b28d611aee389c0fc92cf077e0f940f741f9884635dc6b08d651c4e107c6b9835f1abe124c00c8d750aca439c3b0882b0cba2e4c29b85ef119e44c41e484a51ad507be6ba84671ad5066e1b184f907b2118a0c4c283247d020e0418a26830f216c0e34181937218d42fe84b882c31a2c1fd41578a9e101c47e411f9e8e316480140d9936e11c4080811e80cf050c033862f0dfe0d340468aad030d019e0a18161151e2bc40e38aa7126e2bd4680806702ae2bac35487ad107a1a0436084430c222b5c5568b8280cf071c553893702c22a3c57a86a90f5a20f43d5879f0d0234040a18af1240e0a5403380d90d82184416780050599036649b8aa715e2026c34086a90f561e7c90382950f5a20f43bb819b144a1b04131861104160b42033c161151e2bd434081c71a022a9c49b86a90f561e7c1848239240e0a543d7873f02860d8c57881f9021e060406c84ab149a110c4518ad703123994033815b19dd03664cc909f08ae1cb406c8e6a83032a3c34081ef030107e63408aa7126e1aa43d5879f061208e490382950f5a20f457884ab0d822934221861115ae399411a82d0830314144598a248287071c5538af102c22a3c49b89e30e9e1eac3cf87b30e9a054419481ef06c607e457a8b8b052a050c12384430d9606040be8ad715d614140878405059e18c4314849b088a471c45a8ac1074a1f6a123c92f1449050e0b081c703f20d3a06cc1ef06a229bc39681210c6603640a141f9838e2a9c5788161151e24dc4f1874f0f561e7c3d9874d02a20ca437e81ef06c62894497886f088605f42828ad7021e07e435786610eea177c52641f98c5e348c167867d22f505860e3816103f22bd4317868d068603bc69141f993c624dc5788a251c82110c575848315ad05860e38aa703f22bd40b08335144907e61a0862f011a1bfc346818682c3071c49b8aa703de2bc488384310d9e24dc1b18a250f561df43d78793068207bc0b08239041e44241d283a3074e29345738247049233bc5b782cf052a0a8c537872d239d05861a0919b25b2058457a867d0dbe1f5c459850525ad071e3aa81f913c624dc57880c915ea1c1c5128e4115d62e34222840515820cf4547833b06e220b40e387fc867b289419c81510d0212aa0fcc93715e2289438382811ac60cf41a58a4d064a2a3c57a8681047607e45c6910915d61dfc5c1883d155a184436044ab926e4704512448d89b60102241d159052511be20288b4885b046c02743ed981212d21e2c2790ecd0ee66598e9e875346144f04381855e2704272918286bf357c6b78d77007a358219bc7431a8203cc6e8432388c6150a18ec3a30ee50c0e25283b4843f02041ff83fd0a6a139410f8db285f715f409242ad941e28848c18a1a8537272c4ee918313ad08b61d7830283ff298c31d8aae832b0b8439b833708d905d621e8b1682d7241463341558b060f84291414d930e0d3a09fc7070a8d04ee16c81db05f504de286809f1a550456553899905ee2bca081c5410a9e169c6ad40e9878a136c27084bd155903164848ef481331c1c97d409184ee48fa018c56d03622ffa012c28d01220a44012842307d602b4059854525820264018823714060a0c07380e9170100c614880910062009421183f1013202b405980b50a8a4b04063856d0362031446282350bee1372062cbff17410266048829100622dcc012842307d60fc420e85451a124b04062856d0362369404c80b5069e02b405980e701d21b84167822d020605ac21640c5816a0d3c0599210804b0534048829100622dcc68483bf018e27d41468283004a03141f883eb084e169c2d584dd14961c2c2e184ab0ada08fc70f813b02aa4a5c08a803b0dc630c44c481370a460654247838a82771a8c61740c5804a0a348b2814d01220a440188b730a8a031c2b581b1027e08d4062813b23f22ffa062c091052215140188b73029a00942b5813f046a1ed41468155252e03141f2835720b2402c1c08398818b0a4404881b1018904fe1c8828d22ca27d409f834f03e247e42cc81a4804b0a0c1469165029a0244148803116e6151496083bf018e035c0ff856b082e1ed453481b10b8645ac54f890f056e2b840ba802483ff0a0c1468091052200c41f883eb09ba1c2c25587591a22387a0a6c091052200c496085050836107c21283f107d60a3414184dd0e160e8c2558759099619ac11b8e1f047e086c2eb8295029a145c688910a822b270c08a414d8cfa0a442dd8d8d0d2e4a5c0ff848d230a1eac5858a55029a2a620ffcab71486284c559853b14fd02661f580990992337204cc42522ca292c400403181220efc063828d0062238c55687bd050602642b6856b046e387c667917d0d4202f429f8357083a4594635832108aa4a5c45c409981320fac211916513ea00c455687bd0522024468485c30b4e107c61285450f6a0e44141828d25820efc06380d7018a08d409f817503e216641f64175864a36341ab834f18d61e9411982b900a2))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac168810d0a163cf2086cf33010a19740448009804a44dc18e87bd127100060448f330ad2000471b8423083a10945b38f371e763d0478f83d30a8a3424960810d001215fc8c88b791e7a10a421584e31e7248940c28ea503b23cfc2488663027a135a004c3d30abe3d0479d87d30f8a1f1c3dc838900120e1401681d91e7211dc0b78f3c821b02240008e3708463cdc1e9855f0ad22d9c78f841d1e76043410f87c50f720e243b781d8843f4644214842b00be3ce2086c0890ad2000471b84231e6e0f4c2e181b116ce3c7c2128f41083a3cec79a90b9065e349c16592251e7a365c2bf87d109cd0006000841f1e6e17d43dd87130f721f141e9855f043e3cec2b480891e6645ac5b386e71e3e3cfc8c88791085210ac78c8f3907e24be2000c21f00023a9404d85690112109c4b8804b16e645ac5b381b1058e3c7c29982ed1e6a3cfc086884504b62c9210fc5690112169c2e140019b2e022479983e101be04e4000872b0f86139c10f8f3682831ae435d8f4102f63cd2044cf33011238dc11c841f082e3d0479d81411b2d08e60448e370bda17ac7998f370abe17d41e987bb0e26178c2cb85930cba15d4042848713f902262f685eb0b7e178c2118089083a109479b8f3b1e820f4c11c83850f721f146cb8045006a1e245a18f1f0aea15fc4fe84c11e7908e624786c50109050606f80810bc60f8404e8f3904723a9402582470e4a208c00085970282197479f866f0109091e06f85e30fbe113211cc3e101be00bc0bb81390fea2ba210fc56b16ce3c7c211841f1c6e3d0406f87f5017d02860b68abd1492271c05042138b4e081e101856d114a22a42e141fb91c2246c49582af124907e66378469144507be24a838a839b131c26f8040834f352457a41718ad618d42ff8b7282df04047219130822f08dc05d858922a610e4119410d800e48948ce8835239a337c5f8807881eb0a340e340e380b2224c51c80ed21b902ee03583ee81472e7c3ff8694811f4434376405d8502117202dd2f9087230e201ec281069d00e6012806e80371bec0f682f706d21eac3cf87af0f261cfc04f89f30b7a16dc2f585ed04fe29ec00d911b159e086c60283550f162a648d88b0680230434670400d8cce15a43bd4003883e105c21181ef0072389c02d8003001a15948738763002201746e0825900790176713856521ce1d6c3e283e500ba023c12c8dc502ee124c08b88e51b862b546dc408f947205dc6e291910852017e97c823680bb363c6be91910b4210a4419805f1b1500f67088d890926355a008c4230072389c02d81ef000600342b290e70eba1c4c3b0882b0ec61cc439d83e5083e105c02e92f900be094401e808f1b16377c70b8db30022386432e857d1e5a11142c8408f8be2023c08b81f900f9023e6f18b931c41017e1f2830280bb16a4063841f082e15ac39e808e801b0f9420f84171c46003c70a8177022e02040d38e1b04b212946e392cf076a179c00b81cc8007016c21180391c4e07bc20f84170ad6000c7118e0d001e0f8c70a8177022e028c2978e1b1bea09646e382070b52083c1888e2514b615842bd8419093a178c6db85c304f6114435b86910d05000e02d84230072389c0f7841f082e000c0068e1109263622006c2510aca439c3ad87c50f0e020400684931c12091c215919107fe0ff46e2859b09c6215448782ff178a374a006c0810aca439c3ad87c500fa363c6c3842b07fe0ff429c8507142e19746c84003884600e4713805b0aca439c3ad87c503de107c20b816f007a02040018d8f1b16361c272849e800702041bb856521ce1d8c39d875b0f8a42a40fd80bb001a378c5ad8e091c2e10ac07a90cd01c6100c1ff870d00ba05c432a86590b3a017c001400d8aca05dc08b874313420cdc702800d04ba09642158ded1b8624c4132826f043d00f67088d89007a383a0b7c4230072389c02d856521ce1d8c0f7841f082e05bc7088d8902ee23944d08dcf04b2243c6e091430b52215413c416f9c4e1594873875b0f8a42a404082130472091c0b7807d1af610ac0518c6d00c246440c1826505b235f44988d7e848f1f148548de31b6a10ac03083fd05b2138c4878dd2847338246c38177034e239412e82591b9a37ac6df830b04f1084e0408565042638246c38177034e239412e82591b9a37ac1cd8dbe842702042278e270aca439c3b0882b0ec61cec3ad87c50426378c5ad8d8f017610ac1ff83fd0a7216742cf84ed0c421ea432a86590c3d084e0408e270aca439c3b0882b0eb61f140b7807d08560ffc29c81f9972636420b7ce270aca439c3b1880f02ee0b4448784e30a21016e01c81ef083e105c6d08d791b56369c04081171b4636a420f8da71af2124c20b8da100b605bc1bc405b8aba366432e816f1b3e15ec02d92950b2905be431823680b715ec215805b02dd00e60f7841f082e15ac22483bf07ca00e46cc8da91b3e36846d58da70cba15742bd80810856165440f870f0f8a0e741fe849909c613949518da2807315ac22483e5077e07bc20f8417007207e46ed8de51bc637742bd80810856084c3ad870f0f8a0e741fe849909c613949518dde83f307bc01c856b08920f941df841f082e07e47128e0d1c2a12740408db70472493c3ec4239882e38542b5844907ca0f8c20f8e23009646441ff83fd1b8e166c27184e521a2) (ReplayFast.packedGroup 6 0xf642c490d90291038e02981c924a629e2068c3c10c06116c3b2405380222ccc62e83c100f2107c0688241082e15ac8b581b116ce0e1c8e3805307960aec22a40d1883e15ac8b580110482105c62e831f0ee22cca008c0d10846107c684856b0b8606c48b58391082e0d8c0718911075e16bc0ab8435082230941ab810d16e6346c08b82c9057e0042086c6770cae0104846908f1d32387432e80df1285038e0718423083e15ac5b386cf1a96194c4de80530a1a115407ec2bb058e01e2071c41f077e038c16482bd05861b3c6a58653137a0ce4286823513d9038e3678d4b0ca626f419c80e3058a146c0c140e38d9e352c4de850d0846107c2b58d090362105c07191e91012146c00740e3821a1b3a068c56b16ce3424211841f01a2038c0d5831f068e2972071c96b058601bc84e8d6314b903462b5916b0722108c20f841706c6034402986530fae046411640d1882e15ac0d8841f22d22d9c1c8842306c618445b992df25b203442b5916b082e04f4160822c81a307ac6a582db02f5014e20b856b0362107c029916908462d9c2e1916b06c6038c3b8841101a233bc18f40e39a960f3c293845510120c948f492df068207ac47991852306051a029c41f0ad606c48b5841700a60d5c8e3828a80a715ac20b8d0916ce107c21180e301fa4b048b5852708aa014c96781410d9e0c742d786770cae3232029c56b07222ccc21c877103a2072453c823700a611720a0c423083e34242b581b122d6105c96781410b5e168c0a44141901247a4086c6770f7a0f94612851b04a23bfc143809d1e0503f61b1804b01fe33c43678d4b137a0ae4286845481c7108c20f856b16ce34240d8841706c601e40a0804b033a038c1f2816f0cee13ec1ab8527191a19a432f847315e5038e03c841f021a0504211819d082e0b3407e8a2b038e07640718527051e18f41ab40e3883e012c4c48ea1212241f47be90810cc615840718003211d076632e81d9120228920ecc28f0c7a0d5c1dc41c793e22c345798c03064a0a3c31e8b3f038e19fc58241c7a30a2ad207ec079083e043420b83630096150c96086cf1a96194c4de850d0a4e20248f482e5023a1ffc11b80fd04660a04536419d8ad601e4025841f06c605042118417033a071c16683ef0e1207648108fb3205240e42c28de283b30d5c31e88b506da0a3c14081b11a121b4427d84a719b9071e1f28237017616245ee83571ea240ec73b8fb304e6378a0cec56b00f2105c1b185a916ce1cf4515819d046e0a142eb9152833b16a42b5804b11fe2e7c0ce84dd0f2d06ee6b28dbb04b236620c2c0df1cf239bc73885851ca5050662e8078821b01e40128c5c81130e64020407985a215ac02a83630112105c33392b316e645ac5b3853308460e441728079022e0fba03cc08900aa050495982cb064a00941c88423083e199c2b5916b16e614cc5b3810d082e0d8c308873900f21c1c1d58cdf082629a40f1817b879e23cc298860b028f1a04549414180aa0224959813d8cce105c1b1856b07ee2dcc8b58b670206055c299842307220b9408b410da566015404480251a95022602a80250c2217ac2f68487011212fc1f292b3082e05c421a841f13fa1f8c299863f059619f410d83250456089c147810d156e295453d894515ca26a41788878821b07ac3058aa71316298c48e8aa5155e290c0ff8a1319761e043c287f30e9a131425081371562113c0af89ce81f7057c1a0910c81130d8c2db85bf162a05c202dc3ef04ce08da02ac05b00aa17ac2f682cb09461aec11b82450a6619f420b83250c220a3c2f584350522020e4f0807703d6182a03bc441159d016e16586bb00aa17b42f5848706c616dc58a84d280ab01542b5841705961aec960916b046e04f4599405584824594165828d083e009414886bb12e230ac5364009859a25c416540019e863ccc04480010b7217040048f37082e01dc1b1805500b6349404282cd0a92197435b86af23d2161c6ad407780123cdc2118e370002105c2e080891e66031c0468f1f00ee1aec0a081471e6901de01280850cba01dc14692a703d20c1a03bcb7b0179016e0048f370002105c0448f3306c60dec02a8085059a19748f484390d5901560048f37084638dc0008417011210f435d81411e6a26cc4de825b08722b6478f40098002002402a843d01f64acc00040558012000434d8f33010a197403b8ea5011a03ea004c383000203bc7a0869b1e6638dc00486bb010a197424780550aa5002671b800101de3d040038f3502f60b34355843d1366096c78f8579036a2b6421384f70375000604180091e660004042865d18ba3cdc1e9810d0836109471b85f50f761c4c7968f1900b648c479c413da3e210d421c85d6821b0024000808318ba3cdc1e980851e82123c560408380020b42004c089258234242a2800101063cdc2b5916b05a2107c7a08417084615ac0128f33010a19740448009090a11e479f8f3d07ca16bc89b847b23d1002679d8f41004a3ccc042865d0112002479e89b509ca019c5774083800204f47a082d1011234240868e37004a3ccc042865d030a0b340cf80830706122423e8f3f1e7a48b41f5418585a2106c042802501121ef489b8f3d08fa071c62286ce827b0004042848f1e66022432e802500ce2bca086c3bf010a1574799865d084a3d0424783850f7e)) (q (ReplayFast.packedGroup 6 0x4c2df85bd05220d8c044834f07ea06b4515804503d6086c2c4822b11aa0bcc4c688d112b633fc14d8299084a138404f8be8811302240098a2b013a005c00e8a6b0aae011497c88d5014e02ac04740a78dbe1b4c0cf84e10a52023c42d87b6813b28ac04486df0da6004c053809d0176067c270852910b6045205dca2b01571b7c36984e10a5211c408a409d80260224053809d14561b742de83630fb6145c2138405073208ac59082e8814f28ac047409d86c602dc0cb818d008a183c015408f89c20302044c045003e008c00c86dd109602242a487508113007c01180190dba212c009804513fa28ac2c488d505e61b74270802300320d8c86180a68027004c044808f0b120112047c01307d5022600985b70b7a0d8c5db83f101560faa00dc6c71839004e2db836301122c541f28a2b0b7a229438286510176108c20b83bf0bc617ac2438bb71a6615d411a80130036023c71d81d51acd023e2cb88270fc2023c30c8d9a811f037c0ea844a80373a048288df3013a4132009c3630b6e16f404488a5162a0f943828a2b0bd6121c6998235176e15c42df84170fc6194405d8423083e004c0d5807900360a3c94b82a3020d006e148822f051209d413780cf133a0c640f04013850a16fc04485b706c62c543f185bd114a105c1f2810f084628ac16080bb083e0e441768bfd0e0a17ac243828f003646745db819119b6023c00988c515c5006e5538a25066a2bd2009c3630b6e02242df8417162a0f9445b8a2b0c22108c20f83bf01c6004c14b8a07066a006a071c4bf0706054c07183350269038e50384970fde2a946538a42817702ec515808881770b1407e408981120a3c05d40898722107c2df8417052217ac2f68171096627f404483e5021a038c11a8c9106fa162a086c41f082e450c142918901120f942f585ed096627f41c8842305220d8c8b4815f0e2a1b7423085d1032208d4015840d00064272071c0e3242102ee04483e5083e16fc20b828502260d5c05d810d252e46246f8905f209e412c2c28fbc822716fc14285ed0bd602241f283910846107c20b85b70b7a0d8c38a864702260c4c0bc84cf06821a62089c1ab213e24fc2678230821b02ec2df81710bda17ac04483910b6e16f426e836306aa08d490840bb8112105c14880e281130d8c2db85bd0bd617b405d8c23162a0a3c04440bb883e105c14280bb228616c408c40bb872216f41b185bf082e108c2db80bb0dbe0a3c58a86d30c5a0a1420f833f022e0434089804082434a5c4f641178b7a0d8c20b8423072216dc05d828502320c4c36681168233105c1c885bd06c6108c2db8607022f0a3c2db8363162a02260868088822716c430380a906ca083416b823b1fbe3f5c23c8fda821b0a142f685eb0b6e16f41b184bf07e20fbc20b8423083e0e4432b8cdf131e04b42f286470a5216c45d240ab8b7a011426e8055850a48fc2f585ed04fd006e02a8b0d0846105c51a8291128a230c4d484dd09c204341f28285116e0a3c52a8ae5156e006c737842b1ce1015620b85b70b7a0a444a288c3114a0a1451b8a5516de18a405589a90226043453d812100aa1f8c687820516022b9410d863b0b9a053a02ac423146a2b3c1e08c5d00aa01c418b81ba821b230c2db85bd021a044c1478a7b05e22ada089c8a5146e2edc31488990456081426d410d961a0bd42458a7a8027004c6f141078f060b0418c831709fa06ac1ab84550f460702071c095051e02541f28003058a1b6c515841f0846038c1a7914306ae041c7108d731bc6197488e8a32820f02541f280030ad616dc1628a2b083e122c21183bf0732004e81087232051000e211809501c615ac2db810707ca03f451585eb0bda0a3c1428003046e086c1df832506c61c5413f864707320c4c0868701030a004c30b8942821b02a40c28936820f08dc04a856b072216dc2118363017717b42f580bb07de1624142855904660dcc86b8cad020d038e2df809580de014c1a28417087216e41e08c5d00f2034435682d480df014c071832307ca02542b5805301c60c8c11b84170746045c1b1839100de126c16e8f5900460d2c08e82a700f1038e04a806f0dbe1b5c372823704ee1b4204ac06f00a616e420f84230ad6081c07186cf0ca647a40868113162e05d416482bf0c5626f47ae84b5012a318c5d5851b05ea060c196842e822747a4329820b0b8a0c9415b82c3069a0d241a18f5d137a23cc8f08113167e0d9c87d87ab0f5a027c3bb88cb1216245c12f807d0c7205dc29583051fd1043636b836307de160488c827d0bc20c0414090f705860d341cc851b00f9038e1c8856b0dbe107c20b836303360ebc18e87730936072c5ec8433056e0d341a48d1503ee13a2037c39100a616e420b83630ad6038c103810d0872066c1d787d71a1e1dc406691e30ab207440e4821d0566117403783492591043602985b901c6081c2b5810d07ca04641b1806f086e263c26e411986c60462086c0530d9e16e407182070ad6107c1b183ef07b208d403782b70586196c3b686050291038e029814100a616e41b1856b1a4a105c07182cd0d5e1adc3488c230e2a0f9408b40e381c6014c2dc83630ad6349415c806e81c7014c2dc841f082e0d8c2b5807901c61dc4367810d07ca0504692813c828305cc11b413d86c601bc08cc6910e2904362dc83ef046e) (q (ReplayFast.packedGroup 6 0x94148809b083a2dec05e84a905c234bc0f686fd016a27a487d402b8b32189401540f982da144a079cd29096101d61ae848c80c301d48a78de900ae018408981151b3608d46d7895f0fda0b243394075822a01d46cd4061822a366c0308075813a00d2030c1131b92015c6eb81151b3608d46d782d90afa01d40c1856d01e6178c0038de9229e157c339812512be0e2432886670f7242a43c38061053e03e46f585ef1bda13dc4dc4075822604546cd8057046a0b244af83bf00ea453a089c1151b360af408a8d9b1bae044c15f8df5013a015c0c18de9229e19cc0f74113806a37a4339914f00ae045c01a8de9022a366c17d8112822f015c08a8d9b1bae197415f8df4822b045408b80c70069045608a81179bd2453c29e41159b7a015c01a80d700e6294c6b34113846a36ba083c4e105bd030660c895081432b1c5608507159d021e11b8087031227d48b281a9051a0284141802518724be48b382a30e321a4c26184e1196e33ac54b8040814327d48b281a9010e16241468189114e306c94b828308ae431c003802525f2260405e80a116a6169c2ac8b6f022a0304350808b0dc5028697c8be510e2243c20786f0810f009405089f522ca06a414880d7000e021c6ae80f709521cdc17083070ba903de4c0850e810f27d48b281a901ae021c880820f03ea0e640834087852212a40438736814302844fa916503520a4400390c71a5a009425487370226021e0438339066611b407b82e0810f035c6658bb9010d044e14887371aba115c60d88a705c20a540ca846d17722304543410799960aac49040a18226041c4fa916503520a4406b80c70ad22354146811701762ab447183210a1e12a439b846d0506028208bc6eb1242332a089c9f522ca06a42b78112822b18c4089c61505a9043678d839f1e91041e1c783ea81fb4b9427040b19bfe3bec7f98f9f027202c207dc70b0ce900c614682910ada03ec8b585c30b4e02f4012846d01fa00c437b82e081fb0a442b680fb22d6170c2d380bd2582009416183251856268c05f8505083e11b446a8341068e0b844bb918523062a1207dc28d0ada080c35b86af004a16e45bd86c90c8e19841cc81cc80630a442b6916b0b86169c05e80251a5e1cdc0f284a9018e0c94105803105c2459404d90fa81c7038c074c025060d038e07182910406260410980bc81c70e644fa8025046a0b9c637871b0dd60af415b84c709be2a342618cea81c308d4095889681a345944fa81a8819f0a44063856d224e2a7a060c34f252e453a05fc1f1016a45f48b281ae81771e3469840b181e604ea055c4471b49027601283c0812f001c5508ba919d9022644f8746810f0a3437540758ae6112202bc027002602548a7904500ae14f47b04057804e00d411a914f1be64114806802700ae3a0400281830272025c212905e80af3e6c02b900d01be0e7c97f852d0ac61c8483190a90112088201ac0130129009e01a80271d0201ce0128240804f00d40138073018e3efa039c03500ea060c8068df301ae08d47cd80730e4a1cbc05f841f20bd01d603a809b22ca27d40438fbf201a45944fa8235057a0a0c7cd8fef05ce0c6c16c897312aa08ec4b44087857a0a0c0d4824c80eb00d480685731be604e40c18025089100d682280d7010e3e6c6f9914f14ee3d847cd8057006a0f5406b900d189201d429685630e42418c85491dd01130b6415f8fee810f37cc04e9051004a02ac82283d5018e3efc2d08087078e0222055c42908564be4826409da08a08d44028f611be63efc094841d1d01022611a8f60804f3d846f9809b0026105c8288081012a037c0638523004d020e1b18bd922d2234a03bc0130ada49fa037c56900261aec22992c1047901160229275002d011602283ea80ab008c1e6404d804a01ba00bc01707ce0116012801300dd005e35d80130b72011446a8241082e4b3c1e089710596034400b823721a2055425440458d76001c2dc86ab00261ac4058804500aa01342bb864705e6073202ac01301ee2cca026c6bb000e004c5bd81b304f90116009846316f6143a009c013009a0d8c2db8b15008a282c703804d00820d8c2db8b15051e1baa026c0ab008a013446a85b70b7e16f4148836301760a3c2f585ed09d60304213808303d615c433e80cf00ee278404e80550c1606b4359868f0fb6184411580891db9033e21d81d7063e253408080e880ab01342de85b7008a235414780830ae219f414881eb0b7e01dc04e8055167a141c56040c18b7e011414885050836145c45b8b3d00ee278404e867f0e52461205dc0bb008a013446a85bf05220304282841b116e27644cb807706720a3c4f08b3f230a19f42b840c18bd6013421383f3008a23542df829106c60a3c94284e10ca21c1451585330c221af4275867d0aea00ec0678405131a07ec0608e9f024a3a2a067c9d900ee278459f860a81834a14070829b013e0ab205dc5b70b7a020a026c5bd089217ac2f6804d06e60f0403c408386c61332026c9fd0bda0a3c20b85bd0892107c1208083009a4b42041c5bf0522011420b88b7013a107c2db85bd046e01e423f867d0106184416a8717061e1bc407d40ab802616d2053c08d011d02761d6807680ab0a441d48076808b004c02a9167008a01548b383b680ab052c2de80548127024c4a3408989d61b7c36986dd064a) (ReplayFast.packedGroup 6 0x2e00984450016009400480b522561ecc3d48381000e45640304193901602fa02dc36b0326016a0ddd1f10111053e0a78a2483673a246408f66835f004c7328088835b004c04441ab996e051a0d4c0130392034c8998060834b10ec04441a3a3ce02220cec5c9159e2a1c37a81be8337106c62f419788d244dc1674195802604ea0c8cbe90fe230d20c6ce570a42424432f908c80bf4afc02f81898ee210441d8813d0345061e00083f0801b004c0064171802602fc081c17102060fda0abc0130b8645ac63240358026189c355814b02ad00060008034812b000404a40118002004202ac00100a9000e00080028107000404140538002014a037c36300dd0616000851a82f700040cd40a386c6028a0bcc001030d040e1b18102827f0d8c09f416b800205aa033c00100cd050e000814282ef0004277417580020d6a0b9c36304f905c6000877282df0004465416d800212b20afc0010429055e000846282ab00041fc415380021c9a0a7c001125d052e1b184f6829300040f3414780020e1a0a0c36304d904f61b18cee827700047ac40058002001209ac00114f104b600082248253000452e412586c6114208cc0011011045e00081ea822b00044824113800223ca086c36302f103e61b189d081ef0d8c53a40f18002310a074c001096d039e1b18c9a81c700045d540d7800224d206ac363131d034600085ce819f0d8c40040c78002234a061c0011a95030600089bc817f000436740bd86c633e205dc3630c8d02e600085e8816b000459f40b380022c4a056c0010ca502ae1b18242814b0d8c1f4409d86c6111a04dc3631175025e1b188a2811300045994087800247a203fc363110901e61b1888080eb000405c407380020352030c0010525016e00081f680b3000448b405786c61562028c0011265012e0008942808f00044934033800224ea018c001128100ae0008936804f000446b4025800223aa005c001123900260008944800f24f4000c363001200040238025000e002c3728050800f4594012800b0dca1b74141828d000e45f405e85b30d9231aa012c00b0002002414680250c9a0a0c003803109ba016a012c29104a9002e44f828d000e0bac151800b03e219241a7400b825e227c17582a5125a001c15c828d001200c4000802b22021bac59080c0801300941b1828d001200041838009000e00c402c4009800e00c43218b6b025e33a444f822b08ae00240f880b519da459406182a505720aec0d2802b0cee02fc39a400996d6227c003828d114e306c1a74007800e025c08d8aa0800f00940058007051a000460d86eb004e130c90f86cd054634443258229046a0024108402780020a34003800b18361bac03083e1004d002e003828d00020e6431780ba800f015c025800b0066001c02cc283046e48fc07b40578096002c0198001051a001c4c080e300a3107405e404b80160004023c28d0731002e019800b00020a340038291004a342444f8555229e1bac321898108ae04bc05e82a50812107444b80868067002c01980610002015c1f08047009608d404380b3015a1202025c0070111011e14680250dd500ce14680e90001002e14687a28003000404e800100160094019804700a2107c20b8b5f22ca27d414892d100960e4c2288079121e0aec4a6805f11c602f2028cb5f00ea45944fa8291108a15ac20f841708a231744878078808f00942684033804a0004023803315760e52019c001004a002c0198209015a011c1468075230e22043c7830d0bf100ce02391870dc20b42005c00100e6021a000c28d18ee002c0288001019e031c01280591e9237647d687b100661074809805f0852304c8c84059801601440008425019e031c01280d71e4614f46cc8f211eaa3d4420e838d0ac63d343dc8c490f8a0bf478d400b98ee0a440128acb0016000404d828300b2107494384a905c234bc52381ed137e20dc3d687770a7a09846ec90110b0a404a028c00b0002109404d80cf004a0a441b18c77046e0a0c565805100fe107435d9287016a0d3c170846d1b1a1cdc8a186fd0e3e2b1a03fcc7706c6033c11b828300a2016429280d720062e54030400b819e031c06b8325000e31dc11b82830016014402c853d203637647d6825718e6404202cc0cf01ae3d246cc8f530aa23d2a028c569004a4be461c85890c0602aa005c001019e31dc0738283046e109401280d709e6002c7a48d991eaa3d44791838d17be123c34e87bf00b220347a580f91872062415184c28017033c63b80c700163c2c12b8fb48017033c1928c77084a031c01282910a7a33fc7d6869d04ae28844f384a88003033c0008325010d000614180cf007645944fa80c7004a0a4406b8c77159600040b68a1d0dd2321c0dd82e11a5e291c0f6883700ea139c2af8499046e1f0c5ef82b125f21ccc00580a51cdd00066c68283019e031c012829101ae2b2c000854b141e1d7c4fc85c9106e0a740784001818e033c0688c870a7a033c71c80c7190e00040dd828322ca27d414880d706861514960806f1eaa158c5ef810d00a208cc6108c6a8003033c01d80c701ae0d3c34d86bb05c614f47aa8f511c723c84247807f0c460dd447485f305720002068ccc71d8d033e012829101ae00c4146823518ee2b2c089916501a2033c2618f8900ae400c030855f1891044e146856d0416)))) (q (q (ReplayFast.packedGroup 6 0xf65618175032100de20b8770806b17042dc80350c01005e00b80130b72170438e803300720222019c0130cce00f200bc013064a0d241a680c91b1a00cc51881130026005c00989ef0062027c04a808921f6333c91540338692004c0898325019200dc1a1800f06a21bf488387b30f561d343cf80410b8e110c02c804b000e00cc3428b6480830d341a1832513be2a2c0288adf02a2027c878817d21f60a54087820b256500de00980ac805b004c04a83250e82027c0a8817d021e0b4414a83c521e2035a00bc6fb1611003e0078013002e00b40208037008a01242d384050b86333c27840498026342466e8aad007101160078017005a010400992c11a12199c04e8cdc80831a2c01e80131a4600e201ec5c10c56052c022402d802e003c009802d006e00f40208049080a45642138061068e0344026856d049e170a026c00f002e00dc8ac91c901ce387a024c0132582454c1de8237002a0074034806500ee199403a4041801e005c016803707d500fe3a08058807b00dc1f38013007a39cc0d8403d806e39cc00992c122d6170c2d3840b084e471c06383bc806f004c68484170ad606c466e402d802e004c34586b7069201848ac802d07de161c02691ae805b1aec2dc85c1004f180426e4017801e004c013802d002e34249608037001e1c1c1b881c501561fea01bc00f004e00b400b84df002634240078b73006e337436e86d30dbe1d641b882d3038a13f201bc0131a12003c20b83d101b22b0200bc68b0b821c0c06486bf09c218ac0a58016805b009c1a4800f0026342401685a50b4e3372016c013001e170c2b6823722ce11bc0d640278026009c016803700262e6c2b6814d0816170a016c01300c200b40098036804f004c0138037846e04d48b381530349009e007802700260184016c02d080a0222016c1610b96176c0e781d102c608640364027802634249608027173615b409485c303a2169c09240278026018411b8269027649c476e8667013a13ec4d6919d059500664ed8f76801f01bc00785170a2a006419880268033003c28b851514660cc428b800f1366004c5188515005a006451a8a0912c21bd4409402d936604540098a31220e1ecc51a8d47028625843a682ee803303d4508400f8a2e109420f841b0a2a14140098d09258200b40768023003e036c234913709ea00645cd856d189e45ac2e18211046a03842cd803d032e0c941a7836d06d60d84140823f020a009c327807301ea10a4020803f006e02c42e9800f0092372c70082531b61012606f813902ed003e0078ecf04a63ada01bd01d2036376403e90131cda3f9c7c586130c3600dc1bb808104021d5a01fc03f00fa20fc24a80dd1bce0e7c7ca403f8092021401f800f1b22094c6bf403f807e125417d8e24810b35ec24a8db68093012409380df02ee04e475c8ebd01020ffc3e885f4809326bc0248085092a3b42024c2d903b61e6c17c403d802615b48b592c1083e106c00683f10375006628a80131a1200b406d913708d2007c011801925820b445b982371a360b2c01e8232805b012401685150026342489892c10836140c06786670ada0392024c049005a14540098d092262107c0e781d102ce03cc072856907e203e60ab808881e7004c960856d00da055c6164049805a145428b80131a1206fc89892c1083e106c26e84db001a238c1df8aad0a060dfc0e281d102ce2fc41f580e51a721a7c2b6812901660dc407a82b712ae19ec6c28ebb135e061400782531d9d00b628a80131a1244c49608517083e106c3ff802d09ba136c00683eb155a238c1bf83bc805b145400992c1083e106c01683f1109a06ea016c517083e04741e88515002634240df88ff17e20124016810f226210945b98657036632dc29e832505723de43ee85fb004e21aa072c0db0836213c28a80131a12145c20f82d105aa0ad4192834f06da009c073817901c9039e00992c101e6137206dc41b109e145400992c10032008c00f80e701f215a42b686dd155a212c489832501b6145420f84dd004e039651e8af281b7145400992c10836007c00c80e70ad203e4427856d00461b744258913064a2ab436f8bf1084a107c087865709ba009c0d98af3010e1f748f883bf0a7900f628a806f0a2e00f2037c5150026342428b841b02d206fc427882d06760aa489b810900de2e6c16840418a2a010428b841b0a0a004c0d389f3001226a404f81111a56039422280c30e921d1406d8acf22b21fcc3be810314aa0e5c2e4826b10a623c43a98a99043607e44274041802628c458580130246010401841238026145c4f74041822a004c5788cf7084a107c20d850509c6027c02087490e961d3439f877910be098c13086a7134a2bf40888123028a0e84038875b0a7a1f145bc8e848083004c57881371349009e0098a3f0a2e1094282817f008226944cc8027133e25fc4a786170c6e110c33689950b9245644b7404182fe4aec32884dd0082004c51f816b05ee053c4e28059151e185c5b98a09013e3a720a7c01306a6486c3408857029e27ac4e789ef0c6e0a0429585c91375053e8b88813029d05fe95d865109ba010400989f3161600244d48a9915ea045417b815102222adc0bf82810e8a28d452a877d23a106fe34b81692262066c27f40fb8502088c07d40b581661082012c9d30d4a2b1422c853d1f8d) (ReplayFast.packedGroup 6 0x89c602824b042e1a2c077839501d6015441040018b72003c2e080d500260054030801700021bfc35b8039000e00042dc800f0b820354009801500c2005c00e800500ae217415e801f046d001600086ff001e16e42e080d5003a468c00384490dae004c00a806101de089c12583b3046e085c00280f7084e25f42c680231041007e35b86ff0b72003c2e080d5002600540308017044e09d400f89e70dae004c00a806104ea003c2dc85c101aa1bfc113801f0876015c2f786b704de2bfc00b82cd01fe112444c80ef0d3600ec01289a702b600a435286090542274c17983db0b1e411c5df8a16805302a4194811e804b16e42e08013002a018411380570d6e09bc57f84490dfe003c06a8017113203bc08d84e10c8a009200fc4e121b5007600086b70b72003c2e080d5002600540308017003a08d411390d90599007600380010202170422486b70dae003c2dc8015002601840778237042e001415e8821003e117c014801d10da1632014c013002a018410b86b701de0cac0754025815200f41948a80803f015c11888e70df20ecc05291230b95001e00086b70b72003c2e080d500260054030801711320b3c16a8217046a001c00f86f30c1a1be41d98866803f16e400785c101aa004c00a8061002e1adc44c82d50dfe0f0407787670152023a003c5b9001e170406a8013002a018400b8023021603f405e40018026005403085b90b82003c05d85df01de035400b86bf011200541a68d8d06860c94009815300c2177c2e084b50b72003c06a8017113203bc1df8601003e0b0c15c81650002021c05f8113018202b48f083670f661eac3a6879f005a05bc003850919fd007e00980950b72003c2e080d500260054030801701de064c2e085b9002a003c06a801300c2005c300800f0b72170400a88990731005e35886ab037205ca00ac033069244cc0e4801301921c0c2e080ef001e0c0401c8671011100461d18102801f005c009801f002a15b48b585c32582169c008800f068e4b7c0128423083e4afc4b58038804b007c007834725be005400980170ada45ac96085c30b4e004401492bf001a00e2007c0150026005c2b6916b2582170c2d38011001e0094017c01300a500a600a8013002e15b48b592c10b86169c008802587e24afa007c0150026005c2b6916b2582170c2d38011042e003c95f81d307ca01d42dd4011804a005c009801107d500960098089002a005c009856d0b86169c8b58434803319140104015802e004c684801f002e003c0098465002a006426e92df01ea14740128027801a0b543b384170005009600b8019001a1374556801f25be238c3ff801f050202d200cc019002a003c23280170026004433b801f002e003c012851d08e20082012c013068e00e2010c67706ae06345794019802e005400f85690c6a1a2411b828110b100560078465003e005c00c85690c6a1c1c96f851d004204fc88a86890b4e08dc140876b002a031c9684021802e003200cc4db002e004c0298025098e005c00f800f002600841a381f3078610b416682d50dae03fc00c864507ba0314212818b046e1354307825d03ba02b200cc01f068e0f0c36b842d03e6005c00780131332009c00c818b046e183c0ee8088804f02840788c5100e231646fd40218a3a0d5c0104025803e005c007801325be03d428e8644803f004c00f8060804311c400c401f802e003c009801f00422e6c2b682191a124b048b585c323ce04a401b8217046a169c07680290782235401780268043004c00f8089087e479a00fc017004200d40228013004208d4096826f04ea005c684800f003e11941df81410872156c2b58569083a102420d813d06ae00940098066808b004c0108275002e3424007801f08ca01140a084390ad615a420d876700cd01160108017006b004c0088cce8043008411b402f88ea025c05180548043007c0098021002e34241f692c1077e003c5cd856d042e084c0148129006e03b401382c3057a025c05183570241009e00b8013258215b45cd8d09025243e4065800f08ca1a1c15b8415017214741ab92971be239fc7cc900b173a060c01781390bba07f40d04021802e004c684801f07da15a4333853316ce399400b8013258200448d7401f802e004c3858021003e34249608569096a2d9c335864f044604ac8fb803714cd0086009802122ce068a010c01700261c2c68492c1046e2e6c3ac80370256193a00fc01f0026005c9608d090e160084667813b0ad606da010c01f0026005c9608d090e1600d40108bf1008a04ac01340458026342411b8037802615b410b84750251008600f8013002e4b046848021019500d600b82370053004c9608b9b0ada085c0e185c300521762013c64f0cd600862b584dd235d007e00980171a12034c0a0856d046e034c2ef8017002634240a0856d0a8200848f3800f027603ec01c8699062a0d0438b805b0a3d005e2e08017003e1aec2dc8026802f007c35786b7002e004c1a4834300c2034c2ef803508761e5436c4035802601842ef80d30ee2105c1f8401f802e004c01a817b0072005c0d48013006a13740bd89e701de2c5c1ef85c10876459c11b8217006e01142a4830107761c0c00e801f025e01844108bf117b607341798155064d011600b81a901de004c01a84dd02f62c5c01b89e701b20734046804187a2)) (q (ReplayFast.packedGroup 5 0x15a40c04015800a000c000801525f208d400c856b07a2006c91f809114ce0a048ac86eb10e6024a00dc00100262b2c001808b001e34447988a49033a287200cc2350b124be40358001001e004c5b3916b00320184119869304fe0dbc1b682d5008606aa00cc0010026170c8b5800f14ce0a04439870b0cd612bc322801c802b003c6378005000600040098d09258208dc5cd856d042e0f042e1801b09721b5400a80190e12216c00e8425008100760018001260e008200cc0010026170c2d381b100060dc400c81c510b6066c2808020802b005403040198002004c2e185a703624b040018371038a028c28080188037000c000800f002612bc335870b06da1e62002c677001e190400085690c5219e438380050e0e004c5b392c1046e02cc00ac1df0251001603592f90b120654119809d0871000e000800f00264b04001834102ba344454f856b0ad215b400280390292023c11b83d105e607cc02e40058006004c000834102ba2a7c2b6856925be2ab4030826925b1000e009800300c20d1c1e186d30daa4b7c0f980011a12003c2698005083a109405b80af0106056403c846b029212e2002c00100263424001806125be134c1a383c30daa07cc0078149000a056484f88bf19090016009800300c20d1c0008d0925be134c0a4803907861b5c36a9189001e106c28b8ce3000a15b410b85c3021a062496a84b8800b000426980130072003c76e81070599000e14080030a2e109420f841b0002004c684800f000a16b400a8b9b0ada04a200acf3100264b046848edd0ad2003431a916b0b8619040de83f100bd001600780131e62000c20d8439083e00046848199033e001400a827108a61bbc16840158006107c20d8439033e0014212800f002a013c08640158006067c20f841b08720014533818e800b004c000800f173615b411a8217056e45ac343808907d612941f840038002004c684800f000a0054001856d22d60a040948037046a085c0e48097063e056421182c5056e0fc43de8a4b0d0d000e00080150006005e009805307e1000e0008013001e005c2e185a722d613640068149068e1c2c798866b07ae129c00d80030e22009a00dc00102e1005e2b4800f0f7a01ec000801300720c941a381171e62021c08980c301c60e6408c860b02be006a00ac001000a06bc13a8277001e00bc00385690ada10b40d6843b0762056c04d813d11163cc416889ad0ece2b04009816d18ed001e000801301f100160098b670ad606d2000c00f002616e42e080d5002a018400b80010dbe01fc5568227180a029c00980010dbe003c00a868d0b72170444c80d500c2005c357891300fe) (q (ReplayFast.packedGroup 3 0x4c0298005001e005446a84a5000200345e980130112001c2228af11616185c584809906b21b0c03040078026003c0008005000e003400a8bd3000603a4044802b0062002430b833900960264005401580262b2c0008acf0dea02240028007001a003c00a915900c202642704015800600045678ac713b21e840234007800e00040078013002202b2003c013028d001600a8187000a075c0034015830e003c002800100264b0409981310ad615b44388abb046e0f4435a82f2800b000400b80030002003c00292f7169e12ec37281ad0876018c0668237002a02e41e0841b00ed005621a81ac800b00040078005002a) (ReplayFast.packedGroup 1 0x800f0026001c0088007000a0004007800d0026136401c8003010e02fc06180c101c628fc8c5881302260cec01f40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33142 : (runProg 6 (evenMask 217) (s33142,get4 s33142 0) p33142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,(R Z7631 u116 116),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z6182,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6847 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4118 u76 76),Z7814,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5660,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2146,(R Z6339 u116 116),Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z6989 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4806 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5859 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2345,Z6567,Z2345,Z2345⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z695,(R Z4999 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6043,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,Z7296,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7656 u92 92),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5381 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1968 102),Z6212,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2989 u26 26),(R (R Z6878 u68 68) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z264,Z4534,Z264,Z264⟩,⟨(R Z1260 u26 26),Z5715,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2212,Z6447,Z2212,Z2212⟩,⟨(R Z3199 u54 54),Z7033,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z518 15),Z4858,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5956 u68 68),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R Z7190 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z717,(R (R (R Z5047 u48 48) u76 76) u112 112),Z717,Z717⟩,⟨Z1789,Z6079,Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6756 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z7361,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,Z7692,(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5450 u48 48) u112 112),Z1032,Z1032⟩,⟨(R u40 Z2037 40),(R Z6248 u92 92),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3050 127),Z6912,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4714 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2244,(R (R Z6482 u92 92) u116 116),Z2244,Z2244⟩,⟨(R u63 Z3232 63),(R Z7070 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,(R (R Z4898 u48 48) u112 112),Z585,Z585⟩,⟨(R u90 Z1532 90),(R Z5991 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2526 113),Z6670,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7223,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z739 15),Z5125,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u40 Z1819 40),Z6108,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6785 u68 68),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3639,Z7443,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7729,(R u1 Z104 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5601 u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2122,(R Z6302 u92 92),Z2122,Z2122⟩,⟨Z3089,(R Z6943 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u40 Z368 40),Z4758,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1366,(R (R Z5832 u48 48) u112 112),Z1366,Z1366⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6535,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),(R Z7114 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z6016 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2545 49),(R Z6714 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7245 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z757 79),(R Z5173 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1837 40),Z6146,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2855,(R (R Z6824 u68 68) u92 92),Z2855,Z2855⟩,⟨Z3694,(R Z7483 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7638 u92 92),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),Z6192,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z6852 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4186,Z7839,(R u65 Z221 65)⟩,⟨(R u88 Z1217 88),Z5671,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,⟨(R u127 Z3152 127),Z6996,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4828,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R (R Z5869 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2355,Z6580,Z2355,Z2355⟩,⟨(R u127 Z3299 127),Z7159,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z703,(R Z5007 u76 76),Z703,Z703⟩,⟨(R Z1735 u38 38),(R Z6056 u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6740 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R Z7332 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7663 u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1977,Z6219,Z1977,Z1977⟩,⟨(R u90 Z2995 90),Z6885,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4576 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1267 90),(R Z5735 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2219,(R Z6454 u92 92),Z2219,Z2219⟩,⟨(R Z3203 u54 54),Z7042,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),Z4866,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z5962 u68 68),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z7196,Z3357,Z3357⟩⟩,⟨⟨Z721,(R (R (R Z5053 u48 48) u76 76) u112 112),Z721,Z721⟩,⟨Z1799,Z6087,Z1799,Z1799⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6761 u68 68) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3613,Z7422,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7697,(R u65 Z69 65)⟩,⟨Z1064,(R (R Z5469 u48 48) u112 112),Z1064,Z1064⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z6256,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u127 Z3061 127),Z6919,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4736 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1334 90),Z5781,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2251,(R Z6492 u92 92),Z2251,Z2251⟩,⟨(R u63 Z3238 63),(R Z7079 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,(R Z4908 u76 76),Z590,Z590⟩,⟨(R u90 Z1539 90),(R Z5996 u68 68),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2531 113),(R Z6679 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R Z7228 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z744 79),Z5136,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1824 40),(R Z6122 u92 92),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2815 63),(R Z6807 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,Z7452,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,Z7755,(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z5615,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,Z6970,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z393 88),Z4763,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1389 u92 92),(R Z5841 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2304,Z6540,Z2304,Z2304⟩,⟨(R u127 Z3259 127),Z7119,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4953 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z6026 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6721 u68 68),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3500,Z7253,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),(R Z5177 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6155,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6829 u68 68),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3701,(R Z7574 u92 92),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7643 u92 92),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z5366 u86 86) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1913,Z6198,Z1913,Z1913⟩,⟨Z2965,(R Z6859 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4354 u48 48) u112 112),(R Z7850 u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5694 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2154,Z6431,Z2154,Z2154⟩,⟨(R u127 Z3163 127),Z7008,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,Z4837,Z472,Z472⟩,⟨Z1481,Z5882,Z1481,Z1481⟩,⟨(R (R Z2370 u38 38) u48 48),Z6588,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3319,(R Z7164 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z708,(R (R (R Z5017 u48 48) u76 76) u112 112),Z708,Z708⟩,⟨(R u102 Z1751 102),Z6064,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2669 u20 20),(R (R Z6745 u68 68) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3572,(R Z7338 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7677 u92 92),(R u1 Z37 1)⟩,⟨Z962,(R (R (R Z5412 u48 48) u86 86) u112 112),Z962,Z962⟩,⟨Z2016,(R Z6224 u116 116),Z2016,Z2016⟩,⟨(R u90 Z3006 90),Z6896,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z284,(R (R (R Z4657 u48 48) u106 106) u112 112),Z284,Z284⟩,⟨Z1277,(R (R Z5743 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2230,(R Z6470 u92 92),Z2230,Z2230⟩,⟨(R u118 Z3214 118),Z7052,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4878,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z5970 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6655,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z7201,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z728 15),(R Z5078 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R Z6092 u116 116),Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6769 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z7429 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7709 u116 116),Z88⟩,⟨(R Z1072 u86 86),(R (R Z5503 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2084,Z6272,Z2084,Z2084⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4741 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5788,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2258,Z6504,Z2258,Z2258⟩,⟨(R u63 Z3247 63),(R Z7104 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4919 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6006 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6691 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7234 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z5145,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1829 40),Z6128,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2837 127),(R Z6812 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,Z7464,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z159,(R Z3973 u76 76),(R Z7760 u116 116),Z159⟩,⟨(R u88 Z1158 88),(R Z5636 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨(R Z3118 u116 116),(R Z6974 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4787 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1400,Z1400⟩,⟨Z2321,Z6551,Z2321,Z2321⟩,⟨Z3264,(R Z7125 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z682,(R Z4964 u76 76),Z682,Z682⟩,⟨(R Z1655 u92 92),Z6032,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2576 113),(R Z6726 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3506,Z7278,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5188 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6160 u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2920 49),(R Z6835 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3718,Z7587,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R Z7648 u92 92),(R u65 Z21 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z5375 u86 86) u106 106),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u102 Z1957 102),Z6203,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2979,(R (R Z6871 u68 68) u116 116),Z2979,Z2979⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨Z1254,(R (R Z5704 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2189,(R Z6439 u116 116),Z2189,Z2189⟩,⟨Z3175,Z7027,Z3175,Z3175⟩⟩,⟨⟨(R u90 Z491 90),Z4848,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1492,Z5939,Z1492,Z1492⟩,⟨Z2384,Z6600,Z2384,Z2384⟩,⟨Z3325,Z7175,Z3325,Z3325⟩⟩,⟨⟨Z713,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z713,Z713⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨(R Z2673 u20 20),(R (R Z6752 u68 68) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3579,Z7349,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R (R Z7682 u92 92) u116 116),(R u1 Z41 1)⟩,⟨Z1023,Z5431,Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z6234,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6905 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4680 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1320 90),Z5762,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2238,(R Z6475 u92 92),Z2238,Z2238⟩,⟨(R u118 Z3220 118),Z7060,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z579,(R Z4887 u106 106),Z579,Z579⟩,⟨Z1520,(R (R Z5984 u68 68) u92 92),Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z6660,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z5087 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,Z6100,Z1814,Z1814⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6780 u68 68),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3632,Z7436,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7723,(R u1 Z92 1)⟩,⟨Z1082,(R (R Z5594 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2107,(R Z6282 u116 116),Z2107,Z2107⟩,⟨Z3084,Z6938,Z3084,Z3084⟩⟩,⟨⟨Z354,(R Z4748 u76 76),Z354,Z354⟩,⟨Z1343,(R Z5821 u106 106),Z1343,Z1343⟩,⟨Z2276,(R Z6522 u116 116),Z2276,Z2276⟩,⟨(R u127 Z3251 127),(R Z7109 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4941 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6012 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6706 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,Z7239,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5153 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1833,Z6135,Z1833,Z1833⟩,⟨(R u127 Z2847 127),(R (R Z6819 u68 68) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,Z7475,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4034 u48 48) u112 112),(R Z7767 u116 116),(R Z166 u20 20)⟩,⟨Z1167,(R (R Z5648 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2142,Z6334,Z2142,Z2142⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6979 u92 92) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4797 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5851 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2340,(R Z6558 u116 116),Z2340,Z2340⟩,⟨(R u63 Z3269 63),Z7133,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R Z4991 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6731 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3531,Z7286,Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z5317 u86 86),Z811,Z811⟩,⟨Z1891,Z6172,Z1891,Z1891⟩,⟨(R u49 Z2930 49),(R Z6842 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3725,Z7611,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7633 u92 92),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z6848 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4146,Z7833,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5661,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2147,(R Z6402 u92 92),Z2147,Z2147⟩,⟨(R u63 Z3139 63),Z6991,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4809 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,(R (R Z5863 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨(R u127 Z3294 127),Z7148,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z696,(R Z5000 u76 76),Z696,Z696⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6737 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7299,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R (R Z7657 u92 92) u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6215,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R Z2990 u26 26),(R Z6880 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z268,(R (R Z4538 u48 48) u112 112),Z268,Z268⟩,⟨(R u90 Z1262 90),Z5716,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2214,Z6448,Z2214,Z2214⟩,⟨Z3200,(R Z7035 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R Z4861 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,(R Z5958 u68 68),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6615,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩,⟨⟨Z718,(R Z5050 u76 76),Z718,Z718⟩,⟨Z1796,Z6080,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6758 u68 68),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3594,Z7387,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7693,(R u65 Z66 65)⟩,⟨Z1039,(R (R Z5460 u48 48) u112 112),Z1039,Z1039⟩,⟨(R u40 Z2040 40),Z6250,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3051 127),Z6913,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4718 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1331 90),(R Z5772 u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2245,(R (R Z6484 u92 92) u116 116),Z2245,Z2245⟩,⟨(R u63 Z3234 63),Z7071,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,(R (R Z4899 u48 48) u112 112),Z586,Z586⟩,⟨(R u90 Z1533 90),(R Z5992 u68 68),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2527 113),Z6672,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,(R Z7224 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z741 15),Z5128,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6787 u68 68),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,⟨Z3641,Z7445,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7731 u116 116),(R u65 Z126 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5604 u48 48) u112 112),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2125,(R Z6304 u92 92),Z2125,Z2125⟩,⟨Z3091,Z6945,Z3091,Z3091⟩⟩,⟨⟨(R u40 Z371 40),Z4760,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1382,(R (R Z5833 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2295,Z6536,Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4949 u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R Z6018 u68 68) u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6716 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7247,Z3495,Z3495⟩⟩,⟨⟨Z758,(R (R (R Z5174 u48 48) u106 106) u112 112),Z758,Z758⟩,⟨Z1838,Z6148,Z1838,Z1838⟩,⟨Z2859,(R (R Z6825 u68 68) u92 92),Z2859,Z2859⟩,⟨Z3696,Z7485,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R Z7639 u92 92),(R u1 Z8 1)⟩,⟨Z864,(R Z5360 u86 86),Z864,Z864⟩,⟨(R u102 Z1905 102),Z6194,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R (R Z6853 u68 68) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4263 u86 86),(R Z7841 u116 116),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R (R Z5683 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨(R u127 Z3153 127),Z6997,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4834 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R (R Z5870 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2358,Z6583,Z2358,Z2358⟩,⟨(R Z3316 u112 112),(R Z7160 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z704,(R (R (R Z5008 u48 48) u76 76) u112 112),Z704,Z704⟩,⟨Z1736,Z6060,Z1736,Z1736⟩,⟨(R Z2645 u116 116),(R Z6742 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3559,(R Z7333 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7666 u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R Z5406 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1978 40),Z6220,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u90 Z2998 90),(R Z6889 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z275,(R Z4621 u106 106),Z275,Z275⟩,⟨(R u90 Z1268 90),(R Z5736 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2223,(R Z6456 u92 92),Z2223,Z2223⟩,⟨(R u118 Z3208 118),Z7047,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4867,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z5964 u68 68),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z7197,Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z5075 u86 86),Z722,Z722⟩,⟨Z1800,Z6088,Z1800,Z1800⟩,⟨(R u113 Z2738 113),(R Z6763 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7423 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7701,(R u65 Z70 65)⟩,⟨Z1065,(R (R Z5484 u48 48) u112 112),Z1065,Z1065⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6258,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u127 Z3062 127),(R Z6920 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4738 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5783 u48 48) u112 112),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2252,Z6494,Z2252,Z2252⟩,⟨(R u63 Z3239 63),Z7081,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4910 u76 76),Z618,Z618⟩,⟨Z1542,(R Z5998 u68 68),Z1542,Z1542⟩,⟨(R u113 Z2532 113),(R Z6680 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z7229 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),Z5138,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1825 40),(R Z6124 u92 92),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2821 63),(R Z6808 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3647,Z7453,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7756 u116 116),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z5627,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),Z6311,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,(R Z6971 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4764 u48 48) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1390 u92 92),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2312,Z6546,Z2312,Z2312⟩,⟨(R u127 Z3260 127),Z7120,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,(R Z4954 u76 76),Z669,Z669⟩,⟨(R u88 Z1646 88),(R Z6027 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6722 u68 68),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3501,(R Z7254 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5179 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6156,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6830 u68 68),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3703,(R Z7577 u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7644 u92 92),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5369 u48 48) u86 86) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1923,Z6199,Z1923,Z1923⟩,⟨Z2971,(R (R Z6860 u68 68) u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z237 65),Z4423,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5698 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2155,Z6434,Z2155,Z2155⟩,⟨(R u127 Z3164 127),Z7022,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4838,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1482,Z5918,Z1482,Z1482⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6590 u116 116),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3320,Z7166,Z3320,Z3320⟩⟩,⟨⟨Z709,(R Z5019 u76 76),Z709,Z709⟩,⟨(R u102 Z1757 102),Z6066,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2670 u20 20),(R Z6747 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3575,(R Z7339 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7678 u92 92),(R u1 Z38 1)⟩,⟨Z969,(R (R (R Z5413 u48 48) u86 86) u112 112),Z969,Z969⟩,⟨Z2022,Z6230,Z2022,Z2022⟩,⟨(R u90 Z3009 90),Z6897,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1280,(R (R Z5747 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2235,(R Z6471 u92 92),Z2235,Z2235⟩,⟨Z3215,(R Z7056 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4879 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,(R Z5972 u68 68),Z1514,Z1514⟩,⟨(R u49 Z2512 49),Z6656,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3380,(R Z7215 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1811,Z6097,Z1811,Z1811⟩,⟨(R u113 Z2745 113),(R Z6773 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R Z7430 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7718,(R u1 Z89 1)⟩,⟨(R Z1074 u86 86),(R (R Z5504 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,Z6274,Z2095,Z2095⟩,⟨Z3073,(R Z6934 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4744 u76 76) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1339 90),(R Z5817 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2262,Z6510,Z2262,Z2262⟩,⟨(R u127 Z3248 127),Z7106,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4937 u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6692 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R (R Z7235 u92 92) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),Z5146,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1830 40),Z6130,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2840 127),(R Z6814 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,(R Z7465 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3975 u76 76),Z7762,(R Z162 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5639 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,Z6320,Z2139,Z2139⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6976 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4788 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨Z2326,Z6552,Z2326,Z2326⟩,⟨(R u63 Z3265 63),Z7127,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z686,(R Z4979 u76 76),Z686,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6727 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,Z7279,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5189 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z6166,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,(R Z7594 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7649 u92 92) u116 116),(R u65 Z22 65)⟩,⟨Z917,(R Z5377 u86 86),Z917,Z917⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6204,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2982,(R Z6873 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z247,(R (R Z4497 u48 48) u112 112),Z247,Z247⟩,⟨(R Z1256 u26 26),Z5707,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2191,(R Z6440 u116 116),Z2191,Z2191⟩,⟨Z3177,(R Z7028 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z502 90),Z4849,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1494,(R Z5942 u116 116),Z1494,Z1494⟩,⟨(R u102 Z2394 102),Z6607,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3326,(R Z7176 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z714,(R (R Z5040 u76 76) u106 106),Z714,Z714⟩,⟨Z1783,Z6071,Z1783,Z1783⟩,⟨Z2700,(R Z6753 u68 68),Z2700,Z2700⟩,⟨Z3581,(R Z7350 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R Z7684 u92 92),(R u1 Z42 1)⟩,⟨Z1025,Z5432,Z1025,Z1025⟩,⟨(R Z2028 u104 104),Z6242,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z6906,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4694 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1321 90),Z5763,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2240,(R Z6476 u92 92),Z2240,Z2240⟩,⟨(R u118 Z3221 118),Z7062,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z580,(R (R Z4890 u48 48) u112 112),Z580,Z580⟩,⟨(R u90 Z1527 90),(R Z5986 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2520 49),(R Z6662 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3418,Z7219,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5098 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,Z6102,Z1815,Z1815⟩,⟨(R u118 Z2790 118),(R (R Z6781 u68 68) u92 92),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3633,Z7439,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7724 u116 116),(R u1 Z100 1)⟩,⟨Z1084,Z5595,Z1084,Z1084⟩,⟨Z2108,Z6290,Z2108,Z2108⟩,⟨Z3085,Z6940,Z3085,Z3085⟩⟩,⟨⟨(R u40 Z360 40),(R Z4749 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1344,Z5823,Z1344,Z1344⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6524 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7110 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4942 u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6013 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z6707 u116 116),Z2541,Z2541⟩,⟨Z3488,Z7240,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),Z5155,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z6136,Z1834,Z1834⟩,⟨(R u127 Z2849 127),(R (R Z6820 u68 68) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3689,Z7479,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4059 u76 76) u86 86),(R Z7788 u116 116),(R Z167 u20 20)⟩,⟨Z1168,(R (R Z5649 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2143,Z6335,Z2143,Z2143⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6981 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4798 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5853 u48 48) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2342,(R Z6559 u116 116),Z2342,Z2342⟩,⟨(R u63 Z3271 63),(R Z7134 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R (R Z4995 u76 76) u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6039,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6732 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3534,(R Z7287 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),Z6174,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6843 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3726,Z7622,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7634 u92 92),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5353 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),(R Z6188 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),(R Z6850 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4158,Z7836,(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5667,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2148,(R Z6404 u92 92),Z2148,Z2148⟩,⟨(R u63 Z3140 63),Z6993,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,(R (R Z5864 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2348,Z6571,Z2348,Z2348⟩,⟨(R u127 Z3295 127),Z7151,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z697,(R Z5001 u76 76),Z697,Z697⟩,⟨(R Z1733 u38 38),Z6052,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6738 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,Z7306,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R Z7659 u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z949 84),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6216,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R Z2991 u26 26),(R (R Z6882 u68 68) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z269 u38 38),Z4550,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1264 90),(R (R Z5728 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2217,(R Z6450 u92 92),Z2217,Z2217⟩,⟨(R Z3201 u54 54),Z7040,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z524 15),Z4863,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,(R Z5959 u68 68),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6616,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,Z7192,Z3353,Z3353⟩⟩,⟨⟨Z719,(R (R (R Z5051 u48 48) u76 76) u112 112),Z719,Z719⟩,⟨Z1797,Z6083,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6759 u68 68),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3595,Z7412,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7694 u116 116),(R u65 Z67 65)⟩,⟨Z1046,Z5462,Z1046,Z1046⟩,⟨(R u40 Z2049 40),Z6252,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3056 127),(R Z6914 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4730,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1332 90),(R (R Z5775 u48 48) u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2246,(R Z6490 u92 92),Z2246,Z2246⟩,⟨(R u63 Z3235 63),Z7074,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z587,(R (R Z4900 u48 48) u112 112),Z587,Z587⟩,⟨Z1536,(R Z5994 u68 68),Z1536,Z1536⟩,⟨(R u113 Z2529 113),Z6675,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z7226,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5134 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z6112,Z1822,Z1822⟩,⟨Z2806,(R Z6789 u68 68),Z2806,Z2806⟩,⟨Z3642,Z7448,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7738 u116 116),(R u65 Z127 65)⟩,⟨Z1129,(R Z5610 u106 106),Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6306,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3092,Z6960,Z3092,Z3092⟩⟩,⟨⟨(R Z374 u24 24),(R Z4761 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1387,(R (R Z5834 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2300,Z6538,Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R Z7117 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4950 u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R (R Z6019 u68 68) u116 116),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7251,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z759 15),(R Z5175 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1846,Z6151,Z1846,Z1846⟩,⟨(R u40 Z2865 40),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3697,(R Z7487 u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R (R Z7640 u92 92) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5361 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1906 102),Z6195,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),(R Z6855 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4270 u86 86),(R Z7843 u116 116),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5688 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2152,Z6420,Z2152,Z2152⟩,⟨(R u127 Z3154 127),(R Z6998 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4835,Z455,Z455⟩,⟨Z1479,(R (R Z5871 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2367,Z6584,Z2367,Z2367⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩,⟨⟨Z705,(R Z5010 u76 76),Z705,Z705⟩,⟨(R Z1737 u38 38),Z6062,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2658,(R Z6743 u68 68),Z2658,Z2658⟩,⟨Z3560,(R Z7334 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R Z7673 u92 92),Z35⟩,⟨(R u84 Z953 84),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 Z1981 40),(R Z6222 u116 116),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z3002,Z6890,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4634 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1271 90),(R Z5737 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2224,(R Z6460 u92 92),Z2224,Z2224⟩,⟨(R u118 Z3211 118),Z7048,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4876 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z5966 u68 68),Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z6627,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩,⟨⟨Z723,(R Z5076 u86 86),Z723,Z723⟩,⟨Z1801,(R Z6090 u116 116),Z1801,Z1801⟩,⟨(R u113 Z2739 113),(R (R Z6767 u68 68) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z7424 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R Z7702 u116 116),(R u65 Z71 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u48 48),Z6260,(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48)⟩,⟨(R u127 Z3063 127),Z6921,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4739 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5784 u48 48) u112 112),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2256,Z6496,Z2256,Z2256⟩,⟨(R u63 Z3242 63),Z7096,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4914 u76 76) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1545 90),(R Z5999 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),Z6688,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7230 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R Z5141 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1826,Z6126,Z1826,Z1826⟩,⟨(R u63 Z2826 63),(R Z6809 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,Z7460,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3903,Z7758,(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),(R (R Z5628 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6312,Z2135,Z2135⟩,⟨Z3100,(R Z6972 u92 92),Z3100,Z3100⟩⟩,⟨⟨Z406,Z4766,Z406,Z406⟩,⟨(R Z1392 u92 92),(R Z5844 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2318,Z6547,Z2318,Z2318⟩,⟨(R u127 Z3261 127),Z7123,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,(R Z4955 u76 76),Z671,Z671⟩,⟨(R u88 Z1647 88),(R Z6028 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6723 u68 68),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3503,Z7256,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5183 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6158 u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6833 u68 68),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3706,Z7584,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7646 u92 92),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),(R Z5370 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1955 102),Z6200,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2976,(R Z6862 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z238 65),Z4426,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R (R Z5702 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2156,Z6436,Z2156,Z2156⟩,⟨(R u127 Z3165 127),Z7023,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4842 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1483,Z5922,Z1483,Z1483⟩,⟨(R u102 Z2382 102),(R Z6591 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3321,Z7169,Z3321,Z3321⟩⟩,⟨⟨Z710,(R (R (R Z5032 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨(R Z1762 u106 106),Z6067,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),(R Z6749 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3577,(R Z7342 u92 92),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R (R Z7679 u92 92) u116 116),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2024 u104 104),Z6231,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3012 u106 106),Z6900,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1287,(R (R Z5748 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2236,(R Z6472 u92 92),Z2236,Z2236⟩,⟨(R u118 Z3217 118),Z7057,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4884 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1515,(R Z5978 u68 68),Z1515,Z1515⟩,⟨(R u49 Z2514 49),Z6658,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7216,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z5085 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z6098,Z1812,Z1812⟩,⟨(R u118 Z2781 118),(R Z6775 u68 68),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3619,(R Z7433 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7719,(R u1 Z90 1)⟩,⟨Z1075,(R (R Z5505 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2096,Z6276,Z2096,Z2096⟩,⟨Z3075,Z6935,Z3075,Z3075⟩⟩,⟨⟨Z349,(R Z4746 u76 76),Z349,Z349⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5818 u106 106),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R Z2263 u48 48),Z6512,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3249 127),(R Z7107 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4939 u76 76) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6698,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z7237 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),(R Z5150 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1831 40),Z6131,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2841 127),(R Z6817 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,Z7467,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3978,(R Z7763 u116 116),(R Z164 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5643 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,Z6326,Z2140,Z2140⟩,⟨(R Z3120 u92 92),(R Z6977 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4789 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1404,Z1404⟩,⟨Z2327,Z6555,Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R Z4981 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6035,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R (R Z6728 u68 68) u116 116),Z2594,Z2594⟩,⟨Z3527,Z7282,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z792 79),Z5190,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,Z6167,Z1885,Z1885⟩,⟨(R u49 Z2927 49),(R Z6838 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3721,Z7596,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R Z7651 u92 92),(R u65 Z24 65)⟩,⟨Z934,(R (R (R Z5378 u48 48) u86 86) u112 112),Z934,Z934⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6210,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R Z2987 u26 26),(R Z6874 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z255,(R (R Z4498 u48 48) u112 112),Z255,Z255⟩,⟨(R Z1257 u26 26),(R Z5710 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2203,Z6445,Z2203,Z2203⟩,⟨Z3196,Z7030,Z3196,Z3196⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4855 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1495,(R Z5954 u68 68),Z1495,Z1495⟩,⟨(R (R Z2397 u106 106) u112 112),Z6608,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3327,Z7177,Z3327,Z3327⟩⟩,⟨⟨Z715,(R (R Z5041 u76 76) u106 106),Z715,Z715⟩,⟨Z1786,Z6072,Z1786,Z1786⟩,⟨(R u49 Z2712 49),(R Z6754 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3585,Z7356,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R (R Z7686 u92 92) u116 116),(R u1 Z43 1)⟩,⟨Z1026,Z5441,Z1026,Z1026⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z6907,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4696 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1322 90),(R (R Z5764 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2241,(R Z6478 u92 92),Z2241,Z2241⟩,⟨(R u118 Z3223 118),(R Z7065 u116 116),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z581,(R (R Z4894 u48 48) u112 112),Z581,Z581⟩,⟨Z1529,(R Z5988 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R Z6663 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7221,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),Z5116,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,Z6104,Z1817,Z1817⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6782 u68 68),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3635,Z7440,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,Z7726,(R u1 Z101 1)⟩,⟨Z1093,Z5596,Z1093,Z1093⟩,⟨Z2109,Z6291,Z2109,Z2109⟩,⟨Z3086,Z6941,Z3086,Z3086⟩⟩,⟨⟨Z364,(R Z4750 u76 76),Z364,Z364⟩,⟨Z1355,(R (R Z5824 u48 48) u112 112),Z1355,Z1355⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6532,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7112 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4944 u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6014 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6708 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),Z5156,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1835 40),Z6139,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2850 127),(R (R Z6821 u68 68) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3690,(R Z7480 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4094 u76 76) u106 106),Z7793,Z194⟩,⟨Z1171,Z5653,Z1171,Z1171⟩,⟨Z2144,Z6336,Z2144,Z2144⟩,⟨Z3124,Z6987,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5857 u48 48) u112 112),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2343,(R Z6560 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,(R Z4997 u76 76),Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6040,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6733 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7289,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z6175,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6844 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3727,Z7626,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R Z7637 u92 92),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5356 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),Z6190,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),(R Z6851 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4174 u48 48) u112 112),(R Z7837 u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R (R Z5668 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2149,Z6410,Z2149,Z2149⟩,⟨(R u127 Z3151 127),Z6995,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R (R Z5865 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2354,Z6572,Z2354,Z2354⟩,⟨(R u127 Z3297 127),Z7158,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,(R Z5002 u76 76),Z702,Z702⟩,⟨(R Z1734 u38 38),(R Z6054 u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6739 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,Z7331,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7662 u92 92),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R (R Z5401 u86 86) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6218,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2992,Z6884,Z2992,Z2992⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4574 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1265 90),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2218,(R Z6452 u92 92),Z2218,Z2218⟩,⟨(R Z3202 u54 54),(R Z7041 u92 92),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4864 u48 48) u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1502,(R Z5960 u68 68),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,Z7194,Z3355,Z3355⟩⟩,⟨⟨Z720,(R (R (R Z5052 u48 48) u76 76) u112 112),Z720,Z720⟩,⟨Z1798,Z6084,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6760 u68 68),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3596,Z7415,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,Z7696,(R u65 Z68 65)⟩,⟨Z1063,Z5465,Z1063,Z1063⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),Z6254,(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨(R u127 Z3057 127),Z6916,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4735 u76 76) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1333 90),(R (R Z5779 u48 48) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2250,(R Z6491 u92 92),Z2250,Z2250⟩,⟨(R u63 Z3237 63),Z7078,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,Z4903,Z588,Z588⟩,⟨(R u90 Z1538 90),(R Z5995 u68 68),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2530 113),Z6676,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7227 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),Z5135,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1823 40),Z6120,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2814 63),(R Z6792 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z7449,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7754,(R u65 Z128 65)⟩,⟨Z1141,(R (R Z5613 u48 48) u112 112),Z1141,Z1141⟩,⟨(R Z2131 u106 106),Z6308,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3093,Z6961,Z3093,Z3093⟩⟩,⟨⟨(R u88 Z382 88),Z4762,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1388 u92 92),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2303,Z6539,Z2303,Z2303⟩,⟨(R u127 Z3258 127),Z7118,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4951 u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R (R Z6020 u68 68) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6720 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,Z7252,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R Z5176 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6152,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u40 Z2876 40),(R (R Z6828 u68 68) u92 92),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3699,(R Z7568 u92 92),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3747,(R Z7642 u92 92),(R u1 Z11 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5363 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1911,Z6196,Z1911,Z1911⟩,⟨Z2961,(R Z6857 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4298 u48 48) u86 86) u112 112),Z7845,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2153,Z6428,Z2153,Z2153⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4836,Z459,Z459⟩,⟨Z1480,Z5872,Z1480,Z1480⟩,⟨(R (R Z2369 u38 38) u48 48),Z6587,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3318,Z7163,Z3318,Z3318⟩⟩,⟨⟨Z707,(R (R Z5014 u76 76) u106 106),Z707,Z707⟩,⟨(R u102 Z1750 102),Z6063,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,(R Z6744 u68 68),Z2664,Z2664⟩,⟨Z3561,(R Z7335 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R Z7674 u92 92),(R u1 Z36 1)⟩,⟨Z961,(R Z5410 u86 86),Z961,Z961⟩,⟨Z2015,(R Z6223 u116 116),Z2015,Z2015⟩,⟨(R u90 Z3004 90),Z6895,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4636 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1274,(R (R Z5739 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2229,(R Z6464 u92 92),Z2229,Z2229⟩,⟨(R u118 Z3212 118),Z7049,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4877,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R Z5968 u68 68),Z1509,Z1509⟩,⟨(R u49 Z2510 49),Z6628,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z7199 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),(R Z5077 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R Z6091 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6768 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z7426 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3863,Z7708,(R Z87 u68 68)⟩,⟨(R Z1071 u86 86),Z5494,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z3068,Z6922,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4740 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5785 u48 48) u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2257,Z6500,Z2257,Z2257⟩,⟨(R u63 Z3244 63),Z7097,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1550 u86 86),(R Z6000 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),(R Z6690 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7233 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5144 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,Z6127,Z1828,Z1828⟩,⟨(R u127 Z2834 127),(R Z6810 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,Z7463,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z152,Z3955,Z7759,Z152⟩,⟨(R u88 Z1156 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2137,Z6314,Z2137,Z2137⟩,⟨Z3109,(R Z6973 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z408 1),(R Z4786 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R Z5845 u106 106),Z1393,Z1393⟩,⟨Z2319,Z6548,Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z7124,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z676,(R (R (R Z4962 u48 48) u76 76) u112 112),Z676,Z676⟩,⟨(R u88 Z1652 88),Z6031,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2575 113),(R Z6725 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,(R Z7262 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5187 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6159 u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2912,(R Z6834 u68 68),Z2912,Z2912⟩,⟨Z3707,(R Z7585 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R Z7647 u92 92),(R u65 Z20 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5371 u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6202,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2977,(R Z6870 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),Z4466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,(R (R Z5703 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2162,(R Z6438 u116 116),Z2162,Z2162⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4845 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1491,Z5935,Z1491,Z1491⟩,⟨(R u102 Z2383 102),(R Z6592 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3324,(R Z7171 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z711,(R (R Z5037 u76 76) u106 106),Z711,Z711⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R Z2672 u20 20),(R Z6751 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3578,Z7343,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z7681 u92 92),(R u1 Z40 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z5415 u86 86),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R Z2025 u104 104),Z6232,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),Z6904,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4678 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1319 90),(R (R Z5749 u48 48) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2237,(R Z6474 u92 92),Z2237,Z2237⟩,⟨(R u118 Z3218 118),Z7058,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z573,(R (R (R Z4885 u48 48) u106 106) u112 112),Z573,Z573⟩,⟨Z1516,(R (R Z5982 u68 68) u92 92),Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6659,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R Z5086 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z6099,Z1813,Z1813⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6778 u68 68),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3620,Z7434,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7722,(R u1 Z91 1)⟩,⟨Z1081,Z5587,Z1081,Z1081⟩,⟨Z2104,Z6280,Z2104,Z2104⟩,⟨Z3082,Z6936,Z3082,Z3082⟩⟩,⟨⟨Z353,(R (R (R Z4747 u48 48) u76 76) u112 112),Z353,Z353⟩,⟨Z1341,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1341,Z1341⟩,⟨(R Z2268 u48 48),Z6520,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u127 Z3250 127),(R Z7108 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4940 u76 76) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6011 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6700,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z7238,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z5152,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1832,Z6132,Z1832,Z1832⟩,⟨(R u127 Z2846 127),(R (R Z6818 u68 68) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,Z7474,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4006,Z7765,(R Z165 u20 20)⟩,⟨(R u88 Z1162 88),(R (R Z5647 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,Z6331,Z2141,Z2141⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6978 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,(R Z5850 u106 106),Z1413,Z1413⟩,⟨Z2338,Z6556,Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7132,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R (R (R Z4987 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6730 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,Z7283,Z3528,Z3528⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5314 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1886,Z6168,Z1886,Z1886⟩,⟨(R u49 Z2929 49),(R Z6839 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3722,Z7604,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7655 u92 92),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z5380 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6211,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R Z2988 u26 26),(R (R Z6875 u68 68) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z261,Z4510,Z261,Z261⟩,⟨(R Z1259 u26 26),(R (R Z5713 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2210,Z6446,Z2210,Z2210⟩,⟨(R Z3198 u54 54),(R Z7031 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨Z1496,(R Z5955 u68 68),Z1496,Z1496⟩,⟨Z2401,Z6611,Z2401,Z2401⟩,⟨Z3328,Z7189,Z3328,Z3328⟩⟩,⟨⟨Z716,(R (R (R Z5043 u48 48) u76 76) u112 112),Z716,Z716⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨(R u49 Z2717 49),(R Z6755 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R Z7359 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7691,(R u1 Z44 1)⟩,⟨Z1027,Z5443,Z1027,Z1027⟩,⟨(R u40 Z2036 40),(R Z6246 u92 92),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3049 127),Z6911,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4710 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1323 90),(R Z5768 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2242,(R Z6480 u92 92),Z2242,Z2242⟩,⟨Z3226,Z7067,Z3226,Z3226⟩⟩,⟨⟨Z582,Z4896,Z582,Z582⟩,⟨Z1530,(R Z5990 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R Z6664 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,Z7222,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5123 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6784 u68 68),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3637,(R Z7441 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z7727 u116 116),(R u1 Z103 1)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5598,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2121,Z6292,Z2121,Z2121⟩,⟨Z3087,Z6942,Z3087,Z3087⟩⟩,⟨⟨(R u40 Z366 40),(R Z4752 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1364,(R (R Z5828 u48 48) u112 112),Z1364,Z1364⟩,⟨(R (R Z2293 u76 76) u112 112),Z6534,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7113 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6015 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6713 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z7244,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5168 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1836 40),Z6140,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2852 127),(R (R Z6823 u68 68) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3691,Z7482,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7795 u116 116),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z5659 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2145,(R Z6338 u116 116),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6988,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4801,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5858 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2344,Z6566,Z2344,Z2344⟩,⟨(R u127 Z3291 127),Z7141,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,(R (R (R Z4998 u48 48) u76 76) u112 112),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6042,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6735 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R Z7291 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5342 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z6176,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6845 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3729,Z7629,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33142 ok33142)
