import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 909828284765110308) (lf 57349)) (node (lf 31338833174537) (lf 8265123208911926280208) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432453) (lf 136347495825454) (lf 5436432453) (lf 5436432453)) (node (lf 16040911015) (lf 882810542942093372) (lf 16040911015) (lf 16040911015))) (node (node (lf 92368171745412) (lf 3227987) (lf 8560172056890246201400) (lf 92368171745412)) (node (lf 3154485265) (lf 116555749425176) (lf 3154485265) (lf 3154485265)) (node (lf 63227757764691) (lf 113254932742208) (lf 63227757764691) (lf 63227757764691)) (node (lf 7449927727) (lf 15570108511) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670533) (lf 1597464) (lf 134153707094086) (lf 117108525670533)) (node (lf 11511308765289750265880) (lf 9298275991627431346204) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1108007568553853078) (lf 8265123247394833252438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 103363220307976) (lf 16577650871) (lf 16577650871))) (node (node (lf 778263) (lf 123156241842248) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 11543248940) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 891794096455729172) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 1098986069003108364) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1062960569982205988) (lf 1335435)) (node (lf 127554691580040) (lf 92363272028184) (lf 127554691580040) (lf 127554691580040)) (node (lf 7315628101) (lf 13825065024) (lf 7315628101) (lf 7315628101)) (node (lf 108807751488355205487591464) (lf 1004423676336767044) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1946296333) (lf 3490145) (lf 127555697705016) (lf 1946296333)) (node (lf 7583834129) (lf 756690506821730332) (lf 7583834129) (lf 7583834129)) (node (lf 120410819158163) (lf 1008926169741606976) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 1099008066416705644) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 107213658914856) (lf 129756331606096) (lf 14429642887)) (node (lf 103916399583387) (lf 100066832859176) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 105012487356424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 127552476479496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1318945) (lf 6198808649475800924176) (lf 1318945) (lf 1318945)) (node (lf 43435608825863) (lf 94565516705836) (lf 43435608825863) (lf 43435608825863)) (node (lf 942181) (lf 107758515421220) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 1062970465587003404) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 103365233573926) (lf 10000343173)) (node (lf 1417261) (lf 12214255640) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 117661971955796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 1044943972181205062) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957261) (lf 3482023) (lf 120958896275516) (lf 5435957261)) (node (lf 1089973376418857106) (lf 116558702215196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 119854284357704) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 7305577260705321746440) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12550643867) (lf 524323) (lf 134156257230956) (lf 12550643867)) (node (lf 68723570860061) (lf 963862685005905960) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 9127583752) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 990873288056143884) (lf 16846250203) (lf 16846250203))) (node (node (lf 1368227) (lf 963849490866225168) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 12214255662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 14966636582) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 107762072190996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 8117459203021131530290) (lf 11208351879)) (node (lf 33538124849165) (lf 1116992771199516696) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965257) (lf 100060390490166) (lf 7583965257) (lf 7583965257)) (node (lf 7584194605) (lf 990906280049344592) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 3416479) (lf 115461874925636) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 85769423749148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 8265123242996786741326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982748884) (lf 1044909887320260616) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914386186389) (lf 15033983072) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 9298140890235679752232) (lf 532543) (lf 532543)) (node (lf 123709890928797) (lf 111057050353676) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 909828284765110284) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88859811120682653817520134) (lf 954842291477479440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 116553870213166) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 1062954527366152242) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 9002947938064399990804) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 1044936275599491108) (lf 155659)) (node (lf 31338833158153) (lf 1134986279256981520) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 117659958689846) (lf 6241738821) (lf 6241738821)) (node (lf 9076870068535266164902) (lf 990895278490615868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3359063) (lf 108863999754296) (lf 2885787659)) (node (lf 7583686697) (lf 1117015860944044056) (lf 7583686697) (lf 7583686697)) (node (lf 63227623530515) (lf 136347495497792) (lf 63227623530515) (lf 63227623530515)) (node (lf 131407344877774) (lf 15839518828) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 116558232961156) (lf 756690503801831452) (lf 115462277578826) (lf 116558232961156)) (node (lf 16644513974) (lf 11274666024) (lf 16644513974) (lf 16644513974)) (node (lf 67626072694859) (lf 1008923971792142422) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 7453376393276635529224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 6778593349) (lf 117659287601196) (lf 6778593349) (lf 6778593349)) (node (lf 12987084341976450695200) (lf 12819005460) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 990902974870536204) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 14764703780) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1134999473395925016) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285802479684) (lf 15033172032) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 136355080093924) (lf 1062957271447494724) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5301739535) (lf 3195235) (lf 8707908139066776682552) (lf 5301739535)) (node (lf 32439284424723) (lf 94568469331996) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 136347495825472) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 846751500762972168) (lf 16443662547) (lf 16443662547))) (node (node (lf 84626873552489231146975240) (lf 13087637548) (lf 9003002014245277368400) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 119858042454056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 860280996443275272) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 9003001974662858768392) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6509830173) (lf 756683906530738192) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 963864884029227052) (lf 56630687948871) (lf 56630687948871)) (node (lf 106994141370981130044981282) (lf 115461539381284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 891794094777729044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3522881) (lf 9002920926362240368678) (lf 1105927)) (node (lf 7315234859) (lf 13825064984) (lf 7315234859) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 119861129461846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819))) (node (node (lf 87970662170760) (lf 3342709) (lf 108864805060676) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 10469900316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 1135030259721961544) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 8707529810309797806088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 1335368) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 1116985074618204200) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 101158828146700) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10773348923201055662114) (lf 9664200720) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 40136939708425) (lf 13825065006) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 882798991828877354) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 7453376399873705295892) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 9002920932959310135346) (lf 13356032135)) (node (lf 12617883818) (lf 119852807749656) (lf 12617883818) (lf 12617883818)) (node (lf 7583965201) (lf 100063074844726) (lf 7583965201) (lf 7583965201)) (node (lf 139104127590573) (lf 14966997074) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3359103) (lf 134153572876356) (lf 14161207443)) (node (lf 35737953558569) (lf 8043735265026314502172) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 1008919573745631310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 6936741458422261956616) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730837) (lf 16913031292) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 1116985074618597416) (lf 1564859) (lf 1564859)) (node (lf 1008927827197329564) (lf 1826828) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719069) (lf 1044936275599491084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1035927981128999074) (lf 7822347307946563190800) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 58829979639883) (lf 136347495432238) (lf 58829979639883) (lf 58829979639883)) (node (lf 1099008067021611204) (lf 891817741928415288) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 127553281785876) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 936856480001851428) (lf 1204357)) (node (lf 7046897705) (lf 85766202163224) (lf 7046897705) (lf 7046897705)) (node (lf 6241738765) (lf 138550679928886) (lf 6241738765) (lf 6241738765)) (node (lf 66528037642341) (lf 909834883244310596) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3391835) (lf 8117477220718175928376) (lf 11476787339)) (node (lf 4362444841) (lf 92369446043676) (lf 4362444841) (lf 4362444841)) (node (lf 102157552558725185994768402) (lf 1117005965339246656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584194665) (lf 1044956072647655516) (lf 7584194665) (lf 7584194665))) (node (node (lf 1677910023) (lf 1008895937198424092) (lf 134153975529546) (lf 1677910023)) (node (lf 1531963) (lf 92363808948264) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 9298276023513268551766) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259417144) (lf 111059801817096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269903) (lf 123156241973344) (lf 1269903) (lf 1269903)) (node (lf 125358554259650) (lf 138550008840236) (lf 125358554259650) (lf 125358554259650)) (node (lf 123709890896033) (lf 1062972117538930708) (lf 123709890896033) (lf 123709890896033)) (node (lf 974943) (lf 13959299084) (lf 974943) (lf 974943)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 1062977062656868388) (lf 2483101701)) (node (lf 102815948431499) (lf 94562295316504) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 13825065032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355080093864) (lf 945864786217418822) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5301985295) (lf 3342691) (lf 8707746011679214305340) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 85766202310684) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929188018558074372242) (lf 1008919572671742024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 9126903816) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598984) (lf 1335342) (lf 127557442535506) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 819747495453573160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 801722100888010764) (lf 8389615675) (lf 8389615675))) (node (node (lf 6510092321) (lf 8264898028930557345808) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 927836088755142700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 1826852) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 1062930883167944724) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 101166478721066) (lf 4764852231)) (node (lf 33538124898317) (lf 15033171992) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 123159932829786) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 990902981514461258) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155233928) (lf 3424633) (lf 8117477227315245695044) (lf 936836693155233928)) (node (lf 135802102669491) (lf 9150422815860589019164) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785941) (lf 8265096221399022469198) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 828737101985251336) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944730714125) (lf 14227767331) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 1008898681950765096) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369885) (lf 105013292728332) (lf 8389369885) (lf 8389369885)) (node (lf 68726792364093) (lf 294924) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 8043600150440423374864) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 917550) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 990885382885965866) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 120958225186866) (lf 40133852274697)) (node (lf 129754989961386) (lf 138546787123224) (lf 129754989961386) (lf 129754989961386)) (node (lf 15034097870) (lf 1116992771199664182) (lf 15034097870) (lf 15034097870)) (node (lf 138554371817644) (lf 1062964973599031378) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 9003074065242245660740) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 8265105201110486532124) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248573974) (lf 8265105231896812109908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 8560054936911655288840) (lf 16712130803) (lf 16712130803))) (node (node (lf 990895282853224602) (lf 102265521045562) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788228421268288241696) (lf 819749693805674540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232471708) (lf 134153237331980) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 12616957964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1384489) (lf 9150512881256066826256) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 954876376337989678) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927719) (lf 12348547128) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 9003074038853966594068) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1098986069003108388) (lf 1204359)) (node (lf 128104447402121) (lf 85769423388696) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436383245) (lf 123157785346106) (lf 5436383245) (lf 5436383245)) (node (lf 66527500509225) (lf 13154115652) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3375457) (lf 8117504242315940200504) (lf 13624500363)) (node (lf 7583670289) (lf 7822176177757792567324) (lf 7583670289) (lf 7583670289)) (node (lf 120410953392339) (lf 116555749425216) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184976) (lf 1099000919389798492) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921751) (lf 13087604776) (lf 8560235120479169036368) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 1008898681950552104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 1117015860944175200) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 114358336749576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564823) (lf 756683904919994384) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 94562832351276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9445746397716005126304) (lf 105015708942372) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105583) (lf 14764703756) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 97867675353126) (lf 4630618117)) (node (lf 1053944578930204834) (lf 4295344152) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912858300559) (lf 917576) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742795) (lf 14966898758) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3244397) (lf 111063291478076) (lf 13892706443)) (node (lf 133603213598867) (lf 100066027552796) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 981902372551442504) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 6272559592575707807752) (lf 2007157) (lf 2007157))) (node (node (lf 6107144219) (lf 13086818350) (lf 129757136912476) (lf 6107144219)) (node (lf 35738222026797) (lf 837761897184313384) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369947) (lf 945830694914506760) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 909808493555515404) (lf 16980599003) (lf 16980599003))) (node (node (lf 303139) (lf 9664053264) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 963864885774172204) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 129755190755364) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 103364025614356) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 114360618450986) (lf 9597689991)) (node (lf 3020201997) (lf 100059853537304) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412361) (lf 138553498501216) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501035) (lf 1062972121162809418) (lf 8389501035) (lf 8389501035))) (node (node (lf 5570207763) (lf 3187075) (lf 114362363281476) (lf 5570207763)) (node (lf 135801968418983) (lf 1008892084880932892) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 8265105228598277226574) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863588) (lf 909801896485879816) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51131384569877) (lf 14362632278) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198956) (lf 9298113868637915480104) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766869) (lf 105015708942348) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792886373586534460) (lf 11408850956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 56628003266567) (lf 1008885487811166224) (lf 56628003266567) (lf 56628003266567)) (node (lf 12101532530700077023300) (lf 100060390408238) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564517) (lf 945860937054306354) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8707773011286746021908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 7453367412465659838520) (lf 79791760605869319544422404)) (node (lf 7449468967) (lf 981897974504865816) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 1135007169977909302) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211051) (lf 14765514844) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 954852740864573456) (lf 115462009143366) (lf 46731190542357)) (node (lf 66524816023577) (lf 9298140883638609985564) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804116066455) (lf 981901274516242516) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 7231952413996934955016) (lf 16577880279) (lf 16577880279))) (node (node (lf 270351) (lf 10939662400) (lf 270351) (lf 270351)) (node (lf 614467) (lf 94565516558380) (lf 614467) (lf 614467)) (node (lf 778327) (lf 828743701672427540) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 945863679390810124) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727112241189) (lf 8043744265628499492880) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 116555749425198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577798375) (lf 990896933730746424) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 936842186350477348) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 936849882931986468) (lf 155653)) (node (lf 3825541157) (lf 981863891120898064) (lf 3825541157) (lf 3825541157)) (node (lf 6241787979) (lf 12214337590) (lf 6241787979) (lf 6241787979)) (node (lf 16577781959) (lf 909830485197799484) (lf 16577781959) (lf 16577781959))) (node (node (lf 92368641532038) (lf 3277139) (lf 8707746009480191049784) (lf 92368641532038)) (node (lf 7583686701) (lf 1008926169741606936) (lf 7583686701) (lf 7583686701)) (node (lf 47834460741651) (lf 119852807815232) (lf 47834460741651) (lf 47834460741651)) (node (lf 7449731119) (lf 15571083368) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771907383428) (lf 10939269144) (lf 114362765934666) (lf 85771907383428)) (node (lf 136901614297257) (lf 774711497971826728) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798001593970114710) (lf 981902374027870294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 9002857859474782650376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86441664369572614215221262) (lf 10939662408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 11543314476) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 13288128524) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3309867) (lf 13959299108) (lf 1597579)) (node (lf 1044936279962468488) (lf 92363808899096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241689613) (lf 14227767360) (lf 6241689613) (lf 6241689613)) (node (lf 108807751488355205353373736) (lf 1044942878508122180) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3020038157) (lf 3514795) (lf 129754720993336) (lf 3020038157)) (node (lf 11215908652483279650832) (lf 9150341751067296202780) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 133604958691475) (lf 123152819290176) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 666607512983797768) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 11543085091) (lf 134154378182736) (lf 14429905047)) (node (lf 138001394393259) (lf 11274813480) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 666607515869544456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 129751499767816) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830105) (lf 7895909104260166680592) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 1116987273641459756) (lf 56630687899719) (lf 56630687899719)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 1098999263142838284) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 107763280150566) (lf 13221568645)) (node (lf 3020251173) (lf 12482723864) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717199) (lf 123159530176596) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 1062958376529264710) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435957257) (lf 3178869) (lf 127555966140476) (lf 5435957257)) (node (lf 8929061901273685835922) (lf 117658213859356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1117012562409111624) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 7453151213295266594824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698127515) (lf 1335360) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 981877083783823400) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555767837) (lf 990896930509520904) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1062930883167813644) (lf 16846250171) (lf 16846250171))) (node (node (lf 1400995) (lf 1008885487811018768) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 12482723886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 860285396771553322) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 8117450179329202356244) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 9002902918560800620594) (lf 13355835527)) (node (lf 59927477723173) (lf 4832362520) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416017) (lf 954863182198341686) (lf 5436416017) (lf 5436416017)) (node (lf 8389500973) (lf 1062972121565462608) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 3441021) (lf 120959433146436) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8043708243428550230044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 981897975981359182) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1062924286098178056) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230805) (lf 1335408) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 1008898683024703528) (lf 516155) (lf 516155)) (node (lf 139103322218653) (lf 115461539381260) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 936849882931986444) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100616656707719) (lf 981863889644355600) (lf 100616656707719) (lf 100616656707719)) (node (lf 6107553867) (lf 117653516058670) (lf 6107553867) (lf 6107553867)) (node (lf 16443613413) (lf 1098983324385181746) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 115458653700116) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 12616957988) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 756690501989793816) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 123157516910646) (lf 7315480645) (lf 7315480645)) (node (lf 1908841) (lf 891820491177246788) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3424599) (lf 8560181064089500958776) (lf 5033271307)) (node (lf 4362461201) (lf 136347495825432) (lf 4362461201) (lf 4362461201)) (node (lf 63228026216531) (lf 954876376337989696) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211053) (lf 16376127604) (lf 7584211053) (lf 7584211053))) (node (node (lf 954848892909928580) (lf 13087506460) (lf 120959835799626) (lf 954848892909928580)) (node (lf 136351858475176) (lf 819747494782418984) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515496) (lf 108860778528776) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1564833) (lf 117660831318102) (lf 1564833) (lf 1564833)) (node (lf 4899512325) (lf 119858310889516) (lf 4899512325) (lf 4899512325)) (node (lf 106390194929471084095471648) (lf 9932890132) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007735) (lf 1062960569982205964) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3359031) (lf 15570108452) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 94561087356952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 917568) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425576) (lf 1062972120760156228) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301723147) (lf 3228003) (lf 9003074058645175894072) (lf 5301723147)) (node (lf 63225878470707) (lf 774704902110019612) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361344659) (lf 138546787516480) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 882780298318807048) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330320810210796666888) (lf 94568939257900) (lf 9003056057440805912656) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 123156577386536) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 860285394489851912) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 8707908112678497615880) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4362346521) (lf 756683907067609104) (lf 4362346521) (lf 4362346521)) (node (lf 47834057990151) (lf 981879282807144492) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892581) (lf 115455096930340) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 909808493555646484) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 114360350015526) (lf 2617319431)) (node (lf 33538124898341) (lf 14227767320) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 123159664394326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 13557555274) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233928) (lf 3252619) (lf 9002902928456405270596) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 138546787516488) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 9002677715489687502856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698111115) (lf 1597512) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696767532) (lf 1134999473396121640) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8389369941) (lf 1062954524547579912) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 107756703219724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274378863047984037892) (lf 116557896908816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 14227767342) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 891817740988891178) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 108861583835156) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 114361155321906) (lf 7305658333200028598407)) (node (lf 129754989961386) (lf 123151745286168) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192777) (lf 1116992771199598646) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554371817700) (lf 990907373118521426) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013756563) (lf 3383707) (lf 8707854102468317904964) (lf 12013756563)) (node (lf 35737953558553) (lf 8265096193911231774748) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 9150593980134220103758) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 846764701413228692) (lf 1008906383028650038) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564855) (lf 1134999473396514856) (lf 1564855) (lf 1564855)) (node (lf 9298167940976811344028) (lf 120959097602060) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719037) (lf 1062950674377408524) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1035920284480454790) (lf 7896134284241535614992) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 50033081278475) (lf 123151745351726) (lf 50033081278475) (lf 50033081278475)) (node (lf 1892455) (lf 909832140437930040) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 129752305074196) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 13153894436) (lf 1335429)) (node (lf 7046766601) (lf 963856087935844376) (lf 7046766601) (lf 7046766601)) (node (lf 7315480589) (lf 12482773050) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642313) (lf 936856487451033668) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3490139) (lf 8707773031077955321912) (lf 13624270987)) (node (lf 7583670313) (lf 6715371533333206204444) (lf 7583670313) (lf 7583670313)) (node (lf 102158438002440724053245970) (lf 1135020364117164096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194641) (lf 1062970471157170268) (lf 7584194641) (lf 7584194641))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 8707854105766852788298) (lf 3691192343)) (node (lf 33539064487979) (lf 927833887449923624) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 1008926170815397978) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710125199416) (lf 8560199052099731406856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1564827) (lf 1117015863829921888) (lf 1564827) (lf 1564827)) (node (lf 116561454579844) (lf 819749694476828716) (lf 116561454579844) (lf 116561454579844)) (node (lf 1153045214564942032) (lf 105014769303588) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138689183988937637950) (lf 990906273405468684) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3309881) (lf 1099005860212703268) (lf 4630585349)) (node (lf 129205167038635) (lf 94565516541976) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644899552838074382) (lf 14227767368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355080077480) (lf 945864779774967878) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 9731956875) (lf 3178857) (lf 9002893916859104002108) (lf 9731956875)) (node (lf 102816619585683) (lf 85766739181596) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 963886874261880904) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 990866690986311688) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345582600) (lf 1597486) (lf 129756465823826) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 819747498674798632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 891817738707189768) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 846758097832804364) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813393) (lf 756683909751963664) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 120959097602084) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 91269397528596) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 103365502009386) (lf 2617434119)) (node (lf 59927477723179) (lf 917528) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465225) (lf 14630649946) (lf 5436465225) (lf 5436465225)) (node (lf 1941613) (lf 990902975072010314) (lf 1941613) (lf 1941613))) (node (node (lf 114359947894920) (lf 3449251) (lf 8707773037675025088580) (lf 114359947894920)) (node (lf 101717107859607) (lf 85766739329052) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 954876378217087054) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 846751500763168776) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 18143888187405) (lf 14228414548) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021021) (lf 92366493515816) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890978005) (lf 12818087948) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419804) (lf 129749620129804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30239724216359) (lf 79169669562384) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 16643981358) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 860290894866645042) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 7674755343157132083220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 134152364916786) (lf 40134926082057)) (node (lf 15839232173) (lf 119852807815192) (lf 15839232173) (lf 15839232173)) (node (lf 123159329751184) (lf 8265123229802647207990) (lf 123159329751184) (lf 123159329751184)) (node (lf 1135037413930598572) (lf 1062972121699680338) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 107212047761424) (lf 111063962566726) (lf 1220629)) (node (lf 66524279136281) (lf 963856089681149980) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 963886876006727764) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 8707628889501600137224) (lf 16712130791) (lf 16712130791))) (node (node (lf 990895282651873428) (lf 1135009371618508858) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1597507) (lf 94562295332908) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 105013292859412) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 1062952873400696844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2751782949) (lf 9298086833846011674640) (lf 2751782949) (lf 2751782949)) (node (lf 120410416439435) (lf 1117005965339246638) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986798663) (lf 12819300408) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 936839987327189028) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 936857579513495588) (lf 1335431)) (node (lf 128105521160329) (lf 92362064068632) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315628113) (lf 12483166266) (lf 7315628113) (lf 7315628113)) (node (lf 108807751488355205487820840) (lf 14966882372) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 909820593553129611) (lf 3408225) (lf 9002947957855609290808) (lf 909820593553129611)) (node (lf 4362412049) (lf 7895963154052764991516) (lf 4362412049) (lf 4362412049)) (node (lf 133605092925651) (lf 1008923970718318656) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 1062977068226936936) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 92369916002344) (lf 8707809073069113884752) (lf 12282159251)) (node (lf 103916399648939) (lf 92366493302824) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 12818571276) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 9002947931467330224136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1564815) (lf 79167924404240) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 927836086473326636) (lf 1630279) (lf 1630279)) (node (lf 1153045214564843680) (lf 105015977410596) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105567) (lf 15570108428) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 7674674288259443916838) (lf 2483200005)) (node (lf 1053936882281627786) (lf 4832215064) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967751) (lf 16912449608) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 990900782491205702) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3342701) (lf 8707773033276978577468) (lf 1187857)) (node (lf 837769598262853778) (lf 102265050841116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045651) (lf 1008923970718318664) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159701) (lf 6567707497755597504520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6107389979) (lf 123156241842222) (lf 134155183489116) (lf 6107389979)) (node (lf 35738222026781) (lf 92363809095720) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 1004418174752014344) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 936830091722391564) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 819734300642885648) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 981879284283686956) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892515) (lf 882796792805621798) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 101167015591986) (lf 10134560903)) (node (lf 7315234853) (lf 100060390408216) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434569) (lf 16643981424) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792478765) (lf 13960208464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5570256915) (lf 3219847) (lf 8117504248913009967172) (lf 5570256915)) (node (lf 135801968320663) (lf 85769423683612) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 963883577471844430) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863572) (lf 936823494652755976) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51131384569869) (lf 14362894422) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 963862686750916648) (lf 138551150198940) (lf 138551150198940)) (node (lf 121510733455517) (lf 107764957872140) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245805) (lf 1062942977795899404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88858040197222780681601030) (lf 79172353916944) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754491495030974873608) (lf 102259413696558) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 6778560549) (lf 12819251250) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 9002920916466635718676) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92918464454791) (lf 3244369) (lf 7674728341350577111096) (lf 92918464454791)) (node (lf 25841409253391) (lf 1008919572671741976) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034097808) (lf 102262098100282) (lf 15034097808) (lf 15034097808)) (node (lf 7584211047) (lf 14764728412) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981044251920580612) (lf 954870333050617872) (lf 120959567364166) (lf 10182981044251920580612)) (node (lf 66524279021593) (lf 1008892085954936860) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108007568553951430) (lf 9298140914424935563348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 7305739390291907379208) (lf 16577880247) (lf 16577880247))) (node (node (lf 778273) (lf 13087146048) (lf 778273) (lf 778273)) (node (lf 680003) (lf 1135001672419229740) (lf 680003) (lf 680003)) (node (lf 778319) (lf 882810540257738772) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 13153894412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825541159) (lf 963849492611383312) (lf 3825541159) (lf 3825541159)) (node (lf 1053955576127045770) (lf 117655261069358) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257863) (lf 1044940129259290680) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 891810587452260388) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 12348489764) (lf 286725)) (node (lf 2751766537) (lf 1008885488885170192) (lf 2751766537) (lf 2751766537)) (node (lf 7315529803) (lf 12214403126) (lf 7315529803) (lf 7315529803)) (node (lf 16577781927) (lf 12819333180) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368641532036) (lf 3293523) (lf 9002893914660080746552) (lf 92368641532036)) (node (lf 4362461225) (lf 119854284357656) (lf 4362461225) (lf 4362461225)) (node (lf 63228026200147) (lf 123151745351744) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943823) (lf 15839256684) (lf 16040943823) (lf 16040943823))) (node (node (lf 954848892909928580) (lf 123156241842200) (lf 8117504252211544850506) (lf 954848892909928580)) (node (lf 12416630952) (lf 774711499179786280) (lf 12416630952) (lf 12416630952)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 107761266884616) (lf 2039929) (lf 2039929))) (node (node (lf 1319067) (lf 13087146056) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 113261241024556) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1004417076045676564) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 936859778536783884) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1044949469739221028) (lf 1335443)) (node (lf 127555698237576) (lf 92366493253656) (lf 127555698237576) (lf 127555698237576)) (node (lf 7315431437) (lf 14362001472) (lf 7315431437) (lf 7315431437)) (node (lf 136904835915945) (lf 1044942872669577284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3020136461) (lf 3539297) (lf 134152767569976) (lf 3020136461)) (node (lf 11216124825265393434640) (lf 9297915703657241051164) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 133605361377491) (lf 1117015860944044096) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 74769206706184) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 8560280156475442823248) (lf 963870385950048390)) (node (lf 138001394393243) (lf 11274879016) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 666607518017028104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 134149546344456) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830097) (lf 6346436645261274316816) (lf 2214830097) (lf 2214830097)) (node (lf 47833655336967) (lf 1135001672419377196) (lf 47833655336967) (lf 47833655336967)) (node (lf 942183) (lf 108858027065380) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 1099008059235991564) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 108862791794726) (lf 13221666949)) (node (lf 4094009387) (lf 524312) (lf 4094009387) (lf 4094009387)) (node (lf 131405532684431) (lf 14227996756) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 1062972120894373958) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 3277173) (lf 129754989428796) (lf 114908697059465)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 1135026961187029064) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 81372987424776) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550627475) (lf 548928) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 1008898681950699560) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389402717) (lf 990866691188293640) (lf 8389402717) (lf 8389402717)) (node (lf 16846119099) (lf 1098959680723648524) (lf 16846119099) (lf 16846119099))) (node (node (lf 1466531) (lf 79172353769488) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 524334) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 860288695306485802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 8560172037099036901396) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 111062620389426) (lf 11208417415)) (node (lf 59926403915789) (lf 116553870213144) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096337) (lf 981884780365217846) (lf 7584096337) (lf 7584096337)) (node (lf 110016824881924623630630956) (lf 14094426194) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 3506557) (lf 127556503011396) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8265069172313467502620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 9150566958536455831630) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147507) (lf 1098953083654012936) (lf 8121147507) (lf 8121147507))) (node (node (lf 121508719730843) (lf 1597552) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 9150593959243499175976) (lf 516151) (lf 516151)) (node (lf 139103053717661) (lf 1564684) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 12348489740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 127005875314855) (lf 1008885487811231760) (lf 127005875314855) (lf 127005875314855)) (node (lf 7181295691) (lf 123151745286190) (lf 7181295691) (lf 7181295691)) (node (lf 15906676933) (lf 882810542673657912) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 891820483057057828) (lf 1106053)) (node (lf 57727112224777) (lf 85764994203672) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 12214730806) (lf 5033730061) (lf 5033730061)) (node (lf 62129454243913) (lf 891820484734795844) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5033287691) (lf 3473751) (lf 7674755362948341383224) (lf 5033287691)) (node (lf 7583834159) (lf 138546787516440) (lf 7583834159) (lf 7583834159)) (node (lf 50033618214931) (lf 981897974504865856) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211049) (lf 16375513183) (lf 7584211049) (lf 7584211049))) (node (node (lf 116558702747780) (lf 837759151358033948) (lf 127556905664586) (lf 116558702747780)) (node (lf 136351858475176) (lf 837761893560336424) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608357357895706) (lf 1117010363386036310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515448) (lf 8707754990291166740488) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1826977) (lf 1008926174237950042) (lf 1826977) (lf 1826977)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450596896) (lf 14966489108) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 1098989367538040844) (lf 1007711) (lf 1007711)))) (node (node (node (lf 872488965) (lf 3506487) (lf 15838576676) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 11543085080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 16643981376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108541542568) (lf 1098986074036666436) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3154239495) (lf 3260771) (lf 7453367414664683094076) (lf 3154239495)) (node (lf 11289920815357227327522) (lf 774704905331245084) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8929206034056162730178) (lf 1135043453861691456) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 891787497707765768) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345598996) (lf 94568939651116) (lf 9003074071839315427408) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 11275206696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321755) (lf 860288693024784392) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410180968632) (lf 81366276538380) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6509830169) (lf 7822176171160722800656) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883271) (lf 94565516771372) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925349) (lf 1564708) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 936830091722522644) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 8560226090190170095654) (lf 4764803079)) (node (lf 24741897609229) (lf 14362001432) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 14362214486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250187) (lf 13556768842) (lf 16846250187) (lf 16846250187))) (node (node (lf 114358941237384) (lf 3375481) (lf 7674755369545411149892) (lf 114358941237384)) (node (lf 101717107957927) (lf 819740898383806492) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785989) (lf 7896161339924160348238) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 765686706262540296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698373275) (lf 13825761358) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696652828) (lf 963862685005971496) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6241820701) (lf 1098983321566609416) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 111055640756236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773348921001831055364) (lf 123154966773776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453641) (lf 14630469678) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 12819185706) (lf 7047258181) (lf 7047258181)) (node (lf 141304157634784) (lf 8560181044298291658772) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1122313) (lf 3342667) (lf 115460666966066) (lf 1122313)) (node (lf 15839109290) (lf 7516717080) (lf 15839109290) (lf 15839109290)) (node (lf 101553901350691461298454544) (lf 981884780365283382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1135037413930598572) (lf 1004423677276291154) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161240211) (lf 3408255) (lf 8707908145663846449220) (lf 14161240211)) (node (lf 66524816023607) (lf 9298113862040845713436) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 1117005965339525198) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 93467615510536) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489084564) (lf 102265520652346) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575929) (lf 9298275998224501112872) (lf 4362575929) (lf 4362575929)) (node (lf 1135030266232520860) (lf 127556167467020) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 882808885621522444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486322021408760414342) (lf 8043708236831480463376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979607051) (lf 7516782638) (lf 58829979607051) (lf 58829979607051)) (node (lf 7047274567) (lf 936853738202202168) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 134150351650836) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1044942872669356068) (lf 1597573)) (node (lf 101716168335497) (lf 981870486713761816) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241787973) (lf 12482838586) (lf 6241787973) (lf 6241787973)) (node (lf 66528037642281) (lf 945863680263340100) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3539291) (lf 9002920936257845018680) (lf 11476885643)) (node (lf 4362444817) (lf 756690503600504860) (lf 4362444817) (lf 4362444817)) (node (lf 102158438020455122562727954) (lf 963886874261880896) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8657969257) (lf 1062970465587028060) (lf 8657969257) (lf 8657969257))) (node (node (lf 5838675991) (lf 92369915854888) (lf 9003074068540780544074) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 954855485616799784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139083) (lf 9150593986731289870426) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 8707773004689676255240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826971) (lf 136350381572208) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 819749697698054188) (lf 125357547602052) (lf 125357547602052)) (node (lf 1013431976714698912) (lf 93464864047140) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105595) (lf 1062963868517138444) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1099008059235991588) (lf 1409392645)) (node (lf 129204227498123) (lf 1116987273641295896) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300615) (lf 14630469704) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 13289119814) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3211625) (lf 108864268189756) (lf 9731956871)) (node (lf 133603213631667) (lf 1008892084880785436) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 981901273039798344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 1062924286097981448) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378251) (lf 13086752814) (lf 134154512400466) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 9150404808059149271080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 909832137216704520) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 882786895388639244) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813469) (lf 9297915697060171284496) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 8043744281021662281772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 120952655151140) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 97866467393556) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 107763548586026) (lf 4765048839)) (node (lf 59926403964941) (lf 16643981336) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223439) (lf 138553095848026) (lf 6510223439) (lf 6510223439)) (node (lf 68727060930667) (lf 1062960575552520266) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3506553) (lf 9002920942854914785348) (lf 1204243)) (node (lf 135802102669479) (lf 927827290380304412) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 9150539936938691559502) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 882780298319003656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537050976269) (lf 14227767363) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 1134999473396187176) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218715) (lf 105014769303564) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 11140382732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30239724199943) (lf 963849490866372624) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 16912449582) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 882810542271004722) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 111060607123476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 103366441533496) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 123151745351704) (lf 3154468903) (lf 3154468903)) (node (lf 14027440272) (lf 1008906379606097974) (lf 14027440272) (lf 14027440272)) (node (lf 138554371768492) (lf 1098993770618060882) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 15944596496403) (lf 10939924496) (lf 114362497499206) (lf 15944596496403)) (node (lf 35737953443865) (lf 9298122869240100470812) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 9298122900026426048596) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 97865662087176) (lf 16712130775) (lf 16712130775))) (node (node (lf 990895282853224596) (lf 10939334720) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 565315) (lf 94562832203820) (lf 565315) (lf 565315)) (node (lf 794719) (lf 81370236092436) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 909834881834975244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338833174565) (lf 7896161305839299887120) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509461643) (lf 1135020364117164078) (lf 129206509461643) (lf 129206509461643)) (node (lf 6912794663) (lf 12348809272) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 11140382756) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 13288128548) (lf 1597575)) (node (lf 101166412513416) (lf 11274616856) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241787917) (lf 138550948364346) (lf 6241787917) (lf 6241787917)) (node (lf 108807456308923179341512744) (lf 990899682979577924) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140957195) (lf 3440993) (lf 115461069619256) (lf 1140957195)) (node (lf 7583834153) (lf 8043537106642709839900) (lf 7583834153) (lf 7583834153)) (node (lf 118211795902611) (lf 117655261069376) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255348851) (lf 1062977062656868447) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642899) (lf 107213658521640) (lf 120960238452816) (lf 14429642899)) (node (lf 103916399648923) (lf 1116985074618056744) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 107764958093380) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283577) (lf 115457848393736) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1826959) (lf 963849490866044944) (lf 1826959) (lf 1826959)) (node (lf 47834058006599) (lf 963864884029161516) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 103360468844580) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 15838576652) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 101166210285606) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 123151745138712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858267791) (lf 123159127523406) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 1004423676470984774) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957193) (lf 3285391) (lf 114361826410556) (lf 1140957193)) (node (lf 1089973376620322978) (lf 10469507100) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995624981) (lf 117655261069384) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 6936642379230459625480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361555) (lf 13087146030) (lf 129757942218856) (lf 10537361555)) (node (lf 68723839311931) (lf 927833887450071080) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 9127321608) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 945837291111350284) (lf 16846315739) (lf 16846315739))) (node (node (lf 352291) (lf 79169132544016) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1008900882047959084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990891) (lf 12819152934) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 7453367392674450538516) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 107764085456946) (lf 11208302727)) (node (lf 4094009357) (lf 981884780365135896) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412305) (lf 16912449648) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194661) (lf 13959422032) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570453523) (lf 3375485) (lf 8707800059272789360708) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1116978477548437532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 9150548944137946316878) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 9127100424) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150084252) (lf 9298122875837170237480) (lf 138551150084252) (lf 138551150084252)) (node (lf 139103053766813) (lf 108864469516300) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 11945787404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88859811120685952419553314) (lf 1116971880478670864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532530700077023240) (lf 102262098051118) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906709733) (lf 990896933328093234) (lf 15906709733) (lf 15906709733)) (node (lf 3408135) (lf 114359142055956) (lf 3408135) (lf 3408135)))) (node (node (node (lf 92918464454789) (lf 3162451) (lf 107764488110136) (lf 92918464454789)) (node (lf 3154485289) (lf 963886874261880856) (lf 3154485289) (lf 3154485289)) (node (lf 1728595) (lf 1116994970222854202) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 14967079004) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981046450943836164) (lf 1008895936393117712) (lf 127556637229126) (lf 10182981046450943836164)) (node (lf 11511056563710617518104) (lf 9298167905236374257692) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 999917328870719638) (lf 1008922872280514644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 101164197019656) (lf 16577781975) (lf 16577781975))) (node (node (lf 221207) (lf 138549404860480) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 100067101294636) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 990899676335603724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2751782921) (lf 9150548910053085855760) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173196812426) (lf 123152819290158) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257831) (lf 1062954527768805432) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 909824986230177828) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 990893079265738788) (lf 155655)) (node (lf 7046766629) (lf 1116971880479064080) (lf 7046766629) (lf 7046766629)) (node (lf 5436432397) (lf 116560447045686) (lf 5436432397) (lf 5436432397)) (node (lf 15503777959) (lf 12617244732) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3342675) (lf 7674737348549831868472) (lf 1138699)) (node (lf 3154452497) (lf 123152819290136) (lf 3154452497) (lf 3154452497)) (node (lf 50033483997203) (lf 7516782656) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040911055) (lf 15838576735) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558702747794) (lf 756690501989851164) (lf 8707800062571324244042) (lf 116558702747794)) (node (lf 136351858475176) (lf 774711502401011752) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278219) (lf 9298140915524447191126) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393785) (lf 9002893888271801679880) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319063) (lf 1008922875703066708) (lf 1319063) (lf 1319063)) (node (lf 5704851525) (lf 116559775957036) (lf 5704851525) (lf 5704851525)) (node (lf 12986944728738600452128) (lf 945837291984273428) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056887) (lf 13556596748) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1062963868517138468) (lf 1597587)) (node (lf 1400875) (lf 1116985074618007576) (lf 1400875) (lf 1400875)) (node (lf 7315628045) (lf 14630469696) (lf 7315628045) (lf 7315628045)) (node (lf 136904835899561) (lf 1062957277017636932) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 8707854095871248138296) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 774704900902060060) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 1135030259721961536) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 765686706262343688) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 11543273516) (lf 8707854109065387671632) (lf 31337759285257)) (node (lf 102816351084699) (lf 113260972589096) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 105012487553032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 8707854069482969071624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346525) (lf 756683905322778640) (lf 4362346525) (lf 4362346525)) (node (lf 56629748359175) (lf 954857684640268332) (lf 56629748359175) (lf 56629748359175)) (node (lf 942187) (lf 111057050353700) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 801722100888141844) (lf 2023663) (lf 2023663)))) (node (node (node (lf 107762072748165) (lf 3506497) (lf 111061815083046) (lf 107762072748165)) (node (lf 3020251149) (lf 589848) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 138552693194836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 1098987173548294214) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817673) (lf 3309941) (lf 134153036005436) (lf 114909770817673)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 123152819290184) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 8559955857719852957704) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698111123) (lf 1597504) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 92366493450280) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321693) (lf 1044940126038065160) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 93461307228172) (lf 2072701) (lf 2072701))) (node (node (lf 10773096719422698307588) (lf 1116971880478523408) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259987013) (lf 589870) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 882810541734133802) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 8707745989688981749780) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 8117477217419641045042) (lf 13355901063)) (node (lf 130304812884139) (lf 117653516058648) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223377) (lf 1008906378532094006) (lf 6510223377) (lf 6510223377)) (node (lf 139104127639725) (lf 14093639762) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3539325) (lf 129755526299716) (lf 12013723795)) (node (lf 1515577) (lf 7896161312436369653788) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 9298140911126400680014) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 91268592222216) (lf 8121147495) (lf 8121147495))) (node (node (lf 121508719763613) (lf 16912449603) (lf 121508719763613) (lf 121508719763613)) (node (lf 516143) (lf 9298167911833444024360) (lf 516143) (lf 516143)) (node (lf 1135030266232520916) (lf 778252) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719085) (lf 990893079265738764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 819747502366670982) (lf 79172353982480) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7181393995) (lf 7516717102) (lf 7181393995) (lf 7181393995)) (node (lf 16443547845) (lf 882806688410271800) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 120956211920916) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 909834881834975268) (lf 1138821)) (node (lf 3825541129) (lf 10469212184) (lf 3825541129) (lf 3825541129)) (node (lf 7315628107) (lf 136351656640566) (lf 7315628107) (lf 7315628107)) (node (lf 66527500754985) (lf 909834889686761540) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033517067) (lf 3359067) (lf 111063023042616) (lf 5033517067)) (node (lf 7583686673) (lf 756690502392545308) (lf 7583686673) (lf 7583686673)) (node (lf 102158438020456222141603906) (lf 113257214492736) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 16376389748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 89620667170844) (lf 129755928952906) (lf 1237015)) (node (lf 16644513960) (lf 92363272077352) (lf 16644513960) (lf 16644513960)) (node (lf 121510733439179) (lf 1135024762163953750) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872496543863466164280) (lf 9002902895471056437256) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269911) (lf 1008926176385433690) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 11543642156) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345474257) (lf 990873288258060308) (lf 141302345474257) (lf 141302345474257)) (node (lf 974959) (lf 945870276460675084) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 16375513124) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 819749693805658136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 16912449600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129425576) (lf 909835989198389318) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301723143) (lf 3309923) (lf 107764756545596) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 10469359644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8043744303020015894674) (lf 981897974504865864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 909801896485683208) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 94565516730412) (lf 120960372670546) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 138549740404776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 882810539452432392) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 765693303332175884) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830161) (lf 8043537100045640073232) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848834) (lf 7896134299634698403884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 778276) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 9932406804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 127554489745446) (lf 2617368583)) (node (lf 59926403964965) (lf 14630469656) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 138552827412566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 14966931530) (lf 16846250155) (lf 16846250155))) (node (node (lf 114359947894926) (lf 3408249) (lf 111063828348996) (lf 114359947894926)) (node (lf 101717107957911) (lf 819740901605031964) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206611) (lf 8043735292514105196622) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 801715503818375176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286173) (lf 13826023502) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 981877083783888936) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 114354578292748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10773348923200854310916) (lf 9664593936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 15033172014) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 11409285162) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 8707754996888236507156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209159) (lf 3391821) (lf 8560235103986494619698) (lf 40133852209159)) (node (lf 129754989961386) (lf 136347495432216) (lf 129754989961386) (lf 129754989961386)) (node (lf 123709085573265) (lf 1008906378532159542) (lf 123709085573265) (lf 123709085573265)) (node (lf 130307833233580) (lf 1044950569250971730) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14161436819) (lf 3473791) (lf 9003056050843736145988) (lf 14161436819)) (node (lf 31339772715033) (lf 8043744272225569259548) (lf 31339772715033) (lf 31339772715033)) (node (lf 12618104422856248672278) (lf 1135020364117442638) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 8117333079141820743688) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939732) (lf 1008908582051905594) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543137) (lf 11543101484) (lf 4362543137) (lf 4362543137)) (node (lf 1135028616763703452) (lf 129755190755340) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 909830483788398604) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1035927981061849222) (lf 8265069165716397735952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 138546787188782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 945860937456959544) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 8707854076080038838292) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1062957271447273508) (lf 1138823)) (node (lf 128105521160359) (lf 1008892084880637976) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315529797) (lf 116560715481146) (lf 7315529797) (lf 7315529797)) (node (lf 62129453998121) (lf 13154902084) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624369291) (lf 3318163) (lf 114361557975096) (lf 13624369291)) (node (lf 7583834157) (lf 756690504137375772) (lf 7583834157) (lf 7583834157)) (node (lf 102158438020456222074355730) (lf 1008922871206674496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584161873) (lf 1062972122370768988) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838659591) (lf 107213658374184) (lf 115462680232016) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 963862685005758504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 9298167939321234718810) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 9002920909869565952008) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237135) (lf 136352529055856) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 9150404810258172526636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564941984) (lf 105015306240036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 1098993765584617484) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 93469628776486) (lf 2483134469)) (node (lf 837764100167843978) (lf 376856) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967755) (lf 15033172040) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255283307) (lf 13288333382) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892722831) (lf 3309929) (lf 9002902924058358759484) (lf 13892722831)) (node (lf 133602945163411) (lf 85769423536156) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 1008922871206674504) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 666607514057605128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 10939334702) (lf 127558113624156) (lf 3959660571)) (node (lf 1548349) (lf 837761893963087912) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 945860934235734024) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 891794094777597964) (lf 16980599019) (lf 16980599019))) (node (node (lf 15100813457) (lf 94567664025616) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 8265105209906579554348) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 127556167467044) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 101165002326036) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 79187223900077411688054791) (lf 3211591) (lf 111062083518506) (lf 79187223900077411688054791)) (node (lf 4094009381) (lf 16912449560) (lf 4094009381) (lf 4094009381)) (node (lf 7583965263) (lf 15033303136) (lf 7583965263) (lf 7583965263)) (node (lf 7584194667) (lf 1062960569982378058) (lf 7584194667) (lf 7584194667))) (node (node (lf 3422724115) (lf 3539321) (lf 7748569367438147846212) (lf 3422724115)) (node (lf 100617327796375) (lf 963856087936139292) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 8043744299713359953998) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 891787497707962376) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129237020685) (lf 14228676692) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916332482716) (lf 954855487496159272) (lf 103916332482716) (lf 103916332482716)) (node (lf 123709890977949) (lf 105015306240012) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 936842186350477324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 56628540203047) (lf 981863889644290064) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 100059853537326) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8117477200926966628372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 7305793459875714990136) (lf 79791760605864921497911300)) (node (lf 3154436111) (lf 136347495497752) (lf 3154436111) (lf 3154436111)) (node (lf 123159329751184) (lf 9150593966940080570422) (lf 123159329751184) (lf 123159329751184)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 89619861930000) (lf 9002947965552190685254) (lf 46730922074131)) (node (lf 66524816023593) (lf 8265123215508996046876) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164759) (lf 8265123246295321624660) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 270359) (lf 123156241842240) (lf 270359) (lf 270359)) (node (lf 581699) (lf 1008900880973807660) (lf 581699) (lf 581699)) (node (lf 778331) (lf 747678908379611156) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 936856480001851404) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 22542605918217) (lf 8043735258429244735504) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 1008922871206674478) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040927463) (lf 14966784056) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 1044926379994693668) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 13556596772) (lf 1204363)) (node (lf 127555698237606) (lf 819747494782369816) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315529741) (lf 589888) (lf 7315529741) (lf 7315529741)) (node (lf 108807751456828358694338600) (lf 990899676537126980) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946263563) (lf 3473761) (lf 120958627840056) (lf 1946263563)) (node (lf 7583637521) (lf 8264898035527627112476) (lf 7583637521) (lf 7583637521)) (node (lf 133605361361107) (lf 1135024762163740736) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 1099005865245966440) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 92369916395560) (lf 127557308317776) (lf 12282159239)) (node (lf 138001394393267) (lf 1134999473395974184) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 129755190755423) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 120955406614536) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140627507527822) (lf 981863889643962384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630151028807) (lf 1008900880973955116) (lf 56630151028807) (lf 56630151028807)) (node (lf 876645) (lf 107764957872164) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 16375513100) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 8560118003799113007142) (lf 4630814725)) (node (lf 1053944578863022218) (lf 136347495284760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 13825343566) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 1044943978019749958) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 3457393) (lf 115461338054716) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 10469572636) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 1008926169741606984) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 7231790284410349322248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537361547) (lf 12215148598) (lf 134155988795496) (lf 10537361547)) (node (lf 68723570860077) (lf 954855485616947240) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321749) (lf 12818907144) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 9932275724) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 79169669414928) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 1135001672419770412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925315) (lf 11140849702) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 7674728321559367811092) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 108863597101106) (lf 13355786375)) (node (lf 7315234829) (lf 1008906378532012056) (lf 7315234829) (lf 7315234829)) (node (lf 6510223433) (lf 837769590544482358) (lf 6510223433) (lf 6510223433)) (node (lf 8389533805) (lf 14966980688) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3391869) (lf 9002947964452679057476) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1008892084880998428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 9298122896727891165262) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 990866690986508296) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663781805736280076) (lf 15033720928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 981877085260431400) (lf 1564735) (lf 1564735)) (node (lf 139103322218709) (lf 111063492804620) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245757) (lf 882806686598234124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88859811084653856798556166) (lf 1134986279256588304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077006856) (lf 4832362542) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443580645) (lf 1044940128856637490) (lf 16443580645) (lf 16443580645)) (node (lf 3457287) (lf 8707800032884510294036) (lf 3457287) (lf 3457287)))) (node (node (node (lf 79174032212100) (lf 3195219) (lf 8117450199120411656248) (lf 79174032212100)) (node (lf 4362461229) (lf 981901273039798296) (lf 4362461229) (lf 4362461229)) (node (lf 50033618231379) (lf 9298276008120105762874) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 15570821224) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525670547) (lf 107212048302096) (lf 129755660517446) (lf 117108525670547)) (node (lf 11511308769138242404392) (lf 1116978477548830748) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108007568553951382) (lf 9298167936022699835476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 8560117987306438590472) (lf 16577781943) (lf 16577781943))) (node (node (lf 778267) (lf 119857706909768) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 102266124582956) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 891817739512496148) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 1062957271447273484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046766631) (lf 9298122862643030704144) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 1117015860944044078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 1062950674377728056) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 11945787428) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p29791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f41ba83d50fb20e348c79185213d1f663e98efd1eca00b404c9051233e171c42887d9102a40148c8c20d039520663e98efd1eca00b404c9051233e06f400f8017236a42942e385b10b56179480290a3041a18ec0e5880d0fa2229c20f9097084e427c40c909d06f61a7c2d485ed232920662d885af099a46623ead17110991f4e3e987d52146179483e918f213e206482880992385463e2118f649033171c3ea90a31032401440388150fb221442f2907d06ea1f4c00f8017236a42942d885ab231e423c8c28f65071a10641e39195212d463e3ea90a30bca41f42068f64a30b16c42d784b7097e466a82dc7790ce1201e103824303951f563ea90048fdf16c42d583be8fab194c8da860b0bd2463c3e9908f1eca00dc04c90510c76182c32991b50bd246440dc8087001e171c2d8919310261f543f78427213e0e4c25b84cd09b642747db80d9100e03f23e9d1b5214a171c2d985b10b5a1f4c80281b9230a41f42f28043214600a48db8fb70076416c8e3903d0bde46f440688130fa21f5445391a506f218e42d451c7a36a42943e985b30b6240148c2907d008600a482d8207238d46968d2908ea0b71a7c350909d01de416a8e4c74b09921b128e3d005236e3edc01d91b5214a1f4c0dc85c7039a20343e888a710261f542d985b1230a41f402180290bca428c2d58df7238e414431d91c9211e0de42d485ed211207bc1e08393093a461a8e4c5c70b6216b48d2d1a507f9471e3e99005230a41f42f291b71f6e00ec0dc85c7039a20343e888270b6616c4021802901aa16b48e38273047e0c4418d82b120b5471e2d985ad047546de80291b5214a1f4c2d985b1230a41f4021802901c6416c35080d50b8e179485191c701ca42748db84b70725471e8d18f64a37f081c80251a3837200dc8d151b786f6203440987d10faa21f446284950d8a46ec28287470e9641d484f84db02d215ba8c2d1b5214a16c42d691b7101a1f4443e91bf00823d947db840d0846132c847909f230a0ff28dfd1b7102a1f644289005007e0dd43e991b5214a171c2d985b10b5600a48df8fb709960e341e883c7212e42241df91c5886a470e7b291c1881a423a8dfc0d5102a1f64428880d0fa221f41ba91b5214a171c07180e520b6427435084bf09260e3427691bea36f401401f81b90b8e46da8dfc5b10b560f1c1e090888fa71f4c80280371ec920662f29005007e41f23e9c7d31032401245cc8cb1171206602e903d0376171c40c51bd8376171c802881983f207323e9d0050092017c844880d0fa2206402e903d037617b40fc81df0fa622d613a90508fa7017c84485ed101a1f44024885506ee1f4c85185e520fa3d941e383b1085610348bb908e8fa716b42d9805f211217b402e903d101a1f4440c8049037607e411f81e1058a229c1bb805b00b246d430585c70b6237cc6fb87d30796425c45a85a90c72423c1fe814d033e031c10f8082a3771d3436248b5803242942d985af0d420afc82d47d3901e1f4c45a805f211217b48dcc6910c3946de10381cca36b179c83e85e3236746b485151b1840e072a8d7d07d235b10947b251ab885610d484485ed009a0ec28d4c40b211d46968d284c90986469e84f850f2139469644188c5230a1b143a5909ea34709940e751a18e02048c170519f849a40128cec3d12141466e84e91998a1e12ca8cbc0bd1df946568448435077d464e8028037039d46461328f64a31f3d942f284132145463600b800f00fd462e26180d901f946262ec81cea30f1c0409184fea30b1414287909d06f61a7c06c8494a30703f46f8c813103b22f43f74807806e06e425b8df11bea055c0a98151213e136426690a5213a0dec34f80d9039e203440987d10faa1f3c40e887d0fde2314005822d092a03ec3628111015a1cbc28681831122238440351818e2a1c6c3d7517f822a1ba48bec1310e2245ee3fd88a311a904361b281130dd60b2c388882b11d62332083c7390a4502160868011020d020e042800d0105166e2be859aa2ef0e048bb517981c2040a8bbc65101320fea8bac5c50d121a9c3d740e181c2037c0cf47858bc2179481847838f061e543c25155838a45528b9c5830895216e44b885a90cb236443251718fa22152002c005000217bc0ef48b390aa2364459516386fa458a8b7c8d9103945b63ea8882a2d717b41d851698fa622d242bc5e122c920a63e988569037206c46d8828a2cf236c40d516586fa0e528b1c5e709be0e62435c7d910d5458640d88db103d457e3dd870ca2bb236440c48219196208233ac11d024200a2338c6750b5a19c28adc11f023600a28acc7390286148a8abc0e3057d1b8603d807d00511b6e37085af0db53d6e12d825904863d6a8aac0e30d560afa848c187031e05c283cd07920fe103484850798822108c83c5153827e050c1fe5093a2a6424c2129078a2a7104c2069082a15b10948565151838200742dc81eea29f06240c88170a29b0f1c1ea8f0a91ff0b3418441cb8372072a15ac1c10b6e0ad40f748f391e624f414588fea297452c4f78cc708ce279a4f7c45f08c6114c4f7514b88c2115e2328457196123ce14682a111e545260308065033d271e14682a1138d451e8a39149005a00c47965149a28e3adc01b8ea2a28f00bc01a803b1d4945168a28f9d084644e28a2c42508423e628a1c1b106e1) (ReplayFast.packedGroup 6 0x22c645e88c4907722f441d4831917a20c243dc8cb10f5219e4658866904b232c41247e991961fa2405c8d910151f3e46c87ce90fb236443e479391de1e4a457c8ed0f2522b64788792915723a43c945a9915a16a2454c8ab0b51229e45485a89017229c2d44809916216a2402c8af0b51060e40481828fbf202c0c147dd900a060a02bc7dd00ad1f6e3ef805680171f6c00547d78fae002a3e7c7cf001548ce02284db07310c561b18314862f0d8c18b431986c60c62285c5770a1513be2bc84ee89e315e427844338af610ca216c57b085910c62bd8430892b0dec24a45898aea16222c3c5750b0d48762bf921ca43306c490c432f86d20cba1cbc37d072d041e2bf810698d7070c635520b86d2482a909c383242547b631f91eca34717548d151b3836a46ca918c05f0fdd46d61b191b4872b0df41ca51cd8afe47328acc55d22b1113e2c1844e846f070c11b423b838608ea11cc1c30471147e2bf851e87270df41c9439986fa0e621c8c37d07210ffe1c083fe87f30e041fc43f787020fda8abc1c522ad11262c18448888f160c223444d8b06113216fc36b05bd0b8e1b582e285cb0dac17244ad870612b219ac36906690cb61b4832c83db07040f641e9838207a20f7c1c103dd08f60e1823c8577071415d42bf838a0afa25ac383096912be1c184ae83cf07040f343c186fe0f02281c5810a0514062c0850089ff160427f42dd86d60b72170c36b05c10b0e0e282c2857b071415e42c1838a0b0211fc1c3047d0f0e1bf83c2877f0dfc1df43bb86fe0eea1dec37f07790fee1c083fa87fb0e041fe44b3870612ca27dc58109f513f62c084fc8b2f15f42cb45278afe149a291c57f0a4514862bf85208a4b15fc29251538702454a2cac57d0b29164e2be85928b3315f42cc521b86fe486a908c3832421480e0e19202a30f16048c351a5838a46928d0c36b234148be0229162a45b177c36c522b825a48a644e87f791a61fda913c0e50215489601e838ca44716dc36c5221828205aa90fc7f1118d48760a58106a43701a430383c2871b0dd41c652198aea1f142c452178abe165a258c4b709623f8e7f184c3097e3f027f1cfe309964382258c38309613ece059819e943f1ef42a18a1f035222940ae88039096200a197c73b065d16362ba858c872f010c1cb4f8d9f6641040aa8f5494b32274468c8d311a1287e2ba81a90a861622178c2f114b228841768a1e94b30be41798b3085e30bec17882f714b118ae2fe862a966b102c2128f8c89631ad42584a61966a298290ac13f02d512c607784b098d70e0432885c486630da41984b3598d60bd41758b3498d72d241778c6a94c3298451382e914dd484e07284b2a42315fc2c084aca41f181430087ae855f06fc1574be9851e2fa2906c38301ca12c2905c73b066148261c184b0916f22dc3f2c8970fc9481e0e085fd03d10cce1b48332a40b0da439d8332a407194404c823ca40306cc06751ff8b9a187a115c1bd011208aa8fec1bd011208ba8fdd1fb21ca0f3c86451fb87aa0f2487e51f79eca049c79f51f5a3ea47dc7be840b1f4147de8fa91f708123dfa8fcc3d50b9a0e328fbc40f23eb3e2c7c484211ee9303e20e8419080e434252aca5523ea300c17c8c0ea3eb0bac1798c2c94ab295452082ed148947ce3cf87950e5547c61b486a70d560cd28f7c411081a43aa8f6c1bd011e08ba428c89710a1220e06c803b098646246f880fa8fe3225c3f841cd8bb206e4441887d117a236440988c3039a0bec36151eb8bc61dd436c47f3907a1fca225c57d08de02dc22547b98f720dc28f4c5d50c7606f404491a3045a479e8b7880ca3cb441c3e387aea3c70dfc2c185810785478638c87210f5d209e047822c81a7236441340cd81a6062406651df85120a744de51dd816e032a80cd0190bb217548785019a02e174480c51db8b8a1b2433542c986ca0b228ecc7d9109d475e014915b056e0b828ead0d9084a3e428e7c5810cea00a409e819ea20f1cdc39a85c4a1bb192434441eb838207aa7cacf9521ba473c8664f95a20e10342058f94a20f441c2128f84a3a719341fd83f700421cf42e251d1827214328e7c41308163dda8e6c73d093e148a8e5d1cb21ba108c7ca51cb8842109c7bb51c79f26449c21290daa38717748dec6450cdd46de42388a1914622828dac73302760c5a8d9c57d0ac2165a8d5c57f06d21d143d74395808a0e528d3c6d10efd469635a80ef057d05d635285c50de61b720b9c173030a05d28cfc5cf0399466e04a85bb0b7216d411f81450051236e0e5881980ee1f8e40787d991b61f8a3e8c7d12142178483e85dd23651f4e34886648fa31f4c77e87d91032179485187d12333423c2098f64a32b053c2b7518f829e14143a3856e90331f4c77e907d0fb21f448e1472d837220340e647298e5a1e5c39447d9806240123e8c7d90b6216b43e8837506ee0dec83e9089213a179485183fd07f6143c21a909f0836425a3e8c7d90fa63bf42e385b10b5a206483e85e5200a428c1fd87d11ec921560dc81cc8fa3083413281cb101a1f4442a918f2327107c84b518fa35610d41e79088a30b222447587f4903346d485287d90fa63bf41ea8819109a1f4442a85b10b5a0fec8d5909708323d9240cc5c70b6216b41c684c5097e469c1fe47d98fa63bf48da90a50b8e007c7b2802d1032)) (q (ReplayFast.packedGroup 6 0x20348b888c49aaf221440a4d559ada35446ae8d571abe34846a98d5506ee06fc06b804d011e228c99bc7d710294cd61b593338c0e01a40f753319be63a2c3848e7ea65f0dac1fb83f90b6a005c0f7532d8bc20e52995c43522ed0ebe2f683aea653017c1e05327902622c435f532586d20dac07786b505854c8e322866a974722e43324b9797460bac5cb526986d249a2990c2ed05d603ec90f86c2a63f30ac1458bd0a63b1a444e7531b8d560af298cc33b18394c5e00f8108a62b0c4c31d91fc8fd31fa4408531386d60c2255dcabd15760cf456553118ef20d6a987c70506110ece1e785ed009a0eca986c03b01f637c442a51ff878e17b48ff530b8bf60f025e3cbc7051a30e2984c0e502114c1e527852f14ad4c166028a4705d6307a981c79d0f521c9a980c1cf0d864bfe4588812a5fb010c8b252fb8eea0d62909c6a924254be697c82e905de291297cca1d25ef0bac59152f586d60c12979c79d0f521c8a978c36b00ba079a359c3630e6222aa357c6b30d5d4bbe01d81c6834b02840d2815e8e171ba438552ed88de1e642cd52eb8c8e19aa959c18f0a4d06be374811509e102a60d780a925661632974c07925cf1f8c42a52e5829a1d1429152e38f8e1b4439352ad8f6e4ab2970c7cb0e4d4b7e05980b500514b762b091db8f96476a96dc1370e620c5a96cc6ff05c90b2e3778119059513be08a86e909dd472640b8808a01347243ac4ed19da2084c10290089da33bfc1038ed0914b227444f88d1117e1e3e388878f0d3120be2c692d5105e229296bc53d0a6e33fa96ac2f302261bac16552d382b2056c79f4b6d8c262db2968c1230a05474639791d0a59f06b409851138dd21c32868d1f511c24344212911281db03b4074819ea59b443c7ce840d21cd4b2e2a285470a5a2be2964c04301014b1e24c84faa45348a40945145a28a438a962c5450a8e14fc57652c38f7a49860d69260a5830da40a0819ea57f191c11d52538e66494a22ac46508aa33b2319c141241518c631885ab0c6520b61e0844e859304643778183105a0b2295ec49909fd4ad695a814705754aee2f186d8a56b469495a82bca57306a4232926ea56f04c43fd882ca56b1acc29152b3885e21d444f52b181c60aea957c1230a014ab62c491c90ea947463db91d0a5571e7c29152638032040a43cd26310e51f7e3ef8878a553051c0cf52a78f2a1e6429292a5832245ca401c80302bd4a8e4018754a5430644292529f8932461a94ec0e1021149f61b4927ca537010402d8028a53347242c4529780860e4a94ac60307814a4e0a1855702e14a460db87c90b354a3e2d685bd0db94a261189288a51b222c44e480182be2004423525fa4be0e32945c88911321632944c2b3005148d63e49234a50f04f409f86e0a4d704dc9355285827a04fc014526b868249aa941c58d245204ca940c7970f3e1e0293fc6f90f5d0f8e1f18683085d49f639f83310d5f1abc3d7527ba2d2203a93cc6a1101549de3e7880d039d49d635286dca4e72274938c86107b949be2a487b70b1549b609b926b8e620c62934c6470471499e2f383989eaf09647ab52658eae22f4420486390c6227a931c88b09e149862c692290261497e40b8852a4bb15542cb525b80fa033292cc37123be04c292bd15b05c549560588430a47711442c94c5b8e8a149a616c5270a4a12642b84bd398b630b41468bd291cf197c3da855102721cbc1f1875724761432401c80311cd494e09d850ca4a30acc16e524f847e09b2926c05d03d547468e8858aa49717f40f552498bca0e42923c115026149160da859aa487050c29252418c0e0f0291fc191019548f6397850ca47720f44725239829a1d14292415d81f2057244ac7a70a011ff63fe8894a46f211c450858ca46b158c8ed5217a36e162a8fcc7390a4947be0db8596a3d306dc2cd51df8ff6211a8edc1b50b2d475e2f08390a3a71cbc28551d18eae472645e889aa38f214440251a79156226202dc05900b6067a8cfc7d71009462645885a8907320e4452516b81de1ad416051438bae1cb2530c36b23ad23c62f191da91df17448e448ed8bb246ea086c2f3021923ae8e591c691d315f490b48e1882647ba46fc03323f10bc61788a6091b30a7c8ef47b986c21ee2441c1b91105234e13291e8904f18fc41348cb8aee4742462c37722d5230601d9188914706e48cf48978702474a449c7c7234d201e2e78806838f06e40e3422f837a08ba116c1bd04590fbe1bc83ee8b1715d42c543af86ee0eba1d9c37707650b2e1b282ca83c306ec0f041dd837607720efc1bb03bd076e0dd81da839306e40e441cf8372073a158c1bf05610ab60df82ac90970d848a1437186c20dc2249c37b09250ec61bb83b0876b0ddc1da448f86f6123a24bc37b092d12461bd84908a1b15dc286442f8af610ba3efc84b0fbd212642588489073212c41c482f909620ba3fec84b0ff9060e45181829003228c4004877914621da41ec8a311251fee45187fa801720f40054817907a205a3f3c83d0fcd1f5e44b87d68fd7225c3f54885912e22123edc8c10fb522fe46088be90eb230443a48639182218a445c8d3111521864698860917b238446f489191c22242437c8e110dd20de4708836915723ac45547dd91d61f72447c8eb111d2226475888890e323ac438483591d620d2415c8eb1055) (ReplayFast.packedGroup 6 0x21d444647e78bc61b5c2de866a8d7745ec096461f85420a3c5f045eb8bc61dcc36b41e783ce36b212bd2f91641079e0f3879d0f52095c3919312869b013403c42578f3a1ea4392933117a5093e5e38c1e83d31c245e941e783ce4cd41b581e900760d347058e230c3e34bc978805d049e07c40f78de510aa16d4409883b09721d1c3ba87731c02095c70e44b98bc619aa1a6c1e903ce4cd471a84b9078e39fa12bc15906da095c1a644b989721aec2f581f104164bc497a8d2c8d7700ec2f1836b1a8e4bc402e81f103de21542db881510a20e3425b84c70dbe1dcc74842398076049c10492e883d3079c69b823903d212e673f803f06ea178c1b5820d114e21543f38773101e237c8b484b723fe1c1418486dd14aa1aa46fc84b91bdd07a635c81e9007e178c99a83691c7e35fc10683d510aa20544288d291b96213435d8313182934a69a98d5d081a38ba11ccd370bc64cd469a82391a6634a43b98e3b0846357269ac5e31a8e34a43b98e91084635b211ccd370bd6082c11c45eb878e17ac01f83750bc606e43d2819306d621544068815101e45c44289169071a47fc25b87050db61b743b985b70d3616f435481ef1016148c024801700ba0ec41fe83e51a6934de99a8e0b1c4634dc3a387750ee6380470e861f1a5e4bc412781f11bca095c1b681c9102620ec1a6815b1ab5187e2f6836b041a00c41e78855101e45a430f870514aa0c246f24d379c464cd470585e31a5234bc01888a69a531e741b587a900ba093c0f785b70e561b62453c5ed0bc608341e78855101e45a430f87050cd6214e2de86d8909b4cd442684b723f60e32426c36b0dbe16dc0f7800d0032042235dc7751c09093e10a92f0847307c41b582071bf507a69a493351bc6350c6ef81e903e208349788d2a83d308e401f81e9039508e61b4824124d2370c12592fb1ba507a61e385e3102a203c4289169071a47fc25b87050dba1b6c35487731bb212e46ee41e784724cd40f38e0b1c46367c71385ed03d234bc1e7820d006246e442a41e9a66a382c2f692f1042a07c46f2825b0d221c240e4927b0c35079e11c824f268239fc0f38db9007e07a46a592f1042a07c46fe88550e12203c8b491fe83d300fc1e385ed0d4206fc1ba804d041a4d543f3917110160e341d884c5097e10ac1f28e931ce23954287932e83cf39fc6d686a106d20dac35d81f1041a079c0f492f1114e005c2da863b047e34a2127c239049e3a6c2128d6c849f0dd499a824f1b46375c72181b9007e4c944298e3103e21a7c25f8855101a205440988511162237c36285eb0cb31964405424f878e093c992885303e221346dc8e71007e12fc92f8854909b214c0f89325078e17b41ba836906d61aec6d4869f097e21340f785b50b6e0b0c00f80e3047e35cc6c9803d037a18ec8e3838c909b0f1c1ba836906d6012400b801900ba0b0c69385bd11be08fc4268d93037a3532429c36906d6079c0f4801926891aee01f81b9078e17b41ba885522862054407885122d20e348ff861d0d76195c405423990a634dc7238238849f4cd41b58dd51bae365c6f0803f269e079c0f89357114508e699a836906d6350c74f93491b2e378401f933b0b6a4d3c0f381f126ae072c120824f04714d5e0f885ed23714d3e99d85b5007e0da400b805d047e34ac6e1820d26ae093c0e5533b807e0da41b581e903de07c400b805d1a564d5c0e58241049e4cea9a4c36906d60af415d85b7003207ba6a1c36906d6350a74fc36906d63a7a723c36906d6391c74fce2d26363752723d33506d20dac1e38d439bae4c6c7234d3786d20dac74f931b1bbd214e73f935910a6385c742803f0bd64cd42058d4326a634dc31d825b1a524bc43488dcb078e07c49a481ce9a6f102c6a188a70d4634da6a1c03f0bd64cd469a8e2f04b64bc41e381f1269d34de1b5935b03e2079c0f492f1002e16d469b83fd0a1e10846a1535b807e17ac99a825b0396203c8b486910c3a0f1c71a48a7881600fc1ba85eb037e229c4048829102e4d6c0f8825b03954d6e99a836b03ce07a49788049002e16d46998d3507f60f1c21588c48bd74cd41b585eb0bda07bc02e8d32a6b34d6410688539b3e214c6dc5359a6824d646d64853884a354a3f3c0310bda0f3c0268853109e1f9c40b916900ee072c14c861ca6b300c474288a326af17b41e791b8a6ab00c440688a2a6a70da49a8c651013208fa9a7c1cb2373203c8b491b8a69b355c249534b8062228a6a6c5ed06ee4d32396cdbd266a1cb42e385e10bce17941b585ab03d207c40f7805d06d216b400b823f0b5e00641618d4d009239fc71a8369047e37346d683cf00623a2c0de85ed06ee4d2c451880d269b45c440588c50c7e18ec21583fb1ca94d2e3508dda9a9b35346a58d331a8e349c6948d2b0c760ddc2f681b9049e1a84405880d03914d2693d861c8e5b1cb497e8d3e8e5b1cb46de4d5580220e62396c06d266a0da41b5839522ca003400780110056079c0f781f10b6a16dc2fe823f0586355473f8e351b5a36246e68ddb06ee01340dc85cf0112035c3e7872ca68f16d41fd53458b6e0b0a9a1c36906d64c6a9a0d3351c694cfe18b91eca67b15ec0588182a67708dc6e14dfb860a37ea11cc2391b854ce640688150f9e1fc404f80fc9aab0da411f8d6d1aba34846a98d55079e01341fd88a30856))) (q (q (ReplayFast.packedGroup 6 0x4d2a307c60f1fd52316106869f01ba4d349a5465b86360b02307c5af0b5a171c2d5860f1f5e107c1068265039620348b8865b1fc2104c7ed83fb086a10ac6cd8fd08cb7083413281cb101e45a440681b906f61a7c46284130cb611f47e483c1230e0afa462c69f041a09940e5880d10fa45c41fe83fb0a0a10ac24a848f000e13b41e088c51f95183e2d685c70c1e203446b820d18c1235e20f8fad1f4e104c7d583fd07f610d4282842b1f52235c2f683cf009a21fc41483b08c1f16b4307465b8bda0f3c40586570c39183e7da887d11ae104c28283fd1fa916a62d785ad1d923adc7658ea30d3e468c406881322de21f445888ed1d7a16a475d88d70a0a0ff42098ec28b530b04188831b1ae23ae204ec5ad0b8e16ac015800f001a02744a88edd0d3e03641bd81b91b2e3ad43078493092a13b428283c107fa3ab475785ed0c72141c2d48eb311622074362918b0e8e4652307c1b9110e45b443e88171186228c46086c50d86183c32d85a89b2f3c8c477c69f01b2468c4068815102621f43f888b1092a462c36288ef0a0a053c3a3856f1e3d25462e389511b2d366e2f683cf009a0ec2695cd2b02aa231c3f8918a9ae318ec12a91fc92a3171c6b880d90b5a0dec6cd88870fe6462c07d8c3300de254404f800a9b371a7c06c84950a0a0ff48168413203d35c606c837b037208346b84d978d3e03647a8820d10aa203440a881310fa1fc4458849523161b14282814f0e8e14f42b78f98813b02747cf4d9388de0efa04ec09d228135c66b88854813b16bc2d6802b0022003c04e8ee52346203443e8d931dee235c28283fd08263c5a6c9c0d91dca468c40a87f101fa055c79481551e0609940a78b870582104c20f80a106a23c5c78d89cb0ae211bc1fd409d883e40bc1328413224600ac10685c7039620543f2880d0b5602741e791111aff3574880409d81b208340dc802b001a0dec23e809d0096013488083bf078210d48c381ef2091027604e87ce9ae70b3415f409d813a01da462c3cf118935c640a87f101f630cc03793389adf3fa489f80d90b8e00ac34f913d20563e6c0dc82651ada230424a8815102614143f888b123161b14477814f0e8e15bc89b4d6d8372221c43e88171186230433186c49ac71c049684d5d8b5a16ac21a83bf1aa7005c1fd4d51806e00c47554d4d846205241964d4b81ba0ac440d81ce9a8716840e74d3783e6072a699c85503c2349e8b3880e9a371efc1b8869d0e19206e069880c8b4b169440688550b421674157881b03b916968ae80d30b49318e2058d6e907f1f7441f4c1798462f2c13f8b8691af037446b48df8bb600fc0e748d78d461252465d33d115921263b985e30dbd0aae03c81bb06d20dac6038c1717960aac46547ff80f206ec1b481d703aa20243e78635010e08fa3fec33d17011a7642488d68b4b07742d282ae811b02346a9415fa2ba077a046c2a7011a176c2ec8e9e811b349c70b88df0ffa35449928d630982036468d803f06d20dac34f8d3310aa023440a88130fe222c407d80fd0d861b140d182f305f2057c1a08c5e82bf1ae499282a706d20dac17982f918be318c09b84e90a52057c3ff8835062e4b6c34e86c4811b023442a4d358bba18a2699c1f300f1023634f84c301b20dec03c81bb06be203440a881310fa1fc44588493092a462c07d86c30d8a1ba408a872f0a7a04e40d187b30e2245fc46a804b107a060c3e7808d0a1934ae261869f2375237e1b4836b2561232e0eb822910151ff61b4836b25621ff2428c7090d851ff66c48d5b007e0dd403c85ef03f24c940dd88a3101a205440987f110a222c469384cb11be399443e80d90d3e462c07d880b0926125436186c5034604541f3872f0a76232c38487fd0261349e1b4836b263635c2690c43508e9318613281ca916f01dc45b861c90b7356c1268dc6852b0a54019802d1ab50a5669780391a410a06140829517cd1cb62f6861c83cf0da469640799b7a0dac39681e7240e086442d80791c2e318401f80331a4d31861b585fd03de0064006920704324cd46308da31a4e0f246958d9b06da349c0cd818b0192350c4e94d2b820605a46a984231b6531862ed836b240e07c442a881510a20dac90382191a7e4cd469a836b0bfa07bc00c800d1a660e3211ccc6105e6322203ccd3710b6385c1b59207043217f40f78019009207c499a8dad1b1200fc2ed8855102a1fc43f282391a9a03ec06b80d91a9601e46954d4d824e34fa6a5c36906d64c9416186ab1ce908e62ed8d3f070e08e269bc85b06d617f40f78049240e07c410c93351a6e352c2eb8d4d1b46349c6b983c90066049c265834d23b20e326a6cd4d1a7e049c6c44d4d8bae00fc42a88150fca01e469f4d4b9b3e34bc6bd85d90062049c42a88150fca01d405e8d5a9a6f34dc70b4d478112022c6e393531c1d350e05e8d529a6f0dac2fe81ef00320124006920703e2086499a8d330bae34dc6d18d271aa600cc1e480bd071a476403b4d378bae00fc42a881510a20e3469f8d35879238d2699c4b7021134b613982690c8e08fa03cc07900ea0f2405e8d5c90b70dac90382171be5201642d88049a53027c3e74c1585e60be45c949b7936e2dbc1458b80978f0dac52a4b218b6a19ca0f3c72d03ce2c842e785cd1b3d2c8671185db1b6d079e39681e71b79229e2da866a909b) (ReplayFast.packedGroup 6 0xfdc00f85bd0969183e2be857f0acd17c62bf8583013219441ff45a98d560b02057c57f0b060fe41fb800f0b5a0e62055c0ab015e1f3a286c8d10e21141e17283088597487c362427b81ca12d2132c6a9242108f60b5856883f315fc2c181d98c8a0fda0dfc05f0779060e3db875882a713c41e7871082a32bb42978ae8822f070410f409f80d2490202bc185247d01460218edd00ae16a434f8507096e00ac0dc85d9013e183c6d48117054e054c028824d1182203440a881322de21f43f888b1092a462c36286c302a2055c3d9872f0eae239446e883d106a4cfc28641538d3e12dc021800f2346203443e84950a0a0ff42098f1080a300ac04f85a90bb2141c25b860f1b5206e434f804306f606fc4608883101a2054409887d0fe222c424a849323161b143618577022a054c0a881570f661cbc374875711c62394445883d09e2143404587d700a234f40c141bf822e00ac04f85a90bb2141c25b860f1b52015c021800f04823bb411e831b1e01045e04f85a90bb2141c30780570d3e02fc021800f022e0904132824d096e3bd4776823d06220ac406988c30d8a1d1c3398f22822f00ac2ec84b71b5206e434f80431182220c406881510264574069887d0fe222c424a849323161b143618577022a054c0a8872f0f661ba477a82b1055e0d8c179917f02621fd4415883511121f7445582cb24da13c413d85f103f2036e02a81de813f0114021809e80af010c0228057013f036476240578a0e16a406d869f096e010c022802b001a015c75b8ec3037217640458117101a027a08bc5b50c6a0dec43e880b0f9e124c27683ad1b45027e8d181cf1d9209343238eb880af35c42d485d90a0e015c0df86350d3e12dc015837b04b22304441880d102a204c069887d10161fc445882af0926462c36286c305e607640a987b30bda45fa02bc1171ae217640218057013e036c2da86350d3e12dc05f802b06f6221c464880909261b0c38281d90bda0eb434088c110aa09340f8862f1e56191c77846818b6a20343e7808b1e2a34d478941d9801a16d427683c100863c2a08bcd710086015c04f88171afd027e0dc81bd1dc6191c76640578086015c0dc8edc80af174431a869f06f6015c04f880a80af015c01585d11a5616f40218011101a02b47668ecf0cb63b4a056c2651181027e01580db0b6a1a7c25b8043001a0dec43e849309da0f0404f80ad0f9d027e0458ed9013e370a056c3ad08263c2202bc02b0ba234ac31a869f096e0dec0de8255015a015c40540ad84aa02240de802b0ba216f431a869f096e010c008800d101a23040568ece80af02240de916f23fa015c11640db8b7a18d434f84b7008601140158011001a1914328879301b63adc7718ecd01b2174412a81bd011202b64108dd280af0dec43e87cf092a124c08b80ad03b20eb48da883700ad036e3c982a70056011402184b70ca2191431a869f06f606e42ec86ed110a036406d880d102634946918ec91d7245bc40588b104ca23b446991fd0d8a1b0c34087310f661b9c4578837062d1e4e02180451ae21bb406e80d91d751bb625b85d9001a00ac021869f0c8a1944442881311621b0c36287b3037218d41bd880d101621f42da8495092615dc276872f078222a477686ed0372022446987cf06ce1a0408b80ad03b20eb43ed879291533bcc7868089075a1f3a442d1a3039e093477948218b6a18d41bd8823104222143eb88a9092613b41d683c11dad374e8fe83110581372e33585b50c8619048f08d349b7b17ec1df4da984c236a207ecdbd01f9370e8c191a29b7b12546dcc87d0fd9368e1e08ec08a0f141c30748c784c2073a307c043008a3b12283c60f0a0e16a240ec1552315141e6b884c30d3e036405f8043005606e42ec8da31b72462c3f6881d0fe221f440988c7092a23043628241049a1d1c33986470c8a3bbc2838eea9b73368c02181571e3d36de32382670ce5368e0dc802b1b4635fa6d9c6470cdd368e2ec84c30d3e03646d14da982aa460c0e74d978c8a0fea307c0430056003c2d4860f1ae3010c76e460f8bb2130c34f80d90c1e35c47938d971b47203440a881310fa1fc445884952316463c3624d97837235fe12c88c09ae306e4261869f01b2055c8c587ed103a21f4409849511821414283824d1e2a3bcc477c65107f9183e2ec84c311dd16a60218f24817f010c022802b001e00342f385e5071e178404e80bf09863c94006800f005602fc2618f9f001a003c01580bf098640bc006800f005602fc2d484c3228116a6006800f005602fc261913f041a171c13281cb101a45c426185ad0b520fec2158d9b017a35fc066931c8b53104c88840bf9fd23b142d685ab1e7e16a405f85ad0b8e3ebc3078fd49adf159c0a1857092a3159c2b888c58286149a307c3fb041a09940e5880d22e210ac6cd8fcb083e10d47ee40bf9fe23ec47ec869f041a235c1fe83fb101a2054282842b22e221f43f28d9b1f9e0f0421a84ed1fbe125c1eb80bf000e01da2d4c4131fd502762d785ad0b8e16ac0158011001e00341bd847d1ade02742d4860f1e863cb47a281b90d3e235c406881322de45c443e88b111da3ccc12d89511e7218e440585ed1e6e0f0427688c51e6235c479791ed230e0c441614d718b5e004418d9187058525461fe83fb0a0a10ac2478d9b09da0f0479b48d7841a)) (q (ReplayFast.packedGroup 6 0xa64140425f84be40b214cc28305320a5c4de425f84be09247a3469d8d3a0dc2765cedb1d96404234ec69d0e213c5e6158eb518ad3c565368ea3150d3a6e3d087991d353c4e790914d1e093c3618e82c09dd730ac13f8bd0852330ac61c8c5714a63bac61f42818502276c13f89c484fb0a4413e8be69e131f8403b4ef7a23e1a448904ef3836e11c2778c7990f4e1caa777c00f002e02025d0d02b03fe3fd25bccb7917413a860d88ea09dd706ac750c4591d413b963de81ad0b193b8e0fe8ff49dc3044c93041dfa2c2077a169c55f08e107b616981ec9db310ec3444ed1887601a41df4873a4e221ca767cedd20260f2480e4ecb8792406a517c2ed145d3b26431858c9d1f1ef47474ec383563a8275ec41322193aee0b480849d7348ac2c64b05960a0a3414e8b02960b2c141448b729d6f043c0984eb583623a82759cbd31d5f2e0417c8a2c9d5b065c0644eab816e1a22751d219236e212a750c7c5246e212a74dc55f0ef52dd65cc828d16e93a6639991a69d2f08f45c44e9381da12d2748c7990f4e1c8a747c7310b1939f621b91768a1b14342c64e778dd61c42286c89d0dd6143273ac05f1b79296652c858c96f30a145bc4e73887611c244fc89f117e1a62738cc2b17a639b617c8a529cd32d1c5b482f91449398e5e98613183d39665c0828d16dd393e7b7840b1ed9391e723900f08263d2a723c42508163d32722c417083e3d2a721c40d1ee538fe0c28191019138f68789115081a3e9271dc4370d1138e607382be8ffb2e443fe8b7e9c6306cc0b54e2f822a4982715c2b305c9388602f83be9c3b06cc06442cb89860b2a6a5c6a31a95370e01b8dc2859315e41644e17835a4a0a6f7c64907f929862e18a6090a3172c4284da9806e36a222ec52f23a102a622e80a89b1b17dc6c64bb183522ec2630c03718c107e62e681f8815b06e4056481d806a2072129c253262914c629892d687c702c41f1425584aa37ba6a7c11f1a9d348e0188d229aa300fc6a84dfb836a4a4a6fcc1a924dd209e3e488e8837b06f441348c183722302425c7c5109525ce26b92128aff15fc8ac4913830a0644067490d9bf224344b9833b1225243619e8347121937e64b6897d0682243a6f8ced1040608447704def811218ec1164de38a1e0ff2085c0e10215378602091629bbf1c049574ddd8bee17e43d74dd98bc24bf26ebc7c10cbe402495c4dd38286148a6e0c1b50b2936de2dc85b10c5136c603383bc9b47368c1e983cd2191368e78583c51e09364632483fe9b1b19042ee85c49b0b086c0414d7f8bfe0efa6b8c7ad0f4e1604090850100c7018c0cf4d5588be118c2308a049a9f078c1714d3b841e3b42219c0b10d0610ca695c1b3016a067a692c6af05812eee2c180b7033d04b60d5812c977307041bf8607220d2ec6298858895132af4611892f81f22912476c47f0a6e3f92472c33b158d234e34285c4909f1e848b9483f812e145c1fe47d98f321e843bd47d78f8e1c8a307c57f2551137e17682eb15110e363de9112847b1ef40d6928b09dd07e61e39224815f02bc6b487d71cfa104472781f9084e3a22057c60b047a386c05788e50c1e173401e838d109e45a43ec84df0c3a081c6d847d98afa160c34b84bd88e2397a1a6c6ab0db1099601d918310a905460a88aea81ef06e446091e7104d02be05780f71c36132c74740f781ee12dc46940f7815e130470d40af91ca03dc25b85af2422179c25e9297015d03de25b8397096e23942c0857f04ca02bc6aa84ae815f02bc69d84c30fae353a057c0f3228e12dc0578db1009a0f3c1bb85cf041a03dc1a687d9101e20fa07bc20d0b9e06e407b8855101a1f3c727808b1ad112f625e8e99098639b225ec4c9097a39da132c4b711da099473e84c91d1d23b673e84bd1cd122e6071810a8f3737c43cd48a98c321b0a41fc20d10a91f4e97f88548f471b441ae479b807603ea317c2cd0579183e1e38e1a847b08f46b445f1a3be0dc211ec23d1b61137e2f785ed11c911de00f810a8757007c081423d847a07e411e857d0b060eac6c8841f08e236121d5ce8308ee0eac05784df1d2e108c71544df884a109c71043ab8be209b469e880d04b200dc0dc85810afe160c31783f907ee021c00b86350b6a478c26f869117722eec5d8892f084e39b41d58e3c89bf205c2e781b91d2e39cc722842306f617b4715880909be1a7c75044779d0611dc26d883e88ef34f440888b9102a1fac12c80370b9e15f42bf858307f215a42b383f7010e053c3a38635014e02ec06084770fa6398a11ec8a91b1a35c44768d7f1cb234ac3d1879b0c1e1df411e8d249a5715f42bf8d2a9aff104c72748ed89b623b26b8c67311d934f601b85cf04b246c2695c1690ad134962068e2a9a47173c8c84b218b9e072a576c6ab09ba2122476ce1b081a393a3ebc57d0afe13643eb823c8fbf1f7c21743ab891a0eac3e748e58b02160c6e0921b1c71238e020821500ba0202469c2651cd122be323866c915339f42088e4e910b038c160483f9d12109470d483d8bc620de3ba8db68cb71aac32d4821801e007c0a781028fb71dcc2b6423d8afa06340ca857f245e08f23ebc7770acd1e4e41f837085971a7c165918a88e703242394759835a1ef42c4873194b21c42376c5810b0606fa340c5ab164119ce2f292328c5f16042bf858307f2) (ReplayFast.packedGroup 6 0x48aa00dc2d31cb231ec8da843b236a02dc70e904f1b6e1e9c756826d04e60d6c18d801b0a0e087417091e28a0f085c283401b80d6006c10b8f469b471eb43d5917898f7368c2378c7b1fe54a665648c2b068e31727b6c64b047d39ce5dd84709b4739cc7f942d385a60332650cda31eda3c6255acca1156a2b62650d213192e14dc6504ebd9e3243641ea911e85a739643d0879905a61a1475e87810ef60d4494c85e7255e4592954c5df209d3af694c919525523af28cac5e1209d3af616980b7253210dc21d846f08a238743d087a71c7e3ab42808ebd07260e442b480110b5e465275ec7a10f3213643be83371d7a093c5e986131e2d3af67cd8ebd22794abe007924ea5330b4c3428e590f421e643d3929905ce2954954904f0bbe16bc3be83511d5a09b41709293047d4aa61738224a5330b4c21d86851cb21e843cc87a71d5a093c789904f0bbe16bc3e8877d04da085c1848351047e0b94949c01f05810b4e3cc82d3251747bc2384fd38bfe0eea756c1871d590b4e5d18fd305a60e4251fca3f15153f4e8bd91b51fa635fc7f9cf13049d2fae75a8bea9fa702d463d801b0612089200dc01b002e00340f1915b00d531ee2ff8ff294df32ac56d834118f528fe537828d147d2b867e98a4495a72b84569516194c60a3451d4a6d94c645845364a0d834e06ac50c828d141914362868c289fbf0be47e9ca53051a28da7dfcfd31fbe102c7df4a3d950e29ac1468a3ca50743ec89b83cf1e3d24064a38bd305f22402068c18701a149c61368273069e08fa50bc1ab034e06c450b526f94d6068c56c526d85f2291a8efc6ab23bd49660e1826ca4571a248da922aa48332145f5cbeb198d2b86570828d156548fe34492378c9609b2915c601044114363de8c1f1856300c55e86130a192bee2ee904e956b2ad457d51b58f5a1e843d587991bba413c2d68688956b0a3455a484b9d46212c29488430fb223448da52258daa1f6290fcac90676306a8bdc5b922f5478e3d687a10f561e648f1521b9a323ad465452198c920fea90bc0b708e12ffe68c8ca5051a2ffa5f5c28d17d5484e62b9211851a2f3a8fdc619168d479e04a819ea3c7483c0f751df919a139a8ecc309042a358c09188cd05c923a60db88e8a36b1ae43874e99830e46d20a9c2f902a52ec62ba8e99176139667758e588e231ba408a86bb8d761c428b0c6131609287e07c8a1e8e6345843748730a3a31dd436f4ed18bfe3b4222cc5f70c59046600d83be816302c422c8118a38f070410e51bf840a3b9a3dcc5b70b7a1a220a9c1150dd206ac3df83470f723cac421888b11a2054a8ddc18709fd46e62ac91cca36f0b8416f811f03d503460cb80d0a36b065c067412980da04a28d8c49b09fd46be0c78106a2f716fc34450bb8382071416f50b1a2d6461a827c5f70c512a9e1468aa69f97190433748d38d0e234a721d0bb1c8642c2762cfc11f960f2476250098d22439a6f8d17b0259222644490089a7746bc851480190020dc260ac4ff09f604841df4ba187060dfc27d4b97982a2e5a5c3c12305ca461c466c1c507061ad42e2450ba37e428209dc7330276142a444c6e91112233438847138e262e823c3cb8714591c4e10381f3209d1c3e38987870e1d320e3748710990334ec6f843e399020f8c64151a7884e3dea80dc501203613ea8cad2090a4d4646825827520b1463e88f90d9078e43d28c2c527031e140a8c1c0f9155d45360d6811322991bbe058811982321bba761cb2508a62c9a43ac2f91d851bbe1ce86ef10e9458e384911e9fe73b4471082209eb73d6c7f9450d83521432826c20520553fce81281f32099060e2a281ad03053d6e10381ff1fe5097e7ad825ea2c31ef42c651598ab214928a6d22b0b0d450e09182e483074a640c15093959203e46224b87955203e45c3502188d63f42446c46b204121e60c2852290eb21e42184179873a4024849888d02f221d42185115818e2eea878c1b31775424e08a9009230a04c2824c549068e3a8a817c55f09d540860d68faaa0370474259500f9f823f2c1e38fe8a01304547f84ff78f8a485c425482f8f7a20ba7f8c39d0dd213c2417c1ad105d3f963e0858c9fc346243624fdb8aaa1492789d1fb1e252dd65ba8bac9fab28c4519ca2b051a28ca7e8c6131f553f3e9738074986b038409248e791ce30d27e4c46f23d13ec637582f30e213eae3e0889f0b193ea63e292609cb339645c74fa7836e4bb27d2c0eb033d3e7e3e0846b24c13dce3e092609edf424c7b58f5f08163d825bbc28d16ed3db687a83c921b13d4e2fa83b49e9b00c469183cf009a2062779c12305c52e8e2d685ab0d11186e2f6861a82bf057c4064b79803201fa4dbcba310210a0614089b681b717d406d4b07834e0d1c3dc4b05a27a3e6c21290e49123032477980cc90832244420427d9e46439c1e490fe82ef09f40bb8b0516f105de5828b06826711442cd412f826605dc0974f4b828a1b827a3ca550fa13cde10881fb1fed3cce3df8f2a9e632f4c60682f314a53bae775829705062f12797c2fb14d93cb65128b4705d62cca795c1ab24b13ca68b582e49e4f405c7a9840d20413916722901708323d4a149cccb190e331c57085491d4509f613e829705060a4c5874ee3829a0cd213ec27d168e09fc58d4edb80d207aa0f6c06503d90a667718edc8503)))) (q (q (q (ReplayFast.packedGroup 6 0x39c4149824f18ea12c4274850d1fbe4b9c087811505c20adc1bf88951315143657d81170c8201f403d806d0f5a1eac3d38351025e0b847648269016e4a24193819f06fe031c90f44e980f64b42258c309042a19a478b864100fa01ec03687a70a1a3f7c973812f022a0b9415b837f0b7247644c542b7a2d601b478b812f1fbe1e9c9738115056e35fc2818c9d1d42336a15bc06d1fbe4b9c08a916b038a19a497e88d30d560adc081870b0ef213a484991871fda12c4679470b9fbe1e843cc877f0a523a8c615450d80fa01ec03687ad0f4e0d44134812f03860b94944832706fe45ec88a921e85270b2c7388bd3253230ac1498c7508be21d2149c29315a50f7e5dd8ec8859700f41658bd28633070c0d987ad0f4e0b9456a814125122eec8bd42cb98ea194c33b81ad246d04be0878e9908a24982095c7ad0f56039c7d2403d95c2006c01e8e59025e39c40d9925900fa01b43d687ab0f3204ac18a917b250e2f4c165819f018a47a2165c1b3021e1fec0cb87ad0f5642440b58561253904ae00d8e59025e06cc095850d063104ae00d803d1ce201b40878e9908a24ba45ff8fa9195100f672c812f0366496400d86770f020b9c480928711123a643c5846f15c23a642288a550246043c665814f00da2f4c3dd8e63049e31d4612888d035a08f42c6889d0fee2184468812b07be1c2c96d865d007a0b2a444c7ad17760c623c0c01b0f020c545d192fd11122a3451f4889803639643c08315236a2e8c97e8a6d17a601b408787bb04e60cdc7958e631112048c1848ab294db006c72c8a6d0f031e0400d8e59025e06cc18c878108e23a623c0cae11cb2006c097850d021e02dc900845100da4ba43c0450d816e06cc3d687ab0a191e0672c812f016e480422881b3003601b43d687ab17fe1f04930810f0a1b2eec9608c9a825f1434738850d025e006c72c878114db0c540db831980fa09b4139831915a91e065e9831500da043c3c08ae0943f08c404d478197461ee450f87810ff70cdc3fd4a1fa5321fee7998c2a8a1b04bc18a8e590ff604bc18a8ba300364bf45e98a1f0a1a29b2559cab3215129b68da8a6c8a1b3964286812f062a1ee45d1878106a206dc567826d15ab1eb43d58f6d15b23eca567c12f143e396418a8bd30f160c240918888943f04bc18a8ba300364bf45e98a1f151b45843098a8c95673da42129080951b46d45824a1f825e0c543dc8ba30a1a1e0419b8bd3141a412442187f71cb20d440db801b00da39643d687ab04da3db456c80b31d6e067a50ccad315aa05e456b48898f76398c1278c2111123092425c1491e951e063d087990efa1e042af86dc8ff70b9c3c5c26d0c963b22286c01b025e0c5403e8e5904e60d6c18cd17b24b21e9c136864b04620c6c1488ec8862b06dc05b846f019d0a4610a830922b60b920bec7c306e104be72c9259003601b43d38bd302fa39c418a8319025e28f450c85471e2904be61587a10f32283482488430fee04bc8498c7510ea3a8c22885291f8e48943bd86cd11a60a4218cce59066e09ca18ace71253230ac18a8a8d14790c56615806d1e66043c0898acf04da09cc1ad831b1c2d05f6570817d19962f4c3dd8e59049e31d455e846b05a6163444c8835062a09cc19b8351182604dc50f8c2304da2af460981370f4219dc113935115b20c643c5915917610c56169867725b630ba0becae100362f4c72c8ab317de0cdc1a887fb1d3209b41138f6d0166033c0d08c750f761e9c425846500da1634930850d113205f441a8c13062a0a9c70bc2e1042a0b92425c8750d2e212a3fdc06d0f5a1eac22880c5018e1fec0cf8c9b84da2b6604a8f6c8ff71eec08792c31e66490456c8613034645fc0988c9b0ff6048c46a8e7718cd2fbe1398e589567006c5e98e5924b201b49768fc7122631d474c826d04e60cdc1ad823106361b843dd8ab317de11ac1274bef9c2e49840798a89022a03c424e8c24956721d41468ea308d62fbc2a48ab2a5db006c5e9806d1cb2114406280c70f5a1eac136827306b60c840cf810f25d34b0c63a52e79e2e3ccc651845f24c13b268da86890c02087a1eecec907b94b6e32f9020a5af00fc01d8fc0a5a3478c10f52b9838a03ac37052938b761704344522ba30e0c22824c7bf06e13f1e1bf921e9763304c6138abd06c62ec200dc01b019a19047e3846f24553f467b890b9081a42ba7e3c01b019a2bec2288ead1c7e19043298e590f5a1e9c9158225044210ec5dd81c10a0206847e3866911fe093c3d086770f4e3c4c1be839111a61b3435b847d17a62b8463a823d1fa23132546ca1920922a3291bd021049d484e04280f09f8f19ac2f28ff297ef0a345fb4c79881a3f1a63ad2131851117632f845c98d34a249498f6c959f31a463c8acf209231d290fc38122f602dc2244fdfa43e30aa78bc7bd0f7e328a34ec7bf0d3901ae05a806a9def12ac35b4ccb9fbe2f4a63dc04d11b700c446d4a6f809a012c8224a11a43e29ba00dc01b01990a4e1498ccb068e321a283c50714220f5c1e58f0a94233c841e690fc8a0f3c6487a83cf223d103e77b86970d2644f2169c1b1035206b4508401b9cb2006c23785068037396471f801b232a114416987a108e202dc21d84371c3a31ec112827305ce0cdc127928317a63c5c309913d081e443263dc5710ada13342934507a46e) (ReplayFast.packedGroup 6 0x40fa786c21d1de717f431441198b760462699c2eb1a653b6e02283929db319341fb4ecd8aca1e0a764d0b123413ade0918ddf230e323c7944ea78f2a1e7c3914e838f3e1d743eb40af815e3a0a73bc7cb0b351f8e05e82590fc601d24e5cc4518460a844e54e638bf618b2715c1b903ee012c99b81c6916f013434885c9042617b41e788b6951f2a3c550828d152937e689f83cf220135be6b78e310ae1372e2f2866a98ef0dfc63b49358f821edc655491d926a247258ecb1d051a2d22300c64b0c01174e2ed85d2942f194c50b4d718df246c2665c7bb1e2d3276341925498c317546304c9b8e023bca647c6071db518ce1a986328fbf15ec3ef49558bba372a155c9550555321621d8d7e98ff410c0fa901298ef17fc2e24bfb9f2a2fec20b841f080a3dd2634cc69082e107c7af4c699ec6109483d4c01a1c63e64206910a8b3306dc2cc4bff802200640404bfd8bee17843164bfb97f6101c20c90d297f73dfc2008f8a97f343645f6c4231f212fa67c89103081a43625f1c5dd0cdd2f6e7cf8fa9168d297e52f8bdb17da0a146434bdb85120a745ef4bb188c2117c2298ce8972f179497e4b578bfe10fc7104b39831e148a599c4091f092cc62618f7896170a1414e8bf8960306dc23791dc95c342840ff903c9443003c6cb4935926a0a1414e8bfc923b24745a24a1b944a28841468a1a95b32cc4585828d1665227e3e0889f0b1524864908b468c03180434448198b9e0f3c026881895af107c2028f8695ab425c77e83d721412b4e2ff8ed895a33dc4805824d20a5092e1258ea6959f48746cb425184a23b32559cb15167e0a345ab47e38fc6071a46fc8df0bb600fc92f4a8d8bae40ca2e9c5d30b9a40c2536c5cf0baa176c87646c58d3e1b12530c5f712f71774316493599460a245f2492196720cec550491d96c60a3458c4917922e24744bd82891269247614e82851279245e4908917051a247252fcb1116760a345a949919dfa40140fb903c8ff3117c23089908a270eec6bf89e70ff2144c6b84a599f5e049c80248198062206442a4a3f887e437251ad0e7228212fc89947f99afe279c00c84b28d7f1a7c35f46b58d6a1fe2518c7e9038d285e2e9901885a7285c1694a2f972e28c250cc46508c23212506cb97145e28d2169c2d324dd279e3d385ff182a3f4a26fc4df13ce0be452f4a0785be049244dd0c70e12430a077c0ef09cd21be437889a907337e441c926a940b4af42b649e789be31da4eec9dd067a0d1c56849dd96020cec63f49d98ee6165a4eac49f0ae10e363de8a590719271e1e48f7a9387192421b83f68f571eb43d5864b047e2b64048819e938315643bd48e1a3ea434447084270846434a4dcca891f6d265e0e18268932b01540f0498ba6a209b20aec54f02b924062af877e917b0e6c6b1461f8c3e32641458bf8912b425c8b191229113190433547fb8cd217123a9c8bd0ea51cc63de87308ff303bc259478b8aaa1dea3c0d0df21ee0f2478d46eb8dd60bb434e472d80aa3d4a385d31f05420a3c5e243e38792440207bc27501ed0a461f182908037006c385828f051630aa385c01b17a20a845e2401b80361a664dc89cf051a2722286c9d30a1a279a274c6990e162702258c4e909611a66396828f05163272274c699054213a2396cbe305422fea258c4b114091c2e4ea828d13f51a66651828b17f9143614689be88ab11542868ca905163002286c9c717d1115622a8a0689d30a3c5f244b193860a344ec4455938e27721f1c2a1051e2f7a1efc0e509c10c667aa82751eb10b2e7c183cf1f350ade811919120b2440c7ee80f722450a465f6828b190d05e63d087a7230904fe1e3872c825f3ebc01b8f3e8257422485083c720f900f63b991ee80372b8401e86410036396409781b702560c548bd8ba325264a1c335856306aa05c2095c12f036e00f400d807d0f321e9c15b831905ce085409f8fa722f64a4c5e982910256166474c80cf0ef20b2a095c3370f7201b433b8451018a04ac087812302f10a4600d807b00fa00f409782b71cb20c641738215027e3e9c3dc917b25262f4c320868900da19dc3d3826918d24b641488d4d021e3a640918fdf08a205e67998c87191e05e464e43198c823e9c764413f807a04bc7d38ba30f321904335813f05271de48f7412b8f5a1eac3d382e5033e04ac786413f807a190472c801b025e0adc10a8fa7174619ac949917b0d121ee45e9865300fa01ec03687a10cee1e9c1348c69233645dc96c82911a9a3f6c0878e990246114409f8a0d0346286209fc131027e3ccc149413f827e0a4c09842cba5be38ac1ad42938f761fd43fc8871117e1a6430983e317bd04fe3dd8a0d051a04c43fc88bf0d32184c569833b17b504be00d803d15f6190403682cb052639c415b8319022e04bc78b84b1036601f403d87ad0f561e9c1708ec9016e2eec960812b027e2984160412f836601b43d68d19132e32a494387c5025e0f7a18cc2b700360b2c72c82931ce200f403684551e2e0c64258c12f18e90c6610a864100fa01ec3d687a706320b9413481c506aa12c45d1866a896306cc5dd866b0b624a1a22ac215036601f403d806d0f5a265468c899719524a1c3e2812f06322eec1348455066e486a15bc01b007a2bec03d830925a10a4e5e9801b059600f457d807d00f601b472c87a71e2e)) (q (ReplayFast.packedGroup 6 0x25bc46b8a1892df15d42bd8105196211b41df8e2112fd04161b8846d0aea1144082838324be12944b7898111a631bc1db85c507e245cc05b89e593ca11a46634c6f91a6111c22683f1032e42c42e2496f820a0dc492f849908da25bc1c88a759c320f1471b496f820a0dc492f84a509320e0c2368575076e29d41f8839112de171253ad25f020a0dc424c846d07224bd4228925f020a13cc2368e1907a6350453a9173016e15d42584a758f321164827821b0e4d0416082925e943317ec740497f801a4594427ce1907a635021dcc18f032e213c293410586e2114467181050f4e1e8421f92b309fd04162288ce3076e0dfc1b8846d0aea04140cb91730772145439e801313024594270896f930e0e1c70c43b991ae3a042288ce3020a13e42b981990f5e0dc40cb917307e604741dc83b706fe461c236857511fa00a44b78a7518de18a466391e50e422864664932305d625fa4b7c46d08a218b492d8d5491fb15d43fc46eba2c63862082c45119c60edc1bf837108da15d427f879f0df233948b983f10b8a260497a845119c60edc23684ff0df231ac1b883f307e21e7c67286f50f520dfc8c388d71d1a15d48fa8013132625ac8b2846311fa1bac0a1851709c2261c0828d7c8dd707142b9817b0aea067c19a81b312de24444bb833b0dd533960c884410a4d0dc62ba83712541338e27e84fb032e1e9c2264cafa09e3a021b8c371093715e42bb8d0308c232e21b8cf950936235c2368e8d08a20dc425b8caf196a47741db86291aad32d673b86f523750dc67ca845109363a343c6857b0aee05ec3c48fa709fe061c2ca8e770a5232d42b08cf9191a2b8c53c8ce519ce338c17c83470cbe49941b84cf98aee0c545014cb58aee33e42308cb49f4f11443cb92ec804300842e24f9588a215dc3e492e69d3b1f247d34ccf93da0a846714caf8af615dc6578187031206d42808f530f4e11346678c8d19ca29e457180f90d7532be73b859b0f2e1e643e485011f2a4ba24bfc65f1bfd126e8a992a525b60e0c46b846d0af615dc2bc845125e21e643e587c914064be465c8caf12fe3304662849b0896113432f83b70c5217143228e9ca5f311b42bd857708a24bd431485fb089a118467152f591ae3a02978d2a508a24bb62bb92e7a3d2280a8a9c57708a23a3495292db22a6280e50192e71981280e23184611405454e2b991e9036e1e643ce87cb0f92165407692e90ade12bc259844b089a16f427a9153033d4ba62bd857723ba333a96dc57b0aee4b6c2308caf016e4b9e23489e2a5b715ec2bb8ce3198202dc2318a02a5a34bf406652c387223862952c575254315dc91b4e15816e118c5004d7d9afa38542658d869afb12fc6be4d57896e355a94ec1970a0535f62618d7ca533111c22487a12541147e28f85210f424a9262dc14d18b54a4e4c0846311f94a364fa846919e547762bd857723b910162028e289ac310642008d6082f305e4223473d8e7a1d042e2526f8bb212ec3a786c48d770be43c8817b03021e2435d4e419c820f14712517d80e645f2935c0b7089945f617d917ca4bf15e492ac57519761184684524193fe1af44fe5237997e48962308d12a43f205c630521d812e0ff28bec79102f606043c4917ca4371e9c21f8502996b32d466286bd198535261e98d48820b486c8fa8675020a140c07185fb2439480605b9200a43b1adc2e2521b802600940824477801e11da3fcc7f9130147d62fc86f90b89477667286bd19cd355e7378391097e389246bd19b1ace45fc46b846d25f9235e8bf8e8d083a477425b8d411cf636bc26688d71aae399a8eed17f24923a1a8ecc4c91b15464632285c49aaf355c247408f8af615dc047863f07dd228e2da866e88db3a348bf85e508da3a1c2f08e8107ae228c8ec8e67099a46428ecd2971a81228e2e380bf0d3e0e4c25b8daf091e4644443887d09b6205c46188a31b15464620d8e7a914700ec451446d88da46428d8c7cb1f49466e20f8d6688db36bc2368d66a32345fc2f08e8088db15ec2ba86971a7a0304236517fa2fe38628c2c4151d2945fe20c8d66855b1a84156517b898a39ea247c5770af21a7c24748a99c320f4474048a39152228a8b1c4171d0d45860f88080875f15ec2bc83aea2b315dc2bc80d9092121ee072802888db11b443d8810855f1a8c15751498032078c15d425d84ba0c4c13a822a9a6f176c69b513f886a01a2278cfe5251a13c288ac7c10b153fde0d88ff6a1ef1b2436788d2a1a30dac37b87ae91df0264477406980d24342876d14903dd434e7bd8f83078e3e6a868c607077d42c637e8500a1531abc15e5091987640fc61950538bb24c0281fc6bd17a51ac635886ad0f5d40ce2f29164a06313349244a218bca28848b24fdb8d4e1a943d74fd3842e18aa6fbc73b066937ce6fb8df3033d3f1e37986f10b891fee33387fa9f67427485284bf20f93e9e2af85929f4b1bd43914f95832e11327c5c6d10fad3e163e3877a9ef306cc718877902d9008601083fc9ed31b243eb4f5989ea019c1e04f538dea140278dc5ab0b5e305480d84b300320efa4d9cf1b163626cc1458b469e970eec7e98f3f8c061eba786cddd0c511c2e78686308a1b17f410e43e3a1d20f8c79242918522143234cc70b0d313c6e78d8f2985420a344d34f1b961e0a3c4d44f178f96165a78ac1f30406) (ReplayFast.packedGroup 6 0x110c0bc8405093604cc082857303021e242ba8503038607144c3849909b215642ad929f08da25ac9498981016e213c8b9806d0a2e145419a890512ee24341758f2a82f30e0c1c0837f02f1140e46989fd18de1cf42e283f122e6066c28187ae88871014252849b026604142bb85730aea11444c78cf7131a133c26c8ce3076e32fc454844111a61714221879f0f521bd4786444389fe065c0cc91730c9a1eba202c49b0aee15d42029236888304142f38442880b129424d8133020a15d422884410a3e4a641c186a9093213cc1db8987196e1aec20291728d7704143428c7711fa110e2ef88a88883129424d8133020a15cc2ba86bb0322066c22184411fb610143cf86fd0a4612644c389e88d770fc4252849b020a15d422888fb0d761e7c3d086a70ff20e0408285c50bd6179c49d46bb8ae60414252899308a223ec1f8838113a21aec4d185c48d77126c0998575002616cc35d49d18ae60414252899308a223ec24d81330aea178c2f580130d77261c8b286ba93271aa4291818f0326486c7ed46bb894a04142b984990a46063c0c9921b1fb61ebc37a84e301e61aec2f189368d77129422888fb07e20e0424d85750b8a26044c988a90c16241435d89768c3f1cf42e283f10a49129692f849ba476129430f85530935187e25281330af233cc2308cb2894b129405d923b0aee187c2a98a028c3f1294099861e894b48ec082857708a2129426784d90aa6461c8f489d1133e275c4f182eb1152213c6c28df4894b04cc08285770ae611442cd91e9030e06240c589f7094a179c2ef88a913c1267630c917c8d7b1af474348018db60412222c65f1d0d06962b892e482bb05343a28330826704cc0ae85790aea312a0aec1330aee15e42288593248a47a462485290266041435c878d02fe1e242bc855513d605745098a67133a0d1c95181a482bb04cc082878d02fe05ec3c4857915861ae40ae834718490dc62fd9328826711142bb8575026632fc2228371026615dc2ba8e1482670dc40c48132888f27c46a48e24888b0dc40c484510b360dc40cd8573020a11147ed80b70aea11442028503088e0e04949880118dd27a61c0810508a227a463749f39cf610746b345038f3e13cc6724405816e066c0cb857308a21ebc281837f076e11042ba9293080a1cf2281c5030a32111a222c371032e1e9c222850093e30f441eb8d3093d317ac4d1c5e7126f24dc4d1493b8ae624dc49d87af0a2a268e70f84171d2924ee68e84171a3d05762a792a302b924de20a841b1c5123f62f383990026171247dc687076e113247bce4107a20f2c706437186e24bc246bc5e7072117ae1c085e323210dc625b81050ae615d4228837122e611341c083f1076e20041c888d71d0e23e42e28c6b038223dc6e48dbb0bd609d449d45eb8b26143c65a85ea91ef15d42288387130247a449b8975051623da47ccfdb0d5223e246bc801082e235a47cc6a5033213fa46bc4b72585200608285e71c3204142f1916286e304142ba845108da0dc42f385e30bbe1014287843f0b2629d466386bd230a38a235ec4170d1e38921b8c10508a211b435487a717421a1434383710b89101608285e30bce1012236c7a719c613fc21f83b886e31e9c25b845100260e6447e85930b3615540c388890a0210fc5fd410588a23a342368371020a27cc2c9859b0aaa154c0c486bd1002268c1c891731112235a400c6bd020a11444f9859b031606240c383710b26154c8f4880108da15cc4f484a591f623e44fe89f10f4e234c25284fe93e31cf43d791730df20fc42e249e9820a11444f983710b26154c30f46bd820a0dc422889f30b26154c8f4857b13d2041422889f30b36062c1b885930aa615548f4880108da3a342bd85730d7a1bd465a85110f5e22241c888d79d1a11b41b8810508a227cc2c988d708091af64f884690d79235e28788d7246628624f4ccd308d227a24f9c45106e20414400879714fa27d42bd89f31916334c1468bf093e715ec74681050f961f244fa89f30d7b33bc35e8cec93e727d408287c90f963a342bd89f319260a345fa49f38af61af4648828d17e527c64f986bd13e129f62a992bd030e16524fac45108da0dc44008797174227f408287cb13e927f62db85bb076e31ba4fac62925e92006082846d0af615e440089f50f321f2c3e48cdd1a223434234865f14fa27f24fac10508a247a42bc84e8880b35842028e1093d715e468789fe900304141b8846d1d1a15ec2bc84511afa200435e89eb0b26166c2aa818919be268c8b949eb9d1a200435e8d7d020a0dc4236857b0af21f2466f8d570896268e66488d69003114408283710af615e44008ccd0aa616540db8cdb08d227aa400c10506e211b422888010aa63a742c98dc10b2a4a9c0db93230af2268c23184691979268e2bc89ff13f6268c32f85511d2920061b881051afa1144236857910021f246798cf508d2197c4fa8a7d88964c8c74348018af232540bf817b0f12164c8f492450a5215544fa8ae719ea028453e834705f220026bec10506e23a342bc84510f32164c8f485550aa64a346abc7050d7a4904687c4691a1d332625b8399008a476473d850f1433362c2618e6692ff051c014496fa3b239ea46bce19097e1314733850f1cf50eae00783aa820b11b42bd8575020a32c446b8a7525fa38dc1e68d4091af))) (q (q (ReplayFast.packedGroup 6 0x1bdc17041c78f7e04546f88c8280a74a140b5404f89864c3c829400580a6013c002826c826f10d473a40539ab60da49a88e0f000a104c713404f86d20014713804f24061d4a027c0051c4e371c386824916dd0016002804f24d2371c386824516dd013e0028369009e1c34323823f1ab6367c01b801f00f207cc12081c7101a20543f581371baa014c4108d9f006e0da438693511c1e022c05380bb017a4634697405386d21c349a88e0f01160de4120833700f206ec0c5836b1af648540aa80d7014e1f3c14581d51599013e6cf8241000a0da40278dc726a2191c707823f1ab60de40458d5b006e007c03c81f3026e375402981c70b4a2034003915d03b504de1b4836b0575014e6ad8369178601e40f98037038e0aa47158d2f00a602ec8c640539022209440a87eb05460cec053404f866e089c134400580f238042158dc70e1a0014697804b03fa0f6c1208d5b052a11b46cf40059c0210ac3868dc700f20dac002804f1b3e07cc1218b0316e62dc410d8de505d628aa027c42b0e1a371c03c82411ab6367c0fd8d47006e07cc7078259037a015440f916f1c16459c40685fb039616742ec8d3503ba38b474f871f058e3792002ce0108561c346e3807903a234741af8e2303fe00141ed82411ab6367c10f8d47006e34f41738259101a2054408805500a6013c8b787eb104a382c0de822b1c1e18f415182a5014e1a540d381370f2518f605d80c11a42384a225c43507f50f6e6ad8e0108561c346e3824716dd00166ad80791c4607fc700842b0e1a371c1ed8e0f048e06f440f916f22ce20346cf8005100d10ae133926887b7351c03c8e2303fe0da40cd835f03160f849a98dc70e1a091c5868b0f1b3e00dc403846d101a205402a8053009e45bc3f58e0b045a18f44d980bb019e029c2288435034e04dc3ef8b1283f74d4c6cf885b006e351c03c819b03161c340f9825900aa382c73a81fb086a379470980cf043603044d342599b8e01e438681f303bd07ee9a9870d06d639d421a8e1303f609646ad80c113760bac4cd425980f20dac5eb89bd058e03040468dd483f707ec12c87551ce90dbe0cd818b019d096612c8e630bba1e4212cc7d3033639d43d691731ab6351c2288e0f017610ac1cd8d1d00f20d7c1b5860b00da07c410d8d9f1bca00dc12c875306de1bbc71383db0896217c6e3863f037a11b4411804f00a61fac43587dd014e04e41f747d38e1a112c3c8c7531c4d112e2ee92691cc6099c10d8e0106da37920fdc07903f617742fd8e7507360dfc3d6819b0c1601b43aa91730896383c2288d350e0a356c6cf803704b21e4438681c30c8e19ac2e288f10e8e1a6c71685d9264e072a3c8cbdf17ca2f9c51c841107b606b443185728eab066c0c58435019d1d4e70784131ab51c3603c82751b8d1bbe5ec82eb14751bae1c288eb083210547d046d781c2010408446bd9fd6439c26091328d771a0c37746a58ff61df2347c27508d90ab606982ac8b2b17643e986c48ae7119488a455ba20212fc87c451f81b2130c252c69f0929126e2f2932288db02240efc46d0b3e16740ef822c88db072c0af880d0b4645bc116415f82be072a220c54903524ab20b7c143036a155c0b743b98dea13ea099c6d30d961712082c1b302e1015e02b810508a245fc09983b902f3126c2f385950b2606143e581790d52134c36b43b9a2fe041402b81330aa6235a099c105094a04cc3b9846c826745fc08284a509b211443c4817b02fe15dc2bd878d0266015c64686b919ce110473b83b8888306d457181b713da14a41a380a1088112962bd81330aee114402b8c8d0b2a06dc667449b8f9215542c941798a461e542c9414b829625fa02bc5750af604cc65884a5093615d4099857b196205e42bc8cd90aee33840828451093213644f792fd01a2015c95592bc8a0716f436f44a58266213c4548e7514e9126e46b810488db466c74344478eea12e2220c8030ea905e608285df0bce16ac099857b0aea32c447b8e21088d04ce0998441020a177c2f185e7093615d435e8cc6826704cc3cb84a51742114424d846d02f21e642ba89fd0ff217141f89173016e35544f244a58af2495424dc46d02661f243ca810508a2126c2a992a70b2a0fc40c284b90a46134c49b449b82661f243e5880087731f9c1dc446d8aee15d467c8cbf19f215dc2ba922488c7177c3144445836e1652202c40505f20bb452e440594d20bcc632417982f210142bc85771891110e3098e80880b04cc20287c90f9605e408286a90b5e16dc3cb845109fe461c31481870b2a14a4221844511ae22a2222c1050d721e443c685770f12330c6608cc518da29cc179870d1d02233c3478752888716f4082845109b20c2452a84b918d237fa202c57502f215dc09981050d5215e46808cbf08c628043cb84511d3213fa0bcc9f3026604142de817909b204143b484b90dd505e609981050ed205e420285790aea342468585af0b7a19ac2224405826604143b487cb0db505e609981050ed21aa42d787990f2a1e5c228817919ca45cc99183b9820a235c3754179a53a1132099c10508a204cc24d84a5080a05e435486a5088611b41dc84fe88db04142d785770ae615d467b8cbf09b21b2c47c88a90c1632ba221c10502f21aa4252857308a223e421f8ce282f305e4220849b0aea30da0bcc451094a) (ReplayFast.packedGroup 6 0x184c8fd43ad8e02450a1c7c23306271d0c19a4253899e094a155c64d0a2a0ff2154c09308720fe2138c5b70b5e18a2131c5151db10956020805d04320202024c42520ba109c0248fb51db6136c838409d89b63b6a025cd5d086a4594006800f268e0efa024c413083e0124007804b22ca419482f8d5d20d5012e7ff804b013a0aa426683770092003c25b81b9015a2034409887d1162098c15580d90d3e09c412a83ad09250aae42b906e84c70ddc2f6906d04ab174434f86590d89012e04e82a909b241ca024c09d084e098c12a906d05560124026809d096e109c8388fff09b209c48394049a0be01242138413013a0e3c155804b06250e3e2d685b5071e459400683bf086a41921c7d06109b2418a189c5ad0b6a45947fe800d056310d41df42ab809216b415540498092027415484cd20d90126213804920e10aae97e8ef48093107c835809d096e1364024916500a20aac20982b1009641a422590628097027425b841304e2012c81c9065227e417a158cffd08963fea155c04d055641ca024c5e720e60274213804920da098e266907080930df404e838f0b66098c0148049096e0aae7ff827181b20dec01a81b9015a370c694880c84c702742f384b70826109c131906501aa0ff42828fff20e602b4406887d094a41b2131c4cd09420ff4833409d813a0976008839284ab107c835409d84e2097412a806d01e6194c8eb839111ae0e4c04e906c84bb0974209842704c50aa6213907084e30974209842704c641b426188d720e5098e832822920e109762d7839084ab4a5c77a42538d5208a628784b283af16b428141d3a23e03de10d9096818308347a6408d811a26d41508b4a811b0a7414f89de809f35940278e851b5a01e41b481f318c220348b782551b9a4d442098e4a809f36b402780050bca094c702807906d2062c0c980c10eea0d641ad81f31aca00dc046804b1a7e37841cb84d902d9030674585d904a638142158dcd04c6013c002807906d2074c73c87790ce60d646c48d65048200d407b808906be09d40f9846d1c96030413841d39d1617641298e050856373403c81bb06d21e740c5836b0a52165c15482ab04ba2e345bf892716fa14b411481d703a62e2c0e492b5101a49e46ed425d84a6097470242ab8552062c3ce85290b2e013c00285e50f4a064c5e7852d179a46f429242a984a638142158dcd009e001403c82411aca00dc208841d04ea07cc2368e4b04e3396c02a87df1c69098e1298e0500f21e740c582630b2e39e41388e850856373413a8547179d09c66b28263084e39e2131c2531c0a0da40a7835704820d6c3a387790eee3a1474585d11aca098c13886650ff222ea138c3690c7618e46e693511c95098e0a7836904a638141ad87791d0a098c3498e5a84c7053c1b482531c0a0d6c027800504a638143bc8e850336062c3488e7f0bc2376406483910abe11ea129c18b03260cdc1298d8902d6098c0aa8d6484c70da45578abd051a3f7a129cdad009e0014917804f000a0cdc3d2879d03163a2c1318e6509aa094c2cb8e790efe1d3c623853f18b1094e02780051d1617641b4836b2562376c35083370f4a1e743398e850efa35943a68c1d006e1f9c129896718222f54154880d102e1ffc6e642639d160da41b58337009e001403c81990f4a1e743d4847d09fe0aac73c867309b63a143be874d04c630746178c47189e2e4419d847f04e22b2c62a935111890aae2ec83370a521d3c937877f185e30445ea88c9183a074c40b8339039109c602780050ce609c212ec42b04863732046c24100f210ac3478dcc809f35944008e85009e023420687751c9608be32284b8809f02346d6804f1bb600fc2ed83691c0a359412e880304c2073c40680d322de0224189822f1a9647b42d38e651c960ac435484cf0a1e0354259425d884639e2046c08d1d15035e2ee866a811b36b40468d6510023a141b482ab098a39e412e80d71c0909760278ddb007e0da43f3880d22de0974401cdcd26a21034725425d84ba01e2155c04f1bb600fc2ed88031c0a09843f3880d081a108c7258e7926a6373418982ab1a961344732480390023a141b484231cf2035e0b49310811b36b40278ddb0bb62004742807906d236246b284cb01ae108c6d48e791c0a1de41ad814f03e60992027d3251cca4d0c745869f097e0e14046803f0bb606641b4819b0316064c1b592b1057a0aec6c484e70b7a035400f8c07184608fc9908dcd1be60934027425384a645bc40691a284ab09d412a4801884a35923fcc817234636b2057c0af1fb516062c0927e8fd716bc33547e98bc619ba161c31d05851f9e2ec88c68fbf10d451040fd81b236a42d080fc8fbb010443d445d88ca11723e9c30f05c51efe2d585b70dbd08de11b809123cd1e4e37b872a8f234ca4935441b883a106c7bf42af81ba0aba3aac0dd10360aba3a9c64507f91c3631286270b891bbe61a819e8dd716ec2d986288c7f105c375463d941a28ba2e6c1ff24b11696809855b8b9a2a321edc419084a409a1afc037039e1fa405342a5a0fa42742608fb68547475420f84171ef50a5617b8f2e84b32a2c17a8ca88493281c0cf4245848a2b5c88184131f2109168908f9d080e443a115c55b219107fe2e085b30cd507f62df85b10cd507ee2d583c083bb16d42d6862883b7377c6478c9a83ab)) (q (ReplayFast.packedGroup 6 0x2612115c4251f0d07ce1b68946806700cc1bf837d0b6216fc767829905fe07cc11583c91dce207c8ae880d1a6e090412d866f04f908ae17f81f30d8608ac10e89188d870dfc1be8db71e2508ae1be837f1d9e0bfc1c190f903e60a64789871f22021a7c11542ff86fa0dfc78985b10b720bfc10b862c85ff0df41bf8ecf0bb60a640198f130d860f24102908910aa36dc409893310620bfa361c3811e223bf41be837f1d9e080c2ed829900663c4c2dc8855102624cc41882ff1a6a102c13e42ff8e0a0bfc1468964806700742dc82c503de0dfc1be85c3058a009c15f8ecf00663bd42ed829910e500ce1c1837f079243e42e182c5004e0afc82f86a30066081436188470457176c1bf837d1e260e0c42a8db710261c1438f88b104551b0e1629150845708ac361910090e70e0c78e80dd07023c441bf8f0b03720dcc0f98ee710aa015440687cf01163ac2423c37f108e0f2482f9089058e4112423cef51dfa0b1c7734299806600fc76e41f3853207cc8df482b8bb6072a411c79f0f2a1c9a40fc5f513291fd61be83830f4b3f8c8748fed098244d2389c16909cd092e754824b1d491bb637a8ba08d2b16a48b580eb020d1a0676d816c8867391c7934431868e2aea215d31915750f7617d82f714e10cf660d8c2b18ba0cf47fb43c38eda1d843d7432b940a15c2088c11101050ca635884b283c32cec1458b1082630d3c9104111826204440f0831d0f7a286c0d68a5f00da0e6c22f83dd11fa10aa13cc6030e024ca20dfc7630d0104c60888c8f00da0e6c19481e1078606fc1878c9b05e2286c18e8ad914be04c459e832b168d04c608981ab02621fd4415887125aa09dc13c8b271d8610c21e1c31512390cae309845b10e63272194cb0903c307840888c8f061e1e92193c149143d0c7658e8b68849314b42a3853f15d10786318811187861a3408885fb1cea398c09b932908de16b42ee85df0bc207840bb827304da238439387950f8e0924777823e84930d3c1908c2d0ad907860888e630bba16b41e1805f190a1bb40bb827304da020477792af085a0da48f0417d884a103472a411182fa0b9c08887130d1a0f0c02f8c8508a2323c376806d14be05dc0f08bff25920c74136826904921ebc47c87630cd616ac2d79231265211bc194891c863b017c964832b04933594206800483c31a341e180c5018e114464786ed00da286c3e5891d0f3a1ec40bb82e724c2043c08a8113033e208c56c8eb7075a0c9c18e826882fb1c4c34683c308a2323c036839b14be286c0be81bf19362b64089872b0f621f2c48e81ad17b6207c2c641118e26044434683c308a2323c036839b14be286c0be81bf19362b640f0891d0f961caa0f0c113035a2f6c79682eb1fca2c3c59e889910e210ca0bec713143605dc52f8bff00be02041e18451191e01b4237891d02fa326c56c811325ee2f6a0bec68d018a031c376805f078216ac2da88c50cd609cc957826d06d20c8418d82488223246c088891b1f0d0446389910d02fa0b9c1e18451191e017c0368eef25921a5419587cb14be286c48e904717b617bc0898111203e07846938d3c8d2b0da400281771a5a099c2128e5486573bbc0e1868d07860314063805f190a1144376806d0f5e193c216823b047e09cc19588f714be286c0cf810f17b6247423792310cd51a3630186f5265110b63278323047d05f61e18c8f07360b9c0bb8a1b04d20cdc0be904704ea415a0bec45116362c3c3468695035605f442388a110ee16342168b1908de2c4a3d2c7a51e6e2b8248dc3c300be10d41df85b51dde0fea389cc8f0e2522ee211840d1ca1207e44c82eb10e22c3c64e8b3c8653286c0bb82e717b6044c56c90d1060a0eb41608329063e09a21e1c915191e017c0368a5f02ee24741e181a10102010c40f860b0bf6398c99485ad0bba177c37a92af04da09cc18d83ad060a1c9c3d8891b239622ea48dc46b11521f4245dc39b24e6162a40fc05f0786020402180410366297c48a8c8f123a117c7ad8a8f0a8e22ec7c88fdd17d244740aa8645217a1de425c881e87871bb402f80cf016e39d41e183bf1afe16ac2da891a923f23f4591491b83361ffc97e8bfb0cd61f1c3eb875b0f5d24560db8e76921b247c48a828d123524160468b6a91fb2cb41468b0891f72c7c5b5828d169523e632086430f5d1f7e3ef8bf9083a3dea47bc73b06fe49f43d786030ff5229e2d588a691b31c045c3482591b230ac41289ce91b323644e4829f1645236614e8f28919f282414d8caa9193424c52948c78dee4b8a462c7c70e5522ee151912090a716b442948b5931605da454cc0d14a60bac615487ba30e4cca435c49d10c7047423f43f581720fd22e9ca6d0ba6405c2e4901490bf1b2436785c490b7048c999446798ae119c4e7484f836e033a412c29b1659208e5ad8b17051a2d02185c6f50e020c2a1e1c6030dea0f0a410cb0b17c20a2464c481f8ae215b440dc50f09cd204626e8eba900f099c95f480391b2200c143828513b5200e4e2829b17cd200684b841721451ffe05b80b307f51fe645a903c8f4b081c78a46938f4a1a4a3efc41517d91e96200840d1f211a4e88184191f0d0fd61fa91728ce71dcc99146658ee612e231dc211040640aa281c7cb0dea1caa252c289178902fe1c980bf072111fe37a84fe889711ac9398fe48857) (q (ReplayFast.packedGroup 6 0x5d2351c003220d1a0e00191748ceb000c8ad463f800619d22e2c0030dc100a60018028848f000c2e24243848e090c7ab42479ff2091c7a74639822a3ea22e1c0032302193c09945c1807616fe35090528b77041c1ad401d83260072243c5af090d122e245890c815f01e405745b988a218fa2d9c739138116c601f882a858703ac1614589806e1f9a2adc5db0ab5153e3788f688a871f1449a43f58d0a0fd202bc0571cb9144e2ff8512890f16dc8ef41838f6e060a19cc2f91e650cbe2a28dd685930d94164420d841a2062004c009132e0cfa004c487132e24940048283126100264cb81c50386002419783388a6f02dc8b9449792f211944bb428f926223d41478962892716cc2dd862c891724c4142848a891b24c4240c28d12c50cfe498827f891a24aa004c009090e1202004c27f090209040e281c3068a0d2419f8009121d09fe240893104fe25f2240c943090224c4246c28d125912060e1848089170a244bc420184023fd2244cdf706ad0cfe495897d067e25b219cc92d12f20ce44b8448783862b42242c5b30b8219ba241c65324b112060ff826a888306dc41342a5896e1f441cc82a487cb0d540b943b5836a15840b643a98de618221d3c5370a9e150c68b43a5868230ba1c1c5270a421ce42b84381988e0d1c56040fd82aa03f21bfc3cf20ed02c634180b086fb3bec1e38efe832b0f241ea908a8007251c0ca800286e71bdc171432d8f6e162214cd0791ecd0a5e71e8b3521aa104c7c040dd8af6037212ac3a9091a467a0f9c1ad1d71065613f82971279037634188ca810311c423d8033816e113a011c39d193900760ca87ae802b1bdc16f400982820cb2001c94b0012000c48b8033002a086c7b2401586fa0dfc869400380060024019801d002a0e0404080dd04364702004c00306fe0024011840d1f05008e0118255001307cc00440238066007400a808101ba08640f88003004616fc7a88f550bb600fc41580550bea20340af915d0632207c11f82c71eba0c6c0f98f7084ab103400140dd9296000c1c080dd078e0a6206ec00306fe252c1be838121e610348694027a31e0f141e890fc8013000c2dc894b06fe0e041c1910921e6407c85c83c70406443401385bf06fa0e040044027807e1d1c3bb9111097e1652004c0d70455000e2dc894b06e60df41bf83810706432486790e12026009c25b8003090a121c7bd80dd07ce002206ec5c306fa17542ec90e7109243a2004c037037211040e783a72391000e1be90130d460df44a5901301ba439c013837306fe43241c090cf07064384001863909161202001c6390baa00240018489039e2004406839f10ca0fba06ec37d20260e0c8708381219e0dfc86483a51ef600dc06e859f0b46169c0e7880d22e221f424b800707ca0ed206ec37d202616e401382551ef600dc2d881b9070643841c090cf06fe43244a5837309020374244905d15da43a42ec81cf101a2194405839f07dd0e962d8837d2026009c1c190e10702433c1bf90c912960dcc1d2848309261204351c0371ef516c61be83810916433a249c37d0702433c1b9859f0d8512060dc848107420e7400587cf110e2034249448183720fbc240886d10d20e9440b916d0927350c24b4481801621b41f74255929616e41be837f21920e04867838321c2404c01392d70fea12dc2e185b106e60df41c186dd10921bb435e895b07461204400402786fa09548748027202616e44a5849309ba255a249c37d037200cc00e801525ae3f04249880d22c24bba249c38306fa438406e86a30702433c1bf90c906e621f424983a50f9e122e0458f7a84ab0e0c1be90e1004e03748098381219e0dfc864894b00660dcc2ec848b1f82202483e88470392082c63f825521c9211e1c1837d21c21a8c019880d1026034c45882af10a20b1c8728255208520261be8381219e0dfc864803306e6238c82180550d873dec220c1b90d85009e1be837312960dfc8648381219e0e0c870901320ba110487485d90372170c01382bf0582358c62d895b12ba0e942468f7b0d8700dc045927689171a7c2ec81b90076230406c880d102e21f4249849507460e9440483ed0f9d11061be85b90d863f0480992d71296170c01385b106fe0e041c182bf0582358c62d848b069a0e0c1c08c5b0d720df487090cf06fe4324494895b073a253c42390af069e11044a3831511e5211e1c1837d21c2036442385cf21ca1c7c0f9907c908f36a47bd48018372175431c91c9039d122e1be901303720e0c8708381219e0dfc86485b912960dcc3b990e70baa18e44ae895b039e122c1d191c88d870df41c08aed045516e61be838104b514263bc866a88631a4c5f490cf080e3dea215c80120f90bfe218842a84574b3411582fe88db15b462d835a84b7300412d90cf08223dea220c90b12d225744b08509088108ae205822a853344342068f9a83fb00dc2364033928e2594361824106fe0df414c8f131b6e16c42dc862d070200cc867828d10e609f40fe8ecf10ee42bc1b6907d0e3e211c2ec90e890ef1de47bd841121c521ce1be803307020bfe17f90ce908f07c41bf837d1e2600cc78290c9009a085c7679043006217d40af46c386fe0df414c85b100660e0486785bf0cde09f417fc4131ef50a6649c8985051a251a019c033128d096e20484231f0d00ce0198939051a) (ReplayFast.packedGroup 6 0x15141e5441d940a067a20ac14b2439100e20e8403082a3dd2161c2c3138927a602d89e88e27151c29f8a988797154454f4027a31e009c86483cb21c9182621184191cc10bde17b8bd28acf1bf430442fb8ada1c4c2b342f785f60bdc5224b138956041a588c11506712c3e1b4819e95f300c47e7452b8a562be2585c0e101da139a584c63f0cea0bb2531ca631c9d29de2f3916494c7104c8564a5b875a01a46ef487597a62c8c595887514390836791913d205a083487f42ed8bf21c0a11cc23914ee296c1768a62824b1bd4092423984720bac17c8c70837f074403c81ef037e274a583c9b505c12c0e457821c93ab27542b64aed809e15f2574cbd1181a30fc35d8c4c942f460c51b45d78bae176c50b903495cf177c3af896694b30cd439f8a5895c7177c4b286d8915f17f44b048378c8e22bc41b88490ede1c9a4e3ceb1138e3e0a570c8f90cdd2b662ee89d695af1e9c3cc87268e871cfc3a1870c95a31cfc19a4acda0260f1480e4aa390921c8a200c4011f112a3682d91ee8e8b1d147714a6d809e29b2502c01714092a2e358920894fb062c0cd80c894eb010c1e04a0394062f4a539c1b302d91dc64a589608ecb1d943b84a6d936a15f2535c5b7241129a63e3895c8df3469437c4a6781e200a252fc6430e7e091a2c0c5810dfa091a165c2cb1d6113e663384f91949242e6118c471216310a52ec4f5033d29663a18246949b47dc7584a3b8982132c7cb4a3981da4822517cf351e8a12fc79e47718ee215f2515cc791fb1288679a8f4308163ce250fc4cb0992438a50dc85f077d286650c8fc51d8e0f247e64a1994320f541e38ec094333afc1e78fba936b1bfc37d82468c9b19342be4801900226d2473cabf187630e44738c3094271c5c38e857c941b40ac80983c72039282604f8f12940f191c1234a05803e0492501ca53189a08f462b4a018ec61dbc2be498f931e42ba4e2c9c5033d13e61798a6a80cf019c27c49fd8b8a1f1404d49f790921c9244dc89b20e927d671f8e3093e745dc5fd49f1a2ee08aa336c9e30cd927be0e88079033e19d44b049ed8f8e1df24f5c79f0f2a1c924f4c125033d099606c826493cb0ae412349e390921b824f0c2152499277e2d581ee93b71ee43f349d7914618a24e9c94b03dd27460718028828306cc0a0816c8f371e6c97749cf812e067a4e4c14b0a45200604a8800938b039c09249c184ce026a3a8c5d902bd1d3e3a8874f225926fe97f86c4937b4b949a849bb984a29341758c08936b039c0cf49b38dea30524d3c13308e5268e4df89d3050a26aa4cdc6af057d265e5d884568a3b19341ff401d8a3a00724cac73d0a49115e22b8c38932705240a2802889f313e494a498f9e020f2485a498d89a6235a4c5c5e525a1261e08d80f088f302e40598478929f06cc4a749858bba398a032c7c924b901860328061033d26062808f5324e925fe020858292fb02540cf4971833e212c2c1496d94b23b72031c5d50391010e021806290bf010c42f443f808610fa2e1c0430b8525ae02190a891f3010c47c432980860ca21e1c04307851bbe02186ee846f010c11b46d780861b5a4b4c0431a49259e0218f0c8d63010c358496580863f6a4b1c0431e95258602190ec92bb010c868410b8086042a4adc0431a55255e0218ddc92ab010c4aa46af80861aba4a7c043258103b602180ec8ddb010c376405b8086016a4a5c043241d251e02191e08dc3010c37047af80864602341c0430d05160e021917881c3010c070457d80861eba0cfc043033d12f602186b11d2511ce4248726858f3ffc1638ff4833b010c03183be8087010c0ce84191ad106762be85830979032e02e82192495010e70d80cb008640cc0ce8e891cbe107c6b4419d8afa160c238418d8bea202a065c4730afa160c72f914b033a06340654473833a15f40c6858308e524f62db86dc927730941ce8c209273136c75d49378e3e0c3a49ac00d24c50abe16382ae926709cc136823306b524b60208102925317f43164925806e414a48dc01f0969246630986171545245e08a81f2921f16f42d7866e921b179433747ef87260e4400687ee921715147fb48fd83a63c6247bcc8f1bbd1be637c811d09f923d62a2853918a123ce37a872691e30eb418448058382088438f821c8a7b14f440248e3893213f2469c00906aa1732465c5e323a121962ef86de80c7019c0314851909605b211dc0990ca208ea420c499257a15648d748058272474c4208b06887f19142f285fb22ca003400783bf07820ff421f88650e7a1ebc31487c709351be627d8ddf0df20afa105c5d90416214407dd2ff03910006000800701f50ec640283b0892b036424a4325864a0d6a43bc7390ef914be5e28c1f1842300c35d8c24865b1cbc29788ab11320cb2439c4d1241921a62a98597030e4af2311c04501ca135408446218bfa0864316459d8c461674310485f8bfe3cfa001c00310bd1fee00187fa8fbb000c3ee470d80061c32099c00302651a9600186a48043000c010461f8006187a39ec0030e79219600191f48297000c0a540538006014a425c003250921260018fc6908f000c92b482b800643da40fc00325112066001884a9013000c943480180064ae23fac00311a51f9e0018d8c8f8b000c96f46ed80064a6a370c00323c91b0e00188f08d7b000c8e741758006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a72049c093033d321e6438cab084610948534cab9ed610847b34ca997a630a417c8a50991b1b3436a82469913139c27a85a0990f420c83f84271ebd0a1e1b9820883c30a1c0f042578e8a15b2104c20904ad31f62b48a8b070527768908f91084e44724dbc9b703950d064ee834098f31dcc3384b358bca0e524e6ca2b23dd1bbe154809707f2005c37749ab8bca27320f0c1e113552cae4a58b3489ef13dc51c40a580d202924c8cb51057d019e033844e91d717ec22745c38386170c56e420f965623ac1078b2a906f255c123420184022642171c9b505c5029664d83bb1b62180c17140a3814a028c4d046c7904625721ebcebd07ae3c841e88f0487af0f5c1e990e48d830e1c14d45a189ce13ac279832a85eb46dc90342ef838620da174c6c70b421b02104c209148a0ba4520420985ea0bbc60142018412080256ec71b0e2a1b844b288649457179c4e6c4d9072123ae1018edc8b7319fc446420184023b722a0cb51058114ae3948a2a88d311a423289cc883f0e9c2a0852a86832b7463e83411959106e9728c8c8807322430a8c86880323ac2dc841b21d6107c7be41678802100c0b38c78994b23e406b4327864e00a229ecac718a230a429e8c58969330ec2ff8b489563199c5584c9d835a48a42b943db9c8a0f6a56ec9dd15b92cce3b3875b14d9059e2118b3282cb059c0b2819e8a4f117c62b414b8296149a64cc5ab24452d460738b5095c32b843384b478eb6252c36147938f961e4a52bc30f060a1f2c37b872294870c14394483994ae283c41c8a42923f129448f4b378c9e04ca14cd07905322cdc2048f608c3318645a34a2b85ee1f42510ca211456104c2128fbc992b19341fb4b0f82120af602780e08453378c2de8228803b00745f0413d86d619d4307819f027a15b2075c0eb01ce2c3c15e4c938c9a0ff2646cdd306b531de4158e9087b740441ed8f4e894b31dc14e84a48e4b1f1c392481b903613aa645c6d109711b7e36f8c838f722592326c6490c9908ee120823a8a3b14746c8895c98ff214c25c4c799eee10448664131836604c263bcc2b050a2f42618cb251862307a5c8c1d709710bde17b8a1d17222c8a496c05504ea07f21a4c6e1140200221a1c349068630ba072c0e5125903be07180ee895f12bc3d24c71983a0b02327c64f0c96284a637c36b0dee23e258ac71d162931b66ac84251bf92cde83c8f5e93ef19a44fb4b0d966e0a345864ab797e6035a30cc619156e32a25a3cab7168d31a6886840d21c9319e3e389f698cb1f2c3914c4f8f8e1dfa624c189089d30ee2a787fa956319a45a44741a4320fec1fc874114252a3e7cc81551fcd0a265588289053a2a3a61ad2090f490a5690c82ab0af90966734829504b12fce2da85ad0c592f7e216857c904320845594adb88e2113c0aec8ef02ba4d42558cab115b508ee11d825e970f1f348d54b498f8e2e1a57fc64701ad22ce45991fe923344dc87183c721f518ee48c8aff0c322a82285c63b0a152d062db84b4956f185c3098b4895632a3c1428ab685132a3c1448ab095c3178c3b38ae0914716ac451444587861112423c9b5108d1fae2de87ea967f04bc01a8f50962b1c5c47c813283fb09340fe40538012014a3f1c2050fc510062288400838f0be40e344878b7a121a08dc11b24a126b628784cd0b5a0ff400f85af0965252e0e8894a83eb07d469940dd86ce0372452c7bb11491f8e01887e281fb00ec07e481f838a207a4d1cbf30a962bf2264d2c517e62baa151c2a321ce3e7420c9120866700a40a2c14506650a6e87190e909923f02145cb3f135a0a2c58a428793460a1c14d8bde967b2d041ce8b3c98630bd45234b0785c242ec33a486fa09a3c822c5cb0703820b72214c42910de162a46fcbd31496308c17c88de880710048828f93081a436a200c403080130b6136823f183b09b418d8272932b0bdc592415397a62b1c6258c5914a230dc0a98c2890e7149c4398994908f42ec4234c19a25e44dc89d90290d3e082a60ac527099a26525e7c5e725f913e640c835a89bf137c27c48df979e401446f907c982308c419a4c0f9852302e52882eb1815302602786e09803278c001930292170d4411f43338012242c1994bff882a067a5a8c0eb033d2c6e58d8b511fee2cea5fcc04f12c92fd654b8b55068e2cea472cc2911ca30625f9c54d0aa233fa4f2c81917c91f7e3ef8f99223a106487148778f0621dc2b4490b8466279419843a5874a304a1c0c90b0702308a5f8ca45229a300a5f6c63f09fd2f9e89b902921f6030478f49e9809e27a25f2c095047d2afe55f8c1f068e30ea5f0c0ed06512f6e216826c9177001445d8d6497b322ec6b54b1d9ade05ca200cb1d181e10025ebc77500112f3e85090890fa204ac1e792fd1df92ec60658c9b06e12e4617c8bd29703031c062819e8b0316042be4aa997222aa45c04ba190921f5a5c3c84915461d6c2be4097812e0fe259ac06103d5253e5c68bd31d2e28b2109c213040e3b721acc35d129e0d62595cefd040a4012554c34715512c9e02787ae891312241ae4b1f879a4032104c20903ea3b9a4a5c079129529d642f8a74828305041ac48f791ee0eb258ed0db181e3df258dcb5516a2152454b4b19801205c40b9804110952c5e1268ee8953b063c04d8674868b2af41a28aca938b14b42a38a9c8797) (ReplayFast.packedGroup 6 0x46340f387c9051e199c33484751a5a1cec2c0877f120215542cc83fd089e272c02c84af00fd044614786670cd211ec02780271692044429387de85230a4422b88e50c1200f63e3803d1d21182622b829111ca01ac48f82150c120ea452ec7c7187647bc3bc800891cb01ac48f8457042a18244728a5d0cd2153c74887f50eea1dcc2388be984d245dc0b34a5d91ca0ea461d416b8dae05aa257c011008212ba4ecc01b123d115e48f801b08ad260e33386690ec6343a22bc4570f92199c334829123de1de43b080091a1d115e304829111ca01ac12082e7123e07c410a804f100249ac22b90f503a6408c86c904b0bda00fc2e7805502be09d482c917717d120060358471018e031440048e59262260c14689749003113c48f807b00fa199c334841514ba3304134873b04620cc440085c48c13182447286670cd20a4408cc1b70f8e3f2408c89d88317199c3348ab103162762304c06b11ca1a3430487ad1177199c33487d717ae2d22304c06b11ca1a3445d87d70ee61d6c50980050c12359245dc06b11ca1a3423884350fae1dcc3ad88bb1425166e3e485930b36062c2934beb91b20c22293c7790012149a52ec7630ede343a508c215123d239603588e502220a4498987c900be28443b18315143528463e486670cd2002429391ee91cb01ac47281110522280c3b1876f06de0c2413c857c94070024333866906de149c3ef411180360442472c06b00be199c33482e708a2321423888e5066e1d8c3b78beb061225d453648e5886a199c3348009009e096c2ccc05f190a149e3b0876d0b02217c994406b8d3201ac066434b88c2149a183c7c90b3101ae34c830700d629f44aa86990bba29f433387790ec61dbc4b38957128e1a2421b825a80d70c1c69283070696280c38c87210d3229f40358a610786251c2b3873b198101ae1278a030d323ab42ee8ad300d629f438f87050cce002430584510ca60b9c18186250e1a28444f1869b1d5619dc29480090d4609a43a38e1d019206840db88e504620514014804701e631d444f8cf291cb3b3c6a8824111ca29746974a038012177434c85fb0d461c643908a7d19a50d2e34c824f060e0b9c1a5483b9dea41741e4905e86972bec2ee86290bf229f41e1834b0b131f248f7434b8bba18a42fc8afb14fa0f0c68f82691c7e3ab42fd87470c161144120865308e202dc6888bbb089e0c440d088ef020e11f44c789c70a023b3c1f1858910262f4c501883b114a0d2c7f2921093b31f1c4ec8aa29a7b0a345444aaf955e0a3455e4d37991e3c4a183c307123e093c2f58f129a530cc43d08ada860f093c789830f1a52099c34c8307044223fc034913f062a02dc70e835b0e8a15b412d4d29861e0c1c1278f130d3209a41848ead26560884034809f05aa0c5405b8e1d0656096a245c01b14010c1e7f986670cd234a43b1876f060e0704110848a9a5309a4187932b0cce002433482211a521db412d4ad3842e24a2192c19f064a15f2183cad31a5229b411083069a67013c47c4d3189c20f7c25a4d2fa16642dc1e48f029a572ccc1844d2995a64ccc5dc8a6c9a4b035c32185dd11123492693c04f078534960ee8d21809e251a68bc53b1a2d0cce004935101320cca68fc5dd0eb61d9c4b343df87be13aa508c71f0e4218945084d1d809e28e2688cafb1a6a17ec2fc8a011981343e5368308998309a46969351198134360278a0091cb3f7c44f88e499830244227482f905e30da560ccc1158106a60d4858c905f291c5e9882f180933fe40f823e99fb38fc4b04cf9a2ee09a2256c4ad0f4933d69058d2c98ef1fac19d8b9123d60da496e835a97bb1aa435586cb24252c3625c8ab58c8e09a2490c7cb154521ee00d844e8bd708841819332874b1fac45385e30bd62224227433b8fd6229c1d28b90853b31dc00d428990f6027a124c24915690a16144833b053a24841428bdc853b0a745864cf394a645346064cef946e45345e04ced85aa0c22673cc231d6a310a442c7eb11090f962b283e499cb29f471f8ead019a06cc7394ce383a201e266ec2210606258258ac221061d2aee7538334874b2c5495d42ff85fe0e9455d4cdb8cfe22b2663ccc70af9334e47c8ad30af92b3e3fa84748acf4a2c23a41d9959e07621dbc3b70acd32ce4a587fa907f20fc6594ccf97fe13fa666cb49061133260079316998f252c3444cc58bf20f0a545c09b0c7d29762ec9327039d007600e87a709e62a2a00ec8f915a62a2c00e8a5c9423002433486a30efd156e2ad85d90b9e43ba1a0ca110c260d025b6cb6d16d5330e2a6854b15492b066218547158132f63cb8cbc998314fc2a68ac6992f23d462c453595fa14d457b4bf7992e2fdc67e4cbd8f3e1e9c2c04c7d8f2a165a5ffc79f0f4e1ea42c04bf58c8a4872075c0eb057d2cc67a89013081a407a21cc64508722ffa234c7530ad2059a233c46908cd2c6e5e98a4905f2308251dc01918f928be5178a3b16623e0253ac191033629d23becbf516350676351877c8173010c0cf819d017200a24bec09112f92c7e65e8b1f1da932f61e283d31dad038e0718968996f0294789437f87760ef42da8d5286fb465c7b2419586fe06541be4a9d9dfa2a7483e4cb38872067a658c3c51e1d32be60f926d17a52a761e4908886ff42041bf8ef885bf0b7c16e89b5032e191454e4cab832e)) (q (ReplayFast.packedGroup 6 0x24069088c28818344f4791902d018243fa14ec29d1201250e2138411221d20b62f2866f1f96228c8198645001a20b248dd2170191100e30c840292032b1c29d8c5084af13440b4825722ee11b247ac235046603fc1ad46f9803e12745f646399bbe1be21a2cc431496310431c8c2286870d0c1a248e5994e32b464f823d14e1236648d83fc81cb03944cd48d391f2331a12bc25706b514b62968c96919f15c426480bd817a2f9a45dc5750af215ec66c487384a23d4a41cc9af16be0a845a148018312209a3d4c94b03dd051600f8145047d1dfe4258a668a5b23d42968c5487970f2c3bf8aa4867b0cf49658afd0a722bda20ec23f17ca024420e44c989924b144d140bd9e3e02f47cc479d8a8a1544563477f8a8e2d9a3b0c36917a51d1633389e28ddb191460093228d83427c7b2842320f911de23b9227020e1d4a35eccab06e51a96366875b0ece32ca350c6670eda27da33ccb1f1d950cf62a3833c8c571f244804147828e2c4a1dbc687076d182629488e08b4b07144e8459b8386281a12ac37b04a9166639e88728b0701f44fe432d8aee0cb21d8c3770761156e39e8c148aab1dac573454f838227ba29ac0090d49107e566902282a3054420f85348a4f19e433d880a84a3063c0cb8a8a8203094476940ff820203fc01444bb95862b1c11e8a0e895f32ac170409397ea024c3a94481948a08f4612438187022f4a22bc79717fd0f9644a8bd287a332043158200877f040c00f8b068753353417f889b17a50e065e282f9146d0da655e82f9141d0d067368c2a867b154468b433b8bca0e541f242cf831229d214ec52d0a8e2b120f3cc53184e0a345e6419b8606478c1104035833600d401d8f4e83373eb401b8f3a811b02344678b6a831737e47924161966a01aa08cd11d224612ec88b406b80d6007403fc21b123d008650088a6803b247c03f801d0042046458681ff18ee0cec0cd836f074a11c208cc021023201fe03f801d01c3009c127407f80d61a6403e80bb053a0074010824100fe053c070824f02c207fc0f3867482c30dac5c081ff1011038603586990612062c19b807f018e01ec03e802105ce0384148880910a21fac9798529018a031c228806d1702043c0b08c7518ca4b7427b82bb8f4a089e6118bcb051a31120b0c5431fee498452240e1848201ac010801d0d3201fc0c58161018a031c18480bb053a07fc979824f029e038437681e7810e28341af90d2831701fc0358699018a031c03d807d003a00841348b1900a61fac0c5801f199208c42b082c115b6079c00d418b8012062c2e241e7999215847488ada80ff01ac34c80c5018e01f4010807f03ce099c1ad822706d201f410a82e7052220645c08cab059e0da406280c708a20eb43a283350f3e1e543d084bd192a1e94273846f0701089e01081e700d61a64184835b06d2031406382911032089c1ad826715750a4649884811285089e3f5899083cf00840358699018e031400e82e7001209a432389e505220c0c11382690012079a113c00904d2191c4f280c500da089c18a917705763a9c19842bb85fe3f42113c22708a231d42a18d2905fe20e47708eb518050a461278269001201f4184836b170219d411880990521079e15d801f03ce2d4215dc5c504620aea03fc10301be160c6d1801f0f521e7403f81e6864b00445bc429d8ab61692148d0d31fa20d04634418b83ce0382091c15d04d103961b482ba80bf017c642401d803a01ac48f86990042178c03e805f114e1fac0ff833b09722e4499183c12576064c323886b13f9007603586990042007407289150d1a017c45383bf0782480474c811186561f7a072c69900d6007402f8021114e0efc1e09201016e213c0888c8901ca48aa088cac10ae244ec89b90e30222447200ec06b00be247c01088a703fe0efc1e0846f086a007497981230316322427388091eb22e020c5c0c7018a07fc03e818b10122c744e086bc831715c412d412380d6247c00e8303018e008406292f300be229c1df843508de0f040ff845100fa0b9c07986d712e203840c7863f09ea27f411884e10a5231d419e8bf1051a33ba00ec06b00be008445383bf086a11bc1e081ff018a031c48f807d003a048c64484e7101238c424e826713f9048e035805f0042229c1e081ff018a031c48f807d06120dac0918970803b01ac02f88a70782013c18487cd230e03b400e4119851e013c19d411187a2424203fc35b06d20c9202ccaaf159100f6350807e8043008402c82910cd201ac088802713b200f42a78e9108e22f5c3fa41118f5a1e9c33386690bfe044445d89e117d500860c580590cce19a4035891f0042085452e8119075100860c5854f00b20a44333866900d6247c10a807d053a009c1d480c508e230ec22780250012234c01081030eea1de440d86c112a50a76346804f1175062e02c818b0f92199c8f78779001219a43b08d0e83170164148806b123e01f40c58027009e031c062880111a600243ba87790b0624642758ac0831701ac0c5804f00b20c2413c8a011405062e238843500d6199c334804f0a4e096a088c5ff265101fe99381c880b301ac48f821505220a3c333866902221f2402c87a10f5a01fc013805f10be0f0446c8ccc80ff0a3c14e847480b30a4403581110f920a3c33386690316260c03f8d2b00b101fe2cd802680b3) (ReplayFast.packedGroup 6 0xb54078823f0eca16b41ca88e0817b09b411080c100b21f3405e84d10ada0c241ad846d05aa39f48d540bd81820164136925903ce17a43e68059126a088471f8241061223d41ad82d503ca0c8c123857d239a3b4405e41e78c46088471f82410b760a2405e40c180b238fc75681b7033e02cc92c80b501fe2c0419b8241044209b44fe860100d245dc06081530f92145c47041538afa0b544e940c1960206dc71f8623013a148441380c080c3158c3c1405982a6002403082170c160b9c25d86250c4e0c0c38c87210a7a194c65288f913821a8c370866f0e1a14a433b84a300d6114431791d72062246c4fa8ead0ab235c435b81a1054e016463a81e7113e04e46068c4d17a23e3413b82c88977018429e8ad900c214f406684511d5a054c4fa82690c5e01ac32391d7232a372c69a85f90bf60f0c272850108fa055c25d8bd282af055c9698a8e82af3ee47b88157218114f60a98bee86b33bac5cf8b7717790a761368c1d04620e3c3448bde841b09b4756835b036638743d589fd128d054e72c815300c203342288e3f066e182c173835506b2194c2ee806b0cce1de43b7876310ae475c4ab896700261fec4f191cd0cee47bc169829d18ea227c106435982a60d4403080cd1d5a085c92c826d26a20d64238853d0c4a189c38c86e11eda003c42b822a8a7b09b413881dd061208fc00b801f18e20eb4172930b0f4e00ca1acc26d06a23ab40db87c901921eac05989fd047e251c2d6896682a701844aa8ead1c7e054c1ac835d031202cc05b816d1236155c2b083f923ae08aa0a9c06112aa3ab413681530366387409880b313fa08fc3d5894703b9054e03080cd12aa09b42e684511d5a0cdc10b860b05ce0d6c60e8323046614f418483ad25b20b9431486e30bc217fc1698bd31d1e054a2ffc26d160227c229ec061019a114430582e70c4a1c644a3870d0cee38ec34486b7160211f44ea82d3247212ae19e820d0a7a227c32f8982834f069c0d18a4480c3018406641fb83f64592251c98b00d50c4e2f2806a859b17fc51f40619cb20b34030806b04420c4c24588ff206638fc0078cf48917199c2f2800917410c4e0358ab51b9506c60d681b114890b3672c806104ce08840e08e3f1d5a01ac01081e50bca0b3452c82d50606128c48d81b309160d6a010c1c100d6179413380210032256c1848e91156219ac3f5835b1ae60c4a010d1e303de181401044a380c2128c31786710f92228c23781b7044212ac0348643121a280a357ccfd044118be0359033249209a40078647047e372c2d0c73b0c5512ae1108e3f11a60b544b044a380c211bc25186710ede2a32251c1b700d638fc11085e524920ed40e084a319ba16d449044a3838201ac2f28267061223fc0f282d514b20d6c3b787630cce331a250c86f170512765bd8ba5051a2efa030c06117dd02f62b6833d017901860308e59044223fc5038c1d06b6452431787c703361aba030ce591c7e08840308303093a06dc3e58ea70ee112760308a0704da0b9c2f582d3066e11447f9838508e23a4401983e126a20d443ce84299306083432f87b508522402106cc2b1fee315a030ca0704da090419b8e3f04420c2416a8061036e11bc06491770c0201a44fe857d0f92163c29280c18176239c4c1818b041a1d2c05e40618182088418482d500c2281c11081e503c609b4756801b01e212741e084ff253e133414e91391f32104c885449d806611c2078d35111de0d445c340c184420c2416a806104da3ab471f81c1008e03040db846f019218044fe87c50afa03c425184a10b1e127469840c1844201845038ead00360c2416a81e503c63fcc1e084eb0eca1682030ca0709560304030819b001a0e4a030c0c10bd60c0c50384ab1c7e08843f781b700c2277a3f7c26d04823ab471f87ef06a2233a3f7c35b26a21f1c7538f531f0a28ec4e940c18036088418482d5140e12ac1368241228e0b9c05d8a6306a20c8c2be87cd0a2e11bc1c98391017e1fbc8bb80110b5e48e425980c122623c7445b90f894c709b419b8e3f06b64d443b291f914c606dc3e480c913fa15f2531c24914c63d047eb84131fdd281e1368ead1c7e08840d98e1d14e60d5409880b313fa1eac50385b512c2337416a85170af912ae11084ab06063a4499985e904da09040e08a6706a208cc49088ce94cf4ccc1368e3f06b64d443e3803308e206dc06489fd0ee112ae00d822106120b540f281e304da3ab471f8a670bd2011c0e08231046600a412380f1095623bc1154a6786b64d443b288e093c33bac4f08aaa8e073bac7ea4603903623ba279c4f30c061ab43814a6395123a8c63a44938c622fcc24985dd14c22adc42483c294bb311432f8c46940f04c49274a039dd63c4c5ba485f90be0f024fec0b317b527de6658b690f822d92234c56908d21002350c7730d4127b639d89ec8707129c1c149dfa3ae0e444ef82208e1f184c38749ef960608924f0caa71559175e2eb901888b32e8c22c493d8b5624f24e8c5dd08e2470c7e5844e938300243518c4e935f4024872495387ae4c2c650479d8f3a254a28bc58f0f990d0e1a18aa8812f145c04b49a385fe26424cdc06b04d926465318e429237246c066486f970a2e245be86bb16dd16ee97285ba8427084c437498397aa31741468c2e92e3173c2e585c92069254e565854718b1))) (q (q (ReplayFast.packedGroup 6 0x59a12bc12301a6265c48f821b01e218943138e7504323a641b982a30472090c7a984a10246247c10d821901a603c408082a30c4a189c4cb823913b6090c1b7891304d21d14991858301de095c15b42398b361bc497187ea82030dbc31287150e360404099864d11f22fea080c60b0201048e05b891f01e2086c4898e9906de033c0d9812304722b5c48f80f10246009400f80d324d60dc443582610952218a130c537016e033c0d9870d07e211a211cc0250c4e1c5438d82390a6e2594326870c847300945ee87f48247247c10d80d301e21894313860b0202171409182a2826f09b4139823106b5048e1fa836f17c61b0c3358ad70e8904060e1848d092e25d41218101090624aa08ec11305d63e7a080c93112ee240c2dc897881e31bac13881dd01a6247c10c807d043607c46ec81010482047406280c708e208e407885dd1a6a2bec33585f90bf600cc0918267140201e40028dc51ab237a46cc8055007e1a3a078c91f01a6047423880c7018a0404375827100f601f4139826d026e09dc21b809911de4d4c014860f161203c209bc91f023a08e46ec821b026e3dba11cc91f0432034c08e8471018e031408086eb00f601f410d823904da098413b8bb114a909de00d803284c3026447793530052295433a860e84731bac13881dd0bba34d457d866b0bf217ec0198123178e2802091c12304d2026442380ea823b04046ec81dd01a6247c10d811d0bba34d457d866b0bf217ec9358997047209845e383c284c319ac935804f14022fa211ccded20f628041e18cf921321024846411d9bb2247c10d842b123e047405b823904a7006c2264239823a480448f80d30436182c036839b17620b4c11c84df08963cc208ec1011bb2046e4f9826c820307746ec8be30546034c775891f08e2031c0ee8be31bb2086c03683590e06046c1168eb308a206b42948587113a1fdc7b792cf021e20fa069c91f0436376406981011dd60472116c24b228904760ee8be31d6634ea08dc36b000a18f4636410181a6077408d846f0202177469a8afb0cd617e43e48d270acd040608d846f04da45dc6ec822a81a7046c6ec891f0436189431380d30386036c32388490d864b8206dc46f13e1034e3e5891f0c4e189408d846f1cea376406284510436086403e856701a63bac06d8101067e21ca080c45108de1f2c2b3810112561af408e4101836e08ac027905b0ce2243c7e888270ee60db451c8fb3182d036e3e591c3112e43744ae8101023a036c69d411d97362e645b98b930d762e72080cf53023a26cc37a825325c1036e06d82eb1465036e5ca828d16e1034e48f811b08de09b431387cb0ace09a43bc807d1cea4c8c2e6887301a5029e01b8a31014d034e48f811b04da1f2c313846f0ace09a43bc866b18de190c31a88890fd617349918241043239d46ec80c5043606dc03d807d03e2013c59882c30f5e04042a98b0b097a171404380d321923e0c20690f281a7034c8218f7b125a4152069c5b1101a45bc8ae80d304c208b406d903684c31fe418c840d20ca442415790468203013c51c814b020205a415d411b922a213c6ec811b03ba1ffc1308be317f5098613682690bba19ac3bc83068237247c0e1826104ee245408d427786de0c5400f81c30bba4afc40389db1a5a09dc2fc8445114d09de323801f100e4afc0e18a5f0289046e31886eb04c2086c10c801f03ba08fc08d8dd914aa10aa130c07d0f8a213a125c24b234e439a125c42308423e72106c5dd13c634d20f3c5fb056106fe07682528363154c24c88690b2e1e7c43c41638afa0b444b54161806e072a080c56f04b501861db873c80b3092c0808261162d008602c804900c2058c01081b103660c0c0b088a30d5d06c60248059126a01840b1802102c2228c18181ef04410586035831304d2191c245866a80430164024806102c60c0c0108161114606cc35741638c4e1c64390932d11f201ac337416180b201840248021060619c43b78935037e0882010c049060638fc75680210441018606680590092018431383950e421c64312830308a20584004819d1c7e3ab4775827302c606cc4ad891b1776364c7a984a082c70eac1a1816308e22dd44c784351321058e1a18b0123de0a544c84161809201640f38e59009201641d580610e421c641368bdf02c20d447b641618092016404280610e320eac390826d17be4964325870d0c4a1e8433b8e3f066e114430582e7041a0a7460e8b010d6e0b4c23e849f09550186066805900920c0c0b081b104ee0ab4672806123622c046fd81b30dde1f2c75391db0e46058c37891570662264477587fc855b09dc0b08059013a06cc71f8170854f3a9c7c2427782c2012402c81e782d2476c67241b182c206cc48d827302c2012402c816923b50586110804900b224d4181933303de16ac1ca8ff2817b06c452881ab1851012602c80bd265a01242ee806b13ad012602c80bd265a01240d98161123501260248e5882c33ab471f81b7033e07743ff822a8093016449a83ab061202f4996821703e209b412082c503ba30b411f83ad06224c2c12785d704fa3b3c4e383e31aa2072c02482ad101902f60668e5900b205841398059017a3b6c042834f1d7609b4060d35111c102f692c8ead1c7e016405e895b1c3a02cc07f40bd84da08840608059075602f41a883091eda) (ReplayFast.packedGroup 6 0xd661ac864703860e0c3ad876714fa255c0018d1e87072bfc1acc5e31b660d641b7c225123d0dae618877c86b320f42f18647038601ac33284b907221d6c44986a516290d262f18db2868f01ac09a43438756169219dc4b718690cae139890b04d9081e21a8e20827f473430f403f807e173c7758207164249ec09f43298c8a143c6f189c3003e12cc19485af0eda4c8a030c0610b010c9e2ee8afb0c52331445342dda09e23ac314411f823e0b72191c0051702338c09a43199d5a0b9207bc1b701ee47ba188c021061d0c1e010822485ab07045a882d5064e150216ac1c116a20b5c4e7802880172f4c5c6800b17110b264c9920484af095c33542c3940a25f215cc6311e410ade270839509c90ac665e84fa855f142c2fe8200853b085c0eb40c39dd6030c14e42ad8dee1c9214ec3cd11b50a6628788ee852f3bac34b8bac852b2a441a38b228523160442f42779826494c61342758a9e087a12aca4b17a60be4611401d86aa002491a8255123e0074238847b016e06cc404807b163238c42b2804f0dad007634c9235123e098412a81fd0472007433383550012202408286650d420f92130c451132e48042334255847207f400e822504a9095e3e38b4718cd095691a825503fa095c23d87de84af48d412a847b08ce07f411c801d06aa0024350909707ae265212ad23519c907f60fe835504e5067600487c70c4a189c0ce42518d921c3211cd2350d3206cc002891a83fb0cec92441f58ed21d744b2883683e7406c25641e98baa26da0ebc5e1125102a63bd80a90e6e1cd43864135843e247a06cca7d004102a64f5877a80ef17649938854801728b40d687bd0b0a1c14493892309da1ba408a8b8f1d5e1194772894f09e20e34717873103e622642f685cb09861a7c1e7804d0c2a00bc06c8871111e02ac3f087ed118601dc8c586c50a9202a46cd83b110ba2164005916d026a12541f6923c815311f42ba89230cfa02a435983e116fe316c5c583eb07d20952055c0d9005e17b48b8887d0a4e202c6cd849507d202ac2174067832e019a0e9c4f7033d06662a685471765064e0108ce3044105f671f81579012247a092c22502ed048e0b9815713c1047639481e88237469497292b48227257409240f78a222f82011cff108b6213401140f18c8a1fa2069cb9700d502c62689308800b247c03e80f10c4e4594058891f01e2189c31280d3043611c40028437023a03dc080400581ee0014080c26d1cb1001607b891f01a602c423880f10c4e01ec03e8005020207fc4448671006609a41b882511702212c27c4101800a03dc48f80d30162031407886270c4a086c3e3829102022f8c4e8868d11f1040613487450eea2b5a002c2910202034c05884710f5a00cc1b880c501ee064c04d891f000a0664078858310d6044c1c1856904922f62089c0f1123e01ec7bc87dd08fd040606980b108e21eb40198371032603dc48f80f1043607fc06b858310d6075c98140f7923e03c431386250436070c07b800526a604042cd86470fd61eb4600410182fa318c6af40f78386247c10c80d3016211c407b80f10c4e189403d807d0436182c0fa8101022620ac56b4113838611c43fa86850f32114448f88890866238472c82730226269c2b841139112396477588e10c121a6c33b870503e202ec0a7834f02d23db496b8087014e260c08980150d56233414b8a2f20a5044e05e88a90cbe227c63a4101923e01f403d80f10c4a189c05880d308e207d40e181130d1a1b84080822a81ef02c448f80f10c4e189403d807d043603dc08d812303a607d60f38e7d0225074e09181c31ede166c37887eb0d922b5c3704123800a35649a9840d1bd5046e058891f00f6086c0f8811b00f200146ac8d991b8a09d420681fd1bd601540f38de88237247c10d8d3b0236048c05880f7018a247c078862701a601f410d8889264607fc3388033053209a41b8825102ca0caa091c0f7123e086c07886270f4e1a3401993231a75046e05880f7123e086c07886250c4e046c3d3868d006634ec08ec2910dd9046e08d8f6f190e10dc3b280090dc1046e3e388f906922f8c21b82690ef20a62089c1c30066170c04c865118d64d44477802910921cfc15c8ef682031fac2cd40f78162034c23840b181e2247c10d82191d320dcc0918e750c4e034c30580b101ee26040809305083e265c4dd90d9209643d42ed803f073a17d402a893b03ea2922080c91f03a63d9420c907c81ef02c4078891f0436086474c83730246034c036899701ee4c146028c33186e291c61c909b20f6044c26584c5193903de09180d3132e03c448f821b04323a641b98e7503e203dc62b8c29187a302c84d90872076400c7b18eeb051a0e841cf80370ea103de09180d3132e247c078806d043608640588e9906e603dc0808c03181a0a345e041018202292461f811d184103de07881231d32034c4cb891f017a086c10c83730c16046c45480f68237046c33f867d1791046e7d5865317dd03de09180d3132e03dc48f4101817a3a641b983370202426c83d8ce71d42132c2628bf08203182c454867d1f563964329811a816303c448f821b04323a641b981231cea034c7a98101126225344af893f129202c44ac4101923e086c06980f1024604041b789130c4e1894151823913b6095c130874526460f7c2c14261a386)) (q (ReplayFast.packedGroup 6 0x359c1498327097e3862149c60f0bba01ac33585790aea1f1c47987271092002414782931311183e6b3806b04823a3432286470c1e379c7088dc9011e21b440b82031b41183e32286099ace1034726445788ae4b1a1d7c3c711660eba25fc4231cf50ca674683291c31080e2ec820302c10ca68bd8d67097e015c25b840d1c9a0ca473346018faa0eba10dc5fb000a11ec4c28d3504361a3497045ff9dd608140e5403f8d2200fa061c20903aa0bda026c04d018517b656b864100062222049c4010126059a1dec043077917ae03582728b9b010c6de45c38a521622253c029094e27222c5c58b149505ae0d9880902d516e606c821c8a4f149c014458b85d6301a2c3cb0f008203222c2c00501b218c22c1c73b15d902ae0d681150dd21eec7f284f124c2227444c804d11a221c408a86e9035a13c411e87bb22261cc448b92610d3e184401780ab1e11083632b8fe082a707940f186a302a506f612681bc809f013c10640f7809e03da194c04f0651018602780608b03013c87842c3809e0b0a183c04f060d0b5602782d48623013c188457d809e347a193c04f064d074e02781d28adf013c4be41f5809e07d2158c04f05610126027804882c7013c0b1456b809e217a0dfc04f037d054e02781528927013c2494569809e27ba2b1c04f166d155602787448127013c049441d809e10720b5c04f02d5038e02780e28173013c05c4541809e2caa1b7c04f06dd14f602785408627013c1894531809e324a295c04f1615149e0278b5082cb013c0b24521809e193a28bc04f0c9913de0278c8289bf013c3a044cb809e2f7a263c04f15c1130e0278b80897b013c2c044bb809e1d92259c04f0aa912be0278ae2895b013c45744ab809e286a254c04f13c51286027866c892f013c4bf4043809e010a21fc04f087d1256027896a846f013c11b448d809e25a2245c04f12cd120e027896288d3013c307445b809e255a076c04f01d9016e027805a8897013c341419f809e067a1d3d2bd09322ce20a8c1510ad643048718f1f21f60f2455f415182a214c41d38cfb0a9233da1fac4c707e91126904804f0f721ac20a3c01f251e1b740a383fe888b013c4be823e88732e9c5d488ed175510ce10c8ca08807100c30c8b3a885f0d54766442b85f2412220fc72b0c4e269a010c7c70da2013c37a8fa50e4e001401042b380220acc5834415809e1b7a204c04f12ae252c111437f886a0dfa1fac4c51fd90fb61e48c7a87d7178473143e9800a03321e8c64516021ffc44843c386ce336a1d8c0050d310ea638f92a885eb17f417a43a5828a39621d0c04f14250e7e5b68b5485cb0a6c50f84c7227506361bb818c835322840d4427984f20b92114c9ad099a0e64007801104510e76986800715f10e6e2e8869f098635b428f42c980120b221cbc0110df10e0e0e086a482171f2408540678f4e019a0a4c149182104f6008813c8337066c112436f8bbe2b721acc1f107a10d1e85d84ae868b07fc1d243338bd60892177c26705dd0cb63db832c807b176401e432383862792189c5df0b850b5e2f18b32855f0c0c46342a58da23e12094c2e7025203620c9c1b70aa63c5a0a2c27300f209a2085c7390f15037e4048e3e815f06dc03580af01a6064a057c7cb1356165a051c0a313c202844d240799cb201e432380af0cd6035c189836e815f191c03c80df036e29f4756897d047e032471f8267015e48d43348065104e1cec905839100d6042c042804682171ad41c880b5036e070c3e2881f117205144f787a5055e2aca03cc0df036e02bc0028e5904820c5448f807d172e01ac1a3872903a218040348079054a48d494880650f92209c0628be102161e9446f42a5800a39645cb834703a201e4035891f00f6037c13381b7015e191c0e188a7054a031416b8157163215840b542d7923e074403c80050e5201ec03e81c313ca07bc0cf854f05ae0ea2152c91f00f601f40db91e9019e3a643cb81ef016633fc70b4253800a04d2106c0210609037e057864701be08340028b971cb2128c1a38729054a19ac4538f47000a1ca41f28005123e496c4cb80b700ba1ca412993290512468440f916a854b247c92d805d000a1ca474c82670c8e070c33482a503ca162c1f286a3028a0ccc46689970f8a0a2422442a580ba001439483e5132e478c999926a841b033406fc0af0c8e3964106866b01ae0c4c06f8a7d060e14aa06fc2a51cb2191c106866b062602bc06b87291b96247c1a3847103a201e406f832300650a960578647041a035c72c866b06261ca44ec420d9cb202bc10682a50cd2191c0e1891f0f5a0d248278306854b1e9c002891f05231f5c00d420d9cb219a405786470386247c1a4820d000a01ec97e80d308e20d1c0e8807906b2037c0198bb90521037e23880c5018e01ec03e806d08a2070c04c84390b8a18fc33a8b0b01da037c52a82a506890d660e88079018a031c03d807d0c8e070c3b68323089e026447784150b8a03b408343238386027c42d89e5064508360e18647015e247c53e8307004208742fe820c86931f1c4248aa30e4e001406c4295852a2cba15ac2b5048e079415f40af8c8e178c3358359123e00142f1864703861d9c1a4824700060e0c0e8801b015d0e0e1ac85e30386191c1a48c8d072e00141a38db286931d9c3ad8359000a252c1a48b97068d) (ReplayFast.packedGroup 6 0x1860ff88a700a1015e2be875b164d01463f385df1a6a02841234039806207dc0e5401d8072359c028801d023a043471b80571b1613048ac80bf10fe3a044148203084a36fc0bd8e8680af00e402b811d01f201842c880fd1ccd043602b8061023a10d402180f881fb143c15481be81f339ec02884231acd018602885770aea018465f83870aee15d40308cf70aee15d40308cbf00a2359c21180fd01f205d207ec0570aee15d42bd806119c210d42bc8d01007239ec26783b901fa04340ba40f980c205e401c87db02c1018602b84711ace01442128061007207b408e406182f2015c02880390af215d407c815515e22b7c48889e102c206041c383f1086e05fc2f18aeb039a12e41c1806082ab03e40aa80511ace00e42118161030238241f8844681f305e400e80511ace15ec2ba8ae514f605f421180f91b1d055600e8d6702aa056c6c7417d803a01441c2857b0aea08a42718cd082f305e40c08057003a05e401c81730eea07fc23d817d14e505e601c81750ee6178c0288d67081a4c8c726417580a206d46b3416180a2359c20684231ca5007600e811d8c12014200ec11d003a0602083c1b10f2e058200ec11d0072007426b803900ae19140e685e300a20e142bb8579097203c40358c8b0eea1d6c0ec848b001210dc21a82d7097a041c65c8d05080a04aa083c5790aea041c0c288271895007601c80570c8a07342f1811d02ea1aa4906897302f2146428d8009097a10dc90c8fcb1112003c00e847682eb00e43228175039b178c3b3866a82eb014402b8039023a07e421b8175039a19142f1820b0eea1d6c00484bc839b15e42ba81cd1975082e117803883f319142f181d90cd505d632280570072178c23784b9051e1f243ad817515d907b61f886651d0d047601c80511ace109408e8e868087025c13185910b1e010c25541cd8af215d41c38cf0836b1094743418180a2359c21284231d2905e626b86a9119501460288e19049e359c02b80390bce0e4426c92fd1a8239ec7408411079e39340258e3681fb15dc2ba8d150886344a028c0391c32014404785e70722263442b84d9001e004c07e871b0e2a1b2c28b85310e1a4b9445a40fd9c32215c009800f0072179c1c884d9131a014404785790aea18a40ee85fb07fa0fec15892e504764d441368bb702f211bc140408f8bce19141c8849b191615f2028c0391c32179c6b380fd011e014472b87751b9622243218b2703b9014601c8a2b00a1023e01c922f011e28ac2088d8e811f00e45158181096e134c2088e6b22b222044338413011e3a5441e8dd08303235c01c40fd807238642f3922f1ace28ac1c8898d096e060420885771b06380c6d380fd1c9106062bb8db51b1e382407e8e6a82ff177c322810d26461c6c361875b08b505ee2fe81c112f634d4322825101ad05863ca83a6823b178c339410d8c8a15f406b40bf878e18040fc40a18c862c9a01ccd6700ae0474212811d0072084473d8427023901462138e52807338641058161023a3a3401c8e49091e221c40b84271ca602746c180ad1b4d00e670c820b02c20474746804b00a2043405f80390142109c73d85790aea156414940a19cce13f427d817b031e1e7c291809d1b1500e602580a1007102fe2bc91d7252e02fc737817f1a7102869638797036100e601c810b023a15ec2bc80a122ee337c331826d175d02862bc846f030202844ff865f13f502862bc80a115ea197c57941818aae06d463e8dd2821b15ec2bb85790aea04346808cd708de340c4fc86610cbe02845da8d0703fa2bba086c04b0af615dc086818114f215dc025810d084e11bc0e6809d09fa063c53f899f076a028450a41cd8aee39ac6da848f150a267c443829f243d0606733869f091e221c40b84fd09f6061c3cb86fd0b2e02740bd8d751b0200dc0e68c61040635e40f881ed1aed05ee2478887102e02b46d7405190ba216440b916d091e109c0288e6b015a02746c3410d9ac615dc2ba8cbf18e60ee468a8a83133a38dc086885d10b2205c8b68c61091e36aa086c2f302f606043c485790406043496a83b3256d0a4e685865f1a1108a62bd857511761264668420b882604720b0ce8d096e0584105917b12de3b6c70f420b823a082c21282119c3208a42098e4c8417082c2128e18841712dc05f8e66840715ec2bc872c82ff0ecc71941619d1a131425b91d91db6386208ec0391d0d01466d38db5045236aa01cce590072015c0288645009640cc0078d97086e1d4c00992490bca4bf42bc8575023a115c274411d8c8a0f447568e3f028a4c8c47187630ede24748dc8d0d14da0d24176830680a3359c72680391d1a492481985e525fa104408e80511a7213346a2411d88222cd492484b7023a399c2668e7a823b022c120857b0aee123c44388810fe6205c433808f07de167c08e8d75040a058208ec241103a23046ce82671b2900e602b8d67023a1034726803900d637d4703829306da3a04746811d052601ac1088709075e38dc21a87290af6324201cc06b1bea0a4c740811d1ace10342118267066e0a4c03583290482194c746857b0aea084438483af0072369c6da8da50c8a10d41fb872919aa154c67540398e12108c01c878d02fe1e24101820b0b7e203440985a722de22c4174875711ba20d418b91fd1b9d0476746806b1bce0a4c08e8e248527)))) (q (q (q (ReplayFast.packedGroup 6 0xe448b2800f0002001c314858500b211ec2da83fd08ea200416e4059821611ea003c7c71a42001c2d9873707f9012600085e1072205ec74d847a800f02042208827189211d2000c00100923492000c0070bc2459400981f70fce0e440cc80110002081441192e3118e1f1c029845b1092166c3fd8645057e02043158827030a1222000c0010bc20e54003839103323fb48b2801303ee1f9c25b802b0022372c24d867103ba0204120870525c21bdc15f8faf0b7e3ed2003c5e107220e540009165002607dc3f3800d25fa17ec9858dbd087a18a412386f51a6630243e5867108f63ab40a28e1d257a13fc0b2833d1fcd00062f09165002607dc3f38391033212dc015800d25fa0e5400381f9156e372c692849b0ce2229c0f881dd0e0a25b402c930b1b7a10f437a92e108f602ec75685b9028a387495e84ff03de059419e82c503623b7c18088330fe21f94000807480b325b4008800d01024b8437b82bf03de40141638a40809317841c8819925fa0122003c5e10722066497e81ff000e012602c863100921a6202cc5e122ca004c0fb87e7001e1f1c38c8d211a66343439d8d2d17c5001e00381ff03ee17841c8819922ca004c00892fd072a08143e3820325c623cc2fc859b0ff628b402c8779056e159c25a882d032204fa102c5e125fa1c2a101c705096e4b8c52688c70bf2166c15f8ef50406093477641ff800e17848b281f70722066425b801125fa372c692849b0ce2229c0ee82410e0a07fc97086f7057e3bd4101c5c11e4907fe97e916500260e4423d84711d5a38fc2c0855b067a15b478f40078bc245940098391033212dc00692fd1dd608140fc8ab71b96349424d88a703ba190c10e81eb01763ab471f855b03de1bdc97084710b020cf42b68127073a1e6c2ec80070fc63e8a0fec983149e294c22e8a50824f049c84f41f98bc2459400981f70fce0e440cc800f03f21fec2fc8d0d028a34b42d0847a83f317848b2801303ee1f9c006839125fa05dc4868ad90c860abc3e38d210f5208720fbc5e122ca004c2db85bd04e21fac25481ed82f61a620f5c47b25c21f2c37b87a883cf0bdc1568208839f2bb418f848c80df06e401781cf101a20543e787f100de00020ecc1b310a107362ee8224838b027c10e41bf86ca0d841b18c5e836b133494b41b1a00e3d2420890008333015c36687ea80bf17ec10d805f1a6a2c9c35380568073175401c417f88d63f92030c7150a2e01820b0c16107a632c20aad1270e9a44a20a8c3dd14520be45a5411f83c6047a0a3cc2b0672294a001c003003618c2086ca890b160a3450b4003800a000c0bd817d0bee2b5c06c897b08e210dc115400382fa000c3428470800700143d0879902aa4aa440285df02fa17dc3d381330006091c3548147029204340bc8950829302140d98586828f02dc225410d8bee00143d0879902aa4aa440285df075205ec0be82470d521aac00181330f321e8471f8ead14e6148c667810d02a20d741ad814923e20bbc0a3417b82fa00148ca8bfd02fe0ea44028bfd08e21a140bd417f800a2ff48ca87990f4e05fa0c0c4b71a3a1e920bec17d08de1e643d3800508b246d40bfc0d90e4d05f60028e5925520ea43d0879902aa471c2fb846f0bbe17b42fb923e82f717dc3cc87a7232a107c8eb4179886e11c20bac79f0dea15aa0b2c49909ea05942b6417184e6048a0b6c44d032e1402060c27304da0d3c0b480c082430d6c60e835c81730dd41bb90c880330dfc0f38435001a00640908471012e164405c416b8e9607a20b0d0df21960f3478340638eaa018a0adc1c50986031406388190a79055e07383a4823b23fc58a411b85a20b6410e40e78ebe1dd43b5877701ce0a9408d895d02c2047412f8053010a47bc0ab89e10f0e06647f341578ebe1dd4073876b023625740b0826c823b056c3ba8157038a1aac07386cf0ed61d7c08d895d0fea1ddc152811d11c1058618d865b003e3db208dc0e70d9e014c3bb875f0eea0a94355876b22aa38e498d82bf234a046c23f83510636004400c856b07320584192825f13c21e1c762843882c3097c4f0878708723b14002900e81cf1aac07382bf00321dac3af84b306121ea409a40e781ce02fc16c82d1096604d20a3cdef11c1039e3b586ab0ebe006c0ad87a70582006407381470fa504763bb876b0d560b0434a811c82af1aac0ab82c1002229da0adc3511cb1055e1a8828082ab177c22d862c828f252c0f5411d803e0ffc28e85ad028d043621d83ba81fb1bd4604405d843e0174112401d803a0f0a07cc01d1159033e00e88aa817f1dac3af8aec80bb01743d440a9844a08841d08cec81271694583405b8f8e02a2029c699036648d448d8053012605a4004856500b6247c062816a812706cc0498009229e05c40ab8e1c80a706cc91a891b123e01f403d805301270d5472c405b8366244c06780b7016603e402d816d1ef215741fc8bfa80b703e40d980cf016602dc02d855d07f210c202dc1b3019e02cc48f80cd00fa244c02d85a50c6603e474c80bf229e0d5411b80fd261215fc04940fd81fe24c4121827e81f306cc06780b3123e033403e891300b63a6405f81fd01f2453c5398353046e090c76d833f01fd03e62b28392817f06cc91a80cf016e265a050c29b05ca0fd47f340618bbe2fe4123405780c21dd402b80090fcd) (ReplayFast.packedGroup 6 0x17f469a818304d205cc01585bd0cce19141ad80490ada15c40a6929f0b310126028802b0c8a011412d402b9cb20034007801100260504020821d044a01440e685fd1a6a060c1348173008a00ac386869b00aa042c2d48225043a17f469a870503e2093c1ad874702ca1de402c8167059a0122085c1410082087402882250bfa34d408581d480ab004c008800d056a0154568418384ce191c6968743056a0cc402ac18f03a90146020822502e63964007827304da0cdc216805103ba0cac11f8c2d0642015402640519cb209b41398041044a08742fe814100260144325823302ca0d6a028c1411cb2003c1368013047e30b402886988283050434c81831cb20104022800f001a051406c899b06121c7c0cd842d074105060a08183860a08240bdc045007d05ce0b98699123e014c72c8041008a0514756834f018201ac0e682250e1622140ea41739cb205cc1828209009905ce72c804501823964022806b028300340208225028208720b2c6f70c4e30220afceeb093904e610b80d90e3e118c1848c9902ae4b62097c82301ea47ca095ce910d0a1a1c09940f58c4a0dba01dc12f00762cfa06ecead06e502b60678898811f0af42e280c88117295400c408984e248b203bc077172e430486284271ee101de04492fd0bce171c6ec8b97252e12dc26d81b51f7201dc48f81f1042a43147b8900b2082431c85f8037015a06e42f7837b0d3e165432c880c81133764861407791361ca45e940498cf201dc024406f9cb200643bc80090eda1dcc333866908e60c9c0378d270036079a037c9b514a9017e04289b880b3000c23d40578622006202ac69913060b9c52a838117a646841b387b306820da433f828d034e291461281150dd2015c02a8c2702721cbc19680dd19520c546104057810a015a02ac0591952152402a40598aa60c541fd852480af260c1138a890db640fc7f640558cbe119444f8709030501460ea86f705661714756404b98262f0c1468c1a80331f4400c8efd25fa00fe3e880191dfa0144802804b20fa18848508055214600fc844913f235101567b2907d009a1f4433786452381014600c8efd04a60134140404b80323bf402590a1212e01343e88051052d013600c8efd0fa24bf43e8907d1eca34ec360840d211e191402685090289014602b8050809b006477e87d1049e4bf483e805708ea01348e2812a809b01343e880191dfa093c97e907d235a428c1c58389070e015c120862100be40f484480550bea272c401900502be1fe4975855f0d81015e84b804b2339014697e907c809b11ec23390968097006477e804b1bb241f2025c0191dfa012c8519097000a0a3c02690890bf60dc42338d350dea32d402892e0809b0f14127404b882e425a016c05704e21b243f54019811642840378eeb200a01b41be820f005a25ec8e3804b212e000483e85db07da0064844404b80da022c850806f005a25ec8e38f65083241f40259089087e101c847404ba00a3d9420c907d00de022c850806d041e013420385d9211e023c852402d9eca012c828808900da083c7759005005a022c85085fb0bfa29bc81e87f903bd012e04590a100de01b402580591a69012e03780790116428403680f50c4a012c0f040f580de070c3e885ed0fa2191c0e18c0125d501be7b2808b2142428c0378d3a803317ec83e8f650d82103400c908e8117182c03682251902012c592406f8002464a025cefd02ca012c0bd9097079a0fac844404b82ca05cc7b2817704823bf48508ad5079e4224025908f06f2022c0c290a50b96061c8518b352492084c1be90051f6e12dc4cc806f01ea0d7a0c3d0a115aa059477e83cf2112012c8cc418582ca3d9456a8efd21420f3c844804b211e28ac208909e82f700040b2cefd02ca41f20b9cf65019a3bf400090a1079e4224025908f0826428c03c9051200a05dc1208efd000242841e78d2321122034025916f211e06f464787f882cb1f441e483d52112398c850416197962a041468a6480a31aa402841418bfa07ba085c0cb032e061c0648698820f2a74127405b8aa6041a024c1610f01001e0d687bd0b1a227444581af0fee1ba492383cf1d1d000600385e125fa0004494820102150006024805b0f9617841c8800722ca004c97e8625134e16f40b28141000206dc8f78e3f095a28ac36340018bc24594003804902820034000882303d500062f091650026001c024805b0f960e4431289a70b7a0594000831304da0a020b2c5e122ca004c0bd8ace8283001c09fc5e125fa0872085c0070bc20e44024805b0f964b748b28013001e2ff41f58bf31252212497092e31456263478b8567052a06140c3818905c6113c10483fd0b7641d202dc05b123d03f63e385b280b711ec23880b70006012400380010bc20e448b28013001a4bf43128e591c3a3ab471f826d062603f409f805b11de02049858d711266091a07ec47b04da051497e8ead08e202dc70e839122ca004c00684cd08fe208c1e0803318d6194437886b70952048203ac14102e50166286863080930814003c0490bc2001c31485b70db2161434c404980b21c7c2f092fd0091016600085e122ca003c139826d085a07b4690404982ee036414040078bc24594009800d000e17ec642930b01fa18a2003c0010bc20e540038a2b0e3e18a42fb85f9017e05c2003c0490bc2)) (q (ReplayFast.packedGroup 6 0x18c40f880e3007a027c8d08c1d1d9100f616285d7153a377c13e8ecf037202e41f18bd303921c1c406881305a632a41c08e71106216341b3867f051a0bf444c8c25022a08f406784f10d3e18dc1d1880a803b00f406580af0002034c00e80e3a666295454e401d807a034c31885af0b5a02bc000823903c60074071809f190a160c76440e39bbe006c576873b01e2038c00683be81e32bb439c8167044e08b42af84e711b2020200ec0cb0e02027c54e8699003a02141c087611ce20954762828d125d034e31387270dee481a01ec0cb038217f4057800104821d1c3168ad30c5207c438287c7033a0d4456b88f302ca125404f8ecf107600f41f140af815e075c10c80cd0d3102be069809f015e085c999827306a23b22069c433015f0ec46478ca080ef03dc576406ba472490c1ab404385fe01da017c699005e247c0218471016e02bc01680f100d6034c46b898d04420e0c144834481e3247c05785e3008600bc23880b7090a19c463c80f1098e3f2c3b381570e2e0c240a983ad105a096a057c91f01b2034c72c404389463962017ce59005e051434c402f923e00bc0358b970286000434c80d9015e1dd4021414380d6262c34c402f8ce21de4017412d9d5a11fa08fc4eb01422f2a084c7370e6a1c344f5410586a2482a048c0910132113a073c371038902ae08688c88147435c2128f8e811b1e5c3cf870100b9020e25b81090675016e2a98b0107f10156104801880972e5c183401d8f2e01543cf8a55195e0bdc73886ff0df60e041418eb30a6a0d4400e8d35022e1fea00ece7107021e5c4748ca90f821b8c02982d302fe228400e85b3051a309c399804a80ab015452a8caf05ee39c41c0805b01060a0c75940838dfe1e5c3cf86d509161b3408b87fb2502039c08f856b010601f48b2824b1231020e3d380718f3e02a202dc3811ce201bc3bb828304e63aca02ac70114a901263808055011500be3e491ef0501001e0038053005e01242a5808c8093208401780490a8a016c0518b4480b7001c02d92dd0155016e96e82f680932414017c8fb005e151448e402f805e0124038805b073d01c6294800703663c5a024c529000e06cc0248f1706390126017804900b7152c4104049805e14a40038b5902a214cc5b0814316aa1c140d983870c621a041879080805f23ec00392dd063a14a40a7853900e2012420182f90106016c0a1810502e6210c3fb888b11a205645a68b53022a1ba458884ef22be04b4017918b1b72147a0acc1731086222c3098b5b16220f3c0d7408381062d3a038cb2925ba0c7402d8143020a2c8c50e87b302e60be40388843108a2d345ad88d1117e118432f878e820b0cdc08240718dd206ac17c81c70d3a03cc19b816e800f001c2a88a90800f001c1e5817b00e22a945b58a29169614ec3e181a316c206440c9831d0dd205441cf869d02b21c420bdc00719862a642a88b5880e3065c00385511209001e00380711239028e4d882a116c501c62e180708107184c5af4071833215341458a1d033214a429d883900e20a3c0d387390da203f4449817b0336127c37987fb1cb101c60418739051e26a459d8071035a03f40518892835b2cec4d480710106100c15c41a7863a0be40554199800e2a7c3e4852923de065e5508a9505422682051c19b0f4e1bcc7588141014502ae1878018800f14a42a389c50a7e1c4c39c8a0b035a069c152831d0f7a2a842328fe5113a218446881b1032e02ac31d8199000e3ec42108a9b15260f6424c88bc81570c745058907121202ac54d8841061600620d8caa105422a520d3c653141606b439c8aa108ca2a5c0bf819911261b440cd86f30dee25ec521419b9a1a29847c5419995420c7431d88a5032f0be454a419196c2016c5ae418f90d600a20c6c4710b0215c20c4c2f1061a00620c3c2f70031061614382f6830726f4477417b8abe3a7427084e500022cd4153408989660222074c1bb03190146074805081fb1b4407e4175806217fa073c0e7069905ce0d5842a804b00941cb40eb85aa03aa0b3c4b703e504f600f813c8227044c576414d8bbe07d20a0c6690aa9042e35681d281cb070c2b1405981ca0b640e7405581b20c32028c4f514d63d62024ca25144e184c5114045926a00341a1404398fe0c1a020c1750e4500ae2ec85d52259004621a804308e100360158e59008a01ac0a080410022003c006805100aa01249258c8f1fe501260158141001e010472c804500d605cc008805100aa093c0248217010a01647899187227e13444704059813e3fca02ac6991d5a0c6437b830f02720882028cc710b7a30b2024ce5900920114035802a8093010401581411cb20114007800d04da012460e8051049e0f5c4a982170759014612788f712a50126024823e8057010402880cd00562092028c05100aa05cc04281410dee3964139804500b2238440884d125c2231c236405980a201540b9808502821bdc72c826d04e600ac02080452656231c0908ff305ea005202ac02b00a90146015805100ab0bdc0bd40518056050402080510bba24a406e882480a305043c98173005620940208c8102821bdc228802b008a3ab41b988c51a6e0daa024c65117f500ae0208225043a17f40a0801302e6014469a86f700561f2c0428c6f083d00ae72c800d001e00440098141008208741128051039a) (ReplayFast.packedGroup 6 0x3a440a28337006645942d683230986043c021804101e60af4311809d0226106c3d882e700ba49840678c28808300cc94b891f002a019c03c81c300f601f406280c70082139442880ed026e1712020c03b123e00540028729028a0cdc019804300fa45942d582e71d4e070c03d81b500a2081c020814b0f62247c03e91650b5a0c8c261810f00ce114403680bd03fa498463a4051806614a401d891f002a00143948145066e010c238807d22ca16b41c28e9105ce019c03c84510122020493883e105a610a2021d297002a0014394891f0606031c2378f172362064c2b0891f00fa45942d683230986043c173806708a201b4473898315d214bc3da828d1e5628da019c015000a00ec06280c700ce01e40e185e9008600cc49087cb236216f449991b30302089a021c079018a031c0608496806711c401d891f002a001439483031d223a9c03381c300f601f406280c700862024098858103b24d4401980510a56139c27a89e880a301444a84043828a01e40e1813706b600a4076852b01ca0694477403b8076051448f807d22ca16ac033807903860314063800500ee021c1ad8043103209d2043d1650b5a49c203bc03b028a0cdc120806700f2031c043856f026e043c0a7824f123e01f48b2806703e2001403680bb17a6260c0a386130cbe3e6c0538784807701e40e1891f018a031c01d80f7011d00ee03c822b0386005448f807b00fa0314063845100da45dc04c88ef0c060c54014803b08d22fdc0b08c4504aa043c7b9404380ce01e40e1891f00fa396418480db0085008e60f80231849019e07180c5018e014c48f80791cb2125c0e1801500fa00149a8806701da171404a856f046a03c42f48ba101a60144085801b01021f2403b40d3a05e13ac2ac80d300360202078d165252e06d42d588270fb23d64040406781c64d4406280c700a6247c03c8e59092e005403e800501ca459494b85ad104e13940a2844508e2019c14884ba81cb139c3d28c45179634f451040e39cb2070c48f807b00fa03140638819020a08c429340d39eb213d45a040cf85ce06ac2f8812880bb28f452293071fed00ee0e18029011e03b43d24015819e038c06980150076214c64c805d179e247c03e80c5018e238419180990a9d038e5e78005026a038c01d80d3002a1b6c02e8bcf123e01ec03e80c70386039442880ff01322382072ce59018a031c24b81c3000a04d401d8309002a214c02e891f00f601f40a28137024200a419180ed130d034e00a803b00ba2f3c48f807b00fa03140638e5901a62844072826d01e203de04c822a81e34964014813d14aa0132072c0d300ba396492c83a5002a00ec64c86db123e01f406280c70ac20d6c09b88190a9d034e02e8e5924b20e9400a803b0db6247c03e8005026a0c24069856106b6036e09b88190cea130a069c0150076326448f807b0db6133c00281350612461c1e0805d1cb209b492c80c5018e11c409e85c50036024201dc03b049d02e698280188077034c72c80b9002a1efc02e8bcf0076081c115403b80ba2f3c1c3891f00fa031406380b9161e00ec00285d304821c140f88a0d0396203c8b48b05219226bc30d40d3844e02e6067805d179e036c36586d3019e070c00280e51de202e463581330386247c03d807d1cb2020411a818f265102e6078800501ca033c0698135123e39642da805d002a1ae406381e504e6303c45482c3066e49c405c832f1305034e00280e51de2033c0e1891f10d6171404c80d30c0e0202069c00501a503c600c80e5819e2f3c48f80c7000a284407283030a4239642f580f1069e034c20e40f1802a2f3c06780051cb217ac02e871d0e2e070c09b84cb025611c2071c99b1cb1034e1db8470819f040402ec015123e01ec002802f019e017445381ef0269033e00a8c7e80bb00542f19323123e0014017811700f201f437b8cab068e1aac0ad401581a61b2406280c7019e1dd448f807d00f601e4164853d000a00bc08b86cf0f8e017400a8c6f04ad017606980cf123e1d6c002802f0f8e0172067c91f00fa034c3689267019d034e07180d30daa247c03e9165019f033c72c40e381a61b3406280c70eea247c03e807b00f20b2429e8005005e045c36a8e5900320e0c16f8a5481a7034c3ba83a481a7396448f807d24ce033e0a287770459010e1ad80428197197c3388a3481732af450782eb1571022600480b880ff002410e400b824e3c7a004c71f0bbe18a42fb81dd011200240178c99029a002c2c480d08017022438f807f0bbe18a464c85f70bf600bc005826b010205740ab847a80171c7c2ef86291fa617ec0658eeb0015032e31c88f080ff1c7c2ef8629127a326474e85f701a617ec2fc816d00fe033c17386b905a6119c06540d3811200bc069807f01a309cc140407f80fe24dc068813881a711c438f81dd011200242ef86290bee32640a687c90b1211d42c940898e3e0222067c71f0bbe18a40298c98819712c422a838d09d102e62ef83b10e1502ae032901a803b006448f80ab0da20072055c91f003a1a6411c8085000a247c8e3824f0f8e00b412880f50d0a192400191e91942265c05280ab1f7d02be08680851d89007612787c70e4e1bc43128699000a471c10e87fb003900f62fe86290bba093c00ec01d042e247a00ec01d019602bc0008451047209043d887c90f8e))) (q (q (ReplayFast.packedGroup 6 0x3c1a02cc2e90d3e4622028c0072281012e1c4865d21cd010e44e88d10e1e184c02587588083010472c80430099012e45286e50dce17441064043800e396400a80d9062200b41424041805200042288ff70a5213ac1ef800d020500e675a805e806f005c2384031a15642142059094805300a400c402d86a227b2014c01501b2005c48e401180223c4a010c007000208aa003c02f005201bc0038037007200b42ee8031000213ac2708ad9121e228c24291c30042042413d806b138100a63388007807200bc00a91c7006e00b42ee8003006201e400080170e16008c0a286251c7e003c0a0835b26461d0c19a800701de011402c8047090e1e5c0148d4f057d00e601b85dd005e00543188929007203741044039806e26140008015005e041a01bc91f002a00bc1124031805e005448f8225005e00c448f8015238e00dc0978039005e00548e38625039a00dc2508645002e19c40408a692666087201cc031123e1894016860b006e00bc00a91c70ca6000400b845102823ab471f84711236063405b858103420524264811f0142311433f889f17ed00de01780031de100c601780170032194c6578e7119520e0405e867f20422f4a00fcca31a320be454340138366005c48d400f8366005c00a891a801705744c8400788f2026a000c001002e11c4003802f0016007c51585e7245e235c8b2800f002604ac1d0801708e202dc00a8e1d02e22f6c3d1401f800e005406c891e8017001c00a8311000e0004515898d0bce48bc46b916500260c3c00b802f08e202dc00a800b044209b4144818310f5002e00a812300161dac366875f0fea02a4576400b80ea0d72003c0150002089405d8c81003e1ca40038a2b245e235c78f9029226e3f9c25b85cf00160e7200fc015000208940c34017802e00c400f80150249005e00b81dd0002007c23780150086224200bc03102ee007c01880370c4a000400a91c7002e08aa01bc0410ce1005e0188015000211bc4488eeb171e02cc0db8f170f9605f400b805b00c2143c0328c170196057a018c24f003e06dc2378015112238fc059803702fa00042e6804b0f96006478b8031002e016c131855712ba02bc4544031836e012c018801f002a00dc71f80010f9600e41158c6f0ad1012e00a846f006e0004448801f03ba010e3ff80398456010406b4037802a00c400f8224806300dc10480310c6211bc0db80010f9605f44ae86311e2e124c131822a806300dc120824f003e11bc00a8031008632040c481db04b2001c18e80a5009644dc87e902b0b1e28ac04e8039167a062c7f4913105f2220a018c037049e007c2378015006232dc178404b8c26185c18e4031849e007c23780150f96140c0188f128087007c3e589cd0e5101060378588806f006400fc015003e036400481b708de01040218a2b049e00dc789404381b200240db8f170b12326442983bb005e22443ff824f0596250c94140418082005400f80d9001211bc184811d14b5010600a801f01b206dc23787cb0e2e3c5c0208aed0086133c4f383b880872e8c27b851301561052020c0d90f9606dc78b871700123a0c09684cf0a223c6c20a4039899a0974224401f836e0c3c78b8041003e28ac52b40379c7e0ef200fc46f036e0c3c3e58f17006e064c01c801784c6025c1fc89c30552067c00b801f022501061878037032611bc5f9800107ee00e6017822a806f06dc00a80370166032201bc02f08de00dc5f9800107f608aa01bc30f005e11bc01b8a5709be08aa01bc8d714ad00c68f98482805700c486c84a5245e00ac01b932d007100ae917802f1db6136c25b84d5217a4cb47759123008200ac4b89023222e26fc0e4402ba04a010c01580fa808744ac892926f223101063a78154806f010401b802f053a103c5964041806e00bc508922f01b2034201bd22f008100c686c84a5006e48bc01880419db612dc26a80412246445c34f8f911dd6249481140418e0a0102018c29d245e00bc5088f192046188c01882890a0d00c689180312242447c2e48eeb081e05d440791690c3a16742d1870502d607a488e8747207e136c52e4041912a178477940398e52225410f831c806f436401b922f224500de86c84a50072188c0179023224224e488b86b9223a04643a58595006e3e4201cc6b921b2129401c872907c900e649c8039000e447201cc13f0c46182c173802f001200e447e90232246448488b80311272046488e874b0b2900e66ec8009005e188c187870507d62cb47759023209643d48918f192242445c01580390d3e203440980e91162195435f403384f20c22011c00500fe16e200ac033002a00bc0804015804600540028728807700bc09a4023800a00ec0178135123e396401d801b00f6051401181ef114e181468640239cb2051448f803b000a006c0178117004619a433389b51a19008e72c8145123e001401d802f022e008c16d84c301be13e2011c91f00f63964063807d018a00ec3f580eb028a01040198015000a012c0178bd304822c1c1708347003e043c00c8083004611c41f9852d096a0bec60c402388de39c458d8381051a008a020c91f00fa396401d8005003600bc03d80c5018e01040a2808d1a1a229c3f581ef01d64682020c03b005e326c045403b9cb209b4019ce5900ce005448f807b00fa03140638451000a01b401d8ea70e52) (ReplayFast.packedGroup 5 0x6cc70e8ead1c7e49640a2826d016602d42a0834f26a200740b480470efe058c0c28f6e801b002400a800f002e001c00085e900060054228830f06b20a5443a400b8042002c17b80128017003400a80210622002c72c80090002088c01187010059008e0e88001002e005422884f314aa065441740218016003400a8009001f1bdc02787288017002401086f70e32015400480210dee46940038e5924b2005471f86ad00060004386838f001e0d6c17f800b04dd0086003800d002a0c440c380090bf211f40018001002e11440098a55070239c4380802303c60a3447283c1049e197c13e4013801a005402b400d80121ab4001800d0e2a48b2006c01500120044006822504121bdc17b40118f4e1e7c38b80a9061d003600a800300121ab400684cf000e0004643400d8f4e1e7c36d88650e2e1bdc05480548013005400980090006000400b8015001a00842b881790ada145457687cd049e0044593881a801b002472c800d0162011404284dd075600c415586b7002e000c2b68935000e496400a8ead08e200dc1f8802505ce030c3868728804b006400683ab126a02140818009004a137401b803106fe005c0bc82ab000200546908ff28063002400680b1002e001c0018001006100de72c8015062201340498a54806315b42368c5b13450076003800111c1002600380010459000e00e80030012000400a80311fe600dc1998304806f000c00e80310012000400a8ff30e2e055c1818c8f063100c6001830f003a3964003801b006202fc139403180060c3c00e801b0012005403840038006247a014c6f700a9000e00e8015238e00a401887c70da21cac00180f4806300740448015044900b6026809f1e2632ba014c01d000200543cb879f081200a400c8a550e02118c6578a09044500a600a801d00021bdc38a86f50446027c78980b8803b396401482e7003a0bdc00a8225007a087200ec02905ce3964000801d0e5100a60038001002e00542288029006e00b4029808500620cdc01c804f06221bdc0208f850e7209247fb8a891fde3f0c2128f4080830cdc0428001002a114429484bb1fee000c21d8a891432093a018c053005a001c00b801510ee1f1c02b402d9cb2001c2178e59000e0054018802d00ad00c6020801705a612dc0148747000e00042288c1f148a25144a08abd182630ac2a383630f8215cc44e889911422184447804317a603f4613827702761ccc1f3804b00620164306867b01f2223420585f307b100c60148041157a151c00b82d3185615cc44c888f000e11443a384b7183e29144a2894100862f4c07e827707c2000400a803100a203642058b2300e6)) (q (ReplayFast.packedGroup 4 0x9942828747029e0fdc18a856c800b001c1c28001000a00bc1514005800200141c280e1000a04d448f800916ae002c0028135013e13b400084a5123e002408b838504820f6c1368401013223bc14c85c50a0a03540068387049d00362d8880d10fa0e1424880a32235002e000806924020c5404f81451d320e140468d0d022100260008692800f000478c4003819a0006004800d001e1c5437a85f900161e7c3cb80070002005400182cf07820eec70e8435126a0392001c009001a003c38c80190012003c37b86f10022455c0038e5924b2005471f800d0e2a1b8c0018001002e114410488a9181e4c14386854304fa0f8c1c7868b037e02f44c18fe50e9202b2008c009001a003c38a800b0002139c15d400f802a00243d380030f2e00342578311000200fc72c80090f2e003400380150f4e000c2578311001e004407381f10482000400b845114aa32a473882c502360e04146824f107609f4767806309022f4a008c01500121e9c0018797001a12bc024400f802a00243d380030f2e00342578311030d003600487a70f3e005400680a9060d00360048015001e003400880290006003c00a8009001a00442858295165a005c35c82d30dc6114417b831d13ee457c68d88d5152a06a45a2400f801600243d3879f0f2e39640038001002a) (q (ReplayFast.packedGroup 3 0x33403e8e9907d20004151891522ca0e4c26c84cd19d216ac748847f0f210016000891f003603341f4824f000a14dc003803b172e01a40134005849e3964001845f00120014000800d0c8a1ffc427801f0031003672c826d049e3964001917700170c541a540098002247c00d8e59019a3a640178a1104da001c04c91770ca230b4019926a800f000412240059cb2000c230824e80070004001806d0199000e000800521b2000c5cb9297000e13344ee40078002436497e85e7252e00ac27280012046000486c8b9725fa16b42f385c7252e12dc0158035094a09040e58fdd102622c40009121222e448c122839b0d8a) (ReplayFast.packedGroup 2 0x34c8e590006000406683e9049e001401d8b97004e002c03440059cb24964001824f08a6117c23080050002247c066807b00fa0fa41368007080245942f389151d4e3a4467482611f0a49ac29b813703f6129c47740079cb2000c127845308be11840028001123e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29791 : (runProg 6 (evenMask 217) (s29791,get4 s29791 0) p29791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7230 u82 82),(R u1 Z3 1)⟩,⟨Z978,Z4894,Z978,Z978⟩,⟨(R u38 Z1925 38),(R (R Z5506 u87 87) u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2633 113),Z6494,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3701,Z7649,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1185 24),(R (R Z5039 u76 76) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2086,(R (R Z5709 u96 96) u100 100),Z2086,Z2086⟩,⟨(R u63 Z2824 63),(R (R Z6679 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z503,(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7790 u44 44) u108 108),Z503⟩,⟨(R Z1418 u26 26),Z5192,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2240 u108 108),Z5853,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6834 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4574 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5329 u26 26) u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6135,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R Z7000 u70 70),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R Z7270 u82 82),(R u65 Z29 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4926 u76 76) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1941 38),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2672,Z6556,Z2672,Z2672⟩⟩,⟨⟨(R u38 Z262 38),Z3762,(R (R Z7679 u44 44) u108 108),(R u38 Z262 38)⟩,⟨(R u24 Z1202 24),(R Z5070 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2116,(R Z5743 u96 96),Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z6712,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4244 u120 120),(R (R Z7825 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5222 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2343,(R Z5954 u70 70),Z2343,Z2343⟩,⟨Z3115,(R (R Z6875 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z758,Z4751,Z758,Z758⟩,⟨Z1772,(R (R Z5370 u96 96) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2511 49),(R Z6195 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7032 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R (R Z7348 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1076,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1076,Z1076⟩,⟨Z2016,(R (R Z5566 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u113 Z2727 113),Z6591,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3830,(R (R Z7723 u44 44) u108 108),(R u24 Z369 24)⟩,⟨(R Z1286 u90 90),(R (R Z5108 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2145,(R (R Z5780 u100 100) u120 120),Z2145,Z2145⟩,⟨(R Z2988 u26 26),Z6739,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4377 u26 26) u90 90) u96 96),(R (R Z7848 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1510,(R Z5262 u96 96),Z1510,Z1510⟩,⟨Z2360,(R (R Z6011 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R Z6897 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4807 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2536 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,Z7601,(R u65 Z126 65)⟩,⟨Z1093,(R Z4989 u76 76),Z1093,Z1093⟩,⟨(R u38 Z2042 38),(R (R Z5598 u96 96) u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u38 Z2769 38),Z6638,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R (R Z7754 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5154 u100 100) u120 120),Z1390,Z1390⟩,⟨(R Z2183 u108 108),Z5828,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3017 u90 90),(R Z6761 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z703,(R (R Z4408 u26 26) u90 90),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5306,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2387,(R Z6071 u70 70),Z2387,Z2387⟩,⟨Z3211,(R Z6974 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z941,(R Z4861 u100 100),Z941,Z941⟩,⟨Z1871,(R (R Z5457 u87 87) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2570 113),Z6442,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z7157,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7235 u82 82),(R u1 Z12 1)⟩,⟨Z984,(R Z4902 u120 120),Z984,Z984⟩,⟨(R u38 Z1929 38),(R (R Z5515 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2645,Z6519,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R (R Z7655 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z1189 24),(R Z5052 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2093,(R (R Z5715 u96 96) u100 100),Z2093,Z2093⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6684 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4123,(R (R Z7803 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5208 u26 26) u87 87) u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2312,(R Z5857 u120 120),Z2312,Z2312⟩,⟨Z3086,Z6848,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1724 38),(R (R Z5334 u26 26) u90 90),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2477 u44 44),(R (R Z6150 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3235 63),(R Z7012 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z34 65)⟩,⟨Z1038,(R Z4936 u76 76),Z1038,Z1038⟩,⟨(R u38 Z1945 38),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6563,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3767,Z7685,(R u15 Z309 15)⟩,⟨Z1247,(R (R Z5074 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2125,(R (R Z5750 u96 96) u120 120),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z6720 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z586,(R (R Z4260 u26 26) u90 90),Z7829,Z586⟩,⟨Z1491,(R (R Z5230 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨(R Z3121 u108 108),Z6880,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4773 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1782,(R Z5376 u100 100),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6210 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R Z7044 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7376,Z88⟩,⟨(R u24 Z1080 24),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2025,(R (R Z5572 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3849,(R (R Z7736 u44 44) u108 108),(R (R Z400 u70 70) u88 88)⟩,⟨Z1364,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1364,Z1364⟩,⟨Z2155,(R Z5785 u100 100),Z2155,Z2155⟩,⟨Z2992,Z6746,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R Z5266 u96 96),Z1520,Z1520⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3182,(R (R Z6905 u70 70) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z886 u26 26),(R (R (R Z4815 u26 26) u90 90) u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1822,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1822,Z1822⟩,⟨(R u49 Z2542 49),Z6311,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z7137,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7611,(R u65 Z130 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5007 u76 76) u96 96),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u38 Z2046 38),(R (R Z5605 u96 96) u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2797,(R (R Z6656 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7762 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1399,Z5173,Z1399,Z1399⟩,⟨Z2187,(R Z5832 u120 120),Z2187,Z2187⟩,⟨(R u63 Z3024 63),Z6782,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z716,(R (R Z4420 u26 26) u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5310 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2396 u102 102),(R (R (R Z6084 u44 44) u70 70) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3215,(R Z6979 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R Z965 u87 87),Z4876,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1885,(R (R Z5462 u87 87) u96 96),Z1885,Z1885⟩,⟨(R Z2593 u82 82),Z6458,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,(R (R Z7164 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7250 u82 82),(R u65 Z21 65)⟩,⟨(R u24 Z988 24),(R (R Z4910 u76 76) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1933 38),(R (R Z5520 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2658,Z6539,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z7663,(R u65 Z232 65)⟩,⟨(R u24 Z1193 24),(R (R Z5059 u26 26) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2105,(R Z5730 u96 96),Z2105,Z2105⟩,⟨(R u24 Z2872 24),Z6690,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z517 15),Z4174,(R (R Z7811 u44 44) u108 108),(R u15 Z517 15)⟩,⟨Z1447,(R (R Z5212 u87 87) u100 100),Z1447,Z1447⟩,⟨Z2327,Z5862,Z2327,Z2327⟩,⟨(R Z3096 u44 44),(R (R Z6858 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4710 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5339 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2495,Z6164,Z2495,Z2495⟩,⟨(R u63 Z3242 63),(R (R (R Z7017 u44 44) u70 70) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R Z7290 u82 82),(R u1 Z38 1)⟩,⟨Z1057,(R (R Z4941 u76 76) u96 96),Z1057,Z1057⟩,⟨Z2002,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2002,Z2002⟩,⟨(R (R Z2698 u100 100) u120 120),Z6578,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7695,(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R (R Z5091 u87 87) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2133,(R Z5764 u100 100),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R (R (R Z6726 u44 44) u70 70) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4314 u26 26) u87 87) u90 90),(R (R Z7834 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1496,(R Z5236 u96 96),Z1496,Z1496⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z6888 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4780,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,(R Z5394 u120 120),Z1788,Z1788⟩,⟨(R u113 Z2528 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z7051 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7429 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1084,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1084,Z1084⟩,⟨Z2030,(R (R Z5577 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u113 Z2745 113),Z6614,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3860,Z7744,(R Z404 u88 88)⟩,⟨Z1371,Z5136,Z1371,Z1371⟩,⟨Z2169,Z5819,Z2169,Z2169⟩,⟨Z3003,(R Z6752 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z676,(R (R Z4393 u26 26) u90 90),Z676,Z676⟩,⟨Z1535,(R Z5273 u100 100),Z1535,Z1535⟩,⟨(R u38 Z2368 38),(R Z6030 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3197,(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z917,Z4833,Z917,Z917⟩,⟨Z1830,(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2546 49),Z6335,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7144,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3680,(R (R Z7623 u44 44) u108 108),Z159⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z5011 u76 76) u96 96),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5615 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6666,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z455,Z3885,Z7768,Z455⟩,⟨Z1403,Z5179,Z1403,Z1403⟩,⟨(R Z2214 u44 44),Z5839,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),Z6790,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4502 u120 120),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1629,(R Z5314 u87 87),Z1629,Z1629⟩,⟨(R Z2400 u102 102),(R Z6098 u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3219,(R (R (R Z6987 u44 44) u70 70) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z970,Z4881,Z970,Z970⟩,⟨Z1911,(R Z5481 u87 87),Z1911,Z1911⟩,⟨(R u49 Z2607 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3418,Z7172,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7256 u82 82),(R u65 Z25 65)⟩,⟨Z1006,(R (R Z4918 u76 76) u120 120),Z1006,Z1006⟩,⟨(R u38 Z1937 38),(R (R Z5528 u26 26) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2667,(R (R Z6551 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3758,Z7669,(R u65 Z239 65)⟩,⟨(R u24 Z1198 24),Z5066,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2110,(R (R Z5735 u96 96) u120 120),Z2110,Z2110⟩,⟨Z2880,Z6700,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4200 u26 26) u90 90),Z7820,(R u15 Z531 15)⟩,⟨Z1471,(R Z5218 u87 87),Z1471,Z1471⟩,⟨Z2338,(R Z5869 u120 120),Z2338,Z2338⟩,⟨Z3106,(R (R Z6864 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z752 79),(R Z4734 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u102 102),(R (R Z5363 u96 96) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2504,(R Z6186 u82 82),Z2504,Z2504⟩,⟨(R u127 Z3250 127),(R (R (R Z7027 u44 44) u70 70) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R Z7327 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z1071 u87 87),(R (R (R Z4955 u76 76) u87 87) u96 96),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2007,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z2007,Z2007⟩,⟨(R u49 Z2706 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R (R Z7707 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1280,(R (R Z5102 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2141,(R Z5774 u100 100),Z2141,Z2141⟩,⟨Z2965,Z6733,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4332 u87 87) u100 100),(R (R Z7844 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1502,(R Z5255 u120 120),Z1502,Z1502⟩,⟨(R u38 Z2356 38),Z6007,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3153 127),(R Z6893 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4799 u26 26) u87 87) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5405 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2532 113),(R Z6226 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R (R Z7469 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z1088 24),(R (R Z4980 u76 76) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2035,(R (R Z5583 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u38 Z2761 38),Z6624,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R (R Z7749 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1382,(R Z5144 u96 96),Z1382,Z1382⟩,⟨Z2179,Z5824,Z2179,Z2179⟩,⟨(R Z3013 u90 90),(R Z6756 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z690,(R (R Z4398 u26 26) u90 90),Z690,Z690⟩,⟨(R (R Z1548 u90 90) u96 96),Z5297,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2380,(R Z6054 u70 70),Z2380,Z2380⟩,⟨Z3203,(R (R (R Z6941 u44 44) u70 70) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z936,(R Z4855 u96 96),Z936,Z936⟩,⟨(R Z1839 u44 44),(R (R Z5433 u87 87) u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2550 49),Z6426,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z7150,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,Z3688,Z7644,Z165⟩,⟨(R u24 Z1136 24),(R Z5031 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5651 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z2808 63),(R (R Z6674 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z472,Z4022,(R (R Z7782 u44 44) u108 108),Z472⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2235,(R Z5844 u120 120),Z2235,Z2235⟩,⟨(R u127 Z3056 127),Z6819,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4542 u96 96) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5324 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6123,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R Z6995 u70 70),Z3223,Z3223⟩⟩,⟨⟨Z974,Z4889,Z974,Z974⟩,⟨(R Z1919 u102 102),(R (R Z5491 u87 87) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2622 113),Z6478,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R Z7195 u82 82),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7231 u82 82),(R u1 Z5 1)⟩,⟨(R u24 Z981 24),(R Z4895 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1926 38),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2634 113),Z6503,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3703,Z7650,(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1186 24),(R Z5047 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2087,(R (R Z5712 u96 96) u100 100),Z2087,Z2087⟩,⟨(R u63 Z2826 63),(R (R Z6680 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4078 u76 76) u96 96),(R (R Z7798 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1429,(R Z5193 u87 87),Z1429,Z1429⟩,⟨Z2241,(R Z5854 u120 120),Z2241,Z2241⟩,⟨Z3068,Z6838,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4578 u100 100) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,(R (R (R Z7004 u44 44) u70 70) u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),(R (R Z4927 u76 76) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1942 38),(R (R (R Z5535 u26 26) u90 90) u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2673,Z6558,Z2673,Z2673⟩⟩,⟨⟨(R u38 Z263 38),Z3763,(R (R Z7680 u44 44) u108 108),(R u38 Z263 38)⟩,⟨(R u24 Z1203 24),Z5071,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2119,(R (R Z5747 u96 96) u120 120),Z2119,Z2119⟩,⟨(R u49 Z2932 49),(R Z6713 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4257 u26 26) u90 90),(R (R Z7826 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1482,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1482,Z1482⟩,⟨Z2344,Z5957,Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R (R Z6876 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z759 15),Z4762,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1773,(R Z5371 u96 96),Z1773,Z1773⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7033 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R (R Z7357 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2019,(R (R Z5568 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u113 Z2731 113),Z6594,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3842,(R (R Z7724 u44 44) u108 108),(R u24 Z372 24)⟩,⟨Z1287,(R (R Z5109 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2146,(R Z5781 u100 100),Z2146,Z2146⟩,⟨(R Z2989 u26 26),Z6740,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4378 u26 26) u90 90) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,(R Z5263 u96 96),Z1514,Z1514⟩,⟨Z2361,Z6014,Z2361,Z2361⟩,⟨(R u127 Z3165 127),(R Z6899 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4809 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R (R Z5419 u26 26) u87 87) u90 90),Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6298,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),Z7133,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,Z7604,(R u65 Z127 65)⟩,⟨Z1094,(R (R (R Z5002 u76 76) u96 96) u100 100),Z1094,Z1094⟩,⟨(R u38 Z2043 38),(R Z5601 u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u38 Z2773 38),Z6648,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R (R Z7759 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1392,Z5167,Z1392,Z1392⟩,⟨(R Z2184 u108 108),(R Z5829 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,(R Z6762 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z704,(R (R (R Z4410 u26 26) u90 90) u120 120),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2390,(R Z6078 u70 70),Z2390,Z2390⟩,⟨Z3212,(R Z6975 u70 70),Z3212,Z3212⟩⟩,⟨⟨Z951,(R Z4863 u100 100),Z951,Z951⟩,⟨(R u38 Z1873 38),(R (R Z5458 u87 87) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2572 113),Z6446,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R Z7158 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R (R (R Z7243 u44 44) u82 82) u108 108),(R u1 Z18 1)⟩,⟨Z985,(R Z4904 u76 76),Z985,Z985⟩,⟨(R u38 Z1930 38),(R (R Z5517 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2647,Z6534,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3719,Z7657,(R u1 Z201 1)⟩,⟨(R u24 Z1190 24),(R (R Z5054 u76 76) u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2095,(R Z5725 u96 96),Z2095,Z2095⟩,⟨(R u24 Z2863 24),(R (R Z6686 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4136 u26 26) u90 90),(R (R Z7808 u44 44) u108 108),(R Z510 u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5209 u87 87),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨(R Z3092 u44 44),(R (R Z6851 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4684 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1725 38),(R (R Z5335 u26 26) u90 90),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2478,(R (R Z6151 u44 44) u108 108),Z2478,Z2478⟩,⟨(R u63 Z3237 63),(R Z7014 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R (R (R Z7284 u44 44) u82 82) u108 108),Z35⟩,⟨Z1044,(R (R Z4937 u76 76) u87 87),Z1044,Z1044⟩,⟨Z1977,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z1977,Z1977⟩,⟨(R Z2695 u120 120),Z6564,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3769,Z7687,(R u15 Z315 15)⟩,⟨Z1248,(R Z5077 u96 96),Z1248,Z1248⟩,⟨Z2128,(R (R Z5751 u96 96) u120 120),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R Z6721 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4270 u96 96),Z7831,(R Z587 u44 44)⟩,⟨Z1493,(R (R Z5231 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨(R Z3122 u108 108),Z6881,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4774 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1783,(R Z5377 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2525 113),(R Z6211 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7045 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R Z7378 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1081,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1081,Z1081⟩,⟨Z2027,(R (R Z5573 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u113 Z2739 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3854,Z7740,(R Z401 u70 70)⟩,⟨Z1366,(R (R Z5114 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2156,(R (R Z5787 u100 100) u120 120),Z2156,Z2156⟩,⟨Z2994,Z6747,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1522 u26 26),(R Z5267 u96 96),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u38 Z2365 38),Z6022,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3194,(R (R Z6907 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z887,(R (R Z4819 u26 26) u90 90),Z887,Z887⟩,⟨Z1824,(R (R (R Z5424 u26 26) u87 87) u90 90),Z1824,Z1824⟩,⟨(R u49 Z2543 49),Z6314,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z139,Z3668,(R (R Z7613 u44 44) u108 108),Z139⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5008 u76 76) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2047,(R Z5606 u96 96),Z2047,Z2047⟩,⟨(R (R Z2800 u102 102) u120 120),Z6659,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7764,(R u65 Z449 65)⟩,⟨Z1400,Z5174,Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z5833,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3025 63),Z6785,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4454,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5311 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2397,(R Z6086 u70 70),Z2397,Z2397⟩,⟨Z3216,(R Z6980 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R Z966 u87 87),Z4877,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1886,(R (R Z5469 u87 87) u100 100),Z1886,Z1886⟩,⟨Z2594,Z6462,Z2594,Z2594⟩,⟨Z3378,(R (R Z7165 u44 44) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u65 Z22 65)⟩,⟨(R u24 Z989 24),(R Z4915 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1934 38),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2664,Z6542,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z7665,(R u65 Z233 65)⟩,⟨(R u24 Z1195 24),Z5060,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2107,(R Z5731 u96 96),Z2107,Z2107⟩,⟨(R u24 Z2875 24),Z6694,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,Z7813,(R u15 Z518 15)⟩,⟨Z1452,(R Z5214 u87 87),Z1452,Z1452⟩,⟨Z2328,(R Z5863 u120 120),Z2328,Z2328⟩,⟨(R Z3097 u44 44),Z6860,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z749 79),Z4714,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5341 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2501 u108 108),(R Z6174 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3247 63),(R Z7018 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3586,(R Z7291 u82 82),(R u1 Z39 1)⟩,⟨Z1058,(R (R Z4949 u76 76) u120 120),Z1058,Z1058⟩,⟨Z2003,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2003,Z2003⟩,⟨(R (R Z2699 u100 100) u120 120),Z6579,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3793,Z7696,(R u79 Z328 79)⟩,⟨Z1273,(R (R Z5092 u87 87) u100 100),Z1273,Z1273⟩,⟨Z2134,(R Z5768 u100 100),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z6727 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4316 u26 26) u87 87) u90 90),(R (R Z7835 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1497,(R Z5244 u120 120),Z1497,Z1497⟩,⟨(R u38 Z2353 38),Z5994,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3140 63),(R Z6890 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4781 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,Z5399,Z1789,Z1789⟩,⟨(R u113 Z2529 113),(R Z6218 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R (R Z7439 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1085,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),Z1085,Z1085⟩,⟨(R u38 Z2031 38),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2753,Z6615,Z2753,Z2753⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3861,Z7746,(R (R Z405 u70 70) u88 88)⟩,⟨Z1375,(R (R Z5138 u96 96) u100 100),Z1375,Z1375⟩,⟨Z2170,(R Z5820 u120 120),Z2170,Z2170⟩,⟨Z3005,(R Z6753 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z682,(R (R Z4394 u26 26) u90 90),Z682,Z682⟩,⟨Z1536,(R (R Z5274 u100 100) u120 120),Z1536,Z1536⟩,⟨Z2375,(R (R Z6034 u70 70) u82 82),Z2375,Z2375⟩,⟨Z3198,(R (R Z6915 u70 70) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z922,(R (R Z4849 u96 96) u100 100),Z922,Z922⟩,⟨Z1831,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1831,Z1831⟩,⟨(R u49 Z2547 49),Z6406,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z7145,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3683,(R (R Z7626 u44 44) u108 108),Z161⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5016 u76 76) u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5643,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2804 u102 102),Z6668,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z459,(R Z3992 u87 87),(R (R Z7771 u44 44) u108 108),Z459⟩,⟨Z1404,(R Z5180 u120 120),Z1404,Z1404⟩,⟨Z2229,(R Z5840 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z6791,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4510,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1659,(R (R Z5316 u87 87) u96 96),Z1659,Z1659⟩,⟨Z2401,(R Z6102 u82 82),Z2401,Z2401⟩,⟨Z3220,(R Z6990 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u24 Z971 24),Z4882,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1912,(R Z5486 u87 87),Z1912,Z1912⟩,⟨(R u49 Z2608 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,(R Z7181 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7258 u82 82),(R u65 Z26 65)⟩,⟨Z1016,(R (R Z4922 u76 76) u87 87),Z1016,Z1016⟩,⟨(R u38 Z1938 38),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2669,(R (R Z6552 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R Z244 u70 70),Z3759,Z7672,(R Z244 u70 70)⟩,⟨(R u24 Z1199 24),Z5067,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2112,(R Z5739 u96 96),Z2112,Z2112⟩,⟨Z2912,Z6702,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z550 79),(R Z4210 u96 96),Z7821,(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5219 u87 87) u120 120),Z1478,Z1478⟩,⟨Z2339,(R Z5879 u70 70),Z2339,Z2339⟩,⟨Z3108,Z6868,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4736 u76 76) u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R Z5365 u96 96),Z1765,Z1765⟩,⟨(R Z2505 u108 108),(R Z6190 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3251 127),(R (R (R Z7028 u44 44) u70 70) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,Z7336,(R u1 Z43 1)⟩,⟨(R Z1072 u87 87),(R (R (R Z4956 u76 76) u87 87) u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2009,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2009,Z2009⟩,⟨(R u49 Z2707 49),Z6586,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3817,Z7710,Z353⟩,⟨(R Z1282 u90 90),(R (R Z5103 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2142,(R Z5775 u100 100),Z2142,Z2142⟩,⟨Z2968,Z6735,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z634 15),(R Z4354 u87 87),(R (R Z7845 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5258 u96 96) u100 100),Z1503,Z1503⟩,⟨(R u38 Z2357 38),Z6008,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3154 127),(R Z6894 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4800 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5409 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2533 113),Z6255,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R (R Z7573 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u24 Z1089 24),(R (R Z4981 u76 76) u100 100),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2036,(R (R (R Z5584 u26 26) u90 90) u120 120),Z2036,Z2036⟩,⟨Z2762,(R (R Z6634 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z424 1),Z3868,Z7750,(R u1 Z424 1)⟩,⟨Z1387,(R (R Z5145 u96 96) u120 120),Z1387,Z1387⟩,⟨Z2180,(R Z5825 u120 120),Z2180,Z2180⟩,⟨(R Z3014 u90 90),(R Z6757 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z691,(R (R Z4400 u26 26) u90 90),Z691,Z691⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5300 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2381,(R Z6062 u70 70),Z2381,Z2381⟩,⟨Z3208,(R Z6944 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z938,(R (R Z4856 u96 96) u120 120),Z938,Z938⟩,⟨Z1841,(R (R Z5444 u87 87) u100 100),Z1841,Z1841⟩,⟨(R u49 Z2551 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z7151,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z173,Z3691,Z7645,Z173⟩,⟨Z1141,(R Z5032 u76 76),Z1141,Z1141⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5660 u96 96) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2811 63),(R (R Z6675 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4024,(R (R Z7787 u44 44) u108 108),(R Z483 u26 26)⟩,⟨Z1414,(R Z5187 u120 120),Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z5846,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6820,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4544 u96 96) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5326 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R (R (R Z6996 u44 44) u70 70) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u24 Z975 24),(R Z4891 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1920 u102 102),(R (R Z5496 u87 87) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2623 113),Z6482,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z7218 u82 82),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u1 Z6 1)⟩,⟨(R u24 Z982 24),(R Z4898 u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1927 38),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2635 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3704,Z7651,(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1187 24),(R (R Z5048 u76 76) u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2089,(R (R Z5713 u96 96) u100 100),Z2089,Z2089⟩,⟨(R u127 Z2846 127),(R (R Z6682 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4106 u76 76),Z7799,(R Z507 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5197 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨Z3071,(R (R Z6843 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u100 100) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R (R Z5332 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2454,Z6144,Z2454,Z2454⟩,⟨Z3229,(R Z7009 u70 70),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z7275 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4934 u76 76) u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1943 38),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2682,Z6559,Z2682,Z2682⟩⟩,⟨⟨(R u38 Z267 38),Z3764,(R (R Z7681 u44 44) u108 108),(R u38 Z267 38)⟩,⟨(R u24 Z1205 24),Z5072,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2121,(R Z5748 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4258 u26 26) u90 90),Z7827,(R Z562 u76 76)⟩,⟨Z1483,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1483,Z1483⟩,⟨Z2345,Z5959,Z2345,Z2345⟩,⟨Z3119,(R (R Z6877 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z760 15),Z4768,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1774,(R Z5372 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2515 49),(R Z6199 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z7036 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R (R Z7365 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2022,(R (R (R Z5569 u26 26) u90 90) u120 120),Z2022,Z2022⟩,⟨(R u113 Z2732 113),Z6596,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z386,Z3847,(R (R Z7725 u44 44) u108 108),Z386⟩,⟨Z1341,(R (R Z5110 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2153,(R Z5782 u100 100),Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R (R Z6743 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4379 u26 26) u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R Z5264 u96 96),Z1515,Z1515⟩,⟨(R u38 Z2362 38),Z6015,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3166 127),(R Z6900 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4810 u87 87) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),Z1819,Z1819⟩,⟨(R u113 Z2540 113),Z6302,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z7134,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R (R Z7607 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5005 u76 76) u96 96),Z1095,Z1095⟩,⟨(R u38 Z2044 38),(R Z5603 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2775,(R (R Z6654 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R (R Z7760 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1393,Z5168,Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z5830,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3019 63),(R Z6763 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z707,(R (R (R Z4412 u26 26) u90 90) u120 120),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2393,(R (R (R Z6082 u44 44) u70 70) u108 108),Z2393,Z2393⟩,⟨Z3213,(R (R (R Z6977 u44 44) u70 70) u108 108),Z3213,Z3213⟩⟩,⟨⟨Z952,(R Z4864 u100 100),Z952,Z952⟩,⟨(R u38 Z1874 38),(R (R Z5460 u87 87) u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2573 113),Z6454,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7248 u82 82),(R u65 Z19 65)⟩,⟨Z986,(R (R Z4906 u76 76) u87 87),Z986,Z986⟩,⟨(R u38 Z1931 38),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2653,Z6535,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z207 1),Z3721,Z7660,(R u1 Z207 1)⟩,⟨(R u24 Z1191 24),(R (R Z5055 u76 76) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2096,(R Z5727 u96 96),Z2096,Z2096⟩,⟨(R u24 Z2866 24),(R (R Z6687 u44 44) u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4142,(R (R Z7809 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5210 u87 87),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2319,(R Z5860 u120 120),Z2319,Z2319⟩,⟨(R Z3094 u44 44),Z6854,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z746 79),Z4694,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1736,(R (R Z5336 u26 26) u90 90),Z1736,Z1736⟩,⟨(R Z2479 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3239 63),(R Z7015 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u1 Z36 1)⟩,⟨Z1046,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1046,Z1046⟩,⟨Z1998,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1998,Z1998⟩,⟨(R (R Z2696 u100 100) u120 120),Z6566,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z317 15),Z3771,Z7689,(R u15 Z317 15)⟩,⟨(R Z1257 u26 26),(R Z5085 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2130,(R Z5752 u96 96),Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z6722 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4302 u120 120),Z7832,(R Z588 u44 44)⟩,⟨Z1494,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1494,Z1494⟩,⟨(R u38 Z2350 38),Z5982,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3123 u108 108),(R (R Z6884 u70 70) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z765 15),Z4777,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1785,(R (R Z5379 u100 100) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2526 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z7046 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z7380,(R u1 Z92 1)⟩,⟨Z1082,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1082,Z1082⟩,⟨Z2028,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2028,Z2028⟩,⟨(R u113 Z2743 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3858,Z7741,(R (R Z402 u70 70) u88 88)⟩,⟨Z1369,(R Z5116 u96 96),Z1369,Z1369⟩,⟨Z2167,Z5817,Z2167,Z2167⟩,⟨Z2997,(R Z6749 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4390 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1526 u26 26),(R Z5271 u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u38 Z2366 38),Z6026,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3195,(R (R Z6909 u70 70) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4822 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1825,(R (R (R Z5426 u26 26) u87 87) u90 90),Z1825,Z1825⟩,⟨(R u49 Z2544 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7142,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R (R Z7618 u44 44) u108 108),Z141⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z5009 u76 76) u96 96) u120 120),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2055,(R Z5612 u100 100),Z2055,Z2055⟩,⟨(R Z2801 u120 120),Z6660,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,Z7766,(R u65 Z450 65)⟩,⟨Z1401,Z5177,Z1401,Z1401⟩,⟨Z2189,(R Z5835 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3035 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4470 u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u24 Z1617 24),Z5312,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2398 u102 102),(R Z6090 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3217,(R Z6982 u70 70),Z3217,Z3217⟩⟩,⟨⟨Z967,Z4878,Z967,Z967⟩,⟨Z1891,(R (R (R Z5470 u87 87) u100 100) u120 120),Z1891,Z1891⟩,⟨(R u49 Z2597 49),Z6466,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z7166 u44 44) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7254 u82 82),(R u65 Z23 65)⟩,⟨Z1004,(R Z4916 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1935 38),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2665,Z6547,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3741,Z7666,(R u65 Z237 65)⟩,⟨(R u24 Z1196 24),(R Z5062 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2108,(R Z5732 u96 96),Z2108,Z2108⟩,⟨(R u24 Z2877 24),Z6695,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4194 u87 87),Z7817,(R u15 Z519 15)⟩,⟨Z1468,(R Z5215 u87 87),Z1468,Z1468⟩,⟨Z2329,Z5864,Z2329,Z2329⟩,⟨Z3099,Z6861,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z750 79),(R Z4722 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5349 u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2502 u108 108),(R Z6175 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7020 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7292 u82 82),(R u1 Z40 1)⟩,⟨Z1059,(R Z4950 u76 76),Z1059,Z1059⟩,⟨Z2004,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2004,Z2004⟩,⟨Z2700,(R (R Z6582 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3794,(R (R Z7700 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1274,(R Z5098 u87 87),Z1274,Z1274⟩,⟨Z2135,(R Z5769 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6729 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4328 u87 87) u96 96),(R (R Z7836 u44 44) u108 108),(R u15 Z620 15)⟩,⟨Z1499,Z5245,Z1499,Z1499⟩,⟨Z2354,Z5998,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z6891 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4783,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,Z5403,Z1791,Z1791⟩,⟨(R u113 Z2530 113),(R Z6219 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R Z7448 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1086,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1086,Z1086⟩,⟨(R u38 Z2032 38),(R (R Z5580 u26 26) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2755,Z6622,Z2755,Z2755⟩⟩,⟨⟨Z406,Z3863,Z7747,Z406⟩,⟨Z1376,(R Z5140 u96 96),Z1376,Z1376⟩,⟨Z2171,Z5821,Z2171,Z2171⟩,⟨Z3008,(R Z6754 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z688,(R (R Z4395 u26 26) u90 90),Z688,Z688⟩,⟨Z1546,(R Z5276 u100 100),Z1546,Z1546⟩,⟨Z2377,(R Z6042 u70 70),Z2377,Z2377⟩,⟨Z3200,(R (R (R Z6927 u44 44) u70 70) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z934,(R Z4853 u96 96),Z934,Z934⟩,⟨Z1834,(R (R (R Z5430 u26 26) u87 87) u90 90),Z1834,Z1834⟩,⟨(R u49 Z2548 49),Z6410,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R Z7147 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z162,Z3684,(R (R Z7638 u44 44) u108 108),Z162⟩,⟨(R u24 Z1130 24),(R (R Z5017 u76 76) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5647 u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6670,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z460,(R (R Z3994 u26 26) u90 90),(R (R Z7777 u44 44) u108 108),Z460⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨Z2230,Z5842,Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R (R Z6813 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4514 u96 96) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5317 u87 87) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R Z6993 u70 70),Z3221,Z3221⟩⟩,⟨⟨Z972,Z4883,Z972,Z972⟩,⟨Z1913,(R Z5487 u87 87),Z1913,Z1913⟩,⟨(R u49 Z2610 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4923 u26 26) u76 76) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1939 38),(R (R Z5531 u26 26) u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2670,Z6554,Z2670,Z2670⟩⟩,⟨⟨(R u38 Z251 38),Z3760,(R (R Z7673 u44 44) u108 108),(R u38 Z251 38)⟩,⟨(R u24 Z1200 24),Z5068,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2113,(R (R Z5740 u96 96) u120 120),Z2113,Z2113⟩,⟨(R u49 Z2917 49),Z6703,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4212 u96 96),(R (R Z7823 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1479,(R Z5220 u87 87),Z1479,Z1479⟩,⟨Z2340,Z5915,Z2340,Z2340⟩,⟨Z3110,(R (R Z6869 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z755 79),(R Z4745 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1770,(R Z5367 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2509 49),(R Z6191 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7029 u44 44) u70 70) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7338 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1074,(R (R Z4962 u76 76) u87 87),Z1074,Z1074⟩,⟨Z2010,(R (R Z5562 u26 26) u90 90),Z2010,Z2010⟩,⟨(R u49 Z2713 49),Z6588,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3823,(R (R Z7713 u44 44) u108 108),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),(R (R (R Z5104 u26 26) u90 90) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2143,(R (R Z5776 u100 100) u120 120),Z2143,Z2143⟩,⟨Z2977,Z6737,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4360 u87 87) u120 120),(R (R Z7846 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1504,(R Z5260 u96 96),Z1504,Z1504⟩,⟨Z2358,(R (R Z6009 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6895 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4802 u87 87) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5412 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2534 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7129,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R Z7592 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),(R Z4986 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2039,(R (R (R Z5585 u26 26) u90 90) u120 120),Z2039,Z2039⟩,⟨(R u38 Z2765 38),(R (R Z6635 u44 44) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3873,Z7752,(R u1 Z426 1)⟩,⟨Z1388,(R Z5146 u96 96),Z1388,Z1388⟩,⟨Z2181,Z5826,Z2181,Z2181⟩,⟨(R Z3015 u90 90),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z694,(R (R Z4404 u26 26) u90 90),Z694,Z694⟩,⟨(R (R Z1552 u90 90) u96 96),Z5302,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2384,(R Z6066 u70 70),Z2384,Z2384⟩,⟨Z3209,(R (R (R Z6966 u44 44) u70 70) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z939,(R Z4857 u96 96),Z939,Z939⟩,⟨(R Z1843 u44 44),(R (R Z5451 u87 87) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2568 113),Z6434,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3342,(R (R Z7153 u44 44) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z179,Z3697,(R (R Z7647 u44 44) u108 108),Z179⟩,⟨(R u24 Z1183 24),(R Z5036 u76 76),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2083,(R Z5661 u96 96),Z2083,Z2083⟩,⟨(R u63 Z2814 63),(R (R Z6676 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4034,(R (R Z7788 u44 44) u108 108),(R Z484 u26 26)⟩,⟨(R Z1415 u26 26),Z5189,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2237 u108 108),(R Z5847 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4550 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5327 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R Z6997 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u24 Z976 24),Z4892,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1922 u102 102),(R (R Z5503 u87 87) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2624 113),Z6486,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,(R Z7219 u82 82),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7234 u82 82),(R u1 Z9 1)⟩,⟨(R u24 Z983 24),(R Z4901 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1928 38),(R (R Z5514 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2636 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3706,Z7653,Z194⟩,⟨(R u24 Z1188 24),(R (R Z5051 u76 76) u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2090,(R (R (R Z5714 u96 96) u100 100) u120 120),Z2090,Z2090⟩,⟨(R u127 Z2849 127),(R (R Z6683 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4121,Z7801,(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5205 u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2300,Z5856,Z2300,Z2300⟩,⟨Z3075,Z6847,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z743 79),Z4658,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1723 38),(R (R Z5333 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2476 u44 44),Z6147,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3233 63),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7276 u82 82),(R u65 Z32 65)⟩,⟨Z1023,(R Z4935 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1944 38),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2688,Z6562,Z2688,Z2688⟩⟩,⟨⟨Z268,Z3765,Z7683,Z268⟩,⟨Z1235,(R Z5073 u87 87),Z1235,Z1235⟩,⟨Z2122,(R Z5749 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z6716 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,(R (R Z4259 u26 26) u90 90),Z7828,Z579⟩,⟨Z1490,(R (R Z5227 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2347,(R Z5962 u82 82),Z2347,Z2347⟩,⟨(R Z3120 u108 108),Z6879,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4769 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1775,(R Z5375 u100 100),Z1775,Z1775⟩,⟨(R u49 Z2518 49),(R Z6203 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z7040 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3618,(R (R Z7372 u44 44) u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨(R u24 Z1079 24),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2024,(R (R Z5571 u26 26) u90 90),Z2024,Z2024⟩,⟨(R u113 Z2733 113),Z6598,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z397,Z3848,(R (R Z7726 u44 44) u108 108),Z397⟩,⟨Z1343,(R (R Z5111 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2154,(R (R Z5783 u100 100) u120 120),Z2154,Z2154⟩,⟨(R Z2991 u26 26),Z6745,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4380 u26 26) u90 90) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R (R Z5265 u96 96) u120 120),Z1516,Z1516⟩,⟨(R u38 Z2363 38),Z6018,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3177,(R (R Z6902 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z885 u26 26),(R Z4811 u87 87),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1821,(R (R (R (R Z5421 u26 26) u87 87) u90 90) u100 100),Z1821,Z1821⟩,⟨Z2541,Z6310,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z7135,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z7608,(R u65 Z129 65)⟩,⟨Z1111,(R (R Z5006 u76 76) u96 96),Z1111,Z1111⟩,⟨(R u38 Z2045 38),(R Z5604 u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2788,(R (R Z6655 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R (R Z7761 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z5831,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3023 63),(R (R Z6774 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z713,(R (R Z4419 u26 26) u90 90),Z713,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5309,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2395 u102 102),(R (R (R Z6083 u44 44) u70 70) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3214,(R Z6978 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z4865 u100 100) u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z1879 38),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2575 113),Z6455,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R (R Z7163 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7249 u82 82),(R u65 Z20 65)⟩,⟨(R u24 Z987 24),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1932 38),(R (R Z5519 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2656,Z6538,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R (R Z7662 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R u24 Z1192 24),(R Z5058 u87 87),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2104,(R (R Z5729 u96 96) u120 120),Z2104,Z2104⟩,⟨Z2871,(R (R Z6688 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z512,(R Z4146 u96 96),(R (R Z7810 u44 44) u108 108),Z512⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5211 u87 87) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2326,(R Z5861 u120 120),Z2326,Z2326⟩,⟨(R Z3095 u44 44),Z6855,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z747 79),Z4696,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1758,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1758,Z1758⟩,⟨Z2494,Z6155,Z2494,Z2494⟩,⟨(R u63 Z3241 63),(R Z7016 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u1 Z37 1)⟩,⟨Z1048,(R Z4939 u76 76),Z1048,Z1048⟩,⟨Z2001,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2001,Z2001⟩,⟨(R Z2697 u100 100),Z6570,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,(R (R Z7692 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R (R (R Z5088 u26 26) u87 87) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2131,(R Z5763 u100 100),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z6723 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4303 u120 120),(R (R Z7833 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1495,(R (R Z5234 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2351,Z5990,Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R Z6886 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4779,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1786,Z5391,Z1786,Z1786⟩,⟨(R u113 Z2527 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R (R Z7389 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1083,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨Z2029,(R (R Z5576 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2744 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3859,(R (R Z7743 u44 44) u108 108),(R (R Z403 u70 70) u88 88)⟩,⟨Z1370,(R Z5124 u120 120),Z1370,Z1370⟩,⟨Z2168,Z5818,Z2168,Z2168⟩,⟨Z3002,(R Z6751 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z671,(R (R Z4392 u26 26) u90 90),Z671,Z671⟩,⟨Z1534,(R Z5272 u100 100),Z1534,Z1534⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨Z3196,(R (R Z6910 u70 70) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4823 u26 26) u90 90) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1828,(R (R (R Z5427 u26 26) u87 87) u90 90),Z1828,Z1828⟩,⟨(R u49 Z2545 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z7143,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z150,Z3672,Z7620,Z150⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z5010 u76 76) u96 96),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2065,(R Z5613 u100 100),Z2065,Z2065⟩,⟨(R (R Z2802 u102 102) u120 120),Z6663,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,Z7767,(R u65 Z452 65)⟩,⟨Z1402,Z5178,Z1402,Z1402⟩,⟨(R Z2212 u44 44),(R Z5836 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),Z6789,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z720,Z4498,Z720,Z720⟩,⟨(R u24 Z1623 24),(R (R (R Z5313 u26 26) u87 87) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2399 u102 102),(R Z6094 u70 70),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3218,(R Z6984 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R Z969 u87 87),Z4879,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1897,(R (R Z5472 u87 87) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2598 49),Z6470,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7168,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7255 u82 82),(R u65 Z24 65)⟩,⟨Z1005,(R Z4917 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1936 38),(R (R Z5525 u26 26) u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2666,(R (R Z6550 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R (R Z7668 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1197 24),(R Z5063 u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2109,(R Z5734 u96 96),Z2109,Z2109⟩,⟨(R u24 Z2878 24),Z6696,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4196 u87 87),(R (R Z7818 u44 44) u108 108),(R u15 Z530 15)⟩,⟨Z1470,(R Z5216 u87 87),Z1470,Z1470⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨Z3101,Z6862,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),Z5350,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2503 u108 108),(R Z6182 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7026 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R (R Z7302 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z1070 u87 87),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2006,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2006,Z2006⟩,⟨(R u49 Z2705 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,Z7704,(R u79 Z335 79)⟩,⟨Z1277,(R (R Z5099 u87 87) u120 120),Z1277,Z1277⟩,⟨Z2136,(R Z5770 u100 100),Z2136,Z2136⟩,⟨Z2961,(R Z6731 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4330 u87 87) u100 100),(R (R Z7843 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1500,(R Z5247 u96 96),Z1500,Z1500⟩,⟨Z2355,Z6006,Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R Z6892 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4785 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,Z5404,Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R Z6222 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z113,Z3644,(R (R Z7463 u44 44) u108 108),Z113⟩,⟨(R u24 Z1087 24),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2033 38),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2756 38),Z6623,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,Z7748,(R u1 Z414 1)⟩,⟨Z1381,(R Z5142 u96 96),Z1381,Z1381⟩,⟨Z2172,Z5823,Z2172,Z2172⟩,⟨Z3012,(R Z6755 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z689,(R (R Z4396 u26 26) u90 90),Z689,Z689⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5295 u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2378,(R Z6050 u70 70),Z2378,Z2378⟩,⟨Z3201,(R Z6939 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z935,(R Z4854 u96 96),Z935,Z935⟩,⟨Z1837,(R (R Z5432 u87 87) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z164,Z3686,Z7643,Z164⟩,⟨(R u24 Z1135 24),(R (R Z5019 u76 76) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5648,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2806,Z6672,Z2806,Z2806⟩⟩,⟨⟨Z463,(R Z4010 u100 100),Z7781,Z463⟩,⟨Z1412,Z5183,Z1412,Z1412⟩,⟨Z2231,Z5843,Z2231,Z2231⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4538 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5323 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6107,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R Z6994 u70 70),Z3222,Z3222⟩⟩,⟨⟨Z973,Z4884,Z973,Z973⟩,⟨(R Z1918 u102 102),(R Z5490 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7185 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4924 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1940 38),(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2671,Z6555,Z2671,Z2671⟩⟩,⟨⟨(R u38 Z256 38),Z3761,(R (R Z7678 u44 44) u108 108),(R u38 Z256 38)⟩,⟨(R u24 Z1201 24),Z5069,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2115,(R Z5742 u96 96),Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6706,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4242 u120 120),(R (R Z7824 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1480,(R Z5221 u87 87),Z1480,Z1480⟩,⟨Z2342,Z5947,Z2342,Z2342⟩,⟨Z3112,(R (R Z6874 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z757 79),(R Z4746 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1771,(R Z5369 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2510 49),(R Z6194 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7030 u44 44) u70 70) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7340,(R u1 Z45 1)⟩,⟨(R Z1075 u87 87),(R (R Z4964 u76 76) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2015,(R (R (R Z5563 u26 26) u90 90) u120 120),Z2015,Z2015⟩,⟨(R u49 Z2719 49),Z6590,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z366,Z3829,(R (R Z7718 u44 44) u108 108),Z366⟩,⟨(R Z1285 u90 90),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2144,(R Z5779 u100 100),Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z6738,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4370 u26 26) u90 90),(R (R Z7847 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1509,(R Z5261 u96 96),Z1509,Z1509⟩,⟨(R u38 Z2359 38),(R (R Z6010 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3163 127),(R (R (R Z6896 u44 44) u70 70) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4803 u87 87) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5416 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2535 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z7130,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R (R Z7600 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z1092 24),(R Z4987 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2041 38),(R Z5587 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u38 Z2767 38),(R (R Z6636 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7753,(R u65 Z434 65)⟩,⟨Z1389,(R Z5153 u100 100),Z1389,Z1389⟩,⟨Z2182,Z5827,Z2182,Z2182⟩,⟨(R Z3016 u90 90),(R Z6760 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z695,(R (R Z4406 u26 26) u90 90),Z695,Z695⟩,⟨Z1553,(R Z5304 u120 120),Z1553,Z1553⟩,⟨Z2386,(R Z6070 u70 70),Z2386,Z2386⟩,⟨Z3210,(R Z6972 u70 70),Z3210,Z3210⟩⟩,⟨⟨Z940,(R Z4858 u96 96),Z940,Z940⟩,⟨(R Z1844 u44 44),(R (R (R Z5454 u87 87) u96 96) u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2569 113),Z6438,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3345,Z7156,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3699,Z7648,(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1184 24),(R Z5037 u76 76),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2084,Z5707,Z2084,Z2084⟩,⟨(R u63 Z2815 63),(R (R Z6678 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z492,(R Z4040 u120 120),(R (R Z7789 u44 44) u108 108),Z492⟩,⟨(R Z1416 u26 26),(R Z5190 u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2238 u108 108),Z5849,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z6826,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4570 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5328 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6134,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R Z6999 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u24 Z977 24),Z4893,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1923,(R Z5504 u87 87),Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6487,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29791 ok29791)
