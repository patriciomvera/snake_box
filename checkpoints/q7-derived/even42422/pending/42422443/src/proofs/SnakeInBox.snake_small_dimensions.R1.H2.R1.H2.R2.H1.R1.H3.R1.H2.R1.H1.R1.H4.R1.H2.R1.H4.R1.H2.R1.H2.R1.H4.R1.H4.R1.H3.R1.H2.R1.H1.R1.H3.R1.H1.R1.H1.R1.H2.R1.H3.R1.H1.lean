import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24290 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119861129461846) (lf 155655) (lf 155655)) (node (lf 7315267627) (lf 8117333081340843999244) (lf 7315267627) (lf 7315267627)) (node (lf 1810525) (lf 9002893914660080746552) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 702640716170477700) (lf 122607894986788) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11363716799950966112292) (lf 6936777493816350752788) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 16443580645) (lf 3408153)) (node (node (lf 5838921751) (lf 1004423676336767044) (lf 5838921751) (lf 5838921751)) (node (lf 1459221260487139332) (lf 1062947375842476068) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1957999) (lf 3162467)) (node (node (lf 1269911) (lf 828737101985349640) (lf 1269911) (lf 1269911)) (node (lf 1089990970819895442) (lf 8707755008982864412714) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8121147479) (lf 95668786282536))) (node (node (node (lf 2483134469) (lf 1004413776705437704) (lf 2483134469) (lf 2483134469)) (node (lf 7315365901) (lf 9002812825677532119052) (lf 7315365901) (lf 7315365901)) (node (lf 139103322218709) (lf 7748524331441874059332) (lf 139103322218709) (lf 139103322218709)) (lf 1007735)) (node (node (lf 11745222791) (lf 129757338239012) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 9002893894868871446548) (lf 8120639543) (lf 8120639543)) (lf 1908841) (lf 3244337)) (node (node (lf 10537361555) (lf 1099000919389798492) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442438) (lf 891820483057057828) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974385) (lf 3539313)) (node (node (lf 10805813393) (lf 8560136001704948105224) (lf 10805813393) (lf 10805813393)) (node (lf 14295916741) (lf 1062950674377408560) (lf 14295916741) (lf 14295916741)) (lf 70926621122665) (lf 136350717116456))) (node (node (node (lf 10134560903) (lf 1004423672578670604) (lf 10134560903) (lf 10134560903)) (node (lf 3288670225) (lf 8707908114877520871436) (lf 3288670225) (lf 3288670225)) (node (lf 1827023) (lf 8707854110164899299410) (lf 1827023) (lf 1827023)) (lf 1958079)) (node (node (lf 1204243) (lf 105015306240048) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 103358119854116) (lf 103916399583387) (lf 103916399583387)) (lf 1117020816129425576) (lf 3162443)) (node (node (lf 86322065875085) (lf 6272559592575707807752) (lf 86322065875085) (lf 86322065875085)) (node (lf 12322920488879339913230) (lf 1098993765584617508) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7852679219) (lf 85771570872336)) (node (node (lf 57728185999399) (lf 6272559594774731063308) (lf 57728185999399) (lf 57728185999399)) (node (lf 12617996332616565440534) (lf 1044943972181000240) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 136905641238713) (lf 119858981978166))) (node (node (node (lf 2885787659) (lf 1004410478975811604) (lf 2885787659) (lf 2885787659)) (node (lf 4094058533) (lf 81367081992212) (lf 4094058533) (lf 4094058533)) (lf 1925351) (lf 3195139)) (node (node (lf 237589) (lf 1004406083345154104) (lf 237589) (lf 237589)) (node (lf 499741) (lf 103358119936036) (lf 499741) (lf 499741)) (lf 16846250187) (lf 3473751)) (node (node (lf 6936696433977169445004) (lf 891787497707962376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131956429406352) (lf 990885382684278826) (lf 131956429406352) (lf 131956429406352)) (lf 8389566549) (lf 116557896908816)) (node (node (lf 127555698237576) (lf 882782497342259212) (lf 127555698237576) (lf 127555698237576)) (node (lf 16644751572) (lf 9002839868166017318962) (lf 16644751572) (lf 16644751572)) (lf 16846250171) (lf 2064508)))) (node (node (node (node (lf 1138821) (lf 8265123246295321624660) (lf 1138821) (lf 1138821)) (node (lf 4093992973) (lf 801717702841729036) (lf 4093992973) (lf 4093992973)) (node (lf 51133398294557) (lf 9002902921859335503928) (lf 51133398294557) (lf 51133398294557)) (lf 141304224522429)) (node (node (lf 85771370446980) (lf 122608700391460) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107957911) (lf 8707664924895688933396) (lf 101717107957911) (lf 101717107957911)) (lf 16443547845) (lf 3522841)) (node (node (lf 14429642887) (lf 1099000917779185732) (lf 14429642887) (lf 14429642887)) (node (lf 15302434948) (lf 891813885987192868) (lf 15302434948) (lf 15302434948)) (lf 7584210991) (lf 3309923)) (node (node (lf 1237135) (lf 945830694041813000) (lf 1237135) (lf 1237135)) (node (lf 64327672045651) (lf 846774590507466800) (lf 64327672045651) (lf 64327672045651)) (lf 16712130791) (lf 1376296))) (node (node (node (lf 4630814725) (lf 860268902083624972) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 7305757406889440149516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1135030266232520916) (lf 8117513256112264724548) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105591)) (node (node (lf 1187857) (lf 122609103093798) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 8707773011286746021908) (lf 136901614297257) (lf 136901614297257)) (lf 8121032745) (lf 3391803)) (node (node (lf 12550627475) (lf 5460866824533992112136) (lf 12550627475) (lf 12550627475)) (node (lf 7046995977) (lf 1062957271447273508) (lf 7046995977) (lf 7046995977)) (lf 13577380161132323242032) (lf 3375481)) (node (node (lf 335909) (lf 8117450172732132589576) (lf 335909) (lf 335909)) (node (lf 134704470319253) (lf 909830483788398640) (lf 134704470319253) (lf 134704470319253)) (lf 13872528070710259417144) (lf 113261375242286))) (node (node (node (lf 891795199122014343) (lf 105013292859412) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1466419) (lf 81367081975828) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 8707908158857985982556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067577)) (node (node (lf 5570453523) (lf 127558314950704) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 134148203528228) (lf 138001260109979) (lf 138001260109979)) (lf 7315742795) (lf 3342667)) (node (node (lf 121506572230797) (lf 7305577260705321746440) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040714439) (lf 1062977062656868388) (lf 16040714439) (lf 16040714439)) (lf 16846332147) (lf 92368640737296)) (node (node (lf 57727649128485) (lf 7453151215494289850380) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134423) (lf 1098989367538040880) (lf 14430134423) (lf 14430134423)) (lf 17249018041) (lf 1523770))) (node (node (node (lf 11476770955) (lf 1004423673115541524) (lf 11476770955) (lf 11476770955)) (node (lf 7852154917) (lf 801722100888240148) (lf 7852154917) (lf 7852154917)) (lf 1876069) (lf 3285391)) (node (node (lf 117108525670547) (lf 1044957721445335096) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685099164) (lf 115454224236580) (lf 12685099164) (lf 12685099164)) (lf 1941613) (lf 3178845)) (node (node (lf 8117414155484147122316) (lf 1062924286098178056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12470512453668972429395) (lf 6936804527508742930474) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 139104664576213) (lf 138548129792016)) (node (node (lf 3959808043) (lf 990868890009763852) (lf 3959808043) (lf 3959808043)) (node (lf 51133398278219) (lf 9002893911361545863218) (lf 51133398278219) (lf 51133398278219)) (lf 70926889558109) (lf 136353669906516)))) (node (node (node (node (lf 1204363) (lf 1004384089891045384) (lf 1204363) (lf 1204363)) (node (lf 3288637453) (lf 891789696731316236) (lf 3288637453) (lf 3288637453)) (node (lf 12839492374438441861204) (lf 8707746011679214305340) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104127525053)) (node (node (lf 5301739535) (lf 115461539381284) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974287311026) (lf 8117396136133673811988) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 7986798631) (lf 3359007)) (node (node (lf 1261025489326342152) (lf 1099000917913403462) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 5839118407) (lf 882808885621522468) (lf 5839118407) (lf 5839118407)) (lf 16175194319) (lf 3244397)) (node (node (lf 1826959) (lf 7231952413996934955016) (lf 1826959) (lf 1826959)) (node (lf 64327135158293) (lf 1098976173398310960) (lf 64327135158293) (lf 64327135158293)) (lf 16577880247) (lf 123156577386536))) (node (node (node (lf 10000375941) (lf 76970042195980) (lf 10000375941) (lf 10000375941)) (node (lf 130854635823274) (lf 9002857861673805905932) (lf 130854635823274) (lf 130854635823274)) (node (lf 1826911) (lf 9003002007648207601732) (lf 1826911) (lf 1826911)) (lf 2056439)) (node (node (lf 79724190736521) (lf 860285396771553322) (lf 79724190736521) (lf 79724190736521)) (node (lf 136351858475176) (lf 8560280123490093989908) (lf 136351858475176) (lf 136351858475176)) (lf 136904835915945) (lf 3547567)) (node (node (lf 14698373275) (lf 6936606350433440595976) (lf 14698373275) (lf 14698373275)) (node (lf 1486237360290619402) (lf 1098987168514752548) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16175194345) (lf 3539321)) (node (node (lf 26940786663461) (lf 9002902895471056437256) (lf 26940786663461) (lf 26940786663461)) (node (lf 16443416773) (lf 1062952873400696880) (lf 16443416773) (lf 16443416773)) (lf 136905775554745) (lf 138550143057966))) (node (node (node (lf 335881) (lf 105013292957716) (lf 335881) (lf 335881)) (node (lf 133053390700723) (lf 882786895388770324) (lf 133053390700723) (lf 133053390700723)) (lf 2105569) (lf 8657969249)) (node (node (lf 14161191059) (lf 860290894866645042) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 882798990016725028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8255266859) (lf 3490127)) (node (node (lf 121506840682645) (lf 9002677715489687502856) (lf 121506840682645) (lf 121506840682645)) (node (lf 16175079631) (lf 103358119936038) (lf 16175079631) (lf 16175079631)) (lf 16577880243) (lf 8855220860888101011472)) (node (node (lf 31339370061833) (lf 8707529812508821061644) (lf 31339370061833) (lf 31339370061833)) (node (lf 9076798001593970114710) (lf 1098993765584617520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255135803) (lf 8043735281518988918842))) (node (node (node (lf 11476885643) (lf 1098983322371915796) (lf 11476885643) (lf 11476885643)) (node (lf 7852236857) (lf 891794094777827348) (lf 7852236857) (lf 7852236857)) (lf 7047258149) (lf 3350935)) (node (node (lf 116558702747794) (lf 882810542942093372) (lf 116558702747794) (lf 116558702747794)) (node (lf 16912982172) (lf 134148203610148) (lf 16912982172) (lf 16912982172)) (lf 139104396091627) (lf 3318163)) (node (node (lf 221207) (lf 1044909887320277000) (lf 221207) (lf 221207)) (node (lf 133605092925651) (lf 7305757423382114566186) (lf 133605092925651) (lf 133605092925651)) (lf 139104664461525) (lf 1277980)) (node (node (lf 102266259726474) (lf 76969035481100) (lf 102266259726474) (lf 102266259726474)) (node (lf 138003542139083) (lf 9003056040948131495986) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658288700) (lf 136354072559706)))) (node (node (node (node (lf 1409359877) (lf 1004400582565707784) (lf 1409359877) (lf 1409359877)) (node (lf 7315267597) (lf 1044912086343614476) (lf 7315267597) (lf 7315267597)) (node (lf 139103322218715) (lf 9002956967253887303740) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513899808129212)) (node (node (lf 11745239183) (lf 127558314950692) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 7305793440084505690132) (lf 1515577) (lf 1515577)) (lf 15638257863) (lf 3309863)) (node (node (lf 1261038684136964104) (lf 1044957723190165586) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 126458200178887) (lf 990895278289027108) (lf 126458200178887) (lf 126458200178887)) (lf 16040911055) (lf 3441009)) (node (node (lf 6509830173) (lf 8707691939896383438856) (lf 6509830173) (lf 6509830173)) (node (lf 64327135043605) (lf 909828284765110320) (lf 64327135043605) (lf 64327135043605)) (lf 9150697582724241866934) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 1004403881369075724) (lf 2617319431) (lf 2617319431)) (node (lf 3288719401) (lf 8560181039900245147660) (lf 3288719401) (lf 3288719401)) (node (lf 778319) (lf 8707908146763358076998) (lf 778319) (lf 778319)) (lf 2023663)) (node (node (lf 9731940489) (lf 1004423674591936554) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 9003074038853966594068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136905372803241) (lf 3260741)) (node (node (lf 51129237020685) (lf 8559919828922833928200) (lf 51129237020685) (lf 51129237020685)) (node (lf 119860593516682) (lf 1098989367538040868) (lf 119860593516682) (lf 119860593516682)) (lf 17248952553) (lf 3416479)) (node (node (lf 31339370061863) (lf 8707908112678497615880) (lf 31339370061863) (lf 31339370061863)) (node (lf 134704470204565) (lf 990899676335603760) (lf 134704470204565) (lf 134704470204565)) (lf 141303956283625) (lf 1490998))) (node (node (node (lf 92368171745412) (lf 1004403881905946644) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094107699) (lf 990873288056274964) (lf 4094107699) (lf 4094107699)) (lf 1594336947366314084) (lf 17249018097)) (node (node (lf 14161240211) (lf 1044957721042681906) (lf 14161240211) (lf 14161240211)) (node (lf 499771) (lf 1044928579017981988) (lf 499771) (lf 499771)) (lf 15906726091) (lf 3342675)) (node (node (lf 103914386137229) (lf 801715503818375176) (lf 103914386137229) (lf 103914386137229)) (node (lf 16107962574) (lf 828755793683021866) (lf 16107962574) (lf 16107962574)) (lf 9224480056519836713138) (lf 117657408552976)) (node (node (lf 128105521160329) (lf 76969035464716) (lf 128105521160329) (lf 128105521160329)) (node (lf 16711950549) (lf 1062977062656868400) (lf 16711950549) (lf 16711950549)) (lf 16980598971) (lf 1785946))) (node (node (node (lf 1155085) (lf 12818186276) (lf 1155085) (lf 1155085)) (node (lf 4093943829) (lf 1044916484390125588) (lf 4093943829) (lf 4093943829)) (lf 7852564549) (lf 3440913)) (node (node (lf 1237015) (lf 1099000917242314812) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 891810587452260388) (lf 1564859) (lf 1564859)) (lf 131957302051044) (lf 3473761)) (node (node (lf 1319063) (lf 7305676339897124077576) (lf 1319063) (lf 1319063)) (node (lf 133605092909203) (lf 7305793452179133595690) (lf 133605092909203) (lf 133605092909203)) (lf 1117027414004498644) (lf 123155772080156)) (node (node (lf 1053944579064422538) (lf 6789167508031340363788) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8191345281055680184474) (lf 7305793459875714990136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067180253) (lf 119860995244116))))) (node (node (node (node (node (lf 155659) (lf 123159932829786) (lf 155659) (lf 155659)) (node (lf 4093992997) (lf 8560054939110678544396) (lf 4093992997) (lf 4093992997)) (node (lf 53332555817045) (lf 8117459206319666413624) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719037)) (node (node (lf 702640716170477700) (lf 105015977410596) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 7231925398996240449556) (lf 1499191) (lf 1499191)) (lf 15638241477) (lf 3424537)) (node (node (lf 12282159251) (lf 1044957722250641476) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 1098976173398310948) (lf 125908377182341) (lf 125908377182341)) (lf 7584211051) (lf 3195235)) (node (node (lf 1269903) (lf 846751500763267080) (lf 1269903) (lf 1269903)) (node (lf 1089990970954113170) (lf 8707908131370195288106) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8121147447) (lf 8855220874082240544808))) (node (node (node (lf 4630618117) (lf 1004418174752014344) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 6936804511016068513804) (lf 1433647) (lf 1433647)) (node (lf 123709890928797) (lf 8117459212916736180292) (lf 123709890928797) (lf 123709890928797)) (lf 974959)) (node (node (lf 13892706439) (lf 134153237332004) (lf 13892706439) (lf 13892706439)) (node (lf 466985) (lf 8560181044298291658772) (lf 466985) (lf 466985)) (lf 8121032807) (lf 3424565)) (node (node (lf 10537361547) (lf 1062977070374420584) (lf 10537361547) (lf 10537361547)) (node (lf 7047012421) (lf 945863679390810148) (lf 7047012421) (lf 7047012421)) (lf 62129722695729) (lf 3277173)) (node (node (lf 15100813469) (lf 8707709954294892953608) (lf 15100813469) (lf 15100813469)) (node (lf 16443416787) (lf 1098979471933243440) (lf 16443416787) (lf 16443416787)) (lf 66528306077753) (lf 138549740404776))) (node (node (node (lf 13355786375) (lf 1044957718492545036) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 9003056020057410568204) (lf 7583703081) (lf 7583703081)) (node (lf 1843297) (lf 9003002015344788996178) (lf 1843297) (lf 1843297)) (lf 1827007)) (node (node (lf 5570207763) (lf 105015708942384) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 120952453382180) (lf 138001394393259) (lf 138001394393259)) (lf 1117024664621465768) (lf 3244363)) (node (node (lf 103914386186389) (lf 6567707497755597504520) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893198023) (lf 1044956066809085988) (lf 13893198023) (lf 13893198023)) (lf 7986896947) (lf 85771570872336)) (node (node (lf 57727112241161) (lf 666609713886167052) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248573974) (lf 1062958370958917680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114361) (lf 131953610063926))) (node (node (node (lf 5033271307) (lf 1004411578487455764) (lf 5033271307) (lf 5033271307)) (node (lf 4094058517) (lf 765693303735009300) (lf 4094058517) (lf 4094058517)) (lf 1990887) (lf 3219847)) (node (node (lf 5704491029) (lf 1004410481391730744) (lf 5704491029) (lf 5704491029)) (node (lf 1024061) (lf 107756703318052) (lf 1024061) (lf 1024061)) (lf 16846250155) (lf 3490135)) (node (node (lf 8117288054694580748428) (lf 909801896485879816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16107962512) (lf 1044928579018031146) (lf 16107962512) (lf 16107962512)) (lf 112434676557187077582389332) (lf 119856431841296)) (node (node (lf 127555698237576) (lf 891789696731217932) (lf 127555698237576) (lf 127555698237576)) (node (lf 16644833494) (lf 7231970451485188653106) (lf 16644833494) (lf 16644833494)) (lf 16846119099) (lf 117661569302606)))) (node (node (node (node (lf 1204357) (lf 122605479125012) (lf 1204357) (lf 1204357)) (node (lf 7315365931) (lf 828739301008605196) (lf 7315365931) (lf 7315365931)) (node (lf 68725987057749) (lf 9003002001051137835064) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 85771571798148) (lf 122608834625572) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802102669491) (lf 9002812830075578630164) (lf 135802102669491) (lf 135802102669491)) (lf 1099008067021611204) (lf 3375389)) (node (node (lf 14429905047) (lf 1004413780866187334) (lf 14429905047) (lf 14429905047)) (node (lf 125358554259588) (lf 1044936275599491108) (lf 125358554259588) (lf 125358554259588)) (lf 7449731119) (lf 3342691)) (node (node (lf 1564823) (lf 1044909887320358920) (lf 1564823) (lf 1564823)) (node (lf 51132995624981) (lf 882803388063301680) (lf 51132995624981) (lf 51132995624981)) (lf 16712130775) (lf 113260972589096))) (node (node (node (lf 9463472261) (lf 105012755988492) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943849737030778894) (lf 8117414146134136815628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008927827197329564) (lf 8560235113882099269700) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2105583)) (node (node (lf 26939175837705) (lf 122610311200806) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416630952) (lf 8117513229723985657876) (lf 12416630952) (lf 12416630952)) (lf 108807751488355205487820840) (lf 3440955)) (node (node (lf 14698111123) (lf 630578717038575624) (lf 14698111123) (lf 14698111123)) (node (lf 180326886850568) (lf 1098986069003108388) (lf 180326886850568) (lf 180326886850568)) (lf 13577380161132323209264) (lf 3424633)) (node (node (lf 10847144907794660253702) (lf 8707745983091911983112) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14832804037) (lf 945859281344233520) (lf 14832804037) (lf 14832804037)) (lf 13872528070710125199416) (lf 123156980039726))) (node (node (node (lf 1122313) (lf 122605478903828) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 801722100888141844) (lf 3959873587) (lf 3959873587)) (node (lf 1585337444088922144) (lf 9003056064037875679324) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658067553)) (node (node (lf 10134659219) (lf 129755190755376) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 93461709930532) (lf 138001260044443) (lf 138001260044443)) (lf 7315742763) (lf 3359055)) (node (node (lf 121508719730843) (lf 8117233999950018412552) (lf 121508719730843) (lf 121508719730843)) (node (lf 13893165199) (lf 1099005860212703268) (lf 13893165199) (lf 13893165199)) (lf 16443662547) (lf 8855193839290336739344)) (node (node (lf 31338833158153) (lf 7748299120674179547148) (lf 31338833158153) (lf 31338833158153)) (node (lf 16577650887) (lf 990907372917112880) (lf 16577650887) (lf 16577650887)) (lf 16712016057) (lf 116560715481146))) (node (node (node (lf 13624254603) (lf 1044957719029415956) (lf 13624254603) (lf 13624254603)) (node (lf 7852154901) (lf 828743699055116308) (lf 7852154901) (lf 7852154901)) (lf 7315726437) (lf 3293443)) (node (node (lf 117108525670533) (lf 1062972119954849848) (lf 117108525670533) (lf 117108525670533)) (node (lf 16912982202) (lf 120952453464100) (lf 16912982202) (lf 16912982202)) (lf 8389501035) (lf 3244381)) (node (node (lf 8117414157133615890572) (lf 1098953083654012936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12470512451469814947858) (lf 7231952432688632627242) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 139104933028069) (lf 92369446043676)) (node (node (lf 102816082649227) (lf 1044912086343516172) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626206978123) (lf 9002902918560800620594) (lf 67626206978123) (lf 67626206978123)) (lf 68727329366109) (lf 131955757547606)))) (node (node (node (node (lf 80273610948740) (lf 105012487553032) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315267621) (lf 909804095509233676) (lf 7315267621) (lf 7315267621)) (node (lf 12839366271999406669852) (lf 9002893916859104002108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345131228)) (node (node (lf 5301985295) (lf 122609640030244) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 9002839851673342902292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6912794663) (lf 3162407)) (node (node (lf 1261038684136980500) (lf 1004418179181199434) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 5302181895) (lf 891816085010481188) (lf 5302181895) (lf 5302181895)) (lf 16175194287) (lf 3260781)) (node (node (lf 8191210140627507527822) (lf 7305739390291907379208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327672045637) (lf 846777889042399280) (lf 64327672045637) (lf 64327672045637)) (lf 16577781975) (lf 131952670539816))) (node (node (node (lf 13221601413) (lf 105012756086796) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 7305793435686459179020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794719) (lf 8707908145663846449220) (lf 794719) (lf 794719)) (lf 2056431)) (node (node (lf 9731956877) (lf 1004403883382341674) (lf 9731956877) (lf 9731956877)) (node (lf 136351858475176) (lf 9003001981259928535060) (lf 136351858475176) (lf 136351858475176)) (lf 136905372803301) (lf 3178821)) (node (node (lf 8043618171440365453450) (lf 7231754255613330292744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246156383641610) (lf 945866977925742628) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 141303419347177) (lf 3187075)) (node (node (lf 31338833174565) (lf 8117513223126915891208) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295802005) (lf 1098981670956531760) (lf 14295802005) (lf 14295802005)) (lf 16712130793) (lf 116559910174766))) (node (node (node (lf 92918464454791) (lf 122605479002132) (lf 92918464454791) (lf 92918464454791)) (node (lf 133053122240658) (lf 891794094777729044) (lf 133053122240658) (lf 133053122240658)) (lf 1843361) (lf 17249050873)) (node (node (lf 12013723795) (lf 1004406082942500914) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 891806189405683748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181262891) (lf 3162451)) (node (node (lf 103914654638221) (lf 74769341120520) (lf 103914654638221) (lf 103914654638221)) (node (lf 15101190289) (lf 127550328537126) (lf 15101190289) (lf 15101190289)) (lf 16846315731) (lf 1179664)) (node (node (lf 57728186064937) (lf 9002677717688710758412) (lf 57728186064937) (lf 57728186064937)) (node (lf 15101255893) (lf 1044956066809086000) (lf 15101255893) (lf 15101255893)) (lf 16980599027) (lf 1687630))) (node (node (node (lf 13624369291) (lf 1099000914557960212) (lf 13624369291) (lf 13624369291)) (node (lf 3825508373) (lf 909808493555744788) (lf 3825508373) (lf 3825508373)) (lf 7852630117) (lf 3178765)) (node (node (lf 116558232961156) (lf 1004423675799896124) (lf 116558232961156) (lf 116558232961156)) (node (lf 516155) (lf 828760191729549348) (lf 516155) (lf 516155)) (lf 139104396091621) (lf 3375457)) (node (node (lf 188431) (lf 765686706665242632) (lf 188431) (lf 188431)) (node (lf 118211795902611) (lf 8117414162626811232298) (lf 118211795902611) (lf 118211795902611)) (lf 9298276040563618513108) (lf 113260167282716)) (node (node (lf 128655344124075) (lf 1044912086343532556) (lf 128655344124075) (lf 128655344124075)) (node (lf 138003407855819) (lf 9003074055346641010738) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245805) (lf 136355548954736)))) (node (node (node (node (lf 2483101701) (lf 860288693024784392) (lf 2483101701) (lf 2483101701)) (node (lf 4093943821) (lf 1062926485121531916) (lf 4093943821) (lf 4093943821)) (node (lf 123709890977949) (lf 9003002003250161090620) (lf 123709890977949) (lf 123709890977949)) (lf 9335178535360133824700)) (node (node (lf 13892722831) (lf 129749620351012) (lf 13892722831) (lf 13892722831)) (node (lf 466999) (lf 7748515297854340235284) (lf 466999) (lf 466999)) (lf 16040911047) (lf 3326247)) (node (node (lf 1269787) (lf 1099000918718709842) (lf 1269787) (lf 1269787)) (node (lf 117661570228358) (lf 1044938474622779428) (lf 117661570228358) (lf 117661570228358)) (lf 16040911023) (lf 3457393)) (node (node (lf 270353) (lf 9002839845076273135624) (lf 270353) (lf 270353)) (node (lf 12544308438262509879316) (lf 945857082320945200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2039929) (lf 119858042454056))) (node (node (node (lf 2617434119) (lf 860290892316508172) (lf 2617434119) (lf 2617434119)) (node (lf 3288719377) (lf 8707754992490189996044) (lf 3288719377) (lf 3288719377)) (node (lf 1843423) (lf 9003056051943247773766) (lf 1843423) (lf 1843423)) (lf 2023647)) (node (node (lf 10805715085) (lf 1044957720505810986) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648939) (lf 93461307244580) (lf 103916399648939) (lf 103916399648939)) (lf 1117024664621465828) (lf 3342661)) (node (node (lf 51131384569877) (lf 8707493781512778776584) (lf 51131384569877) (lf 51131384569877)) (node (lf 128656686538890) (lf 990907372917112868) (lf 128656686538890) (lf 128656686538890)) (lf 1153054011731837160) (lf 3359103)) (node (node (lf 26940786663433) (lf 9003056017858387312648) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002017000365523092) (lf 1044942872669356080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018101) (lf 113261912113206))) (node (node (node (lf 92368641532038) (lf 860290892853379092) (lf 92368641532038) (lf 92368641532038)) (node (lf 3825623077) (lf 1044916484390027284) (lf 3825623077) (lf 3825623077)) (lf 1892581) (lf 17249018081)) (node (node (lf 14161436819) (lf 1062954527366152242) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 1062942977795899428) (lf 4094124061) (lf 4094124061)) (lf 15906726059) (lf 3424597)) (node (node (lf 121506572181645) (lf 828737101985251336) (lf 121506572181645) (lf 121506572181645)) (node (lf 15034073232) (lf 846770192460939306) (lf 15034073232) (lf 15034073232)) (lf 2007157) (lf 131951059927056)) (node (node (lf 12349415560) (lf 801717702841630732) (lf 12349415560) (lf 12349415560)) (node (lf 136354475983060) (lf 1099005860212703280) (lf 136354475983060) (lf 136354475983060)) (lf 16846315739) (lf 1835104))) (node (node (node (lf 9887580933094851559428) (lf 105015306240036) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236837) (lf 1062930883168043028) (lf 7852236837) (lf 7852236837)) (lf 7852564517) (lf 3457297)) (node (node (lf 450583) (lf 1004411581708681284) (lf 450583) (lf 450583)) (node (lf 1564855) (lf 909824986230177828) (lf 1564855) (lf 1564855)) (lf 138554573168874) (lf 3490145)) (node (node (lf 1319055) (lf 8560054936911655288840) (lf 1319055) (lf 1319055)) (node (lf 1089990970954121427) (lf 8560172049193664806954) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1135041812513980628) (lf 138548935098396)) (node (node (lf 3288686629) (lf 6936741460621285212172) (lf 3288686629) (lf 3288686629)) (node (lf 9224371956933029675162) (lf 8117450199120411656248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221) (lf 131955623329876))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136355548954736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2885984269) (lf 8707628891700623392780) (lf 2885984269) (lf 2885984269)) (node (lf 68725987057755) (lf 8560181064089500958776) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653533)) (node (node (lf 79174300680324) (lf 122608163455012) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633258023) (lf 7305712375291212873748) (lf 65424633258023) (lf 65424633258023)) (lf 16443613413) (lf 3473689)) (node (node (lf 14429642899) (lf 1062957277017636932) (lf 14429642899) (lf 14429642899)) (node (lf 15302557893) (lf 846777889042399268) (lf 15302557893) (lf 15302557893)) (lf 7584211047) (lf 3228003)) (node (node (lf 1564827) (lf 882780298319101960) (lf 1564827) (lf 1564827)) (node (lf 1744981) (lf 9003074050948594499626) (lf 1744981) (lf 1744981)) (lf 7986667575) (lf 100066832859176))) (node (node (node (lf 2483200005) (lf 1044957718224109576) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 8707691942095406694412) (lf 26941189316623) (lf 26941189316623)) (node (lf 139103322218653) (lf 8707755023276515573828) (lf 139103322218653) (lf 139103322218653)) (lf 115457138689183988937637950)) (node (node (lf 13892968591) (lf 134155384815652) (lf 13892968591) (lf 13892968591)) (node (lf 991289) (lf 9002902902068126203924) (lf 991289) (lf 991289)) (lf 8121098345) (lf 3424567)) (node (node (lf 12550643867) (lf 1099005865245966440) (lf 12550643867) (lf 12550643867)) (node (lf 4765294601) (lf 990899676335603748) (lf 4765294601) (lf 4765294601)) (lf 70926084153393) (lf 3309941)) (node (node (lf 15100813457) (lf 9002857859474782650376) (lf 15100813457) (lf 15100813457)) (node (lf 14295916693) (lf 882808885621522480) (lf 14295916693) (lf 14295916693)) (lf 13872528070710259515448) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 1098983321835044876) (lf 13355835527) (lf 13355835527)) (node (lf 7583703057) (lf 9003074034455920082956) (lf 7583703057) (lf 7583703057)) (node (lf 1585320401457348640) (lf 8707908153360427843666) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 9445859000902036996286)) (node (node (lf 5570224147) (lf 107764957872176) (lf 5570224147) (lf 5570224147)) (node (lf 138001394393243) (lf 127550328455204) (lf 138001394393243) (lf 138001394393243)) (lf 1117024664621449384) (lf 3260747)) (node (node (lf 121506572230805) (lf 6936642379230459625480) (lf 121506572230805) (lf 121506572230805)) (node (lf 16040714443) (lf 1062970465587003428) (lf 16040714443) (lf 16040714443)) (lf 7718199347) (lf 6420223621556246741008)) (node (node (lf 31339370061861) (lf 6567707499954620760076) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430134471) (lf 1098987168514752560) (lf 14430134471) (lf 14430134471)) (lf 17249018089) (lf 136351656640566))) (node (node (node (lf 9597722763) (lf 1004413777510744084) (lf 9597722763) (lf 9597722763)) (node (lf 7852236851) (lf 6789167512429386874900) (lf 7852236851) (lf 7852236851)) (lf 1990891) (lf 3227907)) (node (node (lf 696341) (lf 1004411580903374904) (lf 696341) (lf 696341)) (node (lf 8389107741) (lf 108856349163556) (lf 8389107741) (lf 8389107741)) (lf 15772246187) (lf 3539287)) (node (node (lf 8117414157133615939732) (lf 990866690986508296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728595) (lf 1062942977795948586) (lf 1728595) (lf 1728595)) (lf 139104933028083) (lf 123154966773776)) (node (node (lf 127555698237576) (lf 909804095509135372) (lf 127555698237576) (lf 127555698237576)) (node (lf 16644833492) (lf 8117414167024857743410) (lf 16644833492) (lf 16644833492)) (lf 9298289549712696230074) (lf 136353267253326)))) (node (node (node (node (lf 1138823) (lf 14965792804) (lf 1138823) (lf 1138823)) (node (lf 7315218445) (lf 846753699786522636) (lf 7315218445) (lf 7315218445)) (node (lf 53332555767837) (lf 7305793462074738245692) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527037)) (node (node (lf 1171471) (lf 111063492804644) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 6936804515414115024916) (lf 135802102669463) (lf 135802102669463)) (lf 7047274567) (lf 3391773)) (node (node (lf 963870385950048390) (lf 1004418178912763974) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554259588) (lf 1062950674377408548) (lf 125358554259588) (lf 125358554259588)) (lf 16175194347) (lf 3211625)) (node (node (lf 1826967) (lf 1062924286098276360) (lf 1826967) (lf 1826967)) (node (lf 64327135158341) (lf 1044932977064558640) (lf 64327135158341) (lf 64327135158341)) (lf 16712130743) (lf 116559507521576))) (node (node (node (lf 10000343173) (lf 122604942032908) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 8560136003903971360780) (lf 131403384971407) (lf 131403384971407)) (node (lf 9298167940976811344028) (lf 9002956971651933814852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105567)) (node (node (lf 10035172900632860393480) (lf 134155384815654) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136351858475176) (lf 8560235087493820203028) (lf 136351858475176) (lf 136351858475176)) (lf 136905372803303) (lf 3522875)) (node (node (lf 12550627467) (lf 6272523563778688778248) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 1044943972181000228) (lf 58829979639883) (lf 58829979639883)) (lf 132507192107241) (lf 3449251)) (node (node (lf 10847144912192706764806) (lf 9002893888271801679880) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16443482325) (lf 990895278289027120) (lf 16443482325) (lf 16443482325)) (lf 136905775554793) (lf 131953073193006))) (node (node (node (lf 1140924423) (lf 122605478920212) (lf 1140924423) (lf 1140924423)) (node (lf 102816619585683) (lf 828743699055018004) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843421) (lf 9003074085033454960744) (lf 1843421) (lf 1843421)) (lf 8658034801)) (node (node (lf 10403094675) (lf 134153237332016) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 828755793682972708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7449960523) (lf 3440975)) (node (node (lf 88521223348365) (lf 8559955857719852957704) (lf 88521223348365) (lf 88521223348365)) (node (lf 16040714383) (lf 1099008059235991588) (lf 16040714383) (lf 16040714383)) (lf 16443662515) (lf 95667175669776)) (node (node (lf 57728185999397) (lf 8117234002149041668108) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036119) (lf 1044950569250865200) (lf 14430036119) (lf 14430036119)) (lf 9445854497302812360888) (lf 136351925076026))) (node (node (node (lf 11476787339) (lf 1062954525352886292) (lf 11476787339) (lf 11476787339)) (node (lf 4094107685) (lf 846758097833033748) (lf 4094107685) (lf 4094107685)) (lf 7852597349) (lf 3318163)) (node (node (lf 85771907383428) (lf 1098983324787834936) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551150198940) (lf 127550328537124) (lf 138551150198940) (lf 138551150198940)) (lf 8389533805) (lf 3277149)) (node (node (lf 270359) (lf 74770012225544) (lf 270359) (lf 270359)) (node (lf 12470512453668838203410) (lf 8707691958588081111082) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104933028053) (lf 95667980976156)) (node (node (lf 129205167055019) (lf 1062926485121433612) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357961242) (lf 9002956961756329164850) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329235005) (lf 136353804124246)))) (node (node (node (node (lf 1089541) (lf 122604673597448) (lf 1089541) (lf 1089541)) (node (lf 4094042125) (lf 945832893065068556) (lf 4094042125) (lf 4094042125)) (node (lf 12839492372788973043740) (lf 8560181066288524214332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345131196)) (node (node (lf 9731956875) (lf 120959097602084) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974287310998) (lf 8707709960891962720276) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 16040927463) (lf 3211559)) (node (node (lf 1261038683465875464) (lf 1044957722653294666) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12027736550504854511622) (lf 909830483788398628) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040943823) (lf 3285391)) (node (node (lf 270365) (lf 8117396129536604045320) (lf 270365) (lf 270365)) (node (lf 51132995510293) (lf 882806686598234160) (lf 51132995510293) (lf 51132995510293)) (lf 16577781943) (lf 136350717116456))) (node (node (node (lf 13221666949) (lf 76972189679628) (lf 13221666949) (lf 13221666949)) (node (lf 130854635823246) (lf 8560172032700990390284) (lf 130854635823246) (lf 130854635823246)) (node (lf 778331) (lf 9003056050843736145988) (lf 778331) (lf 778331)) (lf 2056415)) (node (node (lf 9731956873) (lf 882810541734133802) (lf 9731956873) (lf 9731956873)) (node (lf 16644513960) (lf 8707908119275567382548) (lf 16644513960) (lf 16644513960)) (lf 132506789388457) (lf 3195205)) (node (node (lf 1286173) (lf 7305541231908302716936) (lf 1286173) (lf 1286173)) (node (lf 1486246157188947978) (lf 990902974870536228) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16175177961) (lf 3219847)) (node (node (lf 22542605918217) (lf 9002956938666584981512) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443416725) (lf 891820483057057840) (lf 16443416725) (lf 16443416725)) (lf 136905775456441) (lf 8265069182209072152622))) (node (node (node (lf 92918464454789) (lf 860285395295158292) (lf 92918464454789) (lf 92918464454789)) (node (lf 133053390676114) (lf 909808493555646484) (lf 133053390676114) (lf 133053390676114)) (lf 876647) (lf 17249050865)) (node (node (lf 14161207443) (lf 882810542271004722) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 945849385739436068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040960235) (lf 3227987)) (node (node (lf 121506840682637) (lf 765686706262540296) (lf 121506840682637) (lf 121506840682637)) (node (lf 16174932113) (lf 1044936275599491110) (lf 16174932113) (lf 16174932113)) (lf 16846315699) (lf 113259361976336)) (node (node (lf 57727649128457) (lf 76968364376076) (lf 57727649128457) (lf 57727649128457)) (node (lf 16711868629) (lf 1062970465587003440) (lf 16711868629) (lf 16711868629)) (lf 16980599019) (lf 1736788))) (node (node (node (lf 13624500363) (lf 105014769303588) (lf 13624500363) (lf 13624500363)) (node (lf 7852204069) (lf 945837291111579668) (lf 7852204069) (lf 7852204069)) (lf 7315693637) (lf 3326221)) (node (node (lf 954848892909928580) (lf 1044957721713770556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516151) (lf 846774590507466788) (lf 516151) (lf 516151)) (lf 1135039063399416036) (lf 3408225)) (node (node (lf 86441664369572614215221262) (lf 6936741458422261956616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133604958691475) (lf 8560136020396645777450) (lf 133604958691475) (lf 133604958691475)) (lf 1135043461982863588) (lf 116558702215196)) (node (node (lf 128654538793098) (lf 1062926485121449996) (lf 128654538793098) (lf 128654538793098)) (node (lf 138003407855771) (lf 8707709980683172020280) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245789) (lf 138554572243056)))) (node (node (node (node (lf 4630585349) (lf 1004406080123928584) (lf 4630585349) (lf 4630585349)) (node (lf 7315365925) (lf 1098955282677366796) (lf 7315365925) (lf 7315365925)) (node (lf 139103053766869) (lf 8707908141265799938108) (lf 139103053766869) (lf 139103053766869)) (lf 9445872510601273245884)) (node (node (lf 11745222795) (lf 129755190755364) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 8117450179329202356244) (lf 8120639543) (lf 8120639543)) (lf 16577781959) (lf 3359023)) (node (node (lf 6107144219) (lf 1044957723861254236) (lf 6107144219) (lf 6107144219)) (node (lf 126457663250566) (lf 1062952873400696868) (lf 126457663250566) (lf 126457663250566)) (lf 16040714415) (lf 3482023)) (node (node (lf 794657) (lf 7231970428395444469768) (lf 794657) (lf 794657)) (node (lf 12544308438262509764628) (lf 990893079265738800) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 66528440393833) (lf 123156577386536))) (node (node (node (lf 4765048839) (lf 1004406080392364044) (lf 4765048839) (lf 4765048839)) (node (lf 7583703087) (lf 9002956940865608237068) (lf 7583703087) (lf 7583703087)) (node (lf 1827035) (lf 9002956974950468698186) (lf 1827035) (lf 1827035)) (lf 2023615)) (node (node (lf 10805715081) (lf 1098983323848310826) (lf 10805715081) (lf 10805715081)) (node (lf 103916399648923) (lf 3221536804) (lf 103916399648923) (lf 103916399648923)) (lf 9150666052579048063144) (lf 3293511)) (node (node (lf 51131384569869) (lf 9002641686692668473352) (lf 51131384569869) (lf 51131384569869)) (node (lf 128657491845258) (lf 1044950569250865188) (lf 128657491845258) (lf 128657491845258)) (lf 8255348851) (lf 3383707)) (node (node (lf 57727649128487) (lf 9003074032256896827400) (lf 57727649128487) (lf 57727649128487)) (node (lf 1761367) (lf 1062957271447273520) (lf 1761367) (lf 1761367)) (lf 141303956283577) (lf 116560447045686))) (node (node (node (lf 92368641532036) (lf 1004406080929234964) (lf 92368641532036) (lf 92368641532036)) (node (lf 3825623061) (lf 1062930883167944724) (lf 3825623061) (lf 3825623061)) (lf 1925349) (lf 17248952545)) (node (node (lf 7748434236364146507923) (lf 1098983324385181746) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107771) (lf 97859890708516) (lf 8389107771) (lf 8389107771)) (lf 16040943819) (lf 3359063)) (node (node (lf 121508719730837) (lf 846751500763168776) (lf 121508719730837) (lf 121508719730837)) (node (lf 16107815056) (lf 882798990016774186) (lf 16107815056) (lf 16107815056)) (lf 68727597867093) (lf 136349106503696)) (node (node (lf 15570763945) (lf 828739301008506892) (lf 15570763945) (lf 15570763945)) (node (lf 15034138836) (lf 1099008059235991600) (lf 15034138836) (lf 15034138836)) (lf 16846315707) (lf 1966192))) (node (node (node (lf 86321394720907) (lf 122607492284452) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852236821) (lf 1098959680723877908) (lf 7852236821) (lf 7852236821)) (lf 6778560549) (lf 3522833)) (node (node (lf 712727) (lf 1004413780731969604) (lf 712727) (lf 712727)) (node (lf 1564847) (lf 990889780730806308) (lf 1564847) (lf 1564847)) (lf 138554371817700) (lf 3514795)) (node (node (lf 1564833) (lf 8707628889501600137224) (lf 1564833) (lf 1564833)) (node (lf 981902380739747986) (lf 8707746001783609655338) (lf 981902380739747986) (lf 981902380739747986)) (lf 1135043461982748884) (lf 116558702215196)) (node (node (lf 4094042155) (lf 7231889365801174908940) (lf 4094042155) (lf 4094042155)) (node (lf 9224371956933029609626) (lf 8560172056890246201400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067049149) (lf 136353669906516))))) (node (node (node (node (node (lf 1106053) (lf 8265105228598277226574) (lf 1106053) (lf 1106053)) (node (lf 7315218469) (lf 9002776796880513089548) (lf 7315218469) (lf 7315218469)) (node (lf 53332555816989) (lf 8707755016679445807160) (lf 53332555816989) (lf 53332555816989)) (lf 141304224653501)) (node (node (lf 85771571798154) (lf 107764957872164) (lf 85771571798154) (lf 85771571798154)) (node (lf 93696104730989123407855638) (lf 8560090972305744085012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676933) (lf 3490073)) (node (node (lf 12282159239) (lf 1098986074036666436) (lf 12282159239) (lf 12282159239)) (node (lf 14228693124) (lf 882806686598234148) (lf 14228693124) (lf 14228693124)) (lf 7584211023) (lf 3260771)) (node (node (lf 1826971) (lf 891787497708060680) (lf 1826971) (lf 1826971)) (node (lf 51132995625029) (lf 828760191729549360) (lf 51132995625029) (lf 51132995625029)) (lf 16712130803) (lf 102265856147496))) (node (node (node (lf 4630683653) (lf 1099000913752653832) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 7231970430594467725324) (lf 61026184060967) (lf 61026184060967)) (node (lf 139103053717661) (lf 9002902928456405270596) (lf 139103053717661) (lf 139103053717661)) (lf 2105595)) (node (node (lf 7600842263877932630150) (lf 122608700391462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 7748542319452104507412) (lf 8120639529) (lf 8120639529)) (lf 7584161833) (lf 3359035)) (node (node (lf 14698127515) (lf 1099005867393450088) (lf 14698127515) (lf 14698127515)) (node (lf 7047012361) (lf 1044942872669356068) (lf 7047012361) (lf 7047012361)) (lf 13577380161132323242088) (lf 3252619)) (node (node (lf 123156108116112) (lf 7748515291257270468616) (lf 123156108116112) (lf 123156108116112)) (node (lf 121510330785941) (lf 891816085010481200) (lf 121510330785941) (lf 121510330785941)) (lf 13872496543863466164280) (lf 1425454))) (node (node (node (lf 13355901063) (lf 1099000914021089292) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795094032) (lf 765693303332306964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12987084341976450695200) (lf 9003056058540317540434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105473)) (node (node (lf 5570256915) (lf 122610311200816) (lf 5570256915) (lf 5570256915)) (node (lf 102816351084699) (lf 129749620146212) (lf 102816351084699) (lf 102816351084699)) (lf 1925227) (lf 3293515)) (node (node (lf 103914386186381) (lf 7231790284410349322248) (lf 103914386186381) (lf 103914386186381)) (node (lf 13893197967) (lf 1098999263142838308) (lf 13893197967) (lf 13893197967)) (lf 16577896691) (lf 92368640737296)) (node (node (lf 26940786647049) (lf 6936642381429482881036) (lf 26940786647049) (lf 26940786647049)) (node (lf 16577650899) (lf 1044946171204288560) (lf 16577650899) (lf 16577650899)) (lf 141303956185273) (lf 8043708257722201391158))) (node (node (node (lf 10403029131) (lf 1004418175557320724) (lf 10403029131) (lf 10403029131)) (node (lf 3422855189) (lf 8707628896098669903892) (lf 3422855189) (lf 3422855189)) (lf 133056612319460) (lf 3260675)) (node (node (lf 5704491029) (lf 1044940129259290680) (lf 5704491029) (lf 5704491029)) (node (lf 139100906021021) (lf 111055640854564) (lf 139100906021021) (lf 139100906021021)) (lf 9224444023324234301610) (lf 3359067)) (node (node (lf 8117414157133615939724) (lf 1044909887320260616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033618231379) (lf 1098971775351783466) (lf 50033618231379) (lf 50033618231379)) (lf 136905641320661) (lf 136349106503696)) (node (node (lf 1400875) (lf 945832893064970252) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 9002857882564526833714) (lf 1794139) (lf 1794139)) (lf 2072701) (lf 131955623329876)))) (node (node (node (node (lf 1204359) (lf 860268901815189512) (lf 1204359) (lf 1204359)) (node (lf 4094042149) (lf 882782497342357516) (lf 4094042149) (lf 4094042149)) (node (lf 68725987057693) (lf 8560172059089269456956) (lf 68725987057693) (lf 68725987057693)) (lf 139104664395965)) (node (node (lf 3154255887) (lf 122609103093796) (lf 3154255887) (lf 3154255887)) (node (lf 855785096552530070) (lf 7231952420594004721684) (lf 855785096552530070) (lf 855785096552530070)) (lf 7047274535) (lf 3522845)) (node (node (lf 3825377289) (lf 1044957722384859206) (lf 3825377289) (lf 3825377289)) (node (lf 1630279) (lf 1098979471933243428) (lf 1630279) (lf 1630279)) (lf 16175194343) (lf 3178861)) (node (node (lf 1564815) (lf 9002812823478508863496) (lf 1564815) (lf 1564815)) (node (lf 46734814781461) (lf 1062947375842476080) (lf 46734814781461) (lf 46734814781461)) (lf 16577880279) (lf 117659019165736))) (node (node (node (lf 13221568645) (lf 860280996711710732) (lf 13221568645) (lf 13221568645)) (node (lf 104465350082702) (lf 8707709956493916209164) (lf 104465350082702) (lf 104465350082702)) (node (lf 1135030266232471708) (lf 8560280149878373056580) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105535)) (node (node (lf 10035244966473436872712) (lf 105014769352746) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16644513974) (lf 9002956945263654748180) (lf 16644513974) (lf 16644513974)) (lf 132506789404841) (lf 3350935)) (node (node (lf 14698111115) (lf 630578717843881992) (lf 14698111115) (lf 14698111115)) (node (lf 1486246157188972619) (lf 1062958370958917668) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175194349) (lf 3506553)) (node (node (lf 1384489) (lf 8707754990291166740488) (lf 1384489) (lf 1384489)) (node (lf 14832803989) (lf 1044938474622779440) (lf 14832803989) (lf 14832803989)) (lf 16712130805) (lf 136351119769646))) (node (node (node (lf 139273) (lf 860280997248581652) (lf 139273) (lf 139273)) (node (lf 102266796662930) (lf 846758097832935444) (lf 102266796662930) (lf 102266796662930)) (lf 15101304993) (lf 8658034785)) (node (node (lf 12013707411) (lf 1004403883919212594) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 846770192460890148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8255266891) (lf 3457359)) (node (node (lf 103914654638229) (lf 8707529810309797806088) (lf 103914654638229) (lf 103914654638229)) (node (lf 8781650092016033906830) (lf 101158828245030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880275) (lf 95667175669776)) (node (node (lf 57727112224777) (lf 8559955859918876213260) (lf 57727112224777) (lf 57727112224777)) (node (lf 16577650839) (lf 1062964968028782640) (lf 16577650839) (lf 16577650839)) (lf 2056315) (lf 116560715481146))) (node (node (node (lf 13624270987) (lf 1062972117538930708) (lf 13624270987) (lf 13624270987)) (node (lf 4094107669) (lf 882786895388868628) (lf 4094107669) (lf 4094107669)) (lf 7047258181) (lf 3326211)) (node (node (lf 954848892909928580) (lf 1099000916973879352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150198940) (lf 129749620228132) (lf 138551150198940) (lf 138551150198940)) (lf 13429788193594314408036) (lf 3293533)) (node (node (lf 270351) (lf 828737101985267720) (lf 270351) (lf 270351)) (node (lf 120410953392339) (lf 7231970447087142141994) (lf 120410953392339) (lf 120410953392339)) (lf 136905641205973) (lf 100066027552796)) (node (node (lf 129205167022219) (lf 1098955282677268492) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510733439131) (lf 9003001997752602951730) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658419772) (lf 131956025983066)))) (node (node (node (node (lf 872488965) (lf 1004396184519131144) (lf 872488965) (lf 872488965)) (node (lf 7315365937) (lf 990868890009862156) (lf 7315365937) (lf 7315365937)) (node (lf 12839492374438441811996) (lf 8707755018878469062716) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345000124)) (node (node (lf 9731956871) (lf 122610311200804) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220161174) (lf 9002857866071852417044) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577798375) (lf 3227943)) (node (node (lf 1261038684136980488) (lf 1099000918181838922) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 127008023109831) (lf 945859281344233508) (lf 127008023109831) (lf 127008023109831)) (lf 16040943791) (lf 3375473)) (node (node (lf 2214830097) (lf 8560117987306438590472) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045589) (lf 891813885987192880) (lf 64327672045589) (lf 64327672045589)) (lf 16577650871) (lf 138549740404776))) (node (node (node (lf 1105927) (lf 860285394758287372) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 8707745985290935238668) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 9003074065242245660740) (lf 778327) (lf 778327)) (lf 2056383)) (node (node (lf 88520417976457) (lf 1004410480452206634) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550665754) (lf 9003056024455457079316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136904835899561) (lf 3227973)) (node (node (lf 33537050976269) (lf 8117197971152999383048) (lf 33537050976269) (lf 33537050976269)) (node (lf 128657491869899) (lf 1062960569982205988) (lf 128657491869899) (lf 128657491869899)) (lf 17248952557) (lf 3391869)) (node (node (lf 57727112241189) (lf 9003001974662858768392) (lf 57727112241189) (lf 57727112241189)) (node (lf 134705007206549) (lf 945863679390810160) (lf 134705007206549) (lf 134705007206549)) (lf 16712130745) (lf 8043735274921919152174))) (node (node (node (lf 79174032212100) (lf 1004400583371014164) (lf 79174032212100) (lf 79174032212100)) (node (lf 1089973376620322962) (lf 945837291111481364) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 942187) (lf 17249050849)) (node (node (lf 12013756563) (lf 1004410480989077554) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 990885382684229668) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 3277139)) (node (node (lf 121508719763613) (lf 74770012209160) (lf 121508719763613) (lf 121508719763613)) (node (lf 16175079569) (lf 1099008059235991590) (lf 16175079569) (lf 16175079569)) (lf 16309182643) (lf 116557896908816)) (node (node (lf 57728185999369) (lf 765688905285795852) (lf 57728185999369) (lf 57728185999369)) (node (lf 16711950551) (lf 1098999263142838320) (lf 16711950551) (lf 16711950551)) (lf 16980599003) (lf 1753174))) (node (node (node (lf 7453250302387237781643) (lf 122606955348004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852204053) (lf 990873288056373268) (lf 7852204053) (lf 7852204053)) (lf 7315693605) (lf 3375377)) (node (node (lf 116558702747780) (lf 1062954528037240892) (lf 116558702747780) (lf 116558702747780)) (node (lf 516143) (lf 882803388063301668) (lf 516143) (lf 516143)) (lf 1135039063399416036) (lf 3440993)) (node (node (lf 1319067) (lf 7231889363602151653384) (lf 1319067) (lf 1319067)) (node (lf 133605361377491) (lf 8707709972986590625834) (lf 133605361377491) (lf 133605361377491)) (lf 1135043461982863572) (lf 117658213859356)) (node (node (lf 128655344099466) (lf 765688905688498188) (lf 128655344099466) (lf 128655344099466)) (node (lf 9224371956933029675210) (lf 9002857885863061717048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245757) (lf 119860592590926)))) (node (node (node (node (lf 1409392645) (lf 1004410478170505224) (lf 1409392645) (lf 1409392645)) (node (lf 7315169293) (lf 8707664920497642422284) (lf 7315169293) (lf 7315169293)) (node (lf 139103053766813) (lf 9003074060844199149628) (lf 139103053766813) (lf 139103053766813)) (lf 1056887)) (node (node (lf 13892706443) (lf 129749620613156) (lf 13892706443) (lf 13892706443)) (node (lf 3825655849) (lf 8560172037099036901396) (lf 3825655849) (lf 3825655849)) (lf 1108016365787996358) (lf 3408175)) (node (node (lf 6107389979) (lf 1062972122370768988) (lf 6107389979) (lf 6107389979)) (node (lf 126458200121478) (lf 1098981670956531748) (lf 126458200121478) (lf 126458200121478)) (lf 8855513644349823500462) (lf 3506545)) (node (node (lf 6509830161) (lf 7305757404690416893960) (lf 6509830161) (lf 6509830161)) (node (lf 14832804051) (lf 1044936275599491120) (lf 14832804051) (lf 14832804051)) (lf 66528440393785) (lf 131952670539816))) (node (node (node (lf 9597689991) (lf 882810539720867852) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688721) (lf 9003001976861882023948) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827031) (lf 8560280157574954451026) (lf 1827031) (lf 1827031)) (lf 1958111)) (node (node (lf 720655664502898824) (lf 1099000916034355242) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393267) (lf 101158828163108) (lf 138001394393267) (lf 138001394393267)) (lf 1080992019110461608) (lf 3375433)) (node (node (lf 85837127663781805736280084) (lf 666607514057605128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1695823) (lf 1062964968028782628) (lf 1695823) (lf 1695823)) (lf 7852679251) (lf 3506559)) (node (node (lf 31338833174537) (lf 666609713080860684) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856248672326) (lf 1098986069003108400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16712114409) (lf 117659958689846))) (node (node (node (lf 1138699) (lf 882810540257738772) (lf 1138699) (lf 1138699)) (node (lf 7852204083) (lf 1098959680723779604) (lf 7852204083) (lf 7852204083)) (lf 1990885) (lf 1157563659344281824)) (node (node (lf 1220629) (lf 1099000916571226162) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 101158828245028) (lf 4094124061) (lf 4094124061)) (lf 16040943787) (lf 3424599)) (node (node (lf 121508719730829) (lf 882780298319003656) (lf 121508719730829) (lf 121508719730829)) (node (lf 131956429406352) (lf 891806189405732906) (lf 131956429406352) (lf 131956429406352)) (lf 8389599349) (lf 138548129792016)) (node (node (lf 15570641032) (lf 846753699786424332) (lf 15570641032) (lf 15570641032)) (node (lf 136354475983060) (lf 6936804531906789441586) (lf 136354475983060) (lf 136354475983060)) (lf 16846250203) (lf 2031736))) (node (node (node (lf 86321394720901) (lf 105015708942372) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852040213) (lf 6789203541226405904404) (lf 7852040213) (lf 7852040213)) (lf 15906709733) (lf 3375385)) (node (node (lf 5838659603) (lf 1004418178778546244) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 1044932977064558628) (lf 1613893) (lf 1613893)) (lf 138554573168868) (lf 3539297)) (node (node (lf 1826977) (lf 9002776794681489833992) (lf 1826977) (lf 1826977)) (node (lf 1089988771796639890) (lf 8560181056392919564330) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2023543) (lf 7896134290838605381660)) (node (node (lf 3288686605) (lf 7305676342096147333132) (lf 3288686605) (lf 3288686605)) (node (lf 9224371956382669815962) (lf 8707746009480191049784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719085) (lf 138552693194836))))))
set_option maxRecDepth 524288 in
private def p24290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf633486b88e7731cc057473983862bb239bc03f0082064a330c6610cc91cce23f84bc8e5b19f43904727812202ba391cae308f22bc238ec38d14dd1c6e28982308e2b036c2ab82548e1700c464d470985fa334a21ac21514090d9e21a83668a8717542a146fd843a339214fccf1053d1bc60be8c8e8da300ac64c46b18ca632aa114c2f7045108ae17b822a8d5b1ac435646898d621a2233ec6b10cf91abe37e86d0800b1abc00246758d5e19d2330c6f10cc11bbe37886ee8e0f1c7438d46cf8e3a1b3a36dc72d0db51a8e39686a28dbf1cb436f47058e721cda354c7390d511c0639e870082eb1cf40ba46e78e7a1b9a36ec73d0db91b2e39e86ca8d4f1cf435347038e2a1c8a376c7150dd91bae39386ea8d871c9c36146a18e4e1a82335c7330cd51b4e39986d28c4b1cfc31247018e76189222cc70708b11a4638284588cdf1c0c22c466b8e021162333c70b08b11996384845882eb1a440ba40058cde0012330c66b000910e63338004886f199400242f38cc2001215cc2f305710efe21b83be878310dc1e043c3886e0f0a1a0c4390681111e2198446888b10cc2224cf985f233e207bc43d01ed338617c8ce085eb155c17a4d138086327215bc2f3056d323617e8c8c9a2300cc1844c77890631da641c2f9190531be20f8c6e98f700d463d423185fa08c21a7c441069d0fde21e83f685230bec148429585f60a5214bc2fb052d0b5617c82d4859f0be416742cd85f20b321e8c43f07a10a3e17d828e85270bec14943ff887a0ffa1fdc43d07f50fe621e83f887fb10f41fe4c9785f6325a687c0330d8d0ee601a83b89a1b044c685c6f70d071cb43414d0988c615d2371c6fd0dc51a9639686a49a0f144c29d4d05875e03c2186c4870619340e27884f308cd3406050809d002533fe53b8bad026e285a67ec24104861d6a67dc5d7083e185a614c2fd0132323237fc39118511a3e23f84c087db066437f813f0d621a3a1b3c11f0ba20d9c1f64cf98bb20b3a658ccb1164629441c58b24889710cc2254cf7805e0c2a67ac50f0a1a119a679c6f70e571cb43954cf1854e33be150878498632acc618838f188533b631486310c251f165df8a7d071e2f42168c2f905a10a7e3ca829f0f8933ae068838099d310fc21d83de99cf10f421f837a99cb085c11089d899c703441bf4ce18bb20b42658ccb114ae0e1c52c4cb1872a0e3c59d45438caa32c2248c49906390a162488543050a337e22c81ad0ce21c2a169c2f905a5337617c85d905a5336e092816699b3139403a81f699af10941b145f18c92157c2f8423585fa08d266accd5140a27ec1008a2e940b31440fe8a0499ab27dc506820b1435334e1188cd18a36145c2334ccf8046333623a83009997170c15a4cc98c1e0eb42bb49a9936626dc1c689a88bcb118423185e4998f117422f85e481cf039c09f4cc58a120bdc11f808f0451112621986510891171e65e86530c8916d62da85c70c8908de11b806f014a0cea61bccc508f611dc61b4cc5965211cc59542f581b60e0a143c2f5050d330e02280a5064133060358338997f10fc08480130242064a34ec73d0d391a3639c868c997b1754045c5d308cd021e0438009011532ee035833a9973175c20f8618996f01ac19e46fb8dfa1bea65ac0311902004a15bc5d1023e0ada659c2f90bc232c62868644995f10f417c85e30c8932b601a8308995715b430b4ca98aae036c129416b8a8e119c2c4857882d305a40bb816a994f0a7c3dc4ca58252004a651c5d90c89328632a8612993f1b7439e867e993b116c18e4c9b810205040a681928e230b040c946b78d6e1c9c3884c9982a602dc0404c978b2e042c14946c18d821ccc3594c95801a0024649c0b900ad16e6299852d0c8916b62d685b90c891cbe2d486878d0e1bf43974c91876a03c2647c17b02f208d431c8294991b144c11a40f78bae0fea078c0f7001603c2645cc8b0426084449d4c8b925608644b4405d80d2020202dc05d000e016a644c4bb0b8b16cc2e28644990f32040764c8589ca01d419d4c838bc20b3a640c0cd0196064a63fc483090e2d22119c2fd04651876220851d069d186e30d86270c391a6e08481928ce319c434d46bd8de21af263ec6250a561cec39e87168e1b1ccc36046d7891e06aa334c6690dad198e331870c98f70ecc1834c7989920cca39ac6c30e4e1b5234ac7350d290ee624483b88d8f120c18443b987720c2a117c2fd045d19b633686c698ef0ecc1854c7593c2120c4f546938e661a4a639c6f90cf71c7433d44ff834201fc0b14109820a042400944fb89fe117427d4c71820e040c0094c6f8bae049c1fd4c6d819e094a2bec05300aa004a2bbc57d08be15da635c2a505361f12634cc6713ee087c5b24c67842608440fd8a0498cb2764577820d1595318e5a68af1043227ba630c21f042628723e5c2d90f95317e0678c5d8a9a094a62dc1790302059a62cc123024e0cf25f0c17b0306059a5efcbe117be316458f825b17cd2f865f0827104b209b45814c5598aa09c41368af098b3097c13a8af498af2b841348b8897bf2f7c5f0cbe104ca09ec5794be1961e09845f04c5595be09ec5d14bdf960a2f7c1348bf698a700c407a40198032314c00b801b137d314e00c893f004224a200cc019003e00944954c518442085c10589f6989f082c10b821d1595) (q (ReplayFast.packedGroup 6 0x21c443f8c4d1696087c521487f801621fc13f8b4890ff117c43f827f18e921fe13f826b04fa2bfc58d8255057621ee1068ad890e32ad452d821f139d21b62cb8d9c90b7117422d8343063a003419d45d185ce174200dc021003624ca427c01101111cf639e8300906f0be46e1482b80220212414c82b0c8607a4427883704ce20a242ac5c31991213e6f08855109e378413388b090ab21b442d885504fe2372436c85b04d2099c438485b85f2216c10382eb0c1a21b242dc20704ce0be46e188da908b18344224545819215141b6482b8c8607a441588d104ce216a424c4850af520ae32181e91055211624284d909f920ae130827910a9203e2e185768f6f172c25d464383d2190c407888310fe21ec13287b6901f07a443d882b05f20bac174815902be2124407889d0c1a2112407c6370c5e13a44078612908b09ac451480f85f2378417588750c1a227410088788fa31ae418047b79b9e228a321c87b1056190c42482f904b23774441464384ba21ea0f4c80f1056379417c82fb05fa093c6b28251002211942a681f910ea21141758891110e21241c7863705f2190c31782fd05d2057c63788950776184c6f7888d07d21f440f487b6908b228c424827d1105203e4078df9117a21146fc880f117a09fc41448bd917a23b413f8dfb124923b6700827f0b9623b2700ce0104fe23b2712c00d0109388e0058e218022020a476c2f905f609cc47648bd85f20bec128885108ca22f40fd884e908b37ec42248ed9bb623b270fc5cb0565384623f8e109bf70be417d8dda9bf30be417d8d64917b0be417e8df8901f0be417d8d651bf622f44148e1f0652203a70fc2f905f6093c0078c938056324a70ec02b017234a245ec2f905f60bf413f824f04a20044232854d03f222f40fd88cc9bf7092417c82fb1aca37ec42fc27f10bd386e1f483349c3308ec3d64e1782b2022270ac5bf0975384e22681649c2314d425d4e0f87460dfa706c46109f9382e23084f49c130be417d80cf04ad381e05c8d6e9c0b136465d4e0385f60aaa700c2fb055d37fe2a580d107520dfa6fec007001e03ca6e0c2fb1b81235613488d49bf70be417d89071bb623526fcc06903f137de22683629beb001c1844df380160c2a6f8c461067537be26c8cb69bdb0d0c6424deb80860c7a6f4c4890609379e22683dc8ae7152c2b94de585f20bec06d855704ad378e2418dc498ef00d463b4de185f20bf46e54ddf85f20bf46934ddd82b20ba26edc54d04a13766226842e9baf0edc0ad80f09bab00440794dd38a96374624085789b9f0bec6e6c5c3055d314e0ad8c529b9701a40f84dc989320c7a6e3c54501920daa67bc489076233da6e0cdc10559371601783089b8718341754dc18c5e0bec31e8dbf855617321bcc463063a0de41e84dbd8cb212e429d45518aaa15426ddc44d06b536e62448d109b6f15a42b88cd09b6b18a431c853a9b67160407e83c29b6304c42f183fa9b5f025404b80129b5b165414b4dab833e112a355c6a50d552f065e08325177536a60e58aec9b4f369c6d48b0b038e2e7a6d4c1d5039e2b7a6d3c981132e07244ad4cb580d232d26d2cda5043e08645764da59432084c4f54da39b46282c10989dc9b47087c10c8ade9b4328941088b0c9b3f2d245ec82111481367608583d081b3036406a81929b3700bc02c4b4584322d126ccc34f06b1365e0b38cdb024607da6cac009001a01626c9c64f1a3f067468f4d91800e00340444d8f85f204940c94d8d824a0b4a69dc04f1a75362e10288789b132b84506820516b5357e0808d5e9b0f053c6404d8580d2360e26d81f49a6f0b9c69b4d81824a33826bfc54d0af1174621281a319b5039e08e840901cd13162e8869e8987130c22d84c49a730c7c1a74c7394ee056450b40af833e31cc0574197832e03840278d39023135c66b8812b049d35f624285749af700e40d64d7986ba331628e8cc49aef28141ae4d75809e045a6b8cca91ae209426b9c4e303ed35c62aa83fa9adf00b402b4d6d845e07ac6384d6b8e6e015a6b4c24d1a01359e09080e902c50ade12582b69acb033c1274d6387060eea662c0a504691a7e0f48cc50d3e0ae26b0c173015d357e2c282869a4b003c07646a99a4a1b3234fc6a90d3d198601c848f0cc1357601880809ab708c4117863903120a52502c0a51409356633a86ba9aaf18dc30c4d5580660c326a9cc8101e534ae17c8d2a9aa300b439b80129a9f00bc1834d4d808e0f3424e831e9a97049c20d81669a93033c0794d4788ba11942bc4d458dbe1bda6a1c121024615f26a0c07f197d34fe0908123002534f61e8839f07c934ee07d81169a7334640574d37824a337269ac12101d20592699c44b1a160462698c6290c621862697c0d1074a03ca696c58f0c8934ae2ee82d10aa3154432242298a1608a2694c04300ad349e26d81f29a4b1b7c1e14d23809e02ba690c19f009e347e2258d0b022d347601983069a3708bc11a851703ed3466341867898e731cc22546e781260d02345c6e70d15345e08f85d10571345624383048d031a040884c99824e0ff2294cc990a5133c609885e307f9339604c8232991f02646474cd389021302655c5d707f9326e283831106811a06346868099331bec225432b86220caa37dc6fb0e3d1cb639680ae991f144c1194a058a3a08ca39fc4830609) (ReplayFast.packedGroup 6 0x32446b825501da059c21cc2bb1112081445b40c98a8a032421c44ab90a622643e3892111920ecc480846d070a0c0435a86631246166c455843b08820d6429084ab0352225a464c02307662402186c035061922ae24788aa90a722641da884b0422214a2a2c3e90a8921ae10f884a90871534412c0cf04a92026306866c8f8f1f1c46488428f8f2264404843d08820e8c1d68919123a20944e787c6904b202444c83b510d610ec21f83e30b8623a40878c9310491f1e4048899076a21ac21d843f07c6170c474810f104a23440c6863b087a1104021890f052a0c4414d87c691a310f422089c7101222641d6891d0746246421f843d07d22002404c8091206064631f862d087611041ad819106b110e63348438917b0eac1ee4437886e1b0c45e4899887610fc1ee4809924e20241c289da9013202401488989013249c404827f113122ee67985a8901321ac468880911b224741f488bb122923664938d0502ba23d413d889891a3249c21f843d11a12026493843f087a2024468c91905ea23644a089d29013249c23c83010d721c0c35986d30a7e0da41b680c310d6234448e89631012158c2cd892492c718b431d82990b9a24961d78ce890132474435843b087a24941d78808924b03f40ce864b1a1a111a468c92708f20c0435c853f0d661b4c1b4836d018621ac06080fd0dda2344025802d12c603b409a892491a3209423c83010d661b4c29f836d018603041b480fd0d721bb44b188d10bd221ac21f844118ea104c09a832501da243c003831a98eb067408986830dee112a468c70308f210ec21f88d10ac525061d2894093b70e641c689db10d52d5e0af8614865f13241f4832e96730e8421e843f06fa339c22f8df29603170c6744afb887e110436c4ac988b63832560c4871a212a561d68a9495770eac18248c99192226254ac43b087a10a2521c60f085928862a6825493b7250448c49d384d621aa4e8c3ad0c29273e1f489c7998224524e2c2bb05d126f614b82ae934b00d41d980f2924710ec21f83e29193084446448bb887a11046608c851026210c45d820d124508a6049822892c709d444c41918a7606440bf84871b8a344405f46fb8df614aa4acc16d0895251618d8319000e116c1844941887e10f44a049438a96339a4a0c0d106f924fe308815d0859236e21d843f11a3166c1f146eb875e1baa409c43d08821cd626c83368dd710ec21e861108511b66021831a8dab1954651467188a602f41b0403b81b2383a002c02f006a002c004836503860e1446d853f0ce2234449f88151026030c476827d04ee25744ad83ab0e6a093c12a8953000a258c19d8343068a21b42a885c908a20f8a002c02f006a24fc1d589650272030c29f8385002a018c1f489590db21b5400286eb0076249620a84130bd2347a39ac96506ca0aec6d88955067a258c1f484d306da1cd44bf48d191b609fc46d802f006a23b40048035005e19c410d8205128a23444a0467191b600bc01a800b0ce203240618943127e1194492467191b611940178035001619c449f88ed124b09ec12a8945057608144a046718386236c13f802f0ce2131c29f896312b21b54361892512ff018c70d4959870a00bc1b683e91249253e102897c8ce300d40178670924b0eac4b248ed91da09a4135893e91db250c13f89588ce3139426c88ed0ce225a2476c4d904fe087c4a748dd88ae0db246dc009005e25ac01a895104ce263c13c89a5043e08144de897f09b6234615d81f68387070c182489587d21fe2336c4db09f90f9e26d84f88607136419d42ff89ca0cf20e1c033005e00d417f8489090e0c0c24181c30012002c1f383910cda29141c889ef08ba081c10e8a07146207dc15d88948cdb002c1f383910cda318a451c44d06b119b600583e7043e0e441088bdc87cf117c1f3866c911b10a4093842e90ff049c1ff487187ca19962c583dc87cf199410f82191491070e005800710e2070c43f83e70cdb27444df89d308be09ec13489c7138a081c25189c087cf117c1f38665957229741348a890436081454a8a6709470aec12a43e788d2116c10f8a5f0a7e0c9c529831d063e216c19f83bd14aa132445e86c50cda1c0c334866506d2128c1f383e90ac61ff452c85e707ae10a243fc94f127e2544494845f04d209ec4a1894504aa0aec10689408387117c005800710fe070c13f8969125609f44ae826b12b2095415d8671841a25520e1c45f08d222340e1827f0a7e030c338826b08b6228c36a86c308b60c9c57c831d10b60cfc57d88bd80c631e2451c36b077a0c7c1938af88ce309ac58041c384fe19c422f827d04aa070c451467188b609fc29f80c308be09f412982550ce21b641b583bd063e0c9c5898b2f057622c61068ad28ce30a0c33888b111472b1c1068ac105762aea446c53f11462232458c48f1af5228e13f827d04a609544f689df05060aec4ea89d7091e070c01c84cb19bd199e3388666911b09ac13f89da90ff117c005887f13de223444ac267144122364f7888d148922461a9831c911b09e412a8a310576081c503487f8186117c00a800b10fe2d344de81cf04ce2fcc13c825304aa307c14182bb16ae2e14247803900c206b4179c69505e521fe43f821f12d521fe22d8015000e087c061832716620c741a1833f1672018c26483330d92001401c8ac890e3))) (q (ReplayFast.packedGroup 6 0xb040fb4d33864e2cba45dc64f117533ce034822e99cf0c441e14b399672337e0c480be984b0c9c1948c24994710843094c9387b20d8263fc51d06bd31e60ac8e2101d931d64ed8099017e0abc0bc81a1138a0a5a637c45d0c7e276c04c880700d202240a98d8f17e331c4157491582be021a480c0d907051fd648087f512292fae05c81da917722ec2254ab782160a523facab70fe92ce622e845b0c82247405f88170132147a55bc481042e2c6a552c5c307c91fd610b87f4950f160c2d447f58c6618ac30a845d163e080447d8acf00d207d428e89cf0fea17ac4518b18950b09043c94a438a3a228a4e7c4ed0fc124564808b1d139e245458682711699273e2408b48922b24044e78b1d03fa2b6c22e88fb00d207d428e880718fe2ca45a481d912d224540038491064a2cba4edc099045d274e1218788939f24044bf8b48938f1be4383852692ff172c2614963817225724a1c2a50fe5250611e87ae920312844808943042e080447d8941159d250e48084a1163a23ec0fe8adb128301a448781de927f01a40424927801a015a48ec177030602fa48ac45f08ba18cc31f891500d207d40448085045a049405d82d11b1e0a2448cc0d304a524561698d8d025a0222480c9010a461f72480c9151201245e6428b36922b06f45634901963a18cc31588fb03fa2b6c03489010c2a1224594890f065225a2480c9011639244e4b4890f817224360158084921706840b04903864628a2480c2e30f2d23fe07e8d1e91fb010c18e48fb91f6085c10a89ec91f7277c10c8b1c8ed70d2468942e58f2e0b943b548f581320fae0d080be80770fac01d48e999a208d246ec19d1a650efe23983be8cc7009c33148d99b4a367a46bc19b1a7508de17e8236903b035c40e46d585f21b52468c0230601232608382949027165c409401b8052006a45fc1a31a9522de21e8c6e915b0bc409282d49157369c0e281d312cd22a668d81f081eb320407a48a7805a03ca44cc495092e1912143c583050d2256034806504650fee09383fa90df18e4319855919e921ae023831a86f306040bc8162820b003c082837890cb126c18e4857808a064a429c04b1b4e075e0e881d71b51213607981629047068404b819290432084134826715492086542827f17d5207e40f8bf104fe2a1a40fc26904ce2ada40ec187030a20662a88254902f110404d819290270e8c6ce480d81c203943ba480b8a2a119a403c06903ed200e31586330c2520060cc813e8fef09fc135887c8eff05640348d5c8e5315342ba46e384de2212360c6dd0e511ad61f488dd12fd0c2e18d800706151a4e0ac8d5c8cc70e3c18046258b86248a2f6c15b085517a621f844106311686232845f09f9167603481f4899b170c266459b8b36096c13688d28b37238413088ce8ac70e1c44a44cd887610fc1da83da83230ec46aa40378f8e00dc0c888608957056c22bc43b087a0ebc215445582ba03c221cc3b5113110c60ac82f08827094c16a43eb8746250a1dfc5eb0ac500de01b832310c5000600088130c7e18b421d84410a760d62198c43b087a24fa060c0cf01d9000600080c1075e2262196c15d085503fe0ae843b087a0edc52140c989b607da060c0c10322218419187c68183218c060886110d621bc243843f088237d418d40c190c61f1c01bc32915f62042000c7c710a600044348865006e21cc434886100f205fc0c3816301820324439886910c20e4c21e836507761fe2064c43f087a219c17a80c790ae09a442540c1818e0e4c236802306021ae438186b3101610fc218843d07d20fac43382f510ae1504060859d0b4219ac266832d0c4a1b8c0648323077d032621d843f0882201c203877e818f123c42640c18a82158c2f385ed05e2217201bc43f087a110459c886707d20084431880106221fda010c43f08822512000c00107662262000c4ab10a61f1c4a0802108de008c00080371226245c1c3853f06021acc335848f115100de3e3846f01820ca401b40c180460e1c4bf86c1060100de3e38941006d0006255885300421f1c4a08001065200de4118afb06462432000c4ab10a600843e38001006e0ca4410403790a6000425580210f8e2bec191890a800312ac429802100461f1c237838706021acc369869308ae115403c817f030e134c1f4854506da00040608037117e237c4528329104e00b407688ad02ce06dc0d682bb0506093a01bc45710a612ac010838700461f1c23783010d661b4c1f4836d06d203fc060870d00c60cc42a284d30d721bb438186bb0cea131c01b80c911b6158c2f683291032207440b80c7057600240fb40c980c610ec21e804b005a031c2d18d931005031e2b185e901da04d403d841304220244057403788ae214c2558021070e008c3e3846f06021acc36983e906da031c1b480ff01821c3403183310d721bb438186bb0cea10c401b802d11b6158c2f480ed026a01ec2098091033e112c379880d02e900de42984ab00421f1c1948814804323f4484894111fe0e243e380630c5a18ec49185cd006e23ec193848d103e229c01e843911ae00840644439914e00b4031807902fe061c06780ed026a059c21c824f0b36008601088888b370a0c154805b0152222403d81b70ce61a4c0d64037928223fc0318079087e05fc0c3844106320c6c2318007006e003c021881f002e) (q (ReplayFast.packedGroup 6 0x12dc0ef4315990204320b6cc3902da08f40d582110426083c476874f18ea370c15789db0132077c02a845d062a02dc679880718e2367a18ac09903be01541088213041e190431f8a2f017a26c418a89bb0326249c2b8860f020621341744dc3847a369c3a74c7583b2369c24082af0c7219c463a8a2e8ce3026428e89db08ba18cc67988070176367c0c0810b18e20a2403f82d106b219c41784d9f8c8218fc31c8297058e064a61cc16d053223b46cf84b70552370c11e87a501f630e402581de9b3f367c0d54dc38a3a110c1ac4d9f8886084c3fa8e0d1ad51fd60ce8501138d05b64768bf3047a06ac10882130e9e23b46cf81db00961fd4635816d14491fd602a8639052a06043fa8da788ba116c28f83530f55367e1098501033a271c25081dc9ad708f425287ae938f19444e3844a9ad3035c0c94d1f90da042c14b80db0e2a07ac2be4c398ca2347a5f9c4b703b92ce6098812907011a1e08b86870b492c2649689ff064e280a22ac3af08a92c1e1928a3a95f3291413a8a249573003c02b476b8ed62a265208a37064628ea4dcc9b918660c9461c4a858c6618ac521c2e70c31263e0af880292a3035c54249439c0202fa4a0c311094a30e238bc5cb0e2d23b60d581a90f3f274c3cf475b91da2544133898e82db02e44cc4119823205b408a413f82e204fa18ac21318ce084418a82bb148a09a450f470187b203c218ac45f08ba084c633821103ee2914008826904aa287a123c24704fe099c5c28da717e5091e55c8a6704d2201c15d8a8883730c74050822e835706e4123875b0e02077425b86bd062a1d6c12381b90e02077425b81af1c1a1134240880312861f843ef84ed0355245e1de83e28d2b290c320863f10060bc4175816303d61a5247fc3e507c60e7c1e847f588be18e43788295124e370c148475b862a02e43fa8d6b06291d5e12287568e9708045664745825215f236bc15f05e114f60158e2b005624fc11741b9862a091c3fa86d70c721a943d6809909a21c043a581b9017a14f402c80091a360aec148829b0f091b5e18a80b90d49074e0e981b915890c56123831503b61a9459c81a50dad1c066d18b0c8daf38343d64315848e076c18a46bd92860a944a046998eb61a5e1228752862b091c3fa831509061eb4352845b0176245c6ce89d30f2607460e881b912a50c563fa82470d7a1a943d6869708ba1a64019829f01760c5235ec7ad0d4a116c4ad8b0b064e2c2405d89168d331eb4352845f0c721a6414f8295052237744ed46a1969225a41948b288d332c1c4ad832916151a5e04c845f0c8218ac31c88ab0b9a15bc244856b05e20684706815f02b20f5c01d8cb10f3119c665183e089a335a470c42478e02367c12343159362276c4938806848f0c543ee4223807a02a40d782230dae1a5c3508246862b1c042688af90e961dac3a2803d11b2123c33881af00960a6411e85250dae1a6435e8e1b08ba116c28f833f06a60c5447f87aa9c371c0457c88d90ed62b1c2528e0d1a9e0f643ef4b3187560c1a57cc701017219c2529cb3114a609ac57c46718e021fd43b5845d1ad62b1c017849300ae19c40fa8e1b0eb519c6320863f0a3a26c433887369b4b019c6d24da980d6021244dc89b165135ae249802b1b4a124c320863f00561b446b54cfd80820f42409c81307c52b1e3a288d9064636a444dc21913c1134626882b48e8b278c10c8b2e89a31c0426880b5017a1fd43d685c3091600bc44d44d189a21d123a5cac7043227523a2c74b048a08f412187448d4b1a9467e82450e8d38ae04e80848e031c04710c7dd047a1e9a380c7f50e9e3884380897e8f5b1eb411e82430f0138860ef8e209c530c9c4f14e2782620b52710c9d31c411eb63d687929c431e7c0288e0f92a606f44b348d794b6148c52e472f8b061cbc46b474f8e9e13443ad44cf9c1e133c1008ad9064e2b4a3a7c245047a13443a74e1b91b2148c70ccadb03fe27b2679c09d19e5383e4b48d6d840225526b4c2190402275a6a5c8ed12d5328e319862b194526ee4d882af124e0baa4d8c1831a9608ba3c1c9b113760c8c4d647518262049c177474b8f061d2c11c87508f0708ec12087829987011c1e6831e950b0af412a4927924e06246b649278c8218fc31c81931ad20a5a143c19d050d1d6e70c875a850f160c07d864f050d245e48b89268f5b08e43d646a5950a33f43a5428788961bdc34186a50e560a1a493c51d0c8218fc1908cc3001a249a143c287022609ac2d249178a3a190431f83cd10ca003405089169c1b14741ac4e01834a0d62455c853115537d602082969be7193c6f2c19d0895377615d8dc3820609526cecb071b3a256a6d4cb49165e0c8c5944da78576201a6d2c147010131e60188c789b3f07644bf4c6f81f6347a493c047122f346c388822e913f001c2cf489b80b214f6320863f001a1cdc29e89da8e2f170c2454701896e076424086330c5618e428e8c7518de01fc17883590d7f1134309469599023542337c3ab1a39167e0338147011114f61608d1a89a314741ae44cf969234cc4b444938012249a0d5c64d09022d34563859f09022d34250851d0446227c44d84690a02149c3b58717165e1c04249803d0a7a06ac34a866f09a2133c48b8ada86570c4419583c30dba1afa6cec325161135761d0886c9a970b040388d1a9a77) (ReplayFast.packedGroup 6 0x144431c88fd03ba0abc436810b08960a5a34bc3ad073e21ba07ac0f504771e9c11d87528b57291c1008a5c8b4b08f42aec0f50f4d148e26f81f2888f00340508d1a81eb144c3ee85130096111c2d286210b561f7c0258513088e1a5c2d286210d46069404c851b0a3a18cc315863919a203d4212861910060f842a581050d36229c47e80b906f20f4207ac51d0a26012c31089d3013203d43ea855d0a461dc407187b08abb1dc407184a5156913b60258620888f1eac289804b088e1f6c2ae87e10a261a8c27687df0a3614741e983190fa625043eb455d8fc21f7c02587ab0fb6144c22384ed0d460c143ea855d19a212946268c330a961134622838718911fc6020810c8fc72b1c1088a888f632ad410988d68f57110c2d246f584022b3a2f8cda31b41111610981fb14cd05c624a84be82df1034071819b009e11142f886f502e205ba3adc6330c5614bc35f47078c1613f2382c46308ca147a360c6c110991bde09681f48dcf1b9c14b40f5834a03d4018805512851a6e320863f017e01fc0a3807d0d351b9e0c082d48db715a4309468d806203b2223c4d509ed04fe26f859c8227065422386f70dea1a0c346813f02251a9e2268a908d47125425d462189aa13e230fc519101517c620680e3088a17be68581108b4f042c2d3886c81eb190431f80f48b5736dc65145a78aae0a5a2d2c5131c1913ae28e851306c1112e2ab846688670524044440b805601621cecb2d064a2c9a189c37708550bde2d5861f0b4d08ae02584f882eb029c0c940938dee1bd439587050b4a18842f8404b8e0e012c28886330c5608ac279835706260e742b886130fb610040ce8445033a10cc213841d0de61b2c17b85010c721f4c3ec877101261b9c08e830f062205d43eb80f907aa34f21cec04b0e0e0d5c3ed804b045613cc319862b0e0e1f8c25a8357073a184c200819d0c721f541f285cd05320aa407286a701f61ee21cec56b07c90e6e173861486cb01b40fa43138eb6012a115c22b0fc10a163d882390f2d05be34688008203024c080816e8457012c383835704550a063d582390f2108ae11587db009614443ad819d0c9614043e9809308961bdc37986db0d960d0418783110fae0f543ea840b01ca15841ce839b05360d9443687b884571f6c0ce864b0fc606bc02585110a2611a428087a70fbe1f4c22580930dee1bcc37a86a30e561a74365870506820c4c17182a50abe17bc2d28213040213ac1408285045517be2af85ee8fc7012c28985858fc61e220b7c3110b0a05ba3f2c79504721eba3f1c2390f4d0dbe1f1836f07c91f360e481b112e11eee1d083d086df0dbc43641d583aa06ec0e38ac48f4b07ec4be44d198ce13423adc5130f4d1d362b88ca28e0f1c1c3a9439d833a192c22586f70db60394205856111ba0c941ce47078096144c11d87a68dc3107c64c46cf857607ca354c51106b5193e327844a8d4f343422246858d0a1a9c11c874c8d4f1d1c342c24104761e0233fc2470ed60c9c33843ed87da111a123c81f0fea091c5a546718eb6352a2f7c5ef0c421692293c52713ba07ec4fc4527842207fc566452583fe2782123c26b04fe2bfa0b7c6a90681012e02587dc82db068440b404b8096274a08ac19d138d012e34b8671048e05b422e845b06a6147c27d847f090a0454025862b0c72173415483d705321ee43e9816f0fad0cae15781dc822b13a408a8c6b065612943ef416f81f60c442c283c30dc21b943678689193605bc08b432b865619343ef432b8a02149c38c872b0f722a1c3ef41158f4a18ac04c845b11fa069402a804b08fe121432086330c7e18e44fa81dd13b60a64642867f0c2e04544d8861f0c9a14940c987ed01f20caa33fc42107c104564ed81e701320694025848509d21904319863f0c56140430b80b905ae26c4493819307fa0ba407c837901be045433f86850d4e1c1c29384a50f9a345c3f847a588b623f423f84e90a0218e43f2864d094a149c38c872b137616a42c185810f7627d43f146718fb6091c025816d08fe121431586390ce2173415482991c1a194411e8c6f0f4919c62748e0d0ce127d668f89da93770a640ee484d81fa2132123c2470fb923b61fe83f702560dfa123c24713a52136188858107852086328844a8feb207c52d476b9042294a3a7c41907f91af60b983408d2b0ca41938b208ce308f46b587f50f55091e0b6847f03bd088e4d88192835700a4180416d88b61af428e81ab11da1d3c10981fb042205b434a867111fa076412389f51482088c51d424793b60154029809908ba1904319863f016e01a44038cb50afa04a40c9892701a60b4415785c3048d19c60ef80990a3a250c25b84810ce20aba35ec8ed0d2a1af40ec874f08ba06ac1088213041e02e45178c6703e60aec50f876b091209a452246bd91da077c22e845b0a3e06ac10881fb0426120c22e86bd0b3a24ec51b8349160d1af64be8b7d064a0d245c046958e9e06ac10881fb042623b434a81dd09022be40ed89db0902014c04c845d0c8218cc31f80b719e6201c65a857d0252064c069824705a11a560d588ed03ba08440fd8213090212dc34a86bd14491a5622e859d16da09d45c2416d83560844109820f11da1d3c22d823d187205b425b8da70a3a026442688fd13b626ec51780bd13622a242448694937723b43a780b9109b)))) (q (q (ReplayFast.packedGroup 6 0x402420cd0d138604ec50648098a6a13ea2b7c56f112d1a2e21f8441025d15be34588410ade1214463820f101223ca2b7c56f108322e40fd88c68adf248413f856f10d2231c108884100d200c470b468b923e084c463456f91e6083c46344098a7e0db21b3cd0b024a336c0b280311a91039e20480e70d160d9a2b3c56f0ace119a71cc2fd0a361912097c499063103de20c80f6825704bc09548218056208271bc481097538d624c8dea825704ac009472f85421cba2edc5db0bbe119a719c073067938c624b858f08cd34a60178d289a8b118427c4b7b82b63412410c06b00250cd62648334878720846a283c296f315942b5861e95070bec2c6864485ff01d417f4a51896612b423349778b161732415c00b1055259e528827f04d22a0a4b0cac118f6058a34acb7916f60c9c4bb439d92c21a541ce496192ce257c19189609ae70b0c6b94a5194a209ac57b4e2f8a263234707ce0f046138b6230845d098138ae2a882509c3302746464553990a386419d454f8aa6153c3224b2387122c8a711c38d1675386e24383089c3302741194e0f813a07da706c499008a32322a4c5490a8e1912705c5d905a9380607480eb1a0116a634d86230b51377623f84ba8b0f16242c384669b87196468185870aca17326bac19b1ae92d4e3298612839b0684485861102c507060b18079105106de0db8b53039a070455e4c098632235c5aac49d0c89266e44c84ba8dbf117423286de92fb076c261471f9336302238cc2350a3a235a372c3870726311a36fc5d512f91abe0d881c516a91a6e32686e48a57141c32684a50a561c6438f86df0d5e1a6a3f3c49909751d5e3ab87e69b4f118c0224c7598ea2ee45eb839914ed36861ca8bb69b03116c70541b7973e06dc56f4d6b97722f2c1c78a76806b00d41834d69884e186a6a5c6330c4e14ea69ec6330c4e346c29d4ac58c9a2b1268fc4b3095a32f268dc4af096a32f268bc4951c29343609c813d14d92d8e50c820516c531962688c6492e314bc4b84bd989d22f620cac19b03291d3e2eb874e8b4f165c2d341058b1e0412370c5d70dc12ade2cb8ab69a170b9c6c04cfd973e2e541918b9698d3010c67e46fb8df620825a9cb5303662bb2633c4a90f312ed61a4886492a714b45da41b7836e2d3a153c953054e1f7a2f7c19d0bdd2be6005800f00b108861108af898cb31946338c69040a286a677c495090612fa66fc02f16613146628821f041a2b42628c9fd040e2782110cc510441253e5a4894f1481088611089df040e27ea110c21f0441326e0218864988b11fc27c47c5890e371238ecc450e3a1f1263acc7514fa0e4c5374c75872e0e545df41d5813202fa0e7c1d5039d31be67787a08487090c3ee4c6798ca081c6344221841a08845674b839706083410f89548a3f126c1a4851e989f2e7c49ccb950652260249ac935064624e261dc329064a30ea496c203125926d61c98387136930e64ec8a4902722baa4c5c20912a925c624386208f9b2cec52c8391168d07560ea87cd1c1d25b623c8b4a92a70a943d041cb839625b239cc8530e72259c4a981c112b51ce639c81cd036625c239cc997036e25ba391c72308f611f45df41cf839e262c61c8956839f073c39c8abc839f073c0da8b52989b262c0e68956988b31143e24c4994e629dc537856314e931161c88399176d213e005884e9873073c0db896c986726345e0c957040e25ca5dac49508fe12fa4c3cb63175e080c576498590da0f8a402c8051316261c1918984900b2f041938329176912a625484a710092e0e49682071255253e1028b82927724ec4a7896885e7030c1794bd988ea30da590cbbd17860c944c6431386260f7257fcb2115fd2e165768b63040e2f625b2cb5d040e2b8a5afcae5040e2d7a596c3c507b92c866278b6504062bba583c20918a22d9257fcb5b1762081c57046fb8ca21bea3ddc3e50f760f8a3bcc19d0ef12be65178b77040a2c7216fc2df0f912b1e06c837c958b208425286fa8dcb129429546ad95560e3454e42b985721ab43724801823a101c400471d8e3a29d251cc325147114a632885288def33e437b8ce0956b0ff41c14a91869a0d7219bc4dd068a0cda544c41d0c252a1e24981de94cf0ebc1f247b58842185a16ec2dd0fc1106e20d8c9885bb0b743e4474d8122023c3da46db88421d3436d8cf48e83291c0ef4195832a1d02327c19f0c9d18fe31f80128fdb03f43f64a5b9c461a32529c4190c25266e4cd83251801291e01580568db718cc31586da944b059c1d78160943f0c8c3b549f987760f9231fc6410c7e034c6b44745825a1d124facc71052d274e08583e2938f042c15749bb880e1f624bec5790c25256604b80489283137c0fc492789061a8a46ec6510225235e24d8318909b05e466f481f812e041c02447ab88b61eaa405c2a50fbd1fd602480128ef306543bc47b18c8218cc31f862b11321a8c3d5c45d0a3d0dd631986390ab20dd400947a581360d62366c31106821b3436586df0de62564673471180ce01940c942238c8218fc11682228d7b190431f852306ca1c42022c04506391a6e2c083110d7a0f0a219c067086516963d289688abb137c0fa44cf899e07ec1098b8317020c9c4be444b80e2064a11cc141011103d607a85a50fb903d62ae82390f1203d41ab853100960f8c0ef850d0a1e) (q (ReplayFast.packedGroup 6 0x9d4136832d11f1096607f825b022e15bc452887d04e2033c6b2888518a60aec198882d10ee083445040ff8532045c2b78c5f01fe166c43e8259110918d638686d30d6918b6316863510b209b442e463584e609e4470462d91021b8c425425b84be096c4524439805a03b2204c40911f2098446f440984d209ec4694403887a10fc06382f50fee219a19ac43b087e172c1f14003866a000c204424b8b7e33a20c3c5cb0569045e21d87db022e10f40bfc9bb0ee1045e08b843d0f45045e08b8e8310160a6431d843d08060a8c2b68b830f11045e21e87a3080218d4316817f030e045c30b843902c9045e46d8e83080218d4316843f0c7610f422082d705ce224c3eb87d90fbe1f242b686130e6a045c3c48b830552092c3dc4117887a1f6421d843f088206a444783e900a2045a449c43d08071f6420187d4880b1da420287628f471f6420287e08f371e8c202879a8fef246c13f8892818f1fdc06388728fef1fdc46f826711493a16232845f09f13a0e21d844106b138960038e248a970e042a585d30c2d327617c843b0cae176450343f3860e0c140038c9c87e30fc41f94d218c963482740c1dd00b50dae061838f06d51cfe1d0873e8e5312042e0872894ff09fc53f4e7f9a1a0aba73ec9d9141209a450e4e7b97462b7c1348b869cf3170c0ee4e7794fa29a41348a48838306140be81c090af011c42b4e759aa2058a71ecd3f02c5139603a84e503e92df609282e716f9374e6f7833d09c2186257acb1f04d62bd2671c0a30025318e6c880be87530ea46e947f589321fd25aac5d70c2908e60338238948b14ec396c6390c5617321d3c3a719c51a6e0cd804f0e5a1a6a503c49b16a927065228c628623270413f8a06822f1f6c3eb87d3033a0c4408b4a378422084c51b4a458422084c522496d92da2b72525c2b3053e149a39ec1850e7915161c3854483670b5c52541b1836206ca544c5d71511345e2408d168447088c35e4c95825232526f4c4791c79235623e88d487630ec46f448b9887622e2739c0691ae5024e32480928d7b137c35e403b8a9600ea0dfc1cb157a2b7c0df895688eb11d427744c5823e1312738c9f704062762737cd0d07c5382e70582e89cdb34341f04e6b87b20ad2734c5cb03b51bd637a8b1c9c0f277c0ff8ace93f707ec10889fa97cb306c58c826917c933fe2eb861699cf0f2c18f46dd8a2e08ca365c1a30846058a1a0c3110d961b741a0862319cd0f061e089da992b093416a4c5785a20b34271859c8b7716bc2dd86448e17381c05c8c95008200fc3854c0f8a5e14dc2a44bf982f6060c21282e702c916262c4849e94a3315c5d949a18bba17845284841908233fa4cec9a1133a0c9c60749a1864a0c8c4d04a1f864e2fe2123c6ab143e091a4cbc6591a0d264e4c98323132d3016192832918092e0e32c84b90b99072e0d981ca92772e0c49d4e678c66185a5bfc32916fd39962c682949cc718c430b472f8c9a1cba400c0e110010a1e15082869cc3109c1dd45278a4e397272fcb5915be081c5d04e5d96b22b7c1028a0a8e5f12943974e5b8bb2185a72cc35906c62a0604d834e8e7b061c3224545805211f439e8544907f163414841c98a6a13e20dbc1c9036d074e540883e823b194408e80e103a524b6498892d1255141e2838528936f28fc4db80ab17ad395e0c0817902c91876052861c8eb7194c3ad853a9cab116c23184ad112d2c0e66286d890cb161402188649497292c13d883e94972c0c52f826514952c0e131827d1605394e30285f90c8921966628865046a026402d4b0b86860c0a4f9c54f07011abe1e283ba880f12742cb8dea87db17ec56441d38332101c1f641c98d5e074c58541bd839206c40de41c993e607244ea43f387e60eea4b3c51119351aae4b386aa9ca3288414b4e4f89aa135c3224e4d9c9a1eb20bac71102e939363528e4b81ea357a724ccd108ce136c1194e4789aa136c67247c385361f0a722c54b0701327e2b2856b08cd0f066628c84822f03f408b8c9f0781390e26d8e42837b06f44f54b0b8d5e2afc0de8b0a8d5f07243574e43819207cc03682349abf026411a41c383860c1a66ac4db100d2c1e32a8d06886b0b5c66a8435160d1bf616b86fd041e23ea37ec6fd15de086c50d48f19722099c53e46ab91e22caa15bc5e105a9092e12582b70d56357a720c2ff140a0ce271fc06f068e0ce25f3c46308be12ea42dc85b06860c2400380091be20c72545c48315752a06134827b04fe2a0241fc83f04ce09e45f3483f952e098454543b9877220fa71ec39311a134b621f8d2c9c77118c22f84c09c2f0e140788c749ab3121427c4d0d8216334e2cb829698a3002470d4b7d834205925a7c18105a125b61358af0889707c40f9801112d906d60f8806d089506ce0d981b51301072e0e58b4e92db119412a829092430ad414a491f89b20cf2483c29b0f71241625884b708cd0c5618a819291e7356403d48f192ce2fa41338aa091ab11bc4b644bd88c2117425e48c788b60c7a462c46108ba12ea45cc2fd0cba144c32248b59a7e058244bccf50a75217e6288b7d1652081451b483f918a217c48288971bc2086441f489790be241446282011169217e462885f1bbe07f445a488780220024076485f91e2221c41b890710be0be417d8d6511a921a62df8cd28a17320445341018a16) (ReplayFast.packedGroup 6 0x80458e868516362b04588832912c508f63d681bd03f6084c5bb8535042606f40fd8b7713f61a145ba8ac116de089619480b912e906f610781fd042e08540de8adb13ae0894140823d0afe12e443e457f90ea21f423f84b109f2135426b825c847b07f410781bd042e2b6c11e83218a6a0a1623f8d4509750a060fe820f037a085c56d87ad0a6a08f6112821503fa083c0de89d7042e2b6c56c80b912aa2b041948ad0844b1a640fe820f037a085c56d853503ba1a120f7c551010906f60f78d851bbe136c0f98873047a0d542d18225037a089e25c81dc844b19642ec84f30b0e0924190850f1b8506f61ab82810cb20854107828509fa192c23f8485037a17344bb89d50f021e2c2bf878f044a089c36645a390e608f41aa81ef09b607cc6c180711b0a219c07a888101ea085410787e50b4613f432a8457085a340c24b85950b2606f43c2c7850f1e1e04080878a847b07bc26d87ad047a2fcc27c423d83de361426d821510ce083c11e85a309f108f63d7823d0fe521ce0f784db03e6360c03886850d3221cc07a88818a660772439c4b909260792299c4af08fe14cc21684668b4711fc24289eb0b4627ba0f7c217041e1bf444e813f0b3a138c43986fd0b3a138c09f8867110222140f781da811310fc04441ef80d207c42ce802b00a61d140f78c56910b1bf4034890d03b507be0f78c6a910336f434c8217041e227437e85b510fb02e40f248738f5a21cc32c88778b6a14ea439c87310cf219c10781fd042e08545668b0d1b0a2772439c2a50fc9219e58281fb042608445b48bf51b0a288a423c84712d911de23b89ed08d627aa23bc47108ee2902431c1a1024a058a06ec18303120372430c65310bb32f4309485984e609dc57841ef849a07bc009485795e231845ee485593d22d14575484b8bb60fda423c27f11e120f65af8bc290732bac5b0820717a920b62f88da31741209e22a8252903309ec1308bec8d8720643618a3b040a2e02361c207043e27fa1fac3f50e791a462ed83fc88b30be44d08248800711cc26483e90a7e1a4422c86c30cd2000a411c27904f629f240cc9e311622cba40ac12d194920462558d908fef22b416747c7834210fa0e9c1d315ea293a39bc4871c911c46016824b0dd6004c09a805f00f506ae23e81aa8e173404119436b8a7e0daa375c02d04b11ab635686eb155e0e4c54d46eb870e0e2455046ad8d5a2aca371c07103251b5605d843c8d6b064c69f82588d1728645078329064624bc64d8a108c8b14e412440018002215a31dc001140d18b60008e748c4b000438545ed8002303a2ddc0010b7517a60008e2a82eb00040ba45c78002393a2e2c00113e517060008e52862b000418a45b98002354a2dac0010b8906d600081b48b5b000471c450b8002142a2cdc001158d15ee00088188adf00044cd455180021c422a7c0010a9d152600085488a87000460444cd80022a0a255c0011045128e000889888af000436a445580021542220c0011b0d10fe0008d8e887b000465a40d98002036221dc0011aa110b60008d2a8813000439b44038002150a1dbc0010b690cd600085c6866300042d64321800216e2185c001196509760008c8884b30004643424b80023202124c0010c89064e000819283af0a640eb88ab18990636000854f1201045e0008141190d03fe00088570639031e2a684a2806f118c22f84be8043118c2bc40018002045c2b78455006e031c08b856f0806008407f89230b961f1c19188890756070a07fc1170ade10ec21f88bd018e0cd407f87c70646008612582490d162bec3e3818d00420ca407f424b822e15bc21f844111161a2c57d87c7102a0ca444485e90756116c1854249806e218c13f8910831b00dc413827f102103fe01b890904fe218201bc2490003000408b856f075a000458080c6800303fc45288f904f200dc46f8873019e031c08b856f075e314c49288470b96000207fc0c7022e15bc21d843f031a221413f885d01fe221413f885d022e15bc0008b7b1079063608b856f04f609f4425818d000212ac416418d84f609f442580c7022e15bc21d843f01ff172c1d783de818f03fc06388ef031a238413d8880831b03fc12c88eb031a22cc125820d1071092e07f8881006e233c06388ef04fe21640678117049615ba12cc0ff022e15bc06388ef110209fc3758858831b03fc06388ef110209fc42c8037119e0aec31d818d052a3592125c3af18a5031e07f8037119e045c2b7818d087e18ec220854d04961f1c14a8c5f04a6003c316860f018e116c244832111c60c8c47240c78a9a045c2b783ad0af500de063826304c203fc13288a51102045c2b780370b820eb46744037822e15bc21d843d006e00041db85ed1059031e07f825904d6031c470862511f1031e12c80c701fe09ac4778249822e15bc3078a94818f096406f8249022e031c2b74259849203fc08b856f04ba096442c80c790aa031a196c0071a49097612e84091109097642e80ff099a2382125c117049615ba12dc3af114d096608b856f02ba115a125c3ad049503fe14c818d0c760a5407f82990c5a045c2b782590c1e10ec21e8cc9075a16fc216803702be09cc12e882d10fa1534424825111420aec106887684b30964452827710950966139827510e503fe14c863b031a0a5408b856f087610f407f83af04b2))) (q (q (ReplayFast.packedGroup 6 0x32744818a26913b223c27e8a271a26240a44ccd9503ed224e0678826911f121c27e488b844a136c0de888b013208ae1158234911735e40de48898b0e0cd2441ce8504a5220607a82348fe70eec3ab47b78bfe1522112c1bd0e3606f41128d77037914ce72384f8847b00cc04242259c8e08ac67242018516209a0fec45709f906f63db823d044a06f43f988fb040207f410b8adb113a04fc2ce806903e2138c1db853306aa2204230845d098207644b4832511162cba366c4910d9a03fa299c201042e1fcc112823d037a23ec0fe8adb0b3a118422e813f113a138c1db84c103b225a403481f10f6e14cc440cd0f165114ce23083250a662cba100c2250fe623ec3db823d037a220c58e8201159e04fc2ce806903e2118422e84e3076e13040ec895d11020d544448461064a2c4c445c3190a720f2c1854881844a08f40de87f311f62c741008acf0b3a118422e813f1106138c1db84c103b2257403481f10f6e2204444cd0f162122062308325162614ce29c853306151fce3db853504791ede3db823d044a06f447d888103fa085c56d889d0fe5220611288fb047a06f44418b1d04022b3c3f9c13f0b3a118422e84e3076e12ea3dbc23d037a1eb40ec822508fe22240fe88811b0a2b044aa87f3064a1edc5694889847a11fc0de87ad03b208944ae88811b0a2b043f9832516261ede24c87b69103089411e847f07ce21f23c0c033127d08f6112823d11f61e0444081fd042e2b6c2ce845d1a221a82440c225047a23ec58e8201159e167422e8b1b0f022574688832916211e06112823d11f61e040fe821715b602e43c548678812015a3c0c225047a23ec05c8225047a23ec58e82010f162b3a366c1251b210a060fe821715b508f611e82250502361456087f310ce08f411282811b0a2b043f287f2847b0a0405c823c850308f4112828110fa360c00487811c361b3410a892b06522782366c6cd0f0308944408215037a21f46c18ddf00da01c405e81930012386c4f084db03e600343c085370a5e0d54216888915920c7419189e29113136c0f98d830022003437b84571a060a2c2c9810c8f030894440821510fa360c0048e1b13c2377c0368071017a064c26d83230f02278a440c22510fa360c038806d001a00246ef80bd1c36064c588888106aa0c8c5898885879a0c6a440c22510fa360c0048e1b1622377c0368071017a064c26d83230f022c4a43ece0703fa08544eb423d844a08f46c28ac10fe620ec3f2886783fa2b6419489549077124c487423d844a0a0411e86cd03fa08544eb892b1b060ca40048e1b13c11b3611289df12ba07fc1948acf162231446c1423d844a08f411289df03fe1b3456747f3962207f45684281963608544f5423d83fa085436689d6844b06f410781fb042608441128281047a2ddc47b8a2f027e1674034846108ba138c0f883b7098212ec0ec83551346343c29c8c1106160c9460b83cb0631168e6878c10847b08940fd820f037a08f46c28ac116de168c0ec8975064a2dc42e584991c21168e2d18224847b11fc10789fb09b6168c11e84f88b4714d43d64281844a084410981fb041e06f41408b7711ee28bc09f859d00d2118422e84e303e20edc26084bb03b2268c2308d0f0a7230441858325182e14ce1e5831f000e24fa140c5a3044908f62968d8309b6390c0388532844b083c1098225183a08f414080b9134607ec5bb859d08ba21f2112c1fb041e08f46c28b7515822dbc1128281847a084c0fd820f05022ddc60e859d00d21174688878f98220ca448789a2850307ec1078d8515822dd45b7832306522dc44ba8043050108f611e820f0422084c51789fb1b06002470d8a27145a1e3c19489308f1f083c4fd8213042228bc6c180710f1e0d540048e1b144e01b441d80bd03260c8c51483cd0db11e3e1078211042628bc4fd8d830012386c513807100da136c41d8323065228a449880bd03261e06661845b09f108f61078211042628bc4fd8d830012386c5138a2d0652124c49841bd8f02076c3f9823d10ce1674271813f0f1e06f444188848fe708f4433859d08ba1e3c0de87f31a222c42433c7810f1e08f40de88fb1b06002470d8b1110ce1fce3c781bd0f021f964ae832916351e063c080b9047a1e3c47d8d8309b60024006807103e61f9423f80590fe613e23f2c78f037a2c6c0ee823d0f1e23ec6c18009037a219458983231c362c423c7c23d0f1e1f9444081db0b3a138c09f8de1110b16d47164881847a1f942ce845d037a084c3c78d851346307443ec32910e7344460847e58f1e084410981bd145e1f94433c53503b61eb23f2c1bd04221e3c1098a2f047a360c0048e1b144e24c41948a2c8f1f1e0405c8211042608f40de8a2f1b06136c004800d00e207cc3c780590fca1fce29685328fcb084c0de8211145e08f43c787af88fe0f9a3c7c23d042606f41088a2f1b06002451681dd10ca28a41918e1b144d1e063c081db0d091e0611e878b0f0208f436688fa8f0308f43c0878b805624fa3c0c1bd047a084c1088a2f0d9b124c6c1457f84ee2c7a11ec23d03b615fc36681bd159e07fc05c89de8aff1b340de8acf04022c742d1857e8d9b08f40ed86cd037a02e44fd46cd8afe084c0de81fb16ee168e29a86988aff077411e4281948e27ea11ec1bd0f5a08f45678201163a14d40de81ff13be) (ReplayFast.packedGroup 6 0x23646998c8a91df194c26641a9841e01740d485fb11e213cc26d88eb056a06dc47748f1841e05c23afc84f0d1909062cb83e28353017426d820f05d60b0c27d84fd0a26121461488ef04821d7c0d482a311e20ad43ae855f161d23c632c84cd055606da477c20f0f1123ae28982fd0cb2161c12448d391a62782472ca33146a0c9c49945258a4a2b42445c9e303fe2b4a107c20f11161c6a471c3950d590e6635683991861238658481fb0fe638a449548cf8bba119a445c05d119e083c32a8d070bf6077c32a8d0709e6136c28982fd0492161c4458c291d01237e696859308cd233e02e82eb058207ac17888cf03be083c17e8cc5191a05ec0508a4700ae002c6dd862c91b711940fb48d393c60c8c4f548cf9852083a45ec87107760f1c1f148b386520c9c6108c270712308a458c4870cd90dc62ac80d906e20432456c453089a0f4c3f248ab8a9e0eea44dcc9f0e5918fe2a7860981b20dfa2f7c609049116ae2d58395072e30022d5cbfb0732302a28bc63b0639107620e8a9f129a0c94551441d883a0ca41918948883b251c1938a9885df16542c8846682670f1c1e7819305820bbc0998cd9083a0fda270c5db02560ff2222c4450b5511be32985b10b5a327a227c4e10491083e1078d7886eb17bc6f2420f841e0772188ca371135083e10781df1c96276c029809905fa017415489b11abe18e4319804b0a36145c66883750342064c188801103d60434175824f193e0f242ac43119abe012c66886330c720264029805505fa15f431f80d906210dd66af804b19a2145c28d8633198a276c02e82f105d2327c0f5880306ea113c17e80990afa0364029805500ba357c17886390096146c28b8cd10c7e327c2ac444798d617c2203c39d042611ba188c5c30ab108c62d885bd0491085631a86b2841f07740ef87c503be01741188215055213ec2fd86110c1a083c01f8043088e08bc17382bb065a091a107ccc500ba015c523800b005a101c64d82471952093c10782bb0621101e17e86f48463077c07a823100ba228415d82c3046a02846af82fd00ae00b427d86070c1a09241578407048d22962fd86f49143390c118488b855e08c42ca85911103136c233437580a601540f582bb0afa0dd408283dc90fb357c319863900a6015404c82fd19e602dc2be863f01b21562439c01102191fce56c81ff13d504660728118862307ec10883108fcb064c1f08315021a03641dd479f879e0f8a216c441029e050c216478f85821e2e03880c88f0317ec30382488e0f0abc37ac5b70b920922357cd9503e91a86662835a8403195410084568d2b346c30c466383021d140da45a38c5e190429d453d82aa068c1f186af07c913b6084886a88df26e461289ab064626ba1dec695077a2dfc4bc43bd86460c944bd408b811613f2122c99d114a3032121c5c70b8213f2115c91d121508061008ce0842f1d4c12287dc83fb1cb46de41bd8caa14ec02580f519ea1594396417184861e7a040c6530c29017602e81fd077a08ac0348081042e05c4487895c82e306f402e81fd077a08ac03481710102085c3c08b1108de33141928b131c1a126418c8361008a0f5c440446f921e1f92040c1fd077a08ac034805d122606f402e81fd077a08ac03481710f0211bc5948cc5064a2cbc706849909220d840228cc3000e111c229843f010111be48786a082e307f402e81bd013202e46148235009603d4688846f042e2c440b887e488df07f40de8099046a012c68880f5185202e41de805d0d4205c67348170877b07f402e81bd15823314679846f0a7a0ef41ad8085010e14d438d8c8d000e00c466a8bf9073a2b2418e446f985208521dec4fb06c60d7404280870346109450280a50062395c21f8cd485a318c431385cc850305540a481928457017414086f4844b115c6578428842b0264723822a841f32c43f941fd837a07f461481bd03fa026402e88fb09da08d20fec05d11f621f426d81c9041e085402e88fb10fa136c4f581fd12560ca44f084871c36223c1d8830509f200241d585371cb603220fec05d041e08544f588fb10fa136c0de87c513c20c8c4f1804316062ed41e58cc51c86344c0fe835c841f017447d887d09b607240de8cc500ba23ec43e84db05fa2c6c107895d0fca0c9c5888b13090e25c444782351c86176427c80450a6e18ea107c05d163623ec3e28b1106462c4c02181bd198a0c6c1de805d10fa23ec6f68b151636277c26d846f1ade0f145278b1701860e3c33186b30da618d41b58b190e0e2c7a0e4c47f039101760de820f03f6084c1088225145e2ddc034878f00ba026461482351152012c07a81711cd218cc01580b700a61d1431f82d080bb1e3c109820f03f608945bb8211145e06f42d18cc50f16268c1928c1709320c747068cc3008a001c223836100ba114c21f478f8426083c1128211145e06f460e878f013208d4025888b10e51e3e1078225042630740fd8b77042228bc03487810f1d222e19480b9134510b60868192844b0894216888b037a30a4043893f00622282383c4850e0d22866468183198a30a4450835a914b3054194899e9143068c709489d97ee09fc546442d911614d41078211037a222c64680a10306331411284db1c5e30a42898a2d0a6e10b41ad889d12620c9c1948a29144e0c6c1e98d14913b22742798d031b8a)) (q (ReplayFast.packedGroup 6 0x201c16082bb0426325c1f183e10cba128c6878351089a21a41dd882b0aa62ad2109c09d00960a7c1098051809e01443a34171813a1612056c2ef052d027604e804b042d02760d484b902e202b40ec8c8d013a243c0f6c80b0be102b60b882fd035212e407a86a10cba01740ed871b191a02746b9824902f626c425a80ad05ee165c17781ed05d20bac21281631c020f8217bc1a903b612e415740ad85fa03d432e805d0e36323404e8d7304920d44642808d0532012c0d480791a1e021c34989151056106c15785970b220f841c183bb0ab6012c0d484a10d56013c0cd80ad0cf21a0c3958d7505ee1fb2355c75d05ee1d5436087588427256c10989988d4305c402586a08c8b1524455423b8c8a0f8c2cb82ae82e308ec025c6ab009605c2355cc2900961612338c10b1a1a198e4a881928bc302c4125857c8b4b06341dd459b88f211f45ec8b4c8adf12042fb856e8b1f12042a485748a6701ac1a7451b8ed61aac192867089c30c2c17543c187262a3a188c5c709f104ce23f8ddd1b02181c2fd856e8097012c0d4847f026614cc2c74239806208e2025c133035217842c782fd0132169402980551bc60f046628d5f0622012c07a851b0b7e27041ac81a507ae0f643ea88a3071a0e4c27088550b36084c62045e1826606a42d2858f1abe012c6688d1710f916960d48e690b49177673985b48b4b392c2c7c1331c411346462859c888b16943a5810f0889133e2ee85e112090dde4018334826706a425c805d06ee04cc0af835707c6343c0ac81c1028e01f403f810911e104ce0d48535035212e41ab83e3035212e407a835707ca0ddc42784b5095e017417482f90a720d5405d80b302660c2c318879f1c62139c478813119810c2e17c82490616233a099ce7300d204cc12444478c6225321bbcc2903520ddc29c84b901ea249402e853509a21fcc124835707c6165c1578446880f2ffc4cc8325180d0dde1ab81a903f612e40ec85f1041f0f8c55b8c6a83f714d40d4c1a903f61a1410780b9080d083e20381fb1b2a06a41bb84d103ea11744328dc5041d0dde0fd81a9080e21946ca8d83099d08461968d6e83ff19542c7824883f706a411d8407017207fc07a840700aa244402e82110caa14ec30686110bf6386c1bb86631bbe07ea331c3570a76015470d80b504920dc445e80cd08710dde07a865506ae101c05a805d0a7617ec308860d03520b9c69381fb04920dc40a188bc842306a410884d1080e24442d180bd0cc601743f981ff06ae0f8c05a8193021603d43838407122202d405e85a309a206a43318193021607fc223421183fe03d420389110352017410887f31b061e3c6ef809506ae14dc1b8c249017a1e7c0c9421180ba0bc44888537122206841aa81ff01ea101c02a805300ba02d41ab8e1b07c607ec6a18cbf032601dc3cf8735195e0baa0ffc407017225b40ee85b70b860aa44888659080e015402981a900ba07fc3f982110b4636f4650875b017a02d4201804b0d7a148c2ae8cf511fe1b3c0088371085621bc1bb810c842324440d4840700aa19640ee85b712da07fc1aa805d0b8613cc6c184f11bbe349c00883090d9e25a417380ed048d07fe203805d09a213cc2fd830903f609244b384ce83f708440fd81ff0c85084643a8211105d25b60ee85b70b860aa44888659080e014c0d4805d05d60bc40d088ff017225b247fc30b05f21fcc0fa82bb06ca0924008843f009623fa4b6c05d12220d5417582f9080e134426789698cb2014c1f644cf89a2101c3e284ce92c7350c0b1495580fa35023f9c4e30fe5253627382ee9293034c413488b8e8a04240c945258bc6389a267c4cf0a4a0c8c44581fb042227fa4a3c10b0325248e32a853a8e971d2c5b681fb16191d2e109874a85ab04a40c980d305a924362a48d7c91ff04341e4886e90e7003443948e187960f8a469c1930ea30a34124458f8c760c7c2c78d02858b0b143a88cc68a4b14940fd821113f91fce16181f2880f06a4203823a899f1fcc0fd82111405101e267840707d6213448888d306ae06841aa81a900ba13441b286bd08c214ec02286290cb2247442688fe880f06a448884cf11a601f403f805d028e168c4788355080e13b448648d380ba2444267835511a6249429b891d109a12ac1f681a907d602546c188e091ff0f8c47f83e507a20e9448948d39222133c1aa805d00f201f403f814702b22b0441488f1080f13b420344cf922206a402e89471246012c28684cf09a207d4004800d06122ed446944cf80ba244449181a9027e36445da84ce928f077c488852f00ba0bc417484f309e2115c2c3893585de0ab4499c1b70f1124c632c8a4487db145c1f6831c924b05f40c780be924714ec32a82f09237000418f49138342058a488c1a91c41243648684ce880f06a41ce840703f636141de490d8b3a00cc22e8308921718c415f82968b4b16941098d6c8bdf17f42f748f1817602cc0c941a991e206a438d48e191c208440ff87f311160c9c4aa49098a260bf4481c4f10caa13cc2fd88f785de0922472cb0f15e609ac52648d391ee1f8e4728935065228e210cc3d700020c6a107c7e30432084c46941a9920623c40d48d070cb218a4289820f12120acc14f85f0921308d40c48920920701a4107890f039e1e22480c3e311f70aec68648f98482092247bc2110432) (ReplayFast.packedGroup 6 0x2482355c0890caa13c427985fb05f6022429788f68d4300346c1469780ba1a5c14f866309da0224159804b189e2b044588a4a8d2f02241ab85fb0cc613b402e86938566195402e829f0112012c4c08b9f11860f8c1938b97079614bc12445938b26127a1fec3fd07fe0e7c1bf4545972a2e645ce8b871736151456f4671943a2bc41028b668cc702e4044852f017a02d404483570966198c22f86930ce20f8a349c08900ba365414f8c291b061a4a331c08900ba14dc1ab84b309da06a412486630cda0f8c2cb8a4a8d270ac4293466389e224d22d1cae3177e09a45c5455b85f2064a276c5350111138e5b48b05040e2fd2256c207043e280a205c409081512465b6820317e91226025855a8583138c0f942ad89c60922110c1a105e10226044865906aa012c11080b901760ab42d18d070a76143c09f8663170a2bfc160832710790ab611080bb017202241aa804b1a1e12b41568aff0b4e10d42f8445997262b7c10e8ba0855b0224110853105590b061608bb4886b1244160c89f01fd0ab62d986591bc211642da84e3100d08866328221055a0b02189c48906110b06044865906ae088c4268d070a76143435e855d0a461b3c0d0800906260bc2156c08904460b0410082ac85cb21ec4f542c19ae638643f942ad8a6216d2148c001110a064a112c2d112ee150a110c2010446022432c805d18521fcc6ca855d10ed080602588331196087c43c41fb83f60bec3f982c111a507ee17d81f3036a138c3a841ed975e260c1948ba483af10d4110408983f6022433184ed06ae017434b82ad0836214c637408989da08040fd805d0096022435082b5011201a405980bb00ba012c34981d703da089414886ab05ca01fc638843e8d5736d432a84571a0e1572148c069115107b62d18db503da0aec14841ed83da201a350c2ad0d26075c637469393022e5c1938b9e89db08041ab805d0d2613b434bc3e3056a2ada349c05d1c5a30a42ce455b8ab62ef2331c04b1865022603480b301760d54614808903ea001c230831c8be3012c41e8b210ab60c945e045a7809622bc465820710f1166624b859889db0a7c159841a840307ec02e884d04463194100845d08ca38b444b8db50caa0bac15d8297039e0ab4637882c840307ec1ab805d07c6319411182b5040220b415d8c9718d5080617488f503e507ee05e80b501720d5c02e822318ca07ec17c82c103260ad4276882c83f702e4632822300ba08046da85a305d62c1c0fd44ed93a60a7a100ce2d113102260348dcb09da022202ec05d04011616536827f1765080610081de844b2ebc4c18327174d017629a8c2900ba012c57f8355044a372c6f084af040202ec68786cd0b0a260c5d28325174d16160258b21043a255c572832515c50896100805d07da088a100c0b90b4e0154029805d0446164425984db0b0a0aa461483651b06349c008807106ae196402580bd0a5e1f140c98201021a13f42c583d5090a08940798cdb1082385c3be45e195c209d45d945dd80962b7c1018b5885c70b84171877a8b23012c2c885dd0436082456545dd809639c22d3c05d06ae02e405e80b5044614bc29b84b30b4e0f8c686810b03261d1440e44b39bbe12ca2d3c2af0b0916460258d888b0b017405c82230aa714d40ee44e180962e4c505821b15bd10a627884f3197a23da111c04b0dfa2b84506821f176106a62fd84d709f9017602e84b903be02e402e84b903be014c21484b30446017432c84b906aa14bc05e87c5016a25a411382a9114a0bac178843f1292149439a85c3035210b4123442980ba12e40ef82230a5e1e3c6ef805d0cb2014c05e80b5032610a41548c290fe6360c1248011088b162c0864429844e0172135cba314d609ac5c3422380ba12e40ef805d097236f4632835709be196468385230d9e1574004831306aa00340088c851a9602f4111822705520bc408683d501e6258c21483c910fd0c4e2878d4b0cb2327c65082e70e5a2cc438b889710de1a5c189405d888a077c270805d06ae154c1f1455b80962d922a9c0bb0166154c15782f105d6042c21f45538a7214c415782fb0216165c68688f108ae2072270c1db088b02e402e441b8096397a02ec41b00ba0fb629a81de80bb106c29b835500a6017425983ed088a02d405e8357055e0f8c0858d0d0b4e198a259c04b115e362c419444583ba017402581d91016397220dc05d18c90dc602582f796b22e841068a0a835301540298d4300ee32fa02ec05d035208ee6148d8484271f7c6d987d6835301740d48213185214dc29784db1bbe1fcc1b2824907d60abc17884f305dd084e02e8c290425085e0138a488427136c1b283570fe61e3c6ef85370a5e0dc20d4c1dd00ba12bc708405d985206a41ab8db50b4601741f182af11f607ee0f981ed88060baa0d4c05d0352372c1ab82bb1cfe0f8a0d4c05d03b21fcc492853106ae08ea05bc0b70bc1017602e80b1901620b202ec1db00aa37840348dcb016e02c41ab888b07c5012e025821703f601720b8c189046902760388d3a80bb05c417e809d009606a402e86a50a2607b425984ad0cb216cc19a84e083db07b404e82b483db07b40d482130b9605c417e821303520274025805d0d4a144c02d88950d2617742224213813a0ad402e804b0352027402d80f50d0a225434984451ce60bf43528e2d1c76))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc021884f056a0aac735858d0b9237d4013881d104a049c0a1863308ca117c358887f09ea319200fc03b003e33dc3fa401f803e16dc155803b1b36371422f8af90f8a37d446582548077030400f803b0b86085201dc0c10686007c02d80bd016a0bec2e18ab707ba00ec1a9844d109e22141c788751ad609cc1ffca6f070e29d2060c34301820ffc3ea871d19521a4413543ff855603060608343003e016c3fa83ff0d83113463a87d487ff17242c682fb017a02d41ee810b0e2e1f5438e8c7507ea0fbc446863308561b0430a40c1803e1e4c3fa80c105550fd61fa87448183213c43182fb0686016c060871d18ea11341ee810b07fe3432060c343109e1e6406087fa87ff0ffc38b43438686007c3c9c5c30b7e24ca1a1c343054a1fd21a1c343094f0aac3fa43438686016c00f82fb07b2213c1ac8af907aa02f40218bb5063e118c3ca89330512095437a82c9102d11f61298794868721dc3ae8323056329c44528bc4842b2be462e86911155007e00f8d4f003e213c26183e5089a0ac410a84850af2153425488468563130c63a84a6803f1e4c67b8793003e2be462e82b1054e22aa00fc84f0986007c10ac4a911b1007e3c983a3075a007c1c2884f0986016c1a184a9177628645768a79178e2f4c5e6847d0602030c10a485998ba15342adc0d701a6156c12847f590b21fd23c9c84f09861e4a1a1c343123e223c181479390ee12a62548792919f113c19e48b184f222c2465cc650576088a458c267171122be32985cc91572b7c5358267170d13763828548889f137422744a798ce21da060c4a710ed009e17d80c0803f007c01380231385216642c8a4904ea29f2452c27f15c9227e573827f14e5226e13e8af091331cb416888ef0d2121de44c8aec81830a5c0168877018116162c28ae0897b12f4622489994f209fc5ed45bd85f616342e345678b7a159a3cac1c51ced1e4e3ca8792911f0d4c1b74343868637c447e488b8ca6185a444c2fb11ed22161ac83d90fa9215e0148856897f118422e84be90ff0d6417f8cc512820d3a0fcc12503f121f631c86330ab2187a43dc4e518c921de0d0843a871f2e54535838f173521d65718ae9071e2922432c4b30f021642431c47f097e1184622401f941e007c5374857804627623cac4a7094a1e52188c4850bfe0c42429c45b1a89213e02e805a908f29e457682671719159e2d885c70acd20f60bc816083fb12e40fe48399382215a41bc04b10711b5605986d49067012c5c242a583b2061a08cc2a5023120be0258afe86cf0b9c1b3482980ba0d62049c55f01250b6e02e894281cf0b6c07347f594d62b7c13f8ba28fdb2924531820513851f1e13c827b15251e165718bbd043e283a3bdc04b149229ec10f89c28ed729bc571826717151d765df8ae304fe29ba348cca70f11155e13d826515f9143e6388292883b10743b8450d8716238c61643ff8aae2ce438a43a787fe0e9c348432597f6300c192899487a31434287889a86e7125c24c83e507c604241e883730fe91d6606b81928eab1f7c2af87e08ea306ec3c44413802204b4209474b8cb217323a3c1a11c790416127810504a11bfe30d8b55085507e603881f8873330c41cc86ff0d5904063dc87a70fae04043e9441d81c210723a2c0d90b891cae27986551a0632f46964717817a02d40c9433991be09220e5cd1f076d071e32c8e54838b037c42341bb83622b7c4ad81bb157d06c60e581b1038e07144b7407380e60ce2383c07d00fe004a366c2bf0af51b0617d84270296251c1ee46af85e21f1c17546a185e22e4a349c5491ba11a3e319861886ab382c178423b85de127a101c37901d60fc20dbc63b1235022643182ea80bb022429a868f06aa022402e81b7040608ec64742039582012c6c2898700961a4c1018b5d065225ca349cae30652255a347c0890a6a01740448ac106aa06dc35e435791121a3a1aac0b900bb06dc04485910a5e390c044835509e61abc29a8357036e164426d852f00ba115c2ec858705de1a4a1aac0890d5e14d41aa81b70b22136c025888f1592201461486a106391af602581ec8d5f02240db859109b6017461486ae8d2f059c0b4802d1a7d198e09583f88bc708144ba420993d2082456b44ed8436080c50043f1830201dc63842cf87e237ba094c2d30252209c167443196e628ac1028b1887fb178c1fe42c585f631c4009819301ae0a5a110c011060506de0db80890d2e2b24331865909da012c11083550a5e2b0421882c50d7a1734124848503511af62c5831910090b160448697036e2b04218852f06aa0884331865909da012c2db82c4886301e421842c5958202ec564824903520b1435e46ab890a20dc3554221817206de04486970cc61964276805d036e14bc1108487116206a464784cd06aa24940e782490b161e12110c697044206dc0448697159213b40258355124a247435ec0ff10091aae0d48230836f022434b8ac90cc61964276805d06aa14bc3e280bd1b2a2be447e84b3036e171c12484fd090a0bc41758125057e10ec12341b786aa017433184ed0b1a162c61485b7036e1e1234bc08909e6198c2fd84f10c1a1964276805d0a5e23bc2c38dbe886310c4414466386ae0224331848703521a5c297808905f614dc47c46638d2e198c27680890d562b2402e804b06aa201466183190b2e) (q (ReplayFast.packedGroup 6 0x2ea2156c73d05960ab22cdc59b186d1f8e1aa82cc8f07184c427861a85cb24ec42f832905c9008622d80208d872de447b42c780e20b1c46d88168c5f18bc728861a8c5f18a431889d11a61189e3178d5689a3077c66284d0877b1184661439d99860d3a102c39d077a08143f1427591c60e7413a8782846708cc50288d6895b017425640598c62189c02c45df85ca24ec19386c288e311ac5a48473169511ae238846d08d62d321fbcdb119b207dc2ef83f68f4b121c27c862110a6386c26c80071a7112b63d280be85cb253c17284ad129d009e17d802693170c2c492492f840206d235bc6150d6e24ba4b1cb6315d907be2bf859082ab021c0aa81ee847713cc278823b085109861308a688b5b12142d641d383a6258a4adc2eb12b522c641580f2904f29b44588ae0845f08bc41347bd810e00c43de495d8a5e1624681438787260e1c5e84953870e30624a6c14301d916b674285788aeb12142d085748b2b16542d648df8a4a0a2c65748ad92d20cea207c40f0ed1204664f85870b5903ce01880f287e316341f84405880a1d921c6cbcb071a2f5a385c5870e951b96372894c81bb08cc06e870a8fdb012c3f6478580961e12214c2fb08511ed64088e24822f061408b46cd8cae1ed2281c6270a050c5e28c8316840312cc100422d89be08b2335c3d911590d5e4a98356886b126421a43a78bb60e9a101c18904050896096822488531954214456f8c0615ba001c3890005045e0bb81168a0b01ac6e945038c661b321fec13107f910c628185050cd509be3268c7c84db09b46368bde841309bc1048430911b262c4ae483d9a7e059a3e3c9690246289237bc0eb01d2004a1f8c3f1052515fe26d86f71a4d13b626d8d2706ca223437b40d784a6094406b8cdc84e7195c20c8cfe845b08b41b242719286237c48f426f89da10c2136c27304da09bc2bf8a4e84df09c41378a5e84e720f43e38b0f04fa2932136c27304da09d454b4949929226a24cac0d3049d1d8e1f4876280ef048c03b493d85f60a2c2e34929925624a413f893c932725440b1499194c209fc55e4391979629dc1c88bd689a7134c5d449879cda0aba4c2c3a5130926060a781430811197e228865e91ab002c55c471998d20f8223dc47b11aa2cac2368b268d0f0a8c0ddc3c9078e06ea15fc28b057e09222c1c58301f61a1a117c2f9049d05862858160837328140dc40a18e320284052831a837308bc22d81b892f70f4c6b14979816636624bbc183069d25d653b894b015627324b9c0f1036525c65db8bbf07122ee24b7ccc51abe0d724b6cd6b07163682476c1df0569098e13188b115b91a3634688ed14b5137626e857891db0334384c0cb11e108be50287091b4e08ba037c06f06050b26144828b05921cf40c9409f813e338a28fc5c70a3e09222c9c62b1ccd0dee3148e62862f0c5c2c9422186f60dfc11088ec92d300246ea49679cda0aca399c4a30e65258e5888be304d2304a2aacd6518da15546c642c983260b2440b495b84a206ca23dc8d508f611c461a494792b6251c4b346e58dca258a4b3cb231655258e61583891869256e5a38e23164925366258c2f071a30fa4a4c9b5134e0e244d645578aae2f9240cc261103209ec1c38be8928f0e4c1c38b4085a70b4c12887050bd10b4e169812903061c1444645578aae2d1c1308bee92871364719455b8ab6094a4a0cb19149e04e44ef47e9829610ba3dec14d03dd05260aa814902e91e0e3c18c3b184e0c9c61a429d8f7a0a743f442df85be1dc249ac065069d24ce1a580fe8d5b1ab4434492f997a185234ac6550d291b8e03686e2924b033c2bd492190d61a42488c69110d6201239cc73903c61e22471c8e3180a264a47fc3930bd6138a0d8c1db03621e2247dcd1b194123e6354853a91ef17dc2dd444f889e32da322c3d50c8a358a299c0650a65138e2718ccc8e9301743a442ad9bc20ab440348e397fa287c4c843f183120fc246fc06f0325234e3db85f30c76340a427c5d905d11ade318849e89c71adc23a44918922213c27148a58ad215c4233489d907e1a4244dc007063d17762ee8b92911f056c043488d81a6094a442cd4d069d21fe02e835a8f33088c2f0c8cb05d1074656a89e7041a2cfa0dfcc550bc21e620ddc3f5032506c60df81bb0362074243ac4a308cd21ae55b831910d6127414a4863931a255c10f892e909f082c10e8acc892312445864847939e1f7212bc0d304ad14a62848528907b2274582481781a6095222cc04b08b11e6662a8b92857b1e6418f4027804e0b12132c289057a064a013c011004e064a0e9c1d304f609845f441d39656099457b41b38366074a3ccc5e50c751d662ff85f311111d160c0883c8297055c0a58192803f016c05c801e8d5b17dc25146858b1a0b12286c153028e064a223c639088d13d622d8d088733226c52440d381a61d621c7c31109f50d0e3528c8d0d090a8e1cc86ad072e143210ac5d9094504b631e862f0b99007e025801e81830a8c3c44059890a171c2f984f6803f365400f4027852e04b4510401f803e2be402d80bd005a009c07983b500b210ec43c88c304ea233202cc01f005a2be421c80f30182016c01380b5017a0164020843f1cca35941da814317bd0306013884f098600ee15384a9173d009e00f802d15f203cc12d843900b602d405e80590082) (ReplayFast.packedGroup 6 0x7c4096842518f609d422185e7026a0a3c742835d104a027c35a8193001a050c0648593069e37ac23d821b0412105c0e986ed003a1f42147c52f08520aba053c101025a029c2e18843130d029e080896903e204b405385d503ee31942fd8590814f37f46b78969025a109413a84530cae185c309814303260a3c053834d124a0d3437a81df12cd029e1ae80a70a5e13c4279890311d60aba147c5350d7509d617d8e03055e0f642e58dfd047335bc0ef41f182b222c43de83b50c6e1b32096c2f90f7a1742080c1f10cae04b429784f109e60404067822f05f622242ec8924820304b402e81f109e613c429784530cae109411c8101076a18342f9816b0e7a059a080c65703e20404096852f09e613c45ef85fb111231ac0258e7a8473056445883b517bd04b60f881010cae109411c812d02b2190430b86370bb224945ef4239876a16b2096c1f11d0a1744412885302020c84096804b0472330c147423998f6202c67e412d8ba207c4080832118f631ac09683d312d20324293412d98d6214c0258cfd1bd6313a080c1f10cae0f641eb8dfd025a14d423f81c90b66372431085bd0b8e0bf40c7834f020104b60f882390bf618340a183d908a637f41eb8c7b0cae1734096858d062a213c0c487ab04e908e61ec8453084a195c1728239030a059c45880b9036108e62e381c90b9a121411c42e58b5e0dea11cc5cd0b8e0c44297869a83e3114c32b842509220f644b483670f6e20fc2d7856b03e20b9431381d701e708e40798709116107c60fb81f108c2137c17e833485cb109432b84910f6e20fc63d815907b2114c1b3884306e2241c172802d07e120fe16886128f6f12441ec89690cae10942df861b0c260d040ac85d50ba624140608370892312440ac80b08923195c212861b0c321a3c31383b50bb2175449283e1192e25a463581f70921190631c86410b260c4434747ab914e1c5c46a47119ae608b412446bb8b9604ca34dc3b50be60ce42dd83e08cef170c6bf4073998201cc0b1464b83122212276c4ed058e15fa296c91d0a13350c00f44cd881235bc0b142c98592156a222c655090217cc278852d0f6e21d21accca91b6235c21a0c61b1ae62d4a12dc4cd088908fe43f8358815f192c6908173015d062e0478509047e1a6a048c0910e4e0d0433b411789b23562065c0b3022e23c2001c04b017202f40c580b50a16007c1da81150196269423d83a5070a096c02980a911b2319441c878510ae0c042be86bb00ea19d43888a1513e2285c50d8a13091e000a38cc6cf0f291a16125894d0629083e44e82a6822b045448387aa822b045405c8c650e32007c10781d9156e38d405a805300aa02f4342883f022a02e403a805d06b2331454088cb0a4522360ce87da822b223427484a1022a228e02e87dc822b045428085091abe1e9a446c7190fb51eae00f81d9041e12dc05c805d0a4e0f9c416420f803e017438c80b9118a31140ec820f10591c6602e87ab118a311438c47ab803e076405a80b900aa080402581a50b7e0f642dc87f48e33017426181d9017202c2347c62b0d1d1aa63d584dc83ff017435440578e32015a050c4db0a220ce40508d8306ca00340ff834e8143028430e47998a9e0ce41c143cd889a21fc451421588ce08544034047879a011a395c0431add1bf6712848506ba13ec42983110c42339c1a746e5862e1caa346c3170bb5178e4d98005126d0e760c4835d09f6214c2c9839c843724b4446821b0bc513464a488b30dc910d642680bf013206d21d3c09718c50a1621a817f80ba077c14281df0d1a05fc0d083eb03aa025402e88ba82ff0abc26881df0d1a213448e88871202242c44382af0532319443d86fd0f3207d46868dad08ba11941d3817e9217357c31c8799052d240602e81a503aa22ee462881f83ea31920bfc17f0fb51ec6210861a8d1b134401880b301761a3408b819300fa2fc2268c1df0b96134236bc22f036513460ef805d050a0bd411181df00ba231462286d705ea134236bc6d700ba0d4c45146d785ea077c02e88c5188a1b5c268c35909a220ba36bc0bb0166077c02e88c517ce0bd41a982af0dae1ec42ce82c71abe18cc5a78d9e8f6301745f388c5188a0abc05d80b30c36276c3d881b30cbe0b2236bc0bb01661afe40b81b28b4b25ec1f042f58b4a077c02e82f508fe04cc2fd8621076d0bd62d281df05ea1afc2e584ad03420ba4157890118c91afe48e81a50cae1b5c17485d90d7d1b5e21281628b4b0bd4426891d0d5e0bc40bd8163089a12b221ac5cb03bd0bd60ef82f500ba172c1f18be70b4a0aba17ac1a506a610d4687805d0b962f9c4628133055e32ec40f82f507c2169608588ba85eb06941e982f50cae10846518a890166169217ac2eb0dae0bc467883bb00fe01f438382f518e20364485809906ca1fda45dcd0d12a223c2311c6231175231e4638308808f011c086491b8066344468e859f08b60f4c48d499980961e524a2c3f307a62512163c289058d253e686810b058f0b1c0c947cb889a31d2165c2a30f960b2a49dc10907b92386025880491bb0f2430448d78dea23820d6c48f035905fe0bf88d711b703843b846b78c2a1ada46bc05d0ee223743ee46158c5618cc30a485f857626523c5c2230f161642427c63b063d20a623189511b59158e04d882885972eac5d68ba50ac6))) (q (q (ReplayFast.packedGroup 6 0x3761ae80dd0006114c0798147038a02cc05c829102ea0ad417a856f03bd05d62e588e081e7000c229842501e6058a097c1f102c50376173806f0006114c32b842502fe080c0b181c5025e06ac06e80ff11c6101c2b788c51b3a1c7c403827f040e299207fc453005602e443340dd90d603fc148800108c6126c24e8499031202cc0328711063605d412881e1078a00ac06e41ab8986102c7268c4e825f000c21284530406058c0e2817f05ce01bc32b84430bce04d41eb812f0412007c20388e3064a36742df84bf040a201c20b86ed0d7206ac1038b6a8413195c21281c507ae04bc0bf806f041216fc25b84b10b660dda104c04b19f904be09785430bee0892101c14703e30d74079c18301e505fe0bf835c838b000c21281c082ff05fc1ec880a82ff0b9c00184250faa05fc0c081270242202c1eb837d054628842d78293120d05fe0018453084a058c27f80b900fa07044788c7103b61a42037c4250006080c0e081f102fe17ec32b806f08fe128c310825c80df012c03741b9813a058a037c20302fe109400181c103e217ec08084530cae01bc31d854301fe0f2c3c781b90a3d01be2128003040607c40bf860d0bf60b9c080806f0dc20712102c5ab0d4e0f0454941c58382114c742835d040a0f641eb8221041202cc624881703890826742816312a2091a102c35d0382114c10283d30412058c0908381054621b414e82af19f908260e080b3102e1e52102c45307c216941dd8d6701660362101c1f102fe0404229842512c21f140a3891d06b907c60bf85fb08a6195c212852f09e213cc44481f11582258468a878f07b20abc635852683e3000c21281c109e605fc2fd852f0cae13c4306806f0dc2000c22984250f020ce42c3820302c6060c0c681f0840705fc2fd865709e214bc279805d06721e042c3860d00de1b84001882b0f3207c673083e082ff000c229842502d205940c1818502460494487817f0a5e14d40f885f30b7623b40d841f188a6195c30b85d30d7d05fe212800302d2114c0b28125024206140c1806f0dc2195c7428641158205fc1bd897b07ea079e02582ca82ff1094001816902fe114c0b2864102421c1c7428123121e061472b81010cae12142f985bb0af20f4c2a1895882ff0d74080c00308a610940808165024a06140c1816906a60d440378e850dfa1afa080c35306a201bc3708003084a0b5c173860d1d0a04040c181210f1e28140bf83d30f4a25ea0bfce851a2a0e0415187fb0ec21f3c3fc84c50f650406742835308a6058c4b0882b12f609541c080e985461d5c3ca406f8006114c21284d918b2058c0b289611bde01ac1738845116e2c2c0e48715048d000e00180e9020213640378353115901be001810109b203a4229817f00de381419d8009040216e20bfc10106a23a14001834706a2040408b817f05fa382434c88c1119a097c13a88c282ff000c08084d918b203a4229819311ba22dc4b4833c825b23740c9410198f6000c080865705fe32e41738cd88203012c0748101025a37fc06883c507ae0ea44538804825b000c32b8425116e31940ac8504820334dc07480df0cae109422185e70c36200c30981590b9e18dc2eb85d3124a33ac080811f92e20e1c1c64101826a040420b86e90dda1bbc35c87130e4a047c0968bbd041a2d72096cccf1bd22f7208fc6d3143a20c45078a09106a28544fb8a1b08f215046e384cb08ea0efc2c08431094a09ba080cbd516c2083463940e9884a000c1da83a5116e03a42e886570202200c30985d519b208dc43d4101800610941da83a5116e03a42e8810119b2050c1d983d907a6114c48f83210e6a0cdc71f800d06a635bc100891f001a1f943c08271051a078415385268203114c212861b1286059a074cdef02b2186a053c1dd003d000e37086570202029c074811f05ce05640a1835308a60abc17d82b500ba31ec09a80030096079c096805501d60754354817e83cf0bec054805f12d202541c283b503261c8c14485a31cfa011642b88f311a1000e15782fb056a0114096809505b6064c03b8e430005011617d800b00aa03ac0bf80bf07c21714022412d85f634bc638819309561c5c37b817f07c20116010804510d9047e08f803100fa0abc17d8c710195047e1a98453084a059c5f080f38a120b6a074c0a70202114c32b842507b2170c6fe80e90c2e18dc07981670d2e2472074c0a706a60f5c08083d91bfa0c6c229842506ce25a42e58c7b02b203a4064811f040a00b405a84b30d09047e2e582a9003e0812074c5c30259029e0808c7b08a6195c2128275014e062407483d907ae170c2e58dfd12d222c42858c5b023e04b61a08c64823f17ec42788e081d3029c0c48181084a040413a845301d20c8408f8167006222c404283d3076a21cc1ce859306a20a4411d411f86420604212827508a6056415a84cd03bd03a605381810202047c07482ae823f114c21281670c360ed445840e9814e042c1f080a702160b5c08081590512342c07481890dc2195c21283b504060d74309880303ce173c1a7830f0f921f64109811f057103a605381010cae1094157810b07c20ed43098d3d1cd5029e212810104ea195c05383d901d20ed4096861b0c2633b428189bc825b029c1ec812d020207c423188251b5a0aba0f8c0a707b20c841da80e901d60f4c22983850202) (ReplayFast.packedGroup 6 0x2b0402e8067010e109c415865502a606e42b68cfb0c8906e602e808702f613c427986551582019c00183e3067217cc167853d069e0d6a090c8a50371027e25c83e480d30ed455280f10006203a033c0311b52027c090806707c6071c0438057029a271c2a8406780ae071c63c812100ce01940188da9075e0e94006866300d218941da83b307a61144229866b0aa20a24166808700060b7415e81e1048a14d441741e189f620ba0e3cc79076a012c0df41218062021204fc3d507b2027c02b87bd1c4a0d8c11f81891b9214c41a7409f87aa0f6402b8625076a00c463c8a5b029a027c3de80851c4a24fc1b1823f031221cc288834f0b1a077c18f83430e96073c56481e11a6e294416c8786813f0ebc63c8a5b029a34d41da83b30062122c0e381210e5a0b4449f823309ce027c0f4412180ae04840e383b3076a122c1d28a5b18f20f6401882370109091e43e834e846f053402b81e106c608fc437834e838f296c0a6814107aa0f6402b8001063e071c1b142338e5a0b441a784e703d31c2c649412183121ef2077c15b0c3501e631486310c72048202bc07918f607a402b86430096233413488c080df017403780ef03be08967128d6e81df01bc02b8dc1014e06c2037c06f05f604bc70f81b080df37842d384af0972384202bc05705f603bc34880571c0601bc473881b06520ee2077c057003d01be02b812f00dd015e1128dcf046608942df83b51b9e120431e803103b603bc02b83e5000615ca119c11503b508966e781dc81df00c407781b711a908860258855142e087c5ea421b8766353a109c06d0e2108363cd879c819b03344a64209850a0ad20f2c28503c9081e22a82c8840b205466e42038c1e22ba0f8c629051608ba0f0c55100d20a242aa41c5998a1f4a0a4ce250292021a0dcc08b0c2e13f2045c4d7011506de08a80a68357120470a418580962e420bfcc8500ea33146c1412f822a016a093c15312661432082c71510da0412091c58510460e62090c2490b76351c0b540ff8c2a248a079cd6901d3000c1f240dd8aca2412039c00306c501be6e781b08043017402d81b08007195c03780dd000600842df856b0aca225a010c06f01ba109432b86130006005668f8d4a8007000c15a806f01ba109401086571a7a184a001c42508a6000c06e805d024201bc01086570c26174c0798ced00e60de41498015058231ac20d4073884a01bc010861b0cae184c31b814701fe06c2010c0e901ba01747128a4700e60f8421284530006048c1a8806f0cae008436f831d19761b84722886d055e06c2074c07301ba0f842128453000601740918015024201bc0b18379030a06d451080e919a60aba074c80b06e101ce21284530006037402e8123002a0484037865707a61b6c2b480e902d2058c1bc85f7030a06d439e80730b3214ea074c0dd00ba0f4c00a83b102420d440378e251b96291c18d85f080e703741a88003084a114c1d188b700e615c403786db0242195c22382490bee395c3174015884a114c00180dd00ba048c289865705fa03a42a483b106a20484290806f01e6049c712812f1a7a323445c85170a7622546808497096a3744487801508ce0e1426385e700961dac2718b20825f0374289812100de195c29d8e2d1c5d049e06e800308a610940b181831919048e005800f105638f2079c0f310560952090c06f0cae109408dc5d9148503ce4c9816881d301bc212861b05ce037417e8ced080605fc38d40dd80de000c2298657084a03741a980e902d2058c2e8812301e60ec44018613103a35cc50286990f290436182830708b6226a079c003084a114c07481630242049c09181850306046c0b482d70ba203741a9806f0cae04341ec83d70d860df46768341119e03cc097410d8006109422980e902c6048409381690ba203741a9806f0cae06ac1e986df02fe31643ea81b7021a281434c41b7830a060c4018686821b39145028c4912da04320c5c7530f4e1f7c0c587dc8357000c212845301d2058c09181830ba2037403781ab101606dc2ea88a90a2a060c27386dd10f506de001842508a603a40b18121024e060c0b485d106f203741a9806f02fe3164079869905ee0abc4148657114a217422f897a8357000c21280e902d2174403786570dbe05fc632412f8c260a8c2e787fb0f9e1ecc34f876081e708cc30e40e981ba04bc0e2800308a61094074816500de34c432b868f01e504363fd87b30ffa062c3b040e981ba03a409781470d8603fc2b7810d00960d24402410d81ba03a41a986c30ade051c07f882b0bee389409784530cae09240d581b703720e8c45b81e11c7e1434086828d03ba393440241e18c3a1a6440241b981d217dc32b8249036e037436183e0836f195c22980dd028e03a42fb81ab0d8615bc07f812f078e21b41578c6b11c506ae1e581b681d30374097835300de000c32b84250c36200c30982e7038a175c2e9882b12f615ec2e280e8825f0d4c0378657084a0ec468e8033100633b430983d3151202147128637118e113c49a40dd80de000c2298657084a03740d582e70372184c31b85d3025e343c0a3891b06ba03fc05988170cfd04be212800308a604ba0dcc3b101b906ae0378003084a05a46dc861a82ff000c229842502eb201c0dc40dd8006114c21280dd02ca195c0378d310d1e05a4079c2ad105d)) (q (ReplayFast.packedGroup 6 0x28602b80a082db015c0b641c780ae071a104c057041105f602b817c887b015c4c0412780ae049a0a4c0570291086602b82188197015c065443b80ae1112142c0570509085602b8214886f015c42742c780ae0b1a103c057040d099602b8264886b015c4a7443380ae10d2218c05709b910b602b885e8853015c46b437780ae0dda212c05713290afe02b82be8817015c4c541bb80ae06ea204c0570e65058602b8160880f015c3f442d380ae0b4a201c05712490fd602b88f687e3015c34941e980ae07a2140c05705010fb602b8816879b015c46740d380ae034a0a5c0570295016602b8058878f015c30443c180ae14321c7c057071d072e02b81ca8773015c3c043b780ae159a1d4c0570e2d0ce602b833883d7015c0f543a780ae17ba1d2c0570add0e7602b890c8733015c478413380ae04ca118c0570461090e02b8242871b015c3da438780ae1baa000c05700010dfe02b862c86e3015c2f6436580ae16ea1abc0570bd10d3602b85c6868f015c2e0431580ae0c521a1c0570b7106d602b81b48683015c2bd433b80ae154219bc0570a9d0cd602b85488663015c2a1432580ae128a18bc0570881036602b80d88623015c21d42fd80ae102217dc057076d0be602b833485ef015c198425980ae0962125c0570495092602b82488327015c0c942f580ae18fa096c05702590b9602b86550bae128a16dc04b189d0b661bf80570e0a153a16ac19b1a45035e06b8cf885a3383c47442cf80ae0c42166c98d021e29ea165c0570b6902de05b801e85932b142528622858b076c160c11503b90af627a8e368573015c37a42ad803e06c2143c1cf0f1108ce14387b8839f06bc00f81ce82cb012c536415580ae00ac0aa808702ca08cc001823e83ff07fc1b1420180c610da02bc04b00ae21441008dfb119a09fc43c42019182099c43c405780ae0802151c48519ea16ea14ec3ad0ced0a4e29c85310b1d0a4627281b50582148c1198248851f0bec2cb840284eb0e1438e87cb165909c62338cbd0b8e1862137c18102f20624069828919ba093a05bc057016d084e6fc8892831f063c109426385f20b5212fc0570f79097629a86948477015c36a41758cae05d20f8c63903e108ce31c864a83f30aa400f41f58c6e140a038c05d00e107ae23f835683d3180c35641e590ca31920f1c2d704c507862428758839b01740388c8319f213da0bac5d714a505c60f981f702e21b8a085c08718c903d63e680f514be0e2c5a040f587120e5c52b409d850a0aaa038c4fb01ea0694038809905fa042c0f0865710a63a1439b809d003e02fc1d3844d1122335421e85d90c2e0aec28d409d80e203d442980991d0a1cdc26d8c4505fa042c0f081e5198a0f346af804b0c82385c04e863900a601540d2809905fa0ba40f582c50cd61f5207ac071014f331411f407189f60f9c0ba80f509b607d4053807109ca32ac0f080110216117c24381e303d21b3c21c82af1a1a07320f4c1e308be03d426d83651bbe02f427641e3836e03d20e6c5a507c505d607a84db03ea029c0f08d270bb20044085888b0d9e10e44cc40f583c2029c26d81f50216221c07a87af02ea377c0f241758f5a1fd207ac1e11a4e17646ef84db050a1eb415a87191115029e08581751a0a18442bf82fb03c2073400f81150c220bec05382a90516170407a8122839b136c0f081c903ca1eb4091417589b607d40088611110615fa085c4db034213ec0858d8503f207d469381cd05ce336c1d78968821713ec6ef81750216109c04c80030342253c1ee410b82ea026427d8ddf000606840f084db046617ec04e82e70326335408583e311de10d408a801f05521cb20bac4fb0132377c0d081e109b6078c0f4823305ce2654155869119b203240ba800912d20ecc697823780961512119c09909f607842c9823483d307a466a82e70b26357a0f4c0991bbe068426d81d51b2e142408a805500a6244c21685b907aa0abc05341e3813213ec6ef80030342078426d8611084e31140f181e500aa014c6a183dd0326255465f87c70e89078e27d8e850c2202646ef81e319aa01fc1408433123233820f1c01f11e9078624283e68383172c25e41b9813223a20c6ce8103c505f665e825c820313ec1ae83630202021a0b2c02b1b5104a60258a7c82430c5c1eb823e81431a3419c406f80de13cc6e283ec80df14bc09084210bf2184403784f309e2195402e888906b633140b282f90252139405041659a4e1642090c55300de13cc27886550a6a0174297816506b63314543818d1b0634dc0be812102d2316c23188250dee077c6d680430b120aba0bec5350caa01bc27984f100ba17ec3068889055e161c124873d02fa058c0ef8d65074a1cac2ac895c831b154c0c682fb05f218dc15782e90d61063629a852f00ba05941ad86e50a6a1954297805d02ca0d6c2a981b90696234c0c685fb11ae1e020c6c6170bae069c0c683bb0422077a0dcc5350a5e059427984f10372161c1f141658a6a14bc2a984f309e20d4400183d302ca08ec0dc8587055d06e627984f10caa115c174849f0241059636c81de80df0594037805d010e109c56081c082cb14bc02e8067010e109c712882b09e613c432a8535158205942fd860d1cc21e6464c882103bd05960dc805d010e109c0338e250a6a059469f802b03bd071e2b686448373) (ReplayFast.packedGroup 6 0x254001806d14ce186a04ac1d90ca6086c245806d0e561ada036c43d1add019603080ef00ca01b46b4808112d217642ea81f703ad01b601c806100ca05744018dbd00fd019603080f300c200e40ae806511f60194030815d1006053c17380ef18ca23140b8406583be00e2030c03900260184032814f028617ec0c9806d012a0c840ef4095832601b40ef8535096e188417d406580c200e404a8653055201941a680a30392077a051c0390026000c6b78dfd00de0d8a04ac01300720c840ef872b000623541578985114d01b60208d6e80cb0dec2c5842702a205146fe831480c3004c01c800300fe14d41ad80a3047100e60308039012a019403682e702b2181c2018e43041e149a036c065012a018401c80130212032c0c4825f031216445f084e100da18140648d0b019e040c1174109828204943c540cb8072004c0658031029a019c1a140cb812a00e4032806109c2032c0bc86910207399415340cb8006059c1258193144a17e43028347079e37f412d83de80cb025403080390026000c26a80cb0b26223c21381510b2208b43e3855d191a311403240cb80c21354319862b0c72025401c801305ce05640a780cb0496040c4d281090a4e0a9c457832503d5042600f84d50c72012c22580c91c5e33144b48c9309860a9c6274103809635943488e7a819700e40ac8639012a06241168527052a1a4204ac0950026000c0ff409580c200e415582b50b1a194c47783b9068e1764201807f00422f8464681ee80c300e40778061012a05744018c6505560ad447786530195025603082b50c36004c040801519ad018601c80ef018220b201cc04b0fea061c05280390caa194c3038061095220ca030c0a500c2054c17380390caa012c00980031b96201c2328795012a0fb2030c0a50072181c32988390ef609dc15a882c8073042405282e70026000c01c80611a4e242463f8e4280c3018401c80a51006032c30940618072057c084804b014a0b9c009800302ae18442fe8061125e148c0c4810311de07ec1a0812080c32c1c662835e8073073c0af81090096258c00f80a50fda071c141804b05ce00643ca827f13221c544ec8acb12ae123c574806100720bcc6bd415f8212004c05282e702a6057c0e7804b0f2a1fd438a8289013a0cec11e83bb0f19042602584a681b329dc575827f17ad032e31887f3031e08d2052c04b0245025e02585dc812b02941af407f802601ca03bc96d07fe35aa009c09501960ed404a80cb0ad215b404b8077002602cc03e807f03422df41f680d9055e04241e08d3113e9042604a80cb0ada036415a801300ee02e402e8e57074a077a06cc0130166068404a80cb0ad201dc5be83ed0ada2fac153804b1155032e04b8077002602cc03e807f0c360f0406580b918e2015a065c0130166025c03b861b07820b9c0778ced00fa01fc0d080cb08c6117c1bb8c7118d610940c240cb812e01dc30d82e7002603bc67680b300fa01fc0d083ed0a1e032c348818481972fac0094097802602cc0d0805d00e23a1469b83ed012e266403e807f017205640658c7100ae09b204bc013016606840388d3700ba3a141f6809500ee000c2b685711a2201741c7824100ba045c1578c6b074608da04ac077002602cc0d0805d000610641b380951d0a0fb44cc838f0cca16b204ac01300ee06841b380b300fa02540a388a9105d0256009807f00fa000c49d839880ef004c213807f00fa02cc084828080270684001801300ee109c6a784ac80ef01dc1738013034203641f5891d0866025c04a81630dee0c3463240d9816a007c0298055002601dc0d08e3d062e269203bc1a101b2004c2138d4f18f608aa009c1a1000612b4009807702ba109c00f80b502c103665f081670a120faa03bc07707d6000c2b140778026068400f80530d2e050c05a83170622064c1738003047e331406c80710c0e17ec03b834503ca096c3cf40d998ca21ec29181f3077a2a02009c0130a5a244a009c427083e068400184ad003e015402980b5116a052c30780130022012c3ea871d07920df2009c60f00961f5400980d90e3903be0ac80ee838f012c3384121854e09aa032c4fb10e2111c1f2402180ca170c01085351cf20192042c533047d019602e8065010a00c4297883b03620ae4415804b0f2a07d4091406580ba14d441d81df00ba14bc29a8e25158220ec0d8806508aa16dc15c8087105619640e7804b0242071c22982070f29071e11f853304ea0c7c1ea878c8243116c0908ac90352090c0018cfb038e0f7222ac06711610cd6240833508cd049e0a38126889f12043f343ef8902113c429805905ee3772096c3ef0259113e297862082fb11fc29a880910a618840be4111809e0b5468c8110888f0e3c4574331887e0fb218dc04b0fe900060008319066204942f2400180020c6a220c441189105860d08d4301720582222c5c300ad04260848de6888303843be4419868600b401880be872f017408a8285098504c60d2841902620f846d883c903250e4632a83f087130c6c18c800f144236b2138cd31093e09c204ec391013a29d41c4812887172cec09c8a56830b23941c5812904ce06121c5c26914fd02761c8838b072e2f4202bc057013909be02b826e82e3015c0b8427180ae09c2151c05705450a4602b82908527015c149425780ae095a03cc05700f1)))) (q (q (ReplayFast.packedGroup 6 0x174032409f814a01d6012853500ba012c03a8221106e2bac5ea8bd7043a2eb43bf827f14ed01d62578535096a02c403a85390a62027c025805d01461e543fa882b03e20c2c1a040a380ba115204fc04b107209fc134877b013e2e3c10f8e7c813f084c051840a80eb012c29a8025012e02c425a84af0a42255c5778af1003a23fc26384c90996119c5738acb09ca144c03a8539066e0fdc7204013804a1ca4009825c812f025c002853500ba012c3c2848910562b8c5de821d174a037c3ae80c70ed5025e002853500ba012c3c2848914de00c449f4025813e017429a83af004a012c3bd8915012d0096012809f075a0ebc29a805d009609fc0918915107100962268535000a027c1d6839f075e0e1425c804b004a2b8c5778a4915e22ba466686b30da6245c1b5409f889a027a055ca7b17ba09fc577400598ee02c425a8535095e01743638d0f0e7e2a2c1d888fb0156001402780cb00961da45e885eb179d032e02e8c650196212c41c8763019e2cdc13f8aa88197017464282ff06a2176c06540dd9396279c13f8a3c819f17ac3b4400592520014025898881571cfc54583b10d8e343c05885e30a6a017447d8c77097202ac02587670ed2157c5eb40ab936e25d413f89e901562baa065c40507f61d0c2078764805b00b46b7843d01d902c60ec84b90a6a017441d80b0814b14c41da84b901490326025886280e700943b584e300fd00ae015853500ba20ec111402b854a14d402e802b0b7e02c2015c02b092636943688072814b0e442bb40278ad6159466888ee8023004422d84810ad615c415782b511da0a2c144805300aa029401381a51549029602a809b1b5e23f4126810507c100462a680a502ee05e40bd81a50192176465e8255001600441d485c306e623b2064c0c90026033c052817702f20ea40d2805d0a9a194c06582ae819f0a7430c40c9814a05e40bb801301b90296009805d0a9a06e406485ff0be601c405282d3127a033a06ec07107321642067c05d09f1032e15a857903be113c40940c98a9a06e4009882f014e062405988cb0369029e1638858814b187c04d820681470a2c0ed4013814a028c2a6895100260e6405c82890361004e30688cb014a004c174407780ee1102052c60d00ca00e42f040a38a9a376c48c89510c1a028c1cc88ca814718340328ddb05763192036c453034d019601c808680770d2418c403980ca01b401c80130006332c05182e7014a029c064836100762de41fa40c9960e248c29183d1054e106a053c03900da07a405140a58d4a07a40de40a3807201b4665806501460a9c22c40a3807201b43c940798b160be2032c0390c1a17cc2ff860b00da028c0b48c5b00f20aac15a85bd0ada11bc64f8065108636b203cc0390c1a182c0518169090a17cc1da8079014a159415182ce814b00e430680a300da0a9c27040a380da007c01c80a5014e028c153819105b5029e01c84850be600843108364814b01b401c84850bfe0aac15a85bd004213e2051c5f30bfe10ec2044097949229ec10e816480db00e403684850c1a17cc2ff860b0026025c0b4859109b6028c2a68c5f1102078424a8595150e1572051c06d09b600e430685f30bfe342c2bf81f7014609246db89688147136c24286390a8e0b4204bc01300060d8c051803900da1834010809700da13c401c852f03c1025e1578c6b012d028e01c806d090a17cc2ff8d8519aa136c4088d0b0a9a220410a8595065501fe5c78aef04ce29ea036c06d00fd025630185f7049101b602580950caa00e449184af066a028c2b6800300da029c157406d83b6004c01c80a30ada025449184af0caa0cd4036811b04ba000c15288d51442029463580a7851e0f8a052c82d02b222aa051c0950072028c32a8dbd07e2248a051c0e9014601b404a80390026194c2b58565023602942fb85d505a21a6405382a906ae0182053c5d501ba0772052c039012a0d92051c0a300d200e2051c0131bfa35bc0ed406d8072028c04a80390c0217d421380131c4a01b43a04095812a004c00180a50a620d7a052c039012a12045bc85110d45025601c80950a3214544528003154a077204ac1dd014a2a1404a8013000631942758522814b025401c80a38c1e088a04ac04b0072004c00180950c1e375c275813f029209bc030409583be004c347814702a601ce17e8a46804b009410b8ae2804b00a40128a6e80db0bdc1f84061904e078c1308a488073012c036803902ba01840df40659a6e25a46c140398026019401c869900c21fd201cc0610072089c036842701d101b6009807300c200e40ee853511f5019600180a680c3004c039806100ca01b427984f1012a0bbc157406d8caa0184173806d0006028c6768157047e33141488c6481470184173806d0072028c289852318c9028e1d388fb1245018603080a480db01fc03280610072000c32a806d09e613c403780a3019217ec297833907b50326036803900de3554009882b0caa0dec2c98cfb0a0a152c22b81e6814701b401c80130a6a13cc32a852f048605540ef406d8caa00e403688fb1a362d5a036c65501fe263c29d40658096004c001836300da01942db8061004205a404ac52f077101b603280610c22048a032c5cb0096194c03280390552004c036824f11aa077a036c0610f2901962ec839a80c3004c01c806100ca) (q (ReplayFast.packedGroup 6 0x7c0298423014a06dc1ec82af05d6069413280550092033403a8385026a0454054806918f611ec025837f0b4639f402f804480ef03840b240758846359a038c01f058201dc00f805500ba13ec01c8079010a06943e280711d0a0abc04182e90c1a18442fd8c95016a01d403d8d0d0b4902160d280b504b1020e03880b90b2101de03c805d09f600e474281f907b201da03cc05d09f600e43e280711d0a01e40db80b5017a0e1c04181f90ada0f542ad81b305d218442fd82630a4a358a041c05d09f602d405e81b70f8a3a1401c838700e20abc04182e90c1a18442fd807b117a1b9a041c01f00a6015410283ed1cdd01e600f811503ba0f9402e8e8509f600e40fc807780ee094403c85b1071d01e6174897280ef017427d803901e21f140388e85003e014c02a80d70bb2104c30888150afa1f8c06d8359123e012c03b407580ba13ec01c80b500ea0f4c2d6813105d209ca03ac05d09f600e400f805300aa04ac02e84fb016a069403881930e9e03dc06a87f1022e09cc174835504ca06da035c46108ba033a003c483195a001c1d8831a809b194c5444049811205a2003c5cb0906033c24a800912de0ec41cb86991a1e120c6568305000e172c067846300120ec41cb836300921e544a886cb05e1012600485cb0906033c24a896f07620e5c6568699024500262e580050569001e2418309000e002424c8bb51b9201e40674009876201342418305061200240be8049019e125c1cb806b00ea195c12487b11a1e35cc632407589060c2400480cf08c20cf40be8d0f047e187440f406b85ca05d41b140498ca60bec0248a890baa0cf2026c17d09060c1403a8ca303fd01260e583d91cb100be01780b9107600be0178d0f0e7100ce44c82a6805f19bc0268033062600bc687801918f6344468e80b308be0e840358181009204aa035cdb1016602ec019839907f201ac63882570cfd01360198313005e0a140268035056901ee13283ec809b2b040198313005e0a1402e8d0f003231ec688866f08ba32dc4bc8803009a012c06c404d839e0832017cd0f03be00ba01ac3d91a3900be68e8e6b1a3a0e84560866f0066343c00c802f006a020c1b188f90c56021201acac106c600e416b82991a9623e41fd86470cb2073c3a487a10f2236ac3cb87a3012500be560866f18f6343c00c80871cae0d8c6da88f90cb21eea00cc02f1a22116c560803318f600641d880ff069601ec026803504f609f452e404d969a04a413c8c1e806b032c0b2402f803200bc01a83ab038634540258bce806b01342438309000e00d405586070bf610dc1e58bb5077102ae01a804d090e0c2400381a909f616845648cf5063e0f2c29b824880c7136c336806f09f100d663d83b100c602ac06183b118f6018c055816902ca09fc01a8a30815705a405589410ee102ae05589bf027a1dc2031c16900c627a458c8a59026e1dc2061c27904f604a2055c13b0ee1013663d80190762012c055403582721dc2017c3c50742043200cc04b003234a466f8043005e086c1d884e91c3a1d1c0768770803313a400c8d1d04460ec400c8d1d03860fcc182845b060e001c18f83c5009a0f2c661800908ba00d427480c513ce0d2c1a480c301ea0e2c59d87710bd61ffc0e882e703ed03161d880191a3a070c182845b060e001c18f83c5006a087c06e40c3889a0e9c203404d9682087c51e40198762013400c804b15e100661d5804d01860ecc52c801904fa2c6200cc0ff06960064688845b006601ea061c85b003200cc688845b018603fc1a5807a81870e8400c804d0186344423483b3070a0c3c07f833f018a295413e8b148187012c574404d8032344422d803301fe0d2c026807b8b3e330c093839900da064a026c3b107660134094804b04f22eca031c04d025209e460d404d84f609fc0b2401981d60ecc00c80e907560e141d8885b01fe0cfc08180f3020a04a406181390212018c31a821f0ce608044b5804d00f504260258bc8820b012c1c2830f08e6031444f40f389d20c3c23b80f313ca03144f740f3809628742748477061e031413f80f2818b17ac29f84c907d20cbc362870d0e0619a4376870f077e0db41b48411082a13bc2c080c503320f0a081c0190206273451f827f13d1040e274821f08e22d0c52c8965168e2cd4061853f0992018c3308ac281d70eac1d983a1076203ac5558c4304fe2cea075c3b107420ecc075885b166630f413f8aa681d70ec41c283a107660eac07480eb01ba018c26484e908d6006410f8b41071617ac07f833f06661b24362870d0cea1bb4387807b082e02a422183630a4213ba07fc945047d03ce42d89c881db1dec41c8221027209fc4ec40eb967a2ab413f8c4681d3120c24c86c7019e001c1ea8dc881bf00e427d40cf8982001425d40cb84fe2c72064c4cf0595031e0b48770816317fc1244029835600144344023809629aa00ec023003a00a449540a5834234d4383816901d620f2048c0fd0336013c04840a38b0e0d1a04fc07119c9025e07881a1083101d602e8d17022a0174677828518ee0c6a039c7d5078e047a032c00503bd009601f834e802709242ed83cc800b14d4058809f00ca00143bd80c9021e20b2002c097000a027c0328075004a12e429a84af0a42004c025877b04420e5429c853105260cd42f384c700e5019625c80750526) (ReplayFast.packedGroup 6 0x3e0cf8de500ae0dd2006c01100b2007401680390b422b24012800d009602940088005001e048c43b875d06460ac4661831d063e0d441a583c5029627e200ec0a50022012c01680390b422b2402e82a9004a00340328d6f11aa11f2007c05d1ade0192006c011001a01940524001917e0002006c0a5001e0aa4141803f0022010c020800d00520dbc48f801c805300b401c85750b4200446468d83014a00140d783510346012c181843f0662025c16e802909a62d6a012cd7d076e212200ec52f0049003e008805d016a00fc020802d0072168400781a3087e00e46e6895a801f003c01680390b42094c006803f002232346c1805d016a373401e8125003a1fdc3198025804a08fa01ec097049e06ca016c04b002200f4052806f0faa004401e84f309e202940378d150a5e00b407880050f96024c70b403d80c600f4008805d05e214bc29b806b11aa10e436b406b80220dc42e18d7c80c7018c00882e305e2029400286bc80b302943e28064807b00442978537014a0aa41ce804b0022017417182f1014a001403e8211024500b60b58070802300b40088362805b01ec2428011047e026c08b8059071e188405e834e80532e9c5a88b89175e2ecc01e848d035a150423686668023004427d8003005212140168657089a185c04a80ad00ed00b600884fb00521214243845f0c2200b4025809706ba0d1428e8cf100ea1f541ec818a805b004423f802d03be0292016c01109f60ee401484850b6e235401681f1130d00a6008848500f5004604380b709f6195c1d880290022073431080a1014a01ac1a9809f10a6022c124800305be10c415783d3051a0e240228244816f021c03dc07b0149021e27d800307ce00a4043859080c71f14052800703bd00a601480a500c601ee022828480c700a427d84f909b2184400183e71d0a0d741748a0519e21a640318d1500ea1f52031c4f909b213ec308802900060ba467883e70cae06a474283d905d20d3426c80a502660abc49e8597192a0d541c18183048e01ec21b402d80c63a1405681330bf610840018657014a121c1ae82af05d20f4c64a81df005a25ec1fe834511bd018e05280ad1d0a000c099842105d2018c243817f03be33c446a802d12f502b636685d909ae10842c9837b0006021c45081f303c9029614380090381028e1f180191ab9028602c8230812b0b7c2ec82e2812714dc11f8dd9085613cc278809301420f6a049c4f309e2028a03ec983175e07b41938019174d01ee02181de80d700141f740298c1a13f426a860d0d5615d2009c12f022a0d74662801300d600a2009c0c3054a004c1eb83d3156e31ac02f406b822a124c04a807d08c2207a014ccc5022a124c061809500fa00a41ec806b103d00a60148cc5022a124c0618013012a01f41f084b7089a2184111809300f5004e04a807d0186045402d80a50cb612dc25883d70b6638d41ae8cc5092623540d1844d00260dfc0498976814b0454249809500fa01ac6bc881e812b045441d40938aba319203ec115003e02d41f781d9063500b646a802c80d335846c940678542160a02bc1730e75014e2df802909ea125c24a8094806308fc0b6842e8043015c02983e10042170c077803100ae35240ac815b005e34bc3f087d50aae074c2b089471032254a010c05700a600840498100804300841f0405780ce0ed40ac815b0282029403e80b7071a041c02b405380d2014c1ea806700fa02dc104405380d200c46a488b100fa02dc6868056802f005c06580390b96031c00480c9072e04cc08585cb018e002409980c910060e5c035836308a611440b882c30c25005e2e580c7001203241cb8df70b96031c0048133019202b42cd804b054a197c1758085055e04d4066801710721e1411088cb07260c0468686b907c61bb422184170bd6014a066c0c9072e31e40a9879504ca2a4415f40ad8b96031c00480c9026601ac2418c771a1e249c55d865f05d602141578379057e02b2065c0090b96031c06483971bed03261d282bc818f0024062c5cb064220bc2e5806b018a172c06383971af1031e68b83ef12de172c035882f018b167411140c3822a0d8a026c56d009900ee24d803a817b18e421440b983760bd205acd6f001a00fc112832d087a00e427d8c8d1b061642058c285056501de3b880f100ed02ae1d88c7b063502a60258841018d025e175803905d1024e02e80de803b0adc292833c803721ac14f4013868a004a00bc01d0036257c00b89e0811319641a888f8810b1e0c178408380721dc203dc0c905d90096021802480f316fc4be4075870a31d4675811e80e317cc058405f81e22034011405585c61a82024ccc50f4d011600f811503ba01240228071017202d405e8c65055e10d41f14049809202f405a80b903f201c402e85c30096088c41c8c65108e10b4029caef04d22e3a024c0bd016a02e40388039070e170c01c822318ca27144cc404580e206dc022804900a6195c2e1844d0f05014e0248071036e0114029844d0cae1e0c008898680a701140db81a500e2007c029811500aa01741a980b9016a0e1c024865708420f641e98783055e1b6418980110ad215c4474805f05d201d440a835480eb04540fd804b00fe1dc461c821f0d15017e32082708093011403880b905e2088a022c0b9007202d40228097089a0122022c0b50072))) (q (q (ReplayFast.packedGroup 5 0x43a940218002016c0048e78803f001c6de401d9be61be433d80688037001c3ad4019800e07f200bc00106c5004e00389968017001c4984005800a341a003c01b003e001402e800d0319000600087db002e00e401080170ca6007400384010f061dc42068018800f228c0108013033a012c00b801d08921bcc34e800705ae0254170808111de2de4013877300161db41058228800f228c3288013004216340ce804b002e007400385d7009a23bc078880d0a02059437d84a10046080c3b882990225001e0ce88a3002600842c6804b002e001c00080450046341401283a70a021bec250842b1a0a0f5401d841c804b236c0b24023802e194c00e8007008a1e0c2b68009192220345588a9d0652252a010c05d0fba0674025880b05921f7a009c01304661f7a00cc56d0fa9004e02284450026241c00c80168027005c00e804d0042017401c829b00261f0c3e082e10239008600b856d0ca6007401c87831a0a236c01140198072017a00bc04b0002005c3ed829900020174483888d1016211c3ee858d119214a401287a6802f001c000804500322134256817b03421abc02a82e3002e07b200cc01d00ba00644238ba0803302ec059801d000e0114010802905d61abc00c807f1642034c1328046805300a4417402180421d7a014c061014e048a012c01d008a02646ad86f1059a08ec05f401d808a006e00681b080330174423400b8a52141c3d440078156000402283b1000e0f9405180b0800f02ac2db85c9008a0ec41428c7b003200bc0068001047e026c00382ab00360eac005817702f2068401886ff0bc20a5a00dc001047e026c0228285055600342ef867f058e0684042822280172cc455d83ab0016117c1ee886d025a0e02000c001008a076c0608001008a1d42000c045003a0ad432d802506a6017422683d707b2170c0008c7b060e002c16c804b013a1f52000c2b50b860f64226802506a60114000801b00961b0200dc5cb0b860f641eb865b034a01740788143043200ac26887d480030ad41ec83d7089a196c012801b034a0d4c022805d00520004015c0d105b100061ec87d5001a170c30d85cb07ae196c380800109a100a600d80a8804b006c0d2804503a9006e00d802500ba25fc01282868037012c00d8029094200d40128353008a24e4490802f100900a60128353008a012c0148b9f01562442014c04b0036009405981a500ba00dc003844d07ae00241ec80728037017401284c306a60114025802f100a006c6274025808a0b1400ec2850012077a007c04f001d004e14d876e8013014c004801d002601e200ec0c50013002401581b08023001400f80090361) (ReplayFast.packedGroup 4 0x23c3dc804b01f6038c01a40058002002400287dd0f72008c006872f0fbd00361eb8000800b1974002400b87a60002004c001055a0f5c1594001802e002411f8511003e0002004c0230fb61f7c32786f90cf6012c16a808d011e1e9c64680168003008c3ed819f009600a400087df054e0072000c0230fb6012c00087e1018200c2003c4a50c9a001c39087310b51001e33e868905aa05cc6ba4001809600e40048653000e0f5c1ec802b089a00043bb809101fa1dcc3ba80f1101a00d4046808f0eda147405c809c8003001c1eb80010096038400582990536003401a80f901fa39943df400d811e0124012400b800e00e41ec844d07ae009c004805f001a05d45a985d90f921f543eb80e70fb1001e00787da8003020c0088013000e012c00780090016000400d82990e9a065a007c04b08861f6c027808300721de40178009001e004400a82990032008200ac01100260052010c299006500560cb808f0f4d003e00a82d702de038400786510faa0f5402687eb0fde03f43408800802b012c0048039002a0f640788122802b00240178081002a005a004c0090042170c39c4015800e0052002c007000900d60cd81108063013c057402f800e005a000c001011100b6000818a80570004036402980020142013c00103290096000835c8047)) (q (ReplayFast.packedGroup 2 0x1f5c04887d30092008c000804b00061f5c07e808f006a0f6407287d4800700041eb80050fba1f7c00180230096001c14c8ab6800b000400587d50fbe008c0cd804b06a21f4c02787270cf21a0c08c400380020f5c0118001000a013c0cd80030fc21ee43ef86490eaa019a002c00b0faa1dc401180050f4e) (ReplayFast.packedGroup 1 0x187d70002008c025800506a202443e94005800a1f7c00187d700961f74016852b03890016011804b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24290 : (runProg 6 (evenMask 217) (s24290,get4 s24290 0) p24290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u22 := (R (R (R (R (R Z5364 u32 32) u38 38) u86 86) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s24290 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5802 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1080 22),Z6942,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2348,Z7651,Z2348,Z2348⟩,Z3215⟩,⟨⟨(R Z294 u86 86),(R Z6188 u82 82),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1310 26),Z7096,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u113 Z2569 113),Z3433⟩,⟨⟨(R u15 Z531 15),Z6556,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z7225 u82 82),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2806,Z3765⟩,⟨⟨(R u79 Z747 79),(R Z6794 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2134 u97 97),Z7459,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u63 Z3024 63),(R (R Z5211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6000,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1096 22),Z6970,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2386,Z7735,Z2386,Z2386⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z343 79),(R Z6228 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1404 12),Z7136,(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2647,Z3547⟩,⟨⟨(R u79 Z645 79),Z6700,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u97 97),(R Z7248 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2859,Z3832⟩,⟨⟨(R u79 Z786 79),Z6836,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2164 108),(R Z7510 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3082,(R (R Z5283 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1194 22),Z7034,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7838,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3261 127)⟩,⟨⟨Z406,(R Z6350 u88 88),Z406,Z406⟩,⟨Z1481,(R (R Z7177 u82 82) u83 83),Z1481,Z1481⟩,(R Z2697 u100 100),Z3661⟩,⟨⟨Z702,Z6733,Z702,Z702⟩,⟨(R Z2002 u40 40),(R Z7282 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u49 Z2921 49),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z979,Z6886,Z979,Z979⟩,⟨(R Z2211 u44 44),(R Z7536 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3112,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6132,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1293 26),(R (R Z7054 u83 83) u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u113 Z2530 113),Z3319⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6452,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R (R Z7204 u82 82) u88 88),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,(R u113 Z2743 113),Z3721⟩,⟨⟨Z718,(R Z6755 u82 82),Z718,Z718⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7407 u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u26 Z2984 26),(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R (R Z1020 u82 82) u83 83),(R Z6907 u82 82),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7577,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3165 127),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1084 22),(R Z6946 u88 88),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2355,Z7659,Z2355,Z2355⟩,Z3219⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z6196 u82 82),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1370,Z7105,Z1370,Z1370⟩,(R u113 Z2575 113),Z3439⟩,⟨⟨(R u79 Z556 79),Z6568,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z7229 u82 82),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,(R u63 Z2815 63),Z3773⟩,⟨⟨(R u79 Z751 79),(R Z6800 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2142,(R Z7490 u88 88),Z2142,Z2142⟩,(R u127 Z3049 127),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1153,Z6983,Z1153,Z1153⟩,⟨(R Z2395 u102 102),Z7755,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3249 127)⟩,⟨⟨Z353,(R Z6264 u83 83),Z353,Z353⟩,⟨Z1429,Z7150,Z1429,Z1429⟩,(R u36 Z2667 36),Z3591⟩,⟨⟨(R u79 Z656 79),Z6713,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1834 36),(R Z7255 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2883 u40 40),Z3858⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z6844,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z2172,(R Z7514 u88 88),Z2172,Z2172⟩,(R Z3096 u44 44),(R (R Z5456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z6102 u82 82),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1235,(R (R Z7039 u82 82) u88 88),Z1235,Z1235⟩,⟨(R Z2478 u40 40),Z7849,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),(R Z6392 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R (R Z7187 u82 82) u83 83),Z1492,Z1492⟩,(R u49 Z2706 49),Z3670⟩,⟨⟨Z706,Z6739,Z706,Z706⟩,⟨(R u104 Z2009 104),(R Z7290 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u113 Z2943 113),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z983,Z6893,Z983,Z983⟩,⟨(R u108 Z2219 108),(R Z7545 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u108 Z3116 108),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6156,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1297 26),(R Z7082 u88 88),(R u26 Z1297 26),(R u26 Z1297 26)⟩,Z2541,Z3324⟩,⟨⟨Z492,Z6484,Z492,Z492⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z7209 u82 82) u88 88),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,Z2753,Z3742⟩,⟨⟨Z722,(R Z6762 u82 82),Z722,Z722⟩,⟨(R Z2104 u33 33),Z7423,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2997,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u22 Z1025 22),(R Z6913 u82 82),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2300,Z7596,Z2300,Z2300⟩,Z3189,(R (R Z5736 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1088 22),(R Z6950 u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2369 u38 38),Z7695,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3223⟩,⟨⟨(R u15 Z309 15),(R Z6210 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1389 u83 83),Z7114,(R Z1389 u83 83),(R Z1389 u83 83)⟩,(R u49 Z2609 49),Z3460⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z6600,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R u36 Z1770 36),(R Z7238 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z2840 127),Z3813⟩,⟨⟨(R u79 Z755 79),Z6819,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2146,(R Z7500 u88 88),Z2146,Z2146⟩,(R u127 Z3057 127),(R (R Z5264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6045 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1177 u83 83) u88 88),Z6991,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2401,Z7765,Z2401,Z2401⟩,(R u127 Z3253 127)⟩,⟨⟨Z380,Z6298,Z380,Z380⟩,⟨(R (R Z1444 u76 76) u90 90),Z7167,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,Z2682,Z3620⟩,⟨⟨(R u79 Z660 79),Z6720,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7264 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u104 Z2891 104),Z3864⟩,⟨⟨Z971,Z6855,Z971,Z971⟩,⟨(R u108 Z2176 108),(R Z7520 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3101,(R (R Z5463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z6114 u88 88),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7043 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u108 (R u104 Z2497 104) 108),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z441 65),Z6406,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z7192 u82 82),Z1496,Z1496⟩,(R u49 Z2718 49),Z3686⟩,⟨⟨Z710,Z6747,Z710,Z710⟩,⟨(R u104 Z2064 104),(R (R Z7309 u83 83) u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u113 Z2953 113),Z4810⟩,⟨⟨Z987,Z6899,Z987,Z987⟩,⟨Z2241,(R Z7556 u88 88),Z2241,Z2241⟩,(R u63 Z3140 63),Z5688⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6166,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1301 26),(R Z7086 u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u49 Z2545 49),Z3328⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6494,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z7214 u82 82) u88 88),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,Z2781,Z3756⟩,⟨⟨(R u15 Z731 15),(R Z6776 u83 83),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2112,Z7435,Z2112,Z2112⟩,Z3008,(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z6918 u83 83) u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2329,Z7631,Z2329,Z2329⟩,Z3200,(R (R Z5745 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1092 22),(R Z6956 u88 88),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2377,Z7722,Z2377,Z2377⟩,Z3227⟩,⟨⟨(R u79 Z334 79),(R Z6224 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,Z7128,Z1394,Z1394⟩,(R u113 Z2623 113),Z3505⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z6664,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7244 u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z2849 127),Z3828⟩,⟨⟨(R u15 Z762 15),Z6827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2156,(R Z7504 u88 88),Z2156,Z2156⟩,Z3068,(R (R Z5278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6056,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1183 22),Z7006,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7794,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 Z392 104),Z6336,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1471,Z7172,Z1471,Z1471⟩,Z2691,Z3637⟩,⟨⟨Z689,Z6728,Z689,Z689⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7271 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u104 Z2902 104),Z3875⟩,⟨⟨Z975,Z6881,Z975,Z975⟩,⟨Z2182,(R Z7527 u88 88),Z2182,Z2182⟩,Z3108,(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6124,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1289 26),(R Z7049 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u127 Z3295 127)⟩,⟨⟨(R u65 Z450 65),Z6440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z7199 u82 82),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,(R u113 Z2732 113),Z3706⟩,⟨⟨Z714,(R Z6751 u82 82),Z714,Z714⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z7399 u88 88),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z2961,(R (R Z4853 u32 32) u96 96)⟩,⟨⟨Z1016,(R (R Z6903 u82 82) u88 88),Z1016,Z1016⟩,⟨(R u108 Z2280 108),(R Z7564 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3154 127),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z6178 u82 82) u88 88),Z247,Z247⟩,⟨(R u26 Z1305 26),(R Z7092 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u49 Z2549 49),Z3394⟩,⟨⟨Z512,Z6532,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7218 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2802 u86 86) u102 102),Z3761⟩,⟨⟨(R u79 Z743 79),Z6784,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2125,Z7444,Z2125,Z2125⟩,(R Z3015 u90 90),(R (R Z5144 u32 32) u96 96)⟩,⟨⟨(R Z1075 u81 81),Z6934,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2343,Z7643,Z2343,Z2343⟩,Z3211,(R (R Z5797 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5807 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1081 22),Z6943,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2349,Z7656,Z2349,Z2349⟩,Z3216⟩,⟨⟨(R Z295 u102 102),(R Z6190 u82 82),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,Z7097,Z1341,Z1341⟩,(R u113 Z2570 113),Z3434⟩,⟨⟨(R u79 Z550 79),Z6560,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1758,(R Z7226 u82 82),Z1758,Z1758⟩,(R u63 Z2808 63),Z3767⟩,⟨⟨(R u79 Z748 79),(R Z6795 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2135 u97 97),Z7486,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3025 63),Z5219⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6008,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z6971,Z1129,Z1129⟩,⟨Z2387,Z7737,Z2387,Z2387⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z344 79),(R Z6230 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z7142,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,(R u36 Z2655 36),Z3566⟩,⟨⟨(R u79 Z646 79),Z6704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1821 36),(R Z7251 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2872,Z3847⟩,⟨⟨(R u79 Z788 79),Z6837,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2165 108),(R Z7511 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3086,(R (R Z5284 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6092,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1195 22),Z7035,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2454,Z7839,Z2454,Z2454⟩,(R u127 Z3262 127)⟩,⟨⟨(R u1 Z415 1),(R Z6354 u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R (R Z7184 u82 82) u83 83),Z1482,Z1482⟩,(R Z2698 u100 100),Z3665⟩,⟨⟨Z703,Z6735,Z703,Z703⟩,⟨(R u104 Z2004 104),(R Z7287 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u49 Z2927 49),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z980,(R Z6887 u88 88),Z980,Z980⟩,⟨(R Z2214 u44 44),(R Z7537 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3113 108),(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6136,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1294 26),(R Z7068 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u113 Z2531 113),Z3320⟩,⟨⟨(R u12 Z472 12),Z6456,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R (R Z7205 u82 82) u88 88),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,(R u113 Z2744 113),Z3722⟩,⟨⟨Z719,(R Z6756 u82 82),Z719,Z719⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7408 u88 88),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z2986,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R (R Z1021 u83 83) u88 88),(R Z6908 u82 82),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7578,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3166 127),(R (R Z5726 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1085 22),(R Z6947 u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2360,Z7684,Z2360,Z2360⟩,Z3220⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z6200 u82 82),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1371,Z7106,Z1371,Z1371⟩,(R Z2593 u82 82),Z3451⟩,⟨⟨(R u79 Z557 79),Z6572,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7235 u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u63 Z2826 63),Z3774⟩,⟨⟨(R u79 Z752 79),(R Z6803 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2143,(R Z7491 u88 88),Z2143,Z2143⟩,(R u127 Z3050 127),(R (R Z5260 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6034 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,Z6988,Z1155,Z1155⟩,⟨(R Z2396 u102 102),Z7756,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3250 127)⟩,⟨⟨Z365,(R Z6280 u83 83),Z365,Z365⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7159,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,Z2669,Z3593⟩,⟨⟨(R u79 Z657 79),(R Z6714 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z7256 u82 82),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R Z2884 u40 40),Z3860⟩,⟨⟨(R Z940 u17 17),Z6846,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u108 Z2173 108),(R Z7516 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R Z3097 u44 44),(R (R Z5460 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z6104 u82 82),Z141,Z141⟩,⟨(R u26 Z1236 26),(R Z7040 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7850,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z434 65),(R Z6394 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,(R (R Z7188 u82 82) u88 88),Z1493,Z1493⟩,(R u49 Z2707 49),Z3680⟩,⟨⟨Z707,Z6744,Z707,Z707⟩,⟨(R u104 Z2010 104),(R Z7291 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u113 Z2946 113),Z4781⟩,⟨⟨Z984,Z6895,Z984,Z984⟩,⟨(R u108 Z2223 108),(R Z7553 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u108 Z3117 108),(R (R Z5656 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6160,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1298 26),(R Z7083 u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2542 49),Z3325⟩,⟨⟨Z503,Z6488,Z503,Z503⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z7211 u82 82) u88 88),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R u22 Z2762 22),Z3745⟩,⟨⟨Z723,(R Z6763 u82 82),Z723,Z723⟩,⟨(R Z2107 u33 33),Z7424,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3002,(R (R Z5062 u32 32) u96 96)⟩,⟨⟨Z1063,(R Z6914 u82 82),Z1063,Z1063⟩,⟨Z2303,Z7604,Z2303,Z2303⟩,Z3194,(R (R Z5740 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z5962 u82 82),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1089 22),(R Z6951 u88 88),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2370 u38 38),Z7696,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3224⟩,⟨⟨(R u15 Z320 15),(R Z6212 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z7117,Z1390,Z1390⟩,(R u49 Z2610 49),Z3498⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z6608,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R u36 Z1772 36),(R Z7239 u82 82),(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u127 Z2841 127),Z3814⟩,⟨⟨(R u79 Z757 79),Z6820,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2153,(R Z7501 u88 88),Z2153,Z2153⟩,(R u127 Z3061 127),(R (R Z5265 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6046 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),Z6992,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7766,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u104 Z383 104),Z6304,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1445 u76 76) u96 96),Z7169,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,Z2684,Z3632⟩,⟨⟨Z669,Z6721,Z669,Z669⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7266 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2896,Z3866⟩,⟨⟨Z972,Z6870,Z972,Z972⟩,⟨(R u108 Z2177 108),(R Z7521 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u108 Z3105 108),(R (R Z5474 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,(R Z6116 u88 88),Z173,Z173⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7044 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u108 (R u104 Z2498 104) 108),(R u127 Z3291 127)⟩,⟨⟨(R u65 Z446 65),Z6408,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R Z7193 u82 82),Z1497,Z1497⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨Z711,(R (R Z6748 u82 82) u83 83),Z711,Z711⟩,⟨(R u104 Z2065 104),(R (R Z7317 u83 83) u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u113 Z2955 113),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z988,Z6900,Z988,Z988⟩,⟨(R u108 Z2269 108),(R Z7561 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3151 127),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1302 26),(R Z7087 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u49 Z2546 49),Z3372⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6520,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7215 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2790,Z3758⟩,⟨⟨(R u15 Z735 15),(R Z6779 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2113,Z7440,Z2113,Z2113⟩,Z3012,(R (R Z5140 u32 32) u96 96)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6929 u83 83),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2338,Z7632,Z2338,Z2338⟩,Z3208,(R (R Z5750 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5982,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1093 22),(R Z6957 u88 88),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2378,Z7729,Z2378,Z2378⟩,Z3228⟩,⟨⟨(R u79 Z335 79),(R Z6225 u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z7131,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,(R u113 Z2632 113),Z3506⟩,⟨⟨Z618,Z6672,Z618,Z618⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7245 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z2850 127),Z3829⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6828,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2159 u44 44),(R Z7506 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3071,(R (R Z5280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6058,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1185 22),Z7007,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7795,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u104 Z394 104),Z6340,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1478,(R (R Z7173 u82 82) u83 83),Z1478,Z1478⟩,(R Z2694 u100 100),Z3641⟩,⟨⟨Z690,Z6729,Z690,Z690⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7279 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2907 u88 88),Z3880⟩,⟨⟨Z976,Z6882,Z976,Z976⟩,⟨Z2187,(R Z7528 u88 88),Z2187,Z2187⟩,(R u108 Z3109 108),(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6126,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1290 26),(R Z7050 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u113 Z2525 113),(R u127 Z3296 127)⟩,⟨⟨(R u65 Z452 65),Z6442,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1506 26),(R Z7200 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2733 113),Z3710⟩,⟨⟨Z715,(R Z6752 u82 82),Z715,Z715⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z7400 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z2965,(R (R Z4856 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R Z6904 u82 82),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7565 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u127 Z3162 127),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6182 u82 82),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1306 26),(R Z7093 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u49 Z2550 49),Z3395⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6536,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7219 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2803 u86 86) u102 102),Z3762⟩,⟨⟨(R u79 Z744 79),Z6790,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2130 u97 97),Z7450,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3016 u90 90),(R (R Z5147 u32 32) u96 96)⟩,⟨⟨(R u22 Z1077 22),Z6935,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2344,Z7648,Z2344,Z2344⟩,Z3212,(R (R Z5799 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5814 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u22 Z1082 22),Z6944,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2351,Z7657,Z2351,Z2351⟩,Z3217⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6192 u82 82),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1356,Z7098,Z1356,Z1356⟩,(R u113 Z2572 113),Z3436⟩,⟨⟨(R u79 Z551 79),Z6562,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z7227 u82 82),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R u63 Z2811 63),Z3769⟩,⟨⟨(R u79 Z749 79),(R Z6796 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2136,Z7488,Z2136,Z2136⟩,(R u63 Z3037 63),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6020,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,Z6980,Z1135,Z1135⟩,⟨Z2390,Z7739,Z2390,Z2390⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z346 79),(R Z6232 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z7144,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,(R u36 Z2664 36),Z3575⟩,⟨⟨(R u79 Z647 79),Z6706,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1822 36),(R Z7253 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2877,Z3848⟩,⟨⟨(R u79 Z793 79),Z6838,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2166 108),(R Z7512 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3094 u44 44),(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6098,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1198 22),Z7036,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R (R Z2476 u40 40) u44 44),Z7840,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z421 1),(R Z6362 u88 88),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1483,(R (R Z7185 u82 82) u83 83),Z1483,Z1483⟩,(R Z2699 u100 100),Z3666⟩,⟨⟨Z704,Z6737,Z704,Z704⟩,⟨(R u104 Z2006 104),(R Z7288 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u49 Z2932 49),Z4769⟩,⟨⟨Z981,Z6888,Z981,Z981⟩,⟨(R u108 Z2217 108),(R Z7538 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u108 Z3114 108),(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1295 26),Z7070,(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2534 113),Z3321⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6460,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u22 Z1520 22),(R (R Z7206 u82 82) u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u113 Z2745 113),Z3724⟩,⟨⟨Z720,(R Z6760 u82 82),Z720,Z720⟩,⟨Z2083,(R Z7409 u88 88),Z2083,Z2083⟩,Z2992,(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z6909 u82 82),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7584,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3175,(R (R Z5730 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5886 u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R Z6948 u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2361,Z7688,Z2361,Z2361⟩,Z3221⟩,⟨⟨Z300,(R Z6202 u82 82),Z300,Z300⟩,⟨Z1377,Z7107,Z1377,Z1377⟩,(R u49 Z2597 49),Z3452⟩,⟨⟨(R Z562 u76 76),Z6580,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7236 u82 82),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u127 Z2834 127),Z3794⟩,⟨⟨(R u79 Z753 79),(R Z6804 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2144,(R Z7498 u88 88),Z2144,Z2144⟩,(R u127 Z3051 127),(R (R Z5261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6036 u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,Z6989,Z1171,Z1171⟩,⟨Z2397,Z7758,Z2397,Z2397⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z375 u40 40),(R Z6292 u83 83),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1442 u90 90) u96 96),Z7160,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,Z2678,Z3596⟩,⟨⟨(R u79 Z658 79),Z6716,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,(R Z7262 u82 82),Z1885,Z1885⟩,Z2886,Z3861⟩,⟨⟨(R Z941 u17 17),Z6847,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u108 Z2174 108),(R Z7518 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3099,(R (R Z5461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z6108 u83 83),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1273,(R Z7041 u82 82),Z1273,Z1273⟩,⟨(R u108 (R u104 Z2491 104) 108),Z7852,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z437 65),(R Z6398 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R Z7190 u82 82),Z1494,Z1494⟩,(R u49 Z2712 49),Z3683⟩,⟨⟨Z708,Z6745,Z708,Z708⟩,⟨(R u104 Z2013 104),(R Z7292 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u113 Z2947 113),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨Z985,Z6897,Z985,Z985⟩,⟨(R u108 Z2224 108),(R Z7554 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3119,(R (R Z5661 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6162,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1299 26),(R Z7084 u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u49 Z2543 49),Z3326⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6490,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z7212 u82 82) u88 88),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u22 Z2768 22),Z3746⟩,⟨⟨(R u15 Z727 15),(R (R Z6765 u83 83) u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2108 u33 33),Z7432,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3003,(R (R Z5091 u32 32) u96 96)⟩,⟨⟨Z1064,(R Z6915 u82 82),Z1064,Z1064⟩,⟨Z2318,Z7622,Z2318,Z2318⟩,Z3196,(R (R Z5741 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5964 u82 82),Z35,Z35⟩,⟨(R u22 Z1090 22),(R Z6953 u88 88),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2373 u38 38),Z7702,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3225⟩,⟨⟨(R u79 Z328 79),(R Z6218 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1392 u83 83),Z7126,(R Z1392 u83 83),(R Z1392 u83 83)⟩,(R u113 Z2621 113),Z3500⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z6620,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R Z1791 u33 33),(R Z7240 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u127 Z2846 127),Z3823⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6825,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2154,(R Z7502 u88 88),Z2154,Z2154⟩,(R u127 Z3062 127),(R (R Z5266 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6047 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1180 u83 83) u88 88),Z6998,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7767,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u104 Z386 104),Z6310,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z7170,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,Z2686,Z3633⟩,⟨⟨Z671,Z6722,Z671,Z671⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7268 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u104 Z2897 104),Z3868⟩,⟨⟨Z973,Z6873,Z973,Z973⟩,⟨(R u108 Z2178 108),(R Z7522 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3106,Z5484⟩⟩,⟨⟨⟨Z179,Z6118,Z179,Z179⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7045 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 Z2514 49),(R u127 Z3292 127)⟩,⟨⟨(R u65 Z447 65),Z6410,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z7196 u82 82),Z1499,Z1499⟩,(R u113 Z2727 113),Z3701⟩,⟨⟨Z712,(R Z6749 u82 82),Z712,Z712⟩,⟨(R u104 Z2066 104),(R Z7340 u83 83),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u113 Z2956 113),(R (R Z4851 u32 32) u96 96)⟩,⟨⟨Z989,(R (R Z6901 u82 82) u83 83),Z989,Z989⟩,⟨(R u108 Z2271 108),(R Z7562 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3152 127),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6174 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1303 26),(R Z7089 u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u49 Z2547 49),Z3380⟩,⟨⟨(R Z510 u90 90),Z6524,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7216 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2800 u102 102),Z3759⟩,⟨⟨(R u15 Z741 15),Z6782,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2119,Z7441,Z2119,Z2119⟩,(R Z3013 u90 90),(R (R Z5141 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6930 u83 83),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2340,Z7641,Z2340,Z2340⟩,Z3209,(R (R Z5751 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1094 22),(R Z6958 u88 88),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2380,Z7730,Z2380,Z2380⟩,Z3229⟩,⟨⟨(R u79 Z340 79),(R Z6226 u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1398 26),Z7133,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2634 113),Z3536⟩,⟨⟨(R u15 Z622 15),Z6692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7246 u82 82),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u127 Z2852 127),Z3830⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6829,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2162 u44 44),(R Z7508 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3073,(R (R Z5281 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6060,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1186 22),Z7026,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7807,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u104 Z397 104),Z6346,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1479,(R (R (R Z7174 u82 82) u83 83) u88 88),Z1479,Z1479⟩,Z2695,Z3649⟩,⟨⟨Z691,Z6730,Z691,Z691⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7280 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u49 Z2917 49),Z3881⟩,⟨⟨Z977,Z6883,Z977,Z977⟩,⟨Z2189,(R Z7529 u88 88),Z2189,Z2189⟩,Z3110,(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6128,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 Z1291 26),(R Z7051 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u113 Z2526 113),(R u127 Z3298 127)⟩,⟨⟨Z455,Z6446,Z455,Z455⟩,⟨(R u26 Z1507 26),(R (R Z7202 u82 82) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2738 113),Z3716⟩,⟨⟨Z716,(R Z6753 u82 82),Z716,Z716⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7401 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z2977,(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R Z6905 u82 82),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7566 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u127 Z3163 127),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z275,(R Z6184 u82 82),Z275,Z275⟩,⟨(R u26 Z1307 26),(R Z7094 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u49 Z2551 49),Z3399⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6540,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7223 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2804 u86 86) u102 102),Z3763⟩,⟨⟨(R u79 Z745 79),Z6791,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2131 u97 97),Z7451,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3017 u90 90),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨(R u22 Z1078 22),Z6936,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2345,Z7649,Z2345,Z2345⟩,Z3213,(R (R Z5800 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1083 22),Z6945,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2352,Z7658,Z2352,Z2352⟩,Z3218⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z6194 u82 82),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1364,Z7104,Z1364,Z1364⟩,(R u113 Z2573 113),Z3437⟩,⟨⟨(R u79 Z555 79),Z6566,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z7228 u82 82),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,(R u63 Z2814 63),Z3771⟩,⟨⟨(R u79 Z750 79),(R Z6797 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2141,(R Z7489 u88 88),Z2141,Z2141⟩,(R u127 Z3045 127),(R (R Z5247 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6028,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,Z6982,Z1136,Z1136⟩,⟨Z2393,Z7740,Z2393,Z2393⟩,(R u127 Z3248 127)⟩,⟨⟨Z349,(R Z6256 u83 83),Z349,Z349⟩,⟨(R u12 Z1414 12),Z7146,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u36 Z2666 36),Z3589⟩,⟨⟨(R u79 Z648 79),Z6708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1828 36),(R Z7254 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2880 u40 40),Z3854⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6842,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2169,(R Z7513 u88 88),Z2169,Z2169⟩,(R Z3095 u44 44),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6100,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1207 u32 32),(R Z7038 u82 82),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2477 u44 44),Z7841,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3264⟩,⟨⟨(R u1 Z424 1),(R Z6388 u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1490,(R (R Z7186 u82 82) u83 83),Z1490,Z1490⟩,Z2700,Z3668⟩,⟨⟨Z705,Z6738,Z705,Z705⟩,⟨(R u104 Z2007 104),(R Z7289 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2940 113),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨Z982,Z6890,Z982,Z982⟩,⟨(R u108 Z2218 108),(R Z7543 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3115,Z5627⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6148,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1296 26),Z7080,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3323⟩,⟨⟨(R u26 Z478 26),Z6482,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1536,(R (R Z7207 u82 82) u88 88),Z1536,Z1536⟩,Z2750,Z3733⟩,⟨⟨Z721,(R Z6761 u82 82),Z721,Z721⟩,⟨Z2084,(R Z7410 u88 88),Z2084,Z2084⟩,Z2994,(R (R Z4874 u38 38) u102 102)⟩,⟨⟨Z1023,(R Z6911 u82 82),Z1023,Z1023⟩,⟨Z2295,Z7587,Z2295,Z2295⟩,Z3177,(R (R Z5735 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5958,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1087 22),(R Z6949 u88 88),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2364,Z7694,Z2364,Z2364⟩,Z3222⟩,⟨⟨(R u15 Z308 15),(R Z6204 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1388 u83 83),Z7108,(R Z1388 u83 83),(R Z1388 u83 83)⟩,(R u49 Z2598 49),Z3458⟩,⟨⟨(R u12 Z579 12),Z6592,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1765,(R Z7237 u82 82),Z1765,Z1765⟩,(R u127 Z2837 127),Z3810⟩,⟨⟨(R u79 Z754 79),Z6817,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2145,(R Z7499 u88 88),Z2145,Z2145⟩,(R u127 Z3056 127),(R (R Z5262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1176 u83 83) u88 88),Z6990,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R Z2400 u102 102),Z7763,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z378 u40 40),(R Z6294 u88 88),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z7162,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,Z2680,Z3613⟩,⟨⟨(R u79 Z659 79),(R Z6717 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7263 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u104 Z2888 104),Z3863⟩,⟨⟨Z970,Z6854,Z970,Z970⟩,⟨(R u108 Z2175 108),(R Z7519 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3100 108),(R (R Z5462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z6110,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7042 u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u108 Z2493 108),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z440 65),Z6404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R Z7191 u82 82),Z1495,Z1495⟩,(R u49 Z2717 49),Z3684⟩,⟨⟨Z709,Z6746,Z709,Z709⟩,⟨Z2029,(R (R Z7308 u83 83) u88 88),Z2029,Z2029⟩,(R u113 Z2952 113),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨Z986,Z6898,Z986,Z986⟩,⟨(R u108 Z2225 108),(R Z7555 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3124,(R (R Z5673 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6164,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1300 26),(R Z7085 u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u49 Z2544 49),Z3327⟩,⟨⟨(R Z507 u76 76),Z6492,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7213 u82 82) u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z2774 u38 38),Z3747⟩,⟨⟨(R u15 Z728 15),(R Z6767 u83 83),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2110,Z7434,Z2110,Z2110⟩,Z3005,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z1069,(R Z6916 u82 82),Z1069,Z1069⟩,⟨Z2328,Z7629,Z2328,Z2328⟩,Z3199,(R (R Z5744 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5972,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1091 22),(R Z6955 u88 88),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2374 u38 38),Z7703,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3226⟩,⟨⟨(R u79 Z331 79),(R Z6220 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1393 u83 83),Z7127,(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u113 Z2622 113),Z3501⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z6628,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1808,(R Z7242 u82 82),Z1808,Z1808⟩,(R u127 Z2847 127),Z3826⟩,⟨⟨(R u15 Z760 15),Z6826,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2155,(R Z7503 u88 88),Z2155,Z2155⟩,(R u127 Z3063 127),(R (R Z5267 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z6050,Z88,Z88⟩,⟨(R Z1181 u83 83),Z6999,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7768,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3256 127)⟩,⟨⟨Z390,Z6312,Z390,Z390⟩,⟨Z1470,Z7171,Z1470,Z1470⟩,Z2688,Z3635⟩,⟨⟨Z688,Z6727,Z688,Z688⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7270 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u104 Z2899 104),Z3874⟩,⟨⟨Z974,Z6880,Z974,Z974⟩,⟨Z2181,(R Z7525 u88 88),Z2181,Z2181⟩,(R u108 Z3107 108),Z5489⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6120,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1287 u81 81),(R Z7047 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2518 49),(R u127 Z3293 127)⟩,⟨⟨(R u65 Z449 65),Z6412,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R Z7198 u82 82),Z1500,Z1500⟩,(R u113 Z2731 113),Z3703⟩,⟨⟨Z713,(R (R Z6750 u82 82) u88 88),Z713,Z713⟩,⟨(R u104 Z2076 104),(R Z7397 u83 83),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u113 Z2958 113),(R (R Z4852 u32 32) u96 96)⟩,⟨⟨Z990,(R Z6902 u82 82),Z990,Z990⟩,⟨(R u108 Z2274 108),(R Z7563 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3153 127),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z244,(R Z6176 u82 82),Z244,Z244⟩,⟨(R u26 Z1304 26),(R Z7091 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u49 Z2548 49),Z3392⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6526,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7217 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2801 u86 86),Z3760⟩,⟨⟨(R u79 Z742 79),Z6783,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2121,Z7442,Z2121,Z2121⟩,(R Z3014 u90 90),(R (R Z5142 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6932 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2342,Z7642,Z2342,Z2342⟩,Z3210,(R (R Z5791 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1095 22),Z6969,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2384,Z7732,Z2384,Z2384⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z341 79),(R Z6227 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1402 12),Z7134,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R Z2645 u83 83),Z3538⟩,⟨⟨(R u15 Z634 15),Z6696,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7247 u82 82),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2855,Z3831⟩,⟨⟨(R u15 Z767 15),Z6830,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2163 108),(R Z7509 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3075,(R (R Z5282 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1192,Z7033,Z1192,Z1192⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7837,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z400 u88 88),Z6348,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1480,(R (R Z7176 u82 82) u83 83),Z1480,Z1480⟩,(R Z2696 u100 100),Z3652⟩,⟨⟨Z694,(R Z6731 u82 82),Z694,Z694⟩,⟨Z1977,(R Z7281 u82 82),Z1977,Z1977⟩,(R u49 Z2920 49),Z3885⟩,⟨⟨Z978,(R Z6884 u82 82),Z978,Z978⟩,⟨(R Z2210 u44 44),(R Z7530 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u108 Z3111 108),(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,Z6130,Z194,Z194⟩,⟨(R u26 Z1292 26),(R Z7052 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u113 Z2527 113),(R Z3316 u96 96)⟩,⟨⟨Z459,Z6448,Z459,Z459⟩,⟨(R u22 Z1508 22),(R (R Z7203 u82 82) u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2739 113),Z3719⟩,⟨⟨Z717,(R Z6754 u82 82),Z717,Z717⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7402 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u26 Z2978 26),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R Z6906 u82 82),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7567,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u127 Z3164 127),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z284,(R Z6186 u82 82),Z284,Z284⟩,⟨(R u26 Z1308 26),Z7095,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2568 113),Z3432⟩,⟨⟨(R u15 Z525 15),Z6548,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1712,(R Z7224 u82 82),Z1712,Z1712⟩,(R (R Z2805 u86 86) u102 102),Z3764⟩,⟨⟨(R u79 Z746 79),Z6792,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2133 u97 97),Z7458,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3018,Z5166⟩,⟨⟨(R u22 Z1079 22),Z6937,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2347,Z7650,Z2347,Z2347⟩,Z3214,(R (R Z5801 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24290 ok24290)
