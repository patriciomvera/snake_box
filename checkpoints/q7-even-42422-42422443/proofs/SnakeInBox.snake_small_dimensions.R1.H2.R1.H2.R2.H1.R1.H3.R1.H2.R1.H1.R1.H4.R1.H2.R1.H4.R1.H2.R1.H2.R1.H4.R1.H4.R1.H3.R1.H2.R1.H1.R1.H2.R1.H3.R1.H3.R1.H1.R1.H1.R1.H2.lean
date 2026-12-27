import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 1080949679992307736) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 16912449612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144652) (lf 9932996628) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 92368171745412) (lf 878297594512916496) (lf 92368171745412) (lf 92368171745412)) (node (lf 12550791339) (lf 1135039055815114776) (lf 12550791339) (lf 12550791339)) (node (lf 16174948497) (lf 1044940126038065160) (lf 16174948497) (lf 16174948497)) (node (lf 16712130791) (lf 111063828348996) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697043081) (lf 622627) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508531) (lf 9150449844055423057960) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120868889) (lf 990900776048754758) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 936859778536783920) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 7895990169053459496976) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656265465884) (lf 131953610063926) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925315) (lf 7748515291257270468616) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 990906274479308880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 95662612267032) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 131956025983066) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 909808495837659156) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 107214866432024) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 8855256896282189807644) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929188018558074372242) (lf 990896931314827284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956185273) (lf 13556940874) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403094675) (lf 116561319460940) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150404811357684154414) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 630578717843881992) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658034753) (lf 7231970454783723536440) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129505521685) (lf 7822257235954015617040) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 9150449853951027707962) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 1080966172666970136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625501773) (lf 1135043453861691468) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507192074449) (lf 12348489776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 62125695688721) (lf 131951865233436) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 13288333382) (lf 5704818709) (lf 5704818709)) (node (lf 16846315739) (lf 891803990382477350) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408787) (lf 79169937670160) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 11677564974) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 97865662087176) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1044936275868319800) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 116557896908816) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118368) (lf 113262583201856) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108807751488355205487820840) (lf 7231952416195958210572) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145800) (lf 16643981336) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405666967751) (lf 9150666042126304673878) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 11946262578) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 1135014320159031342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 7822203205952626606120) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 945849386612178986) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 101162317971504) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 9150287701274697891856) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150666020136072118318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181573280) (lf 882780298319101960) (lf 17181573280) (lf 17181573280)) (node (lf 3178773) (lf 909834884653596740) (lf 3178773) (lf 3178773))) (node (node (lf 778267) (lf 9298113855443775946768) (lf 778267) (lf 778267)) (node (lf 11953940565911115702338) (lf 8855392024062220468288) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1117024664621465768) (lf 909804098328018956) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 4362346521) (lf 837761893560287256) (lf 4362346521) (lf 4362346521)) (node (lf 963883583311200390) (lf 131955220676686) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 909808493555744788) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 878307490117713936) (lf 2885787659) (lf 2885787659)) (node (lf 15772115115) (lf 92369446043676) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 12818939916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 7674566190327676371080) (lf 13826023502) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 116559507521576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978123) (lf 990902975072010314) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105535) (lf 114356457701424) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 6863008529720864587792) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 963870381587398710) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 909801898767892488) (lf 1876069) (lf 1876069)) (node (lf 3506473) (lf 990907374527807570) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 837769590141796376) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921925) (lf 138554572243056) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946225) (lf 11140464678) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944059559947) (lf 5100560408) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 7822257242551085383708) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 12819152934) (lf 6241820755) (lf 6241820755)) (node (lf 136905708339384) (lf 13959528528) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 7822257252446690033710) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 7453367412465659838520) (lf 2105597) (lf 2105597))) (node (node (lf 85837127537679366701088780) (lf 9297996761853464100880) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 116560715481146) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 927847081589604376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 8043744299713359953998) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507124957392) (lf 13556596784) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3154239495) (lf 1116999920441557020) (lf 3154239495) (lf 3154239495)) (node (lf 62126769446929) (lf 963856087936237596) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045589) (lf 13959422032) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 7748569350945473429542) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408773) (lf 981863889643962384) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 119858445107246) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353181) (lf 108860778528776) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 882808888305942588) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730837) (lf 136349106503696) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 131954281152576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028456) (lf 828739304498331660) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 117653516156952) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071971074416623758) (lf 9298276037806919712880) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727597867123) (lf 111063023042616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175837705) (lf 1116999922186387510) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685090995) (lf 7822239234749645635624) (lf 12685090995) (lf 12685090995)) (node (lf 135804116164807) (lf 115455096930352) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606779068) (lf 909830483788398640) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1677910037) (lf 92368640737296) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 837769591349788726) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 990866690986606600) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 945863681135755332) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 9298122862643030704144) (lf 1319067) (lf 1319067)) (node (lf 125908377182341) (lf 9150548936441364922432) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742763) (lf 76973599457292) (lf 7315742763) (lf 7315742763)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 1319069) (lf 954855485616750616) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 119860995244116) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 81371645476884) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 954852740864573456) (lf 5033517067) (lf 5033517067)) (node (lf 12684976269) (lf 9297915703657241051164) (lf 12684976269) (lf 12684976269)) (node (lf 120410953392339) (lf 76973062479884) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 120959567364166) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936836693155217544) (lf 14631329882) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 136350717116456) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1044950569250971730) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 127550597431344) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 7822239221555506102288) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 1135007169977614390) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 81373255860236) (lf 7852630117) (lf 7852630117)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 954863182198259736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 1117009263874179148) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722499121) (lf 114360350015526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887797105876965343236) (lf 117658683621400) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 7822284264148849655836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 1564720) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615731) (lf 14093811794) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 1135043458626453624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 9297996778346138517550) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 7231790284410349322248) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105585) (lf 882806689819557944) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736230924) (lf 7822284257551779889168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 138550948364346) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 8560036924712169029644) (lf 16577781959) (lf 16577781959)) (lf 3309881))) (node (node (node (lf 2617368583) (lf 3228021) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 1116998268757737496) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 9150566958536455831630) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 15570108464) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 1080971124227833896) (lf 9731956871) (lf 9731956871)) (node (lf 63225878470707) (lf 8043708243428550230044) (lf 63225878470707) (lf 63225878470707)) (node (lf 117112149942421) (lf 14764728412) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329366109) (lf 1044932977064558640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910023) (lf 6420169578360718196752) (lf 1677910023) (lf 1677910023)) (node (lf 1116998273120780456) (lf 963865983540887598) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 120955406614536) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 936852083834486844) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 981863889644388368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 963875879145537600) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 8117450174931155845132) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698237606) (lf 138546787221528) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523155985) (lf 9127583752) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936101522781798484) (lf 127555697705016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429028706310520840) (lf 12886237248) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103366442500244) (lf 102265856147496) (lf 103366442500244) (lf 103366442500244)) (node (lf 135254360342726) (lf 945857083193573432) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056887) (lf 103361341259824) (lf 1056887) (lf 1056887))) (node (node (lf 3825410069) (lf 9150341744470226436112) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 864791189114060854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 107759925035076) (lf 3473693) (lf 3473693))) (node (node (lf 1269911) (lf 9298275985030361579536) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 9298239982621621616704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 103364025614356) (lf 16846250187) (lf 16846250187)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 819750793317302296) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 119861129461846) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 8117450179329202356244) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 13624254603) (lf 13624254603)) (node (lf 1540236) (lf 9150368772665060474908) (lf 1540236) (lf 1540236)) (node (lf 133605361377491) (lf 891794096455729172) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131065) (lf 114362765934666) (lf 8121131065) (lf 8121131065))) (node (node (lf 3422724115) (lf 16644333688) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 9298113868637915480104) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 12818743404) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 7453313365971596410930) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 9297978747454954586128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548445) (lf 9298239977124063477814) (lf 1548445) (lf 1548445)) (node (lf 15571132612) (lf 7453151215494289850380) (lf 15571132612) (lf 15571132612)) (lf 3260721))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 864793387331960856) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 1117010363385823308) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225344864161882050265136) (lf 11408900138) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731940485) (lf 136352529055768) (lf 9731940485) (lf 9731940485)) (node (lf 26941189333009) (lf 113260167282716) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820741) (lf 12819333180) (lf 6241820741) (lf 6241820741)) (node (lf 16980599027) (lf 15570141288) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981044251920580612) (lf 819734300642705424) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 7896071250339426730030) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 666607519426314248) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 8560226100085774745656) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 9150449830861283524624) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241712) (lf 9298113878533520130106) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243881) (lf 936825693676109836) (lf 62129454243881) (lf 62129454243881)) (lf 3326269))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 14227767320) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 9150548947436481200212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896947) (lf 107764085456946) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 9298239962830412316700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120960574963860) (lf 884831) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672658419772) (lf 936849882931986480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659591) (lf 85771570872336) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 9298086850338686091310) (lf 67623924949035) (lf 67623924949035)) (node (lf 17181671632) (lf 6789149491433807593480) (lf 17181671632) (lf 17181671632)) (node (lf 3440913) (lf 7674755369545411149892) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 9150512881256066826256) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 8043708263219759530048) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 7674755338759085572108) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 1080980466318344216) (lf 1400875) (lf 1400875)) (node (lf 1513254010252525584) (lf 891787499385962504) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7986896983) (lf 111063291478076) (lf 7986896983) (lf 7986896983))) (node (node (lf 79724190736521) (lf 1116998271643877440) (lf 79724190736521) (lf 79724190736521)) (node (lf 12617924756) (lf 105564391079976) (lf 12617924756) (lf 12617924756)) (node (lf 1108003719927611542) (lf 1044942872669577284) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007735) (lf 990899676335603760) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 95667175669776) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 9298023804341949300790) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 945866979670638666) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 864776894657298456) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 14362001484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 114359142055956) (lf 68727060930667) (lf 68727060930667)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 1116978477548142616) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 116562057658446) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408012) (lf 9933062164) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 92368641532038) (lf 878301992559493136) (lf 92368641532038) (lf 92368641532038)) (node (lf 11745452171) (lf 1135043453861691416) (lf 11745452171) (lf 11745452171)) (node (lf 131955422773392) (lf 1044909887320743944) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130775) (lf 114362363281476) (lf 16712130775) (lf 16712130775))) (node (node (lf 114909770817677) (lf 1335372) (lf 114909770817677) (lf 114909770817677)) (node (lf 30239992635415) (lf 9298023796645367906344) (lf 30239992635415) (lf 30239992635415)) (node (lf 189124053745748) (lf 1044943978019749958) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105595) (lf 990902974870536240) (lf 2105595) (lf 2105595))) (node (node (lf 3959644171) (lf 8855220860888101011472) (lf 3959644171) (lf 3959644171)) (node (lf 12953559227) (lf 136351656640566) (lf 12953559227) (lf 12953559227)) (node (lf 1925283) (lf 882780301003620360) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 990906275016179792) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1080959575597105176) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 136354072559706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 8117513229723985657876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 107215269134360) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 9150404801462079504412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 990873288258060308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477928) (lf 115462680232016) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013707411) (lf 117660831105100) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9297978763947629002798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241050) (lf 6789032397843495747592) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8657969217) (lf 7453331383668640809016) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 7896044212248988041232) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 9298023806540972556346) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 111060070252556) (lf 6912794663) (lf 6912794663)) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 1116994970222805016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140365) (lf 7896161339924160348238) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303419314385) (lf 12616958000) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3154255887) (lf 107212853313564) (lf 3154255887) (lf 3154255887)) (node (lf 35737416572945) (lf 136349911810076) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433429) (lf 13557555274) (lf 7852433429) (lf 7852433429)) (node (lf 16846315707) (lf 7231952430489609371686) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 927820693310210064) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 113261375242286) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 101164197019656) (lf 139103053766869) (lf 139103053766869)) (node (lf 3318163) (lf 101162855268408) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 117657408552976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 7453313345080875483148) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786848227366) (lf 16912449560) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1071971074416656582) (lf 9298239994716249522262) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846315699) (lf 11946328114) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 8855220874082240544808) (lf 16308986035) (lf 16308986035)) (node (lf 5839151175) (lf 105014769909802) (lf 5839151175) (lf 5839151175)) (node (lf 141304224522429) (lf 101162854842416) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642887) (lf 6420223621556246741008) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 9298239972726016966702) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 909801896485978120) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 8117504248913009967172) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 8043744265628499492880) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 9150539929242110165056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621449384) (lf 8117504218126684389388) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 4362346513) (lf 864783491727163416) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 136353267253326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 990873288056373268) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 10939924496) (lf 5033271307) (lf 5033271307)) (node (lf 15771984011) (lf 7600815248872875294748) (lf 15771984011) (lf 15771984011)) (node (lf 102157552558725185994768402) (lf 9396019212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 13154222148) (lf 16577781975) (lf 16577781975))) (node (node (lf 936828446616682632) (lf 14228676692) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 117659019165736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104575551798932480008470554) (lf 111063493083210) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 115455969345584) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 7084369458605781860368) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 981884780365316150) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 909801899304763400) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 115456506429522) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 864791188308672536) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928820162635) (lf 138555109113976) (lf 59928820162635) (lf 59928820162635)) (node (lf 70926084186217) (lf 101166210285606) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143932939) (lf 5100822552) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971431) (lf 8855274910680699322396) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 12819185706) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315186360) (lf 13959594064) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013756563) (lf 1117010368419266646) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 7896044228741662457902) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 630578721870413832) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 7674728341350577111096) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 119859250413626) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 9396125708) (lf 15638257831) (lf 15638257831)) (lf 3506487))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 954868679756480536) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 9150548944137946316878) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541456) (lf 13959299120) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301723143) (lf 878297596123529256) (lf 5301723143) (lf 5301723143)) (node (lf 11215908654132681310224) (lf 1080949679992700956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327135043605) (lf 14094426194) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 8560226090190170095654) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 1080943082922508304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526441) (lf 131953073193006) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 111059801817096) (lf 139103053717661) (lf 139103053717661)) (node (lf 3211529) (lf 8117477222917199183932) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730829) (lf 138548129792016) (lf 121508719730829) (lf 121508719730829)) (node (lf 1597507) (lf 136352327729216) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 828739305035202572) (lf 136905372803303) (lf 136905372803303)) (lf 3178821))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 119852807847960) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071970524325265550) (lf 1564767) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867093) (lf 114361557975096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 13087752250) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606357) (lf 7896026211044618059816) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 120952655151152) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606779068) (lf 945859281344233520) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1677910025) (lf 756683907336044560) (lf 1677910025) (lf 1677910025)) (node (lf 138001260109995) (lf 8855274924974350483510) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1044909887320358920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 945863681672626244) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 9150566924451595370512) (lf 1319063) (lf 1319063)) (node (lf 125358554259650) (lf 9298122889031309770816) (lf 125358554259650) (lf 125358554259650)) (node (lf 7181262891) (lf 91269397528596) (lf 7181262891) (lf 7181262891)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 1080956277062172696) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385855918146) (lf 131955623329876) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 7674674278363839266836) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 954870333050617872) (lf 9597722763) (lf 9597722763)) (node (lf 12617859212) (lf 7084333436405832597532) (lf 12617859212) (lf 12617859212)) (node (lf 133605092925651) (lf 12819005460) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 127556637229126) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 138549740404776) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 115455969452114) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 127551134302256) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 7896026197850478526480) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 8855392018564662329398) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 666609713886167052) (lf 7315693637) (lf 7315693637)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1080963973643681816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1135023662652096588) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 120957419880486) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797112474035109892) (lf 117660831105048) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664227982) (lf 8855301932278463594524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 778288) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 127558113624156) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 702640708586242064) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 105564793733166) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 7674512142180183867400) (lf 68725718556749) (lf 68725718556749)) (node (lf 17248952513) (lf 7674755362948341383224) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 7896071233846752313360) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222010417) (lf 963872580610654266) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781927) (lf 828739301008605196) (lf 16577781927) (lf 16577781927)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 1135012667535654936) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 9298140911126400680014) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255348851) (lf 884784) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745239183) (lf 878307492130979886) (lf 11745239183) (lf 11745239183)) (node (lf 63225610002451) (lf 9298113862040845713436) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510330671253) (lf 15570821224) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366077) (lf 882806686598234160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 6715317483540607893520) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1080959575597350958) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 127552476479496) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 990895279363031100) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 1116971880478769168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 1080969471202000960) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 882782500026875916) (lf 132506789388457) (lf 132506789388457)) (lf 3293509))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 981897974504865816) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434513) (lf 747672311309844488) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 12348915768) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 12885450816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12617973938) (lf 7822257249148155150376) (lf 12617973938) (lf 12617973938)) (node (lf 118211594469526) (lf 909834883244310596) (lf 118211594469526) (lf 118211594469526)) (node (lf 1056879) (lf 103361878130736) (lf 1056879) (lf 1056879))) (node (node (lf 2214797321) (lf 6715398548333900709904) (lf 2214797321) (lf 2214797321)) (node (lf 9224227824150619963546) (lf 7822284278442500816950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 7453313342881852227592) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 909835983628353606) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 756690501989793816) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 107762072190996) (lf 16846250155) (lf 16846250155)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 837765192095219736) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 131955757547606) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 882786898073387028) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1135014318145765392) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 909808494965243924) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121032761) (lf 120959835799626) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570207763) (lf 16644595832) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 7084369475098456277038) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 5460866824533992112136) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067569) (lf 7748515314347014651954) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 7084387473004291375120) (lf 1286173) (lf 1286173)) (node (lf 2072765) (lf 105565599039546) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 666609717912698892) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 12482723864) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140421) (lf 1135024762163740748) (lf 51132727140421) (lf 51132727140421)) (node (lf 111225898279995991998988336) (lf 111062083518506) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537279629) (lf 138551552344088) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688745) (lf 116558702215196) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852499029) (lf 13154902084) (lf 7852499029) (lf 7852499029)) (node (lf 16980599019) (lf 15570206824) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046450943836164) (lf 837748699420622864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 8855301942174068244526) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788973043788) (lf 91268592222216) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3219847) (lf 936849884811231288) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730843) (lf 9298023783451228373008) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 9150666026733141884986) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227497) (lf 990868890009862156) (lf 62129454227497) (lf 62129454227497)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 14362001432) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300615) (lf 9298239993616737894484) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 108863597101106) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 7084333443002902364200) (lf 12550856883) (lf 12550856883)) (node (lf 117112082825364) (lf 1564788) (lf 117112082825364) (lf 117112082825364)) (node (lf 114852675792889672658288700) (lf 945857082320945200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 702640711807500304) (lf 5838921751) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 8855392014166615818286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14765654176) (lf 801715503818473480) (lf 14765654176) (lf 14765654176)) (node (lf 3457297) (lf 7748542345840383574084) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 9298086833846011674640) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 7748542315054057996300) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260743))) (node (node (node (lf 756683911430455428) (lf 89619861536784) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 1117009263874179096) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271052884099088) (lf 909801897895477256) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986667575) (lf 114361826410556) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059469) (lf 1116999922857476160) (lf 114908697059469) (lf 114908697059469)) (node (lf 12617973908) (lf 864783492532666408) (lf 12617973908) (lf 12617973908)) (node (lf 8120885333) (lf 107759388057668) (lf 8120885333) (lf 8120885333)) (node (lf 1007727) (lf 107759387836464) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 783705505100316688) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 12214435894) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 828737105475076104) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 990902975944425546) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 10469212184) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 14630469708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722712141) (lf 115458653700116) (lf 62129722712141) (lf 62129722712141)) (lf 3293521))))) (node (node (node (node (node (lf 90119) (lf 3293523) (lf 90119) (lf 90119)) (node (lf 4362346525) (lf 783718697226534936) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 117661569302606) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590604) (lf 828743699055116308) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 92368641532036) (lf 878304191582781456) (lf 92368641532036) (lf 92368641532036)) (node (lf 15772016811) (lf 6862945485923151052828) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 74774039224328) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 115461874925636) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817673) (lf 622659) (lf 114909770817673) (lf 114909770817673)) (node (lf 65424633258023) (lf 11274911784) (lf 65424633258023) (lf 65424633258023)) (node (lf 189121772027928) (lf 108864469893190) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105591) (lf 1044946171204288560) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 9150368766067990708240) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 138550679928886) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 882780301540491272) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 1044949470544724048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1116988373152940056) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 138553095848026) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 945837292856688660) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 1335320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 102265050841116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 1044916484390510612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315186360) (lf 120960238452816) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 131952334995532) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 7084387489496965791790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820175514) (lf 7231754255613330292744) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249050873) (lf 8117414170323392626744) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 8855274904083629555728) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 12482871354) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 114358605185036) (lf 16040927463) (lf 16040927463)) (lf 3326259))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 12885426200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 8043735292514105196622) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153054011731804368) (lf 13153894448) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301739535) (lf 954870333855924252) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446953) (lf 138548935098396) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 13556768842) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 8560118003799113007142) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670533) (lf 954842291477086224) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 116559910174766) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 103363220307976) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 7453367414664683094076) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 119856431841296) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 117660629778496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196222757368004648) (lf 7674674273965792755724) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582280) (lf 113254932774936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 936862535504150670) (lf 9298276023513268551766) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16309182643) (lf 107764488110136) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854093) (lf 878307492667850806) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 7084369471799921393704) (lf 16308920467) (lf 16308920467)) (node (lf 5839151127) (lf 107758515421232) (lf 5839151127) (lf 5839151127)) (node (lf 140754468946140) (lf 882808885621522480) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429905047) (lf 6862945479326081286160) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 9298276001523035996206) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 936823494652854280) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 936856481880997956) (lf 3293461) (lf 3293461))) (node (node (lf 516111) (lf 8855401004873196158992) (lf 516111) (lf 516111)) (node (lf 11953940565910645915652) (lf 9298113881832055013440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 936825695555420172) (lf 1925227) (lf 1925227)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 11274616856) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 138552290541646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1044916484390125588) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 9664225296) (lf 2885804043) (lf 2885804043)) (node (lf 102816082649227) (lf 7822176177757792567324) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 909804096918732812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 13154287684) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233932) (lf 14362894422) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 119858042454056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 111057922941002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 120953527566384) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 100065222246416) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 1080963973643862070) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 936823497069035528) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 1044956067077619804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 56628540137479) (lf 12214255640) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535388921869) (lf 981897974504865868) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722695761) (lf 107763280150566) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559941) (lf 113262784528408) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 105563585773596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 11409285162) (lf 7852433491) (lf 7852433491)) (node (lf 140754200363192) (lf 127557442535506) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 8855274920576303972398) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 81372987424776) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105593) (lf 7748515317645549535288) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 864770298393133072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 131953878499386) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 9396191244) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 981890277923356696) (lf 31339370061863) (lf 31339370061863)) (node (lf 59929625468941) (lf 9298122896727891165262) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153054011731804368) (lf 14093533232) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301985295) (lf 878307491728326696) (lf 5301985295) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 1116978477548535836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785989) (lf 14093639762) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 936839989206581286) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1116971880478343184) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 136351119769646) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 114358336749576) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293449) (lf 909830486070214716) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 927820693310636048) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 7453367388276404027404) (lf 132506789404841) (lf 132506789404841)) (lf 3195205))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 22541666164741) (lf 22541666164741)) (node (lf 128105521160329) (lf 131948912148504) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 666607518017028104) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 115461069619256) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44533509398537) (lf 1116999922454822970) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685041813) (lf 9150404808059149271080) (lf 12685041813) (lf 12685041813)) (node (lf 135804116164759) (lf 105015306780722) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104999932092) (lf 990895278289027120) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 31337759285257) (lf 7822176171160722800656) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 9150422830154240180278) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 74774038839304) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 990899677409542212) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 9150666003643397701648) (lf 1319055) (lf 1319055)) (node (lf 116561454579844) (lf 9150566950839874437184) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943819) (lf 9932505108) (lf 16040943819) (lf 16040943819)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 1319057) (lf 1116985074618007576) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 7453367392674450538516) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 1116982327450206224) (lf 10403029131) (lf 10403029131)) (node (lf 1540266) (lf 95667980976156) (lf 1540266) (lf 1540266)) (node (lf 118211795902611) (lf 9932890132) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131113) (lf 13288439878) (lf 8121131113) (lf 8121131113))) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 1080956277062467624) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 120953527591004) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 7785513008) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 8855256889685120040976) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 9150539923744552026166) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 6789068428839538032652) (lf 7852564549) (lf 7852564549)) (lf 3506479))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 1116992771199516696) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 981902372551442508) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279995991999184976) (lf 127554489745446) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940491) (lf 119859854393368) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 12819251250) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 14764834908) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496389) (lf 756683904919994384) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 864786791067549742) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 7748299118475156291592) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105537) (lf 8560199078488010473528) (lf 2105537) (lf 2105537))) (node (node (lf 103914386186389) (lf 8043645186436697161744) (lf 103914386186389) (lf 103914386186389)) (node (lf 70922862534705) (lf 981886979388571706) (lf 70922862534705) (lf 70922862534705)) (node (lf 15503777959) (lf 882782497342357516) (lf 15503777959) (lf 15503777959)) (lf 3391803))) (node (node (node (lf 79187223900077411688054791) (lf 3309941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57728185999399) (lf 622616) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139599) (lf 9150666037728258162766) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679251) (lf 950320) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 11678277678) (lf 13892722831) (lf 13892722831)) (node (lf 63225878437907) (lf 8043744272225569259548) (lf 63225878437907) (lf 63225878437907)) (node (lf 120960574963908) (lf 15570108511) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329235005) (lf 891813885987192880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 6862891436130552741904) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 1116988373153185838) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248788689) (lf 9127690248) (lf 17248788689) (lf 17248788689)) (node (lf 3375377) (lf 1044938474891575356) (lf 3375377) (lf 3375377))) (node (node (lf 8117414155484147122316) (lf 1134986279256686608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 1116998268757835840) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 882782500563746828) (lf 136904835899561) (lf 136904835899561)) (lf 3342661))) (node (node (node (lf 9740061028098481635332) (lf 3473791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 1080977167783411736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843418129) (lf 74773166424072) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147479) (lf 12348981304) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 13087801408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366442500244) (lf 8043618178033072422952) (lf 103366442500244) (lf 103366442500244)) (node (lf 135254360342678) (lf 945863680263340100) (lf 135254360342678) (lf 135254360342678)) (node (lf 1056863) (lf 909834881834975280) (lf 1056863) (lf 1056863))) (node (node (lf 3825410057) (lf 6862972500923845558288) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 8855301946572114755638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 936857581929496646) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 783712100156669976) (lf 1564827) (lf 1564827)) (node (lf 56630151012359) (lf 13825065036) (lf 56630151012359) (lf 56630151012359)) (node (lf 15772246187) (lf 108861583835156) (lf 15772246187) (lf 15772246187)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 864786790262095896) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 136353804124246) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 882786898610257940) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 107212852920344) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 100066027552796) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 945860935041040404) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 127556905664586) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 76974940848136) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 882803391284674610) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 102264245534736) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 7822284280641524072506) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 9395634188) (lf 7047274567) (lf 7047274567)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3260781) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 102259682131992) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 1117024657037197388) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991730552880) (lf 114360618450986) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 10537246853) (lf 10537246853)) (node (lf 35737416622097) (lf 117658213859356) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820693) (lf 13154115652) (lf 6241820693) (lf 6241820693)) (node (lf 16980599003) (lf 950380) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 864770297587499024) (lf 10537312403) (lf 10537312403)) (node (lf 66524279021593) (lf 9150449847353957941294) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853205) (lf 93467615510536) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 936849885348102200) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 9664299024) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288176160) (lf 9298239979323086733370) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528037642281) (lf 76973062094860) (lf 66528037642281) (lf 66528037642281)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 14630469656) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967755) (lf 8855419057754612645974) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 114361155321906) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 1116999921649516590) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 950367) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672121417788) (lf 990893079265738800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 7895909104260166680592) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 9150539919346505515054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17181671584) (lf 828737101985349640) (lf 17181671584) (lf 17181671584)) (node (lf 3490065) (lf 8117477227315245695044) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 7896161305839299887120) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 8117477196528920117260) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293511))) (node (node (node (lf 79174032212100) (lf 107212047581200) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 1135023662652096536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948559) (lf 945830694914506760) (lf 16174948559) (lf 16174948559)) (node (lf 113038991888536552793096246) (lf 120958896275516) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 7822284270745919422504) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 909835982755938374) (lf 5839167513) (lf 5839167513)) (node (lf 1007711) (lf 107759924707376) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 7600842263873569800208) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 116560447045686) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 828737106011947016) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 111058459918410) (lf 3473695) (lf 3473695))) (node (node (lf 855771900466610318) (lf 85767007469592) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12027736546106338197510) (lf 16107044940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930637) (lf 120956211920916) (lf 68727060930637) (lf 68727060930637)) (lf 3162451))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 2214797329) (lf 819747494782369816) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 119860592590926) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314358860) (lf 882786895388868628) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1138699) (lf 1138699)) (node (lf 12550758539) (lf 7084306414808068325404) (lf 12550758539) (lf 12550758539)) (node (lf 50033618231379) (lf 105012488208392) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 120959433146436) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 1597516) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258007) (lf 113260972589096) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 945866978798223434) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 111057922768944) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 9297942718657935556624) (lf 10537361555) (lf 10537361555)) (node (lf 1548475) (lf 954863182198439990) (lf 1548475) (lf 1548475)) (node (lf 8929278100447367282850) (lf 891787500795248648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 114356994801744) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 1135002771930857496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 136355548954736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 990873289667346452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 1597464) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 837755297698627612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 81371108990996) (lf 1744981) (lf 1744981)) (node (lf 140754200477880) (lf 127557308317776) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013723795) (lf 963886881576763476) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 102266258800686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 7453115184498247565320) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050865) (lf 846777892263657528) (lf 17249050865) (lf 17249050865))) (node (node (lf 85835946946058649289785356) (lf 9150422809263519252496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 113262180548666) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 120955675049996) (lf 16577798375) (lf 16577798375)) (lf 3359031))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322021408760414342) (lf 105558217064472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 9298113889528636407886) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663541480) (lf 13288128560) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723147) (lf 963877533110681628) (lf 5301723147) (lf 5301723147)) (node (lf 62125695639569) (lf 927827290380402716) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995510293) (lf 13960208464) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 7674737338654227218470) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295474325) (lf 963849490866044944) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184567) (lf 117659421818926) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 107761266884616) (lf 14832803997) (lf 14832803997)) (node (lf 3408135) (lf 8117450201319434911804) (lf 3408135) (lf 3408135))) (node (node (lf 121506572181645) (lf 131951059927056) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 119859653066816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044840) (lf 8560117989505461846028) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522881))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 116553870311448) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071971074416656526) (lf 9150666044325327929434) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1126035163082014898) (lf 108863999754296) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 26939175854089) (lf 13087719478) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426780905495) (lf 111057050353712) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754468946108) (lf 891816085010481200) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 963870385950048390) (lf 7084306408210998558736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393243) (lf 7084387493895012302902) (lf 138001394393243) (lf 138001394393243)) (node (lf 876647) (lf 945830694041813000) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 8117513256112264724548) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 9150548910053085855760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 8855401031261475225664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742795) (lf 990868891083964428) (lf 7315742795) (lf 7315742795)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 927833887449874456) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 117661971955796) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 81371108605972) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 13087408144) (lf 2885902347) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 8043537106642709839900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 990868890211549196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 114362497499206) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233928) (lf 14631067738) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 131952670539816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 990907373118521426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 120954064437296) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 7600878292670588829712) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1116992771199696950) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 945830696323792904) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 127551134335080) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 100060658843672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 963886874261880908) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722695729) (lf 111061815083046) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42333143965709) (lf 116561319460888) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 864776895462899740) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 516144) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 14093746258) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1117024662070427760) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 9150422825756193669166) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 666607514862911496) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018049) (lf 882806689282687032) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663780156267462668) (lf 7600923328666862616592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 136351925076026) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 6789149493632830849036) (lf 16040911015) (lf 16040911015)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 1080969471201902616) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 8855419053356566134862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663492304) (lf 14764703792) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 9731956875) (lf 13087604776) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 1134992876326453276) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 14765514844) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727732084845) (lf 936839989743452198) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 1134986279256260624) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 138550143057966) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 115457848393736) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 8560226102284798001212) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 963849490866470928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 927847081589702720) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 7674728317161321299980) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 101166412513416) (lf 136347495530520) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434573) (lf 12818907144) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724918087124272316500) (lf 120958627840056) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82208726765350394861289480) (lf 1135014320964337722) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685090965) (lf 7084387486198430908456) (lf 12685090965) (lf 12685090965)) (node (lf 135804116066455) (lf 936849883938816056) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468700348) (lf 1044938474622779440) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1677893641) (lf 8855193839290336739344) (lf 1677893641) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 105565330604086) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 74774575710216) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 990899677946413124) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 9298239956233342550032) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 9150666030031676768320) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1581217) (lf 1134999473395925016) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 138552693194836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 7748515297854340235284) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 11476770955) (lf 11476770955)) (node (lf 1392780) (lf 8855220867485170778140) (lf 1392780) (lf 1392780)) (node (lf 120410819158163) (lf 828743701672427540) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306077753) (lf 13288505414) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8855392010868080934952) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 127550597431391) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058960071049406) (lf 7231952437086679138354) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698373275) (lf 9150404794865009737744) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 9150666024534118629430) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 7231790286609372577804) (lf 15638241477) (lf 15638241477)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 1135007169977434136) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688525) (lf 1080981565829988428) (lf 51132458688525) (lf 51132458688525)) (node (lf 111225898279995991999184944) (lf 11140956198) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10537246859) (lf 131954482479128) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622121) (lf 10469605404) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158293) (lf 12819300408) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 14764900444) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 783705503086870544) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 7822284274044454305838) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 666607518889443336) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 909828287046959160) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 8855301925681393827856) (lf 121506572230805) (lf 121506572230805)) (node (lf 96716463925156082222497824) (lf 1116994970222952506) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1908841) (lf 909804095509233676) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 13825064984) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 8855401042256591503444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 101167015591986) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 9150666010240467468316) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990909030104334484) (lf 1564780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68726792364093) (lf 909828284765110320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175943) (lf 7084252365015470014480) (lf 3691175943) (lf 3691175943)) (node (lf 32439015923739) (lf 9150512897748741242926) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832771233) (lf 9127755784) (lf 14832771233) (lf 14832771233)) (node (lf 3408145) (lf 7453376426261984362564) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615890572) (lf 7896134284241535614992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 1135012667535753280) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 7453376395475658784780) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (node (lf 127555698237576) (lf 1117005965339246616) (lf 127555698237576) (lf 127555698237576)) (node (lf 1513271052884099148) (lf 828737104602660872) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8121147447) (lf 107764756545596) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849055752) (lf 1080971125838446656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12349489300) (lf 9297996775047603634216) (lf 12349489300) (lf 12349489300)) (node (lf 135254360244374) (lf 990899676537126980) (lf 135254360244374) (lf 135254360244374)) (node (lf 1056831) (lf 936856480001851440) (lf 1056831) (lf 1056831))) (node (node (lf 84626873552489231146975240) (lf 7084333429808762830864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 9150449851752004452406) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 7748461248061741924360) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 936859780415881290) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 819740897712504856) (lf 1237135) (lf 1237135)) (node (lf 56630687883271) (lf 14227767372) (lf 56630687883271) (lf 56630687883271)) (node (lf 1126030764498567338) (lf 111060607123476) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 11677319192) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 138552827412566) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 7748542319452104507412) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 107214597963800) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 819740899189112860) (lf 26941189349391) (lf 26941189349391)) (node (lf 8043744303020015894674) (lf 945837291984273428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775456441) (lf 13556875338) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 116559171977292) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8855256906177794457646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241098) (lf 6124949611188743929864) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658034801) (lf 945853786067976242) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069845) (lf 7600896307069098344464) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 8855301948771138011194) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 101164465455116) (lf 7047274535) (lf 7047274535)) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 954865381221548056) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 1135039055815114828) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279994892218925104) (lf 11945787440) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 702640716170477700) (lf 10940022812) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446959) (lf 119857237147676) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 13289119814) (lf 7852433477) (lf 7852433477)) (node (lf 16980598971) (lf 828753594659766310) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670547) (lf 9663873040) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308765289750265880) (lf 9298023799943902789678) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353243) (lf 9127198728) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 945857084602859576) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 113259361976336) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268019740704) (lf 12885524544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044900) (lf 6789203536828359393292) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 16107044888) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 115460666966066) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 783718699239850024) (lf 16308953267) (lf 16308953267)) (node (lf 120960574849172) (lf 945847187588923430) (lf 120960574849172) (lf 120960574849172)) (node (lf 114852675792886373586534460) (lf 1044936275599491120) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 8855139796094808195088) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8855401021365870575662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752254009504) (lf 846751500763267080) (lf 140752254009504) (lf 140752254009504)) (node (lf 3522833) (lf 909834884116725828) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 8855391997673941401616) (lf 221199) (lf 221199)) (node (lf 46734412128261) (lf 9298086860234290741312) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117020816129425576) (lf 909804097791148044) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162443))) (node (node (node (lf 756683911430455428) (lf 783715955024183312) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 1117024657037197336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448465) (lf 990866691188293640) (lf 14027448465) (lf 14027448465)) (node (lf 16712130803) (lf 12617351228) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 1135014321366990912) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 8855301938875533361192) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885273) (lf 945864779774967878) (lf 8120885273) (lf 8120885273)) (node (lf 974959) (lf 108858899480624) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 7822203192758487072784) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 117659958689846) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 7453367386077380771848) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 945870278742392912) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 954848888546885656) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 16643981388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 127553281785876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195219))))))
set_option maxRecDepth 524288 in
private def p28574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c12444a587b6129224fc3db093d090610f8240881b0f5c206431f875a0c7a191c3ad06453e9e06b8fa685cf088c173428f84420a3a205c3d70815101e1eb840688130f5c204442587b21092213c3d9084d128e1ed84a287870ea41e143c587520f121e0c3a907813e8e1ec8fa29fbf0eb47ef50a180863ee2301c21f0c0540b608c82d7205a04ea42fc10f00be09123b4c85f0ed10ac612082470b5e0ac284fce550da2393a03dc2ad01b6034c03d47798ef2079a84ec03907c91e1e42f87868f53217c3d4509b80be07f27e2cfc505ad426630b8646a12f0a041b7509580de3572849c66f07ca1f4c42a509182322bb2847c76510a942362d985ab0d49422e11186bf0d720b9a844c0db01ae00aa1f2c3cd07c9421e2a2855ca10b12b426184bf1c2d419e8429067141a0cb45735067866e419a842ca4516de0cc457c5083840a0de40be81aaa103033c0fe47758f921dd283fc5ab0bbd2b9630986110b0d217642f885c86670ccc5728a0b065e281a572c33b066a2b92199c33d06660ce45154de18862112c6f0507d9c3a12bc7b5507b8e0a1c2c3724aed879a00e409c904507c928565768a14a0f30f6c1ea84daa0ef1c9c373507594c201bc4e44b0187b217d42c3437187560dc23c8c7bb0f212bb65808337065a2bb2580cb0106622dda50aca35142a0cac5285073824a128a838c05b048d41be2d985af0e2d0b5e10e82d6a0db0b0459e44a187b60494250506b8d7e0dc27fbc7271fed41a61ed84a0a0cf28b41958a44a0cb167402785c500ea20dc3a6c81f0e99418e10f85ab0485418606182a486e70eac1b9505f87561afc1b9505d841a02ec08642b3875e0aca82dc3a9041e0f0282cc2af0c37187c30d8586a0ab086c044827e9b2b05d40b78d9487931cd41e44ddd9bba41546e884311bcd41566ee9055085e374a82bc58f07c9415621a8ddd9bbe37742238dcca0a713fc828cb4d17960af44e4504f9c0a05bc6ae504d8e161c0c3554437886e10cc7b6504b806e411a824c21b012209fa823c59307cd1f4e40f87d28ecb207c3b250458faa1d9e3dd8766a08715dc2bc86caa08315bc2b886ca9eb316d47ac503f88fe0354233503d8e6a085c1e3503b8c1a0e9c16080c3054540e6069810ca06f1c741dd503584260f1a377c0bb016e1bbc02f802aa0670f3421e859307c540c62c886d30c0940be32b84c3023204e416b902d82221d82815cfad0e4a1c5a814c2151eed407639a901ca04f1a7c3508716a04b05bc2618138a047024413e479d85060a14213411190c21e72085c11103da042a810c16f1c0d407e15d82c512ed407610b8560a037035408450199d1616447465017849e38b280ac12f09490c361d2830c8e971d2c3e6501380660f8a808c0990845403e7d9802b030e07f2806c7bd0f2721c43c9500b82de37b23b6c8690ed93f1e31e8fc70fd53eb635d86b90b0d3dde069810e848b087c1224f65813210927acc21f1f59379678484311e0137661d4872f068e0f226e7cdd91eca373c7ac4dd99bb210cc2188de49bb33ddc2258dd8a01317c4212842100461b042c3500787520f22802c1df01e5400e0bf850e9b9f10e42188dce9f9b037c7e650018132109a7b1cf631eca11246f24f63888e11346e74de39bc63e042258f629fff084c0874ffd80823f440154ffb8d6e06141af4ff987561b1c7fbc6110e2d3fd62a3855c9fe70eac364871687df01141f741d7842e0f220eac1d503d2075a7f8c4cb023204ea7f7c5a300a60ffa3a5c8630e953fb630b864a8d5b040405f46a98d5a1c143544feb8e4e1b927f4c6d1089a18127f3c6d1099219c27f2c5e70c013f8e1f186051fc31f3c41dc85910753f7636986708f173f743c54fdf8d1e059419147df8fbe3f7643087ca9fb7165401c84cb07cd3f6625b811b02753f5e347816509e91d8e42087629fab010c1f74fd38c2a192a327c1ed03d60acc3888324810b185c1594083810a003c041460787b23f4a301c5ab04d20c5c03182468acb181c2b286028c931924383864e9fa717d405184249f9305d434c894c8007000c0008fc89fa3048408f81fc9f9f165c75c4fc58f3a218442647838b8a3f143c14fcd8c42119a7e5c3af05613e5e310846a8ddf06cc0de80b703fa047c7cb46ed8dda1c0c3774f97843e02fc01581b3037a3e5a7e4c65705ad1f7640f87dc9f8f21c442147d790c21f7a39cc7390fad3f16430882e9c7717a42f38e3a9f8721843c547e18fb21f827dec5e91f793f0621a8ef890071ebc19f473f8e7e200a7dfc59d07f920c62e2873b8e7620c23d0c73f0f411f6639d87d89f7b20e43024fbb8fbe218441c4fb987aa165c1f742ad875e0ab2017c033005e00b47dc8da10fcf0f541f747438e861f9a7dccda10b2e36a27dbc8610f051e3642c878c9f6b167c2e2475b908e1d6a7d9c15f02c600aa7d8c16102ba00aa24bc0d501a200ac24b85230a4217c421243c787520f1a7d7c0c3057a03d27d6c067048d3eae3d9887110c90ef61d083bc9f5301dc03c802a9f4f1c24383828305613e960f581f103a53e8e0c4818d084d3e867d08f3708963ca27d0c43908663cba7cfc21f003e15ec1244f9d8e121c0c0c583709f370afc16489749eab3d54318862d1ddd3d5677886331ea93e6602f8f9780c607f27cac2bf059226127c9c04307e13e4625584b91c45) (ReplayFast.packedGroup 6 0x458684482b28a430f6c1ec85208c7f182431f515f81be0aca8aec18b03a11fce3bb87f2a2b706440fe51598ee61eda870c17d0d6a43840d6515785063f2a8aac3a30f661d141af814d059e0c8a8a9c7bb0f6d44be11a82af055a1c440fb8324870b0e1489751518502425e06f9096a29f02c43a9c7530fa945361089106a2430eac890514b83e6043a8a4c03f07d9451e2d8840ca16f085485b51458f7605fc35981e709ca14328a1c76d035945060cb83709bcb379477b513f842a1ca42b0513d826e06a289dc7bb0a1d44e61de9137835a44d63b987c4a267031407950178bfa405a898c7310ac144be8868281078e07a40f6910a8a931ca42a447a182a2053c16b87a10e7944b613c910982fa44220c4c187031200aa884c37d22111dee3ad877aa257204c3f6512988663bea893c6870e2d449620891238c1e115a890c6c306e2197e32f8716a23f083c39983c6a23b183c151511b9f4611aa059c037016544662f9828ea22f1b1c1b951158d7a14fc37550178186183480b511382fa0de40d6511186fe1c741de510f81860af4079510d85021c0c383837303e6439a885d0e70e1a0dca884c6b506c1441e398855ea20b1c74881c3bd22031b7487fc8530f7d43f611a832503ee021231fc0c103be18fa87dc04307d943e63c98754a1ef14fc2ae50f58d6e104428750f380f202e408550f19f620c92877c0b9016a00aa875c2bd018643aa876c041017d43ae1de90b501e543a6068810ea1cb183415f90e4a1cf0a047e550e5a176212c31d50c38bfa1c6c29c817f0d66104436e90c30a1d438e408876aa1c31b74436c77510d9437e0c286b706c11dc60d6877101e543760c2850ea1b70a3c14b50d984f20a5a82ec0d320b9435e02d8244a00b40140d650d58b560912869c2110ac143460c68524a19f124428f50cd8c16115a865c5b5081943260f98108a18f05fc29890c58d66143a861c7bb10d543060cb86c90a4942fe09b81aaa17b1c4427b463f86c209e47e546398c7e1bcc31c50bb840a42e639183bca16f035408650b58eba1f12859c0d31f9515262a490a8a163211431e50af887a36d2425c7c7109542b610a855ca15708542b050a984221572853c7eb0ea9429630b8fcaa12f18847e550938c1e0a9283ec5a90bbd41866b084bf1add41662cb83ea8ee31d6c3b850578e7e1f42825c6b30a19411e12b8e5087930ea41e450378fa61df2817c7910efd40961079006a047015c02c81fca03f079c414501781e618ec3afc75f1095404e2ca90928c8b185432250098d66211a801c0c501e93fde72285951ca93fc630b82ae9fd309e41b046ef80821bba24bc0cf092d3f8e1e68fe28563087c1584fe7875e41627dfc21d205d3ebe842907c9ec7405c7224de38062409250ac5911fcd21e62c88fe890ef3d8c6f148758756425a21bc439086d21ce225904a90e300cc82b46bb8d763fda437c3a720c10cce1998a1490d30b1c80f4867874240da431c3cd208d21861e6901290b717ac81148598e66192a3cec3d90f39211e2a790028c9f07bc32741d78e62075a410c3cf1f7d207e1ec9008902f00e47f843bf87420efa151c3a7054509ee10d827a84ff086c13f427d843609f23e4c20b1f5d0fe61e783f887ff0f3c1ff430f874a0c3a119c219046508c610c8230845f086411742a5874e0a9220bc3d1082d0c2e1d2830a86130e94184435d87460d72153c3a7054d0b6610e82d887770e841dd43b987420ee21dbc3a1076d0f8e1e683e287c30f341f043e7879a0f9a246c3d309190fee1e783fa87fb0f3c1fe4401879e1002244c3d30911122e1e9848a8a17153c285450f8a9e143a22bc55308ad1dde3e487768f8f1f243e347ad8f921eb23afc7c90ebd079e41081e68ee720843b947f190421fc23ddc821102d1d76410875c801b1eec00647b98f761ee23a9c7bb0ea51d3e3dd874e8f4b1eec3d24741903e1d0240ec81f10391fee40f87fa900b207c4024845908e21123f7c8470fdd214e4348866902721a440947e990d21fa23dac8690f69209e43888268e8b21c43a2481190e220423f5c8710fd51ece43887b28f4f21c43d348419082214a40dc8411035203e420880e8ff321643fc47e390b21f8a405c86310151fde43187f68f0321843c0473790c21cda3fec8610ff91c0643a8700905b21e4380482b90e61c02414c8770e01209e43787008cfb216c33e456b905215aa412c8270ad5208e412856a8f03208c2b5477f905a15aa3bec82b0ad5079e3bf81e68ef71df40f347778f02079a3a3c77b03cd1d163bb81e680ab1d1c02a400d8e8a00323a0c74100191cf639e800c8e6f1cdc00650a3808a134c1f8435b87460d6a1afc3a306bd0d861d183608a1b153c28644598aa6116220ac3d1082910661e8841888270f44209448f87a6123a7c8c4c11f210f2610b83c8a0e3087c8384f9387aa3e4a580c221160141ae1d5906aa0e70f6c83950498bd64122808c3d9202140563329014a0030f648004fdb879a3f6a7fac2111fe93fee1d18ffa9ecb0f647b24fef879e3fba1f7c3d507dd3f561ea8fd4810b0ebc04242af875e0aba15ac3af05690fb61ea83ec87e30f541f843eb87aa0faa211c3d9084510861ec842086430eb41904325875a0c92193c3ad064d12761ed849c86eb0eac1ba436f87560dba123c21f048d090e10f82428493)) (q (ReplayFast.packedGroup 6 0x1f862f488788b8716742e143818fc2105a169c2c105922872168cca905a20b4c1c08cdaa40f164c66b51d196de0cd45e550918afe0a3a81bc17510e140be08c811b196a47ac6654381a05e0eb41d79063049609ac90383811976165465f8c6f192600cc0b684cb10e21ee63a583e4870340bc1c08cba8767071c05f4381875a0ebc2d58249003201240079063049609ac81b8381098a333a1c0c59518de00cc1f290490faa038c3dc8381196203a46444381817e066c0e28cb91962333c1d986d5070140de2ca83ad075e16ac124801b003201240079063049609a413590372122071c05f80e318de41260199048a12316546588c6f191200cc074904987ca1d2c0395037894e12cc0a581c9199647ac179502f875a0ebc8318269196d3f962f5902f20911e2e3c583e285a70b441698cd30b1e32ea169c2d105a632a268cc3ab075a342e09182e69a0b0b241608b3699c71f4432b88410cdd32862608c929903144424e491789964242438c04f00e90b4e65d8cdb240e21c465f8cd719a6167432b821d079a0eac1d683af122e31bc02780331902092c1208243003215dc1478cab0bd20b4c3be8cc30fba338c2124c818b3a08741e68c811986327465585e919421df248bc7150e121c4c8e882670c8e32c465b86a50c5e1a5c613487199b6334c9038cbf196a335c8f5859d079a0eac1d683af199619542598871049215dc2bc82e70042048c1478c93195600e410d85e9206e0f92438c3cd07560eb41d780490032006c02d82e718de15fc438828f0f9632ac10d89169a07025c1474ced83960a52671c45107f902c604480b085ab10c47f242d38bd20f3410e83ab075a10c404883e30f961e0439b82d505a62da2640c0330b3a013c21883e30f961f543e687390e9e3202650c0330b3a013c3ee874d0fa60ffc03a84fd07c932761d583af190f17d4051828e99031cec1ff807509fe171248bc59d079e245a168cca9241616242cb83af075a15b4121824900b60eac2b780190ae2006c1738049001e0b441f649178e721e0441085eb0bd211442128d0a85a3481c640871303f213dc1258cbf05a2334c34a8cda85a31c2438986a307560eb460e8917175e2e0c2718cd3079e0eac1d7828f0b3a17144178739104211442128c8719da346467182d10bd21e02643c59d0b8a20d44208ccb1986335c65a84d1099a10d49068ca099031c2438986a303f213dc6408c871a0648946824c878e1207bc5fc8c9d09a61572640c7090e261a8c6438c81244b1a545ff52238bd6105a910ca6f243b48745c74c9d83de1c242718a5502de3274266855ca43f15dc212521d865a0cd45ea520b9952482c3f3508f823248348478de2a41b1634906521b87fe15a42465219891a485e39f87daa42b03a47e450658b1a1a5483252138aa603340f3521192720cbc49e520f82de01d2905c3ad075e003c022803f049216ac649920b18dd483632b91eca4171c2438986a319a6336c0b7869514c1482617382f6a40f0eb41d792058b6a019c12452038b2e0fba900c07d23ff006405f51fd82ea01d28fdc04509a60fb28fcc59d07f147de02283eca3eb144480051f380ba10328f8c0910bd610628f7c171027147b634a84c30cdd47ae1d583ad23d304bc33282e6a3cf165c8e94f938b2e3e4a8f2c6990cdd478e19a8a52a3c32fbc19a8b74a3bf0cbc19691dd8272423c33745678ace17028edc59d009e0ffa8ecc5a90819475e32d811d0919475638487130d4d474e01f87e6a3a30eb41d7805b048145be306916ea26311f489851cf87461ad441351cd8f4e1ef28e5c7c710594726110821f055d198e39585d70c8d197e331865ea38f1ad436e5157805642248ab51c5815e080c0d642399f960acc14282390b0d470e38284f6890308542409130a247033489151c18e0a1c4432351bf8e4a1a9a8dec72d0d4d46ee06780d1005546e62a391b78e5a42a28dad0b5077d05ee055817b035946ce0be91b18d6a0d7a82fc38f20bd46be3468326a35b120c2b04397872e0f1a8d5c67b02b60c3a8c6c21301a646ac8c68fcaa3573dec148903ca35314e487051a78f6a20aa8d2c2cf05f10f0610983c0a3470d343979006a1c30df487051a19a8639c412e8e40a33f3ec401582dd06454636383918ca33b0b841b8519b9f6613da7fec09704423ff28ccc56f0bb1465e19a8f8f82a619dc18743c187220f027a1cf431e821a647c74f438d2a1a6c7a150dd82fa0df435a90dca32b0e8c35a860b104d464e0b284f89ef70e4414c4f5d9bba10dc7ae844b1ef504a6096812903f9464601f8080a31f1244278518d87220f1a8c5c15302aa2e228c4c011003202028c3c2690bbd46160c583890399460e10885470ab5460638e86b30a5a440a8bfc7030c9545f631080df08d145ee3da87bea1bb1ecc1b0503b8d6e437280bc20b20761c8c3c987bd077d178e101871b015e405a2f0c5e10ada178a802c2030eba1dcc802479d8c42425c06f82b30f3a08dc11c840d08d545e606d823f05651dee3bd80f281cf124427a40e582fa0e8c10180e7034e039407487470ed205da073c76f0ed61da43a280e702ed45de0268232a2bf18848af517583ee0c9a8b9c7350ab945c635986dca2df0b0431d516da2b206aa8b5c70b0d121a3c2508522a2d300f403e516782ba0c7a8b2c16509ed458e06280c316ad) (ReplayFast.packedGroup 6 0x352c0458159100e1cfc3fe87670f4a0034426813905ae05c49068d431aa6068c2c88d54834715dc2f2856b0cde08b434991871a75032601f85770caa129c0168d4102b2201c3b381a301910566253803f001e209424640c99a8a0ba409c81711a8501562f28655094e00fc022802d001e0f4c2fa8cb7059e34b46aa8d3d0236164410d80890eca1d046a2905504fa0ba46a180c900aa1e02064c03f008a34b4253802d0ec247ba02ac3d30ffa1cdc247848d02b2032411583f71ff61ed402a4cb7801e00b4022803f094e17d42bb85e50caa0f4c6968d551a7a350408d8591043602243a0827d0536209424688070e7e1e94006856b05ae08ac17e82491a75209627084e3196d1d062bb85e507a61e3c3c688050e82209424684e107ee32de2068d48996b00fc6ab4cab8b52102a654c4091a9132862058d48992720143d14c8987d20faa637c6950a05068e0d18fd8940f19b42fe85be8f3715dc122477f8bea109a1f4c043007e01141f485970efe12bc3cd45678ace17fa410c29705320e1c147479b895a380a3bfc0110efe20846968d911c0215bc3cd8e031bf231bc6fa8653140e37da637c65517ee10e46fb8427084a141c2288c930fb61cfc2718488882f022c2f38416904315bc2c480110236208432a8c6f1aaa347465087fd109a3222650c48f0a0e109c5038d4a98df16246374c938b3a013c1fe4c6f8caa31bc42a91ec98df046c63747659fba068c42a87651fb1322632a91ec98df1d946f14c6b8622091a51ac7671bc528662cf9176904320846d6485788fe102a410cebd0022208408d856f17ee10e42228d8b1b1a109c21286530a0e11446c3859d09c6215c1fc482180222082503c43917ed20863cd811b0ade2fdc75584391d42109c21286530a0e114474b84e3009e208442bd21709151e6e2228bf6882f10e420b47998bfa304a3bfc77f1bfd1e46403876702711dfe52c816f1aa51d8e22583e28dd31c2c38286e68cb71a3c8c946538ade15b422d840b073f00642124355850e064c1b7422f8a2241ca0c1c7450f7905b6102913880a3484c4144009801232ec6448051197232d40b68c9319b6165432b84bf030632ac64e8ca91986335c2f284310da640c433888411079060e66d84bf0b2a010465c870f07561c241aa818302260474665822f073e071c0a386e917710e7e38481ef0ec6052a117c3ab07521b5466781c7099e2aa41bf8b9c83070d5432b82d90222213433886d319ad05b609982f882771c841df4051801232ec0b68cb7079a32246358cb505a208641bb822f0276332c32d811d05de324c66d80390b2a0a4466b8cab196217a414e8183142a01443ea88070efe218c246859b0b4610f421884e1197e331c661845b080d04ee11782ef1926336c32b859500720ddc1e68c8918d60b4410c829119ae32ac65885e9053a060c50a8ccf00a21f543bf83e70b4610f42188cbf198e330c046c45b01321444211405182320b441cf87670f221e94028813b027209ec16b817d0402054c04641838bd200e408c83cd05a20e7c426885510ae3f0c08887650fa6014413e827b05ae04ec09c83e70306054c1008447011b1d143b581ac80a308640468051001908be1778ca082db05b425f8cda82db481c65a82d105fe32241d683a902da324c329822f16e60cec65a82d105fe01041948cdb05e6195c33781c5109a052c088811305ad08be65a816d19261c240f78cdb045e332c3b1c4cf0ab908be32b82d105fe0474117465385a20bfc1948709075a1c4c66d86a70d3228d2117c2d7022221348f2416d996a32240b682d105fe32c40b883ad075e0ea45158a19057a24e20b6ccb505a20bfc1948225075a08bc0808cb118de09bc126816d140d0b2e2b482d6845f32c46638cb505a20bfc38a8709075a335c325843d0c622e32004ccdb245632248f58ccb1976002468c8c93045e32ac64e8291198632e466b8fdd086221543e98fda845f335c8f58ccb0caa48ac6448cbb0966002468c8c9307560eb417380130226008400d822f0ce219bc01c82d11fba285465c8ccf05d2072c65b80bf19620934071829d05961d8c09d81390402194a165c7990fa20b342fe8fda845f12cc32a83cd05a2086442688411f861ff4246848f09c2141c1179001198648b442d422f85a208642f285770ad610342d18cbe8013335c2bf8ca9195647ac66584b30caa0b442f4822f001240bc64982ed19721b4c338884d1f8648b413e422f8afe32a465585e90ae215e48f58ccb096619541178c9305da32e4369867124662144402883b091e48bc818422f8afe47ac66584b30caa0b2c42a822f0ce10b2e32a9230845f15fc6548cab05ca16148f58ccb04460b4411283af0da61b4465c8ccf05d2072c65b8cb1049a0a74165822f007631bc137816d14090b2e6548cab0bd21954043827d24621e3a117c2d1195232ac14e824d007212cc32a802b009202fc91880e30f0a1e6c11791df059548ce1e682d1043220fc42a877d0bfe19b42cf86250d2617646695231896a20143e9848f1fb648be28384312002330a916c29d196148ae9038cbaa4530e6417d520180764802913c013004202fa905c3e71fc21802329d1eb059e0eac1d683a9066a0cec5b38b7302fa137429481ad0ed61ecc1af91b30ca619c27eec4b70caa3f72654c3ab075e340a43cc4c107c9))) (q (q (ReplayFast.packedGroup 6 0x87c13752d78af215fc31152d5872640f295bc55321ea1adc95b52d382a605f40c152d1a5462b92967c1eb09e94b361a1929aa5971f14964c17d227545061719140a49f0c8c190816104891d1e9278746a58f07dc08752c583ee0432961c2cf25514b060128ae4a57f092413752bd83160e2495dc2db06e14ae610f822306414ade409882aa56b16942ed52b38a6e4ac688e837d02fa45b2957c5a50bb1362e30e8d8a9c4b38942558e1aa55b0d3c8de52ab87120dc236fc5350e3e19ac2fe837f0dbe43fc1dd52a5868608d495252a98e1a1c442498666a54f01040a552a585be0c82951c493254313d4278816308154a7e1ed83d709e14a7611183db0cca161a94dc2df06454a6601d8080a52f1c1c38883450d4d143635b81850a194a56110821f23d9440e881825923414a4e1bd86b5252319ac36d528f81c207f2936c4f724da13c2946d0f5225744ac892528b8d6605fc36d886d90da06aa944c67500a14a1e2a38b44a50b1ad41ae50d7a50a3a9a42fd0d710bd4a161288e30a50709741278e34835f04dc0d752818cee473a93fc32904ed49f600d80e0a4f70b6c7ef527982ca0c9a88fc393223d2bae0be81e68f0b054c0aa8aea83471e140d1527785b60be293ac1e90a4549ce61392718a02304a5cbc33b065a2e5a937c34305f549b60af84a2a4d70d0c13852699d4e09746a6526782a641c2803c34b200d499623f90aaa4c704ac0fe4fa19f4237246e084311b851b3e36788268803168c20052618862218a92fc165064949761a583c8a4b7006c03e41a38b46068a92cc1eb0ac1495e102837f10cd495610a8106a4a7204c3df41d98252128a0d8cf3b020235ea0d7c1af03b206c2928c70d0e0e1b9a8d3d1090d6a469a927c7a920e1493620580db0559492e52a8bbf06762ffa924cbc917020cb452f4ec5831e3ea26bcc063048d35667628d7904a23562762c25d049e3b12126c259049a34ea923c53d042d491601f807c9d3f3a2c6d584331d3d490e27f8c1aa3cb4794745843f1b550dd60cb83749d0f3a1c74f8e8b085e3ad2920c067048948fe69d82511aa50c5e0318316a39b1c8410491cca47b124426a523b8e0e1c4435552398cee054c80f47dd8c0607f23c2c7850fba3fba18bc317048d48c691c8631246148e675c86331d5148de2188d4aa46b10e422b523388c2019c20552318c5e3a9a8efc01123bd48be0279048a39b465c8e683baa45b3f0c42d522b83ee041a803c213200d484e0278072a41b04a42524e9b8e0e1c443514e879d363a1c21a8e809d3710c42238e9a80e700cc039520b80ba32aa039c073240f1d2c43051ef83160dc28f6c0d3055947ae15586229b4347ac74084391b4147ae22584311b45479621e84451b41477e00c807c9efb07a40f981069bd33dc47be84331bd146ce10681cca32711747b251878072132c32b9012a3030174205517f82323462635c5710ada0c44635801b05cd1bbe10f86ee892f07cc24b4d418e3a35027f2c3d11fc9455e8e491568473186c11c51738e1a45fa7f1c5931fc50fde21883f68bc711d42f150e58e464392875c20b21d5459625f90ca995300dc654513b874e484a80bc2c9202d44960669124a1eb061487a510f8416443a89cc733200d3d1e0b08f469433095c50c511d86fa46ca888c2052221421e394908690e70f34439485b8436216a0ebc3a903ad444e0f481f30219440e8d0825b1aa5432e2ca83e4a193144421350b18d1e45921cbc5a50b4e1c5a107c20f072d41c633b830ca0bf0a0439e5055812e024c7e550318042004c08181c3017d40be108855aa02b1c44386866715c93fee2bd85730bb13f7603284089fb307c40f581ce9f8b16b42054f4b80c207f27a3c23b06493d1612c825f1ca122ce1a2834f048508c62cf8230916322c445985869d2f081410582091265378e6f1844708623d2a6f1cf47086a3d126c5c6190b0d361e06284730c16116210bc21722e5350629686b322e2460443581d9227534f610291129a33195c16b4cdb8ffa123266bc05b00f9333e08c86571f8a4832665c28120bd331e25b866e9987099c83847499f6e1d2265fc66f0e86170262cc4ad18b132ee34a866c8bf317e42df47758eea20b216cc11d05b10ff622983fc8ea71d4c1f147f38fe6115a65cc03d04ce32de02d808087f31ce43fe848d091615a420883f887fb014c2d183fc996b15bc8e94ca988660f9a412c2c910491b6687f86d8847b0c8c19282df047a161a650c0cd223928563a084dc9203202c3e648258e46182c105847310030efc3f1d0b10f851d9e87f86da8ecb04942524743908220d23a0c3db20291cf6364819706e5166e2ca884d10aa04443e9800307c915ae38e86b322050fde2f3859324150fd610f827087d3019c865438b871641aa1e9c72b0d5505660f490c880ab32d46448055007e0114696811b0caa129c008800f1aaa05644028743091e123428384e1084e352c20b84e308a232a20acc03f1aaa16440228d2d02361954253802d0022003c1e98855142a35441158d5307d2352c1fa848d02b2138c2d48d4887eb10e42f3808b10021cfc3f1841708a2240439e877d0b360fd465043e98a7a109a115c58d23d9068e0298230819316ac6354055807e011402a811b1a59015601f80451a5a322465a80550aee195425383e9007e00b41e980c9043a) (ReplayFast.packedGroup 6 0x23965f882c1167d07fe0ff8711264e174c320935b11ca4ae495f935715c9239699386110ba607fc2d2805111c94d7e15e8a1ea5e3414c28092f0a6bb0af45a6535b80a224fc993935b0ba6014444552bf8e0e1c447cfd259253523963868f9f11ca4afa7cfc01f1f3e265413752bfa3fe480495f535b8c2a18442e981ff0b4a029c028870d0e2226e44a68897130a276444a83a104122b944728553019a4c8c4b089f106fe27ac9ac87790eda06b429c89d2a6b305340a9929b132d27ae0bf817d13d5484629c91c497cf0b045f3440180a610024cac03b00f9083e4c5820f132923ee47d921116370cec19a898a91f726e44a6832d132d23e61608b1a91bb23ec15e88dc91b723e415e88daa6af235c15e88f4a6a31c8438f89b697b71c34383839b0dcd2c7e15e8b1e841f0afc4b941ff8e0e07fc107864121a523961cc88e50529083e38381ff041e2fbc38381ff041e41b24f7c987057e27ba472c2211a0623942c341ffa6a2190480e81ff17b6287c9aac2bd14892f6e0ff93510c82407430a85d30b4a1c445ed850109fe4bc415e88f525a323c45e192d117894bc630a871111ae23549788b4497b740745a682bd179507fe028893f26a2174c028888b0e0e4d4432085590a5215840ff901d0c2a174c05380510e1a26e444a8961130a225c4ec8ae506520d0c991899713e2054c1bf88670f8a1dcc89d8d3d02fe27ae4d38bdb13d54d461a5932797de41b60288b6097cf2cd42fe8b3e96c326ac5b089c696732ce4836898096bf0afc4d64b3996720b0415e8be696732ce41648b5ea0db26cc15f89e49f2b294415e8a2497df4d449934b61857e25e24f6c9ed1f2a2fbc15e8b609f2b3e5483649eda6aa27b2169d35705a624f415f8936a6af293c4a582bd14454d567ca89b8a6a70a541e3809703d24c629a8c2c905822cca9a4c097017d4cb609284d48047005401180bea6570b7c3335329a5d20a628ffc00f23fd4c9e5a582bd17910b6632b82d8a5d30e1c998829700324cea965c0bb0305124e38884f1253e124a931c399052501462408050a103033415350078ba619224fbc9f9065e27da514ca39065e28a244fc8a3065e227a634c101052d2f6e1c3914096bb0e6c14c48e991f60cb44744ad7a652297a1aac38705b60d5253ac2790525286e38a8127824e498a028c707200e2d74028818387320a62028cb5d21ba014419492e8814b0a1c052405194362d7486e82150c120a5c14c92e904f20ddc1cd8387068642040a6818300a2293c5008a23148229d499392cb2689014656b8b3b173e2acc5f88bdb16ea0e9c100817d0e32014256bd327268a1ef43d9932b175a44246144183a65a2b5c6348bbb18aa2fbc5b0820102fa219c1d18553019a060a840c71526764d2c84052f58a7a42b2762c1931d894ba614b85ef2691437610a80d508fe043250dc21516ba1c543838297053209e42f7837707360e1c99d934b019e07f4086814d08fe4d2419490ad25d24cb45229327268a0afc3de8a27143643744fa52e9a5ea1404995820126a24ba429e8bc2a6a34d1415f87bd169e437459352f595ae08049a88b3d17e62e845ee910902fa4bd29a8c2bf269a2cbc5b2934fa1ba1ef29a6c72307754d2e04f933a80a31ad433b855300a14d2698386230b5e09c25aecb5d02024d1e38390aaa68b1c841dd5341824a052a989c37b15493d469898bbe9e9f3d443178f4e9c3710cc70d406981a201a298cc70d05220dc499d51e194660cbc5274b97972e4782909c43124254c5603192fa96bb1c1c5ae90aaa6172f24613833b14bd48ce3868295233a4cea5aec4810e2a1c1c3889007268202ec05c80b501f6040c23f90ad260e4c2c99882730aee160c2f7801b00c648cc8cd829503fa0e1c0cc853d262a4c64988933d184e13f45ae53439e8e467a9a0c48108fe4c3c985533f8a0213fc607533d94b2296c27d8a60a67717bc14753398b2e4aba86dc01121b54cde10680bb020d4cd62d68406a45707ac915532da65a29fa982c56d26094cce00e8019001e08ec7d88068a66309cc13b834325f52d765f182bf16b94cbe5f88ab306fa2e7a56bcad715694cb652882bf14494cae98e8aaca653291415f8a1ea64f08141048a01057e27d2992c33b18152dfe0aa815316fd4c8e1cd9076a3374a7c8cd52c783d64b1a990c221052d4c2e311930726154c7e3908723184d4c76560931b857e2a52974d2e917914c6698884fb262f304c15f8b44a62b2f145e584fb17854c4e5fe82bf16814c4660d82bf168d4c3e2f78296a61b1694985c5af04e54c265a682bf184d2b5e54c82bf15ad4c1e38a870d0e0e0e5c95793058ade188a039c59300e54bee38a870d0e0e4bea981c5ed08491b7e10286dea5d32f349748aaca603025404981fca5ff003c00880e0a5fb018420552fba0de09228a5c1e922954be60f88322a5ef17b47b252f5a2761eda979c0210295238e95c88e2a58b07ac9624fab9f56471a445c6130c2a1c4428084ff111e222c4e092d113854bc69688b468927124c57252ef82fe079a976c34b07854bae2808bc2a5d32f045df90c3178d4b9e1ca903ca3df154c8e7434186820f22472c2e323dd228e451833511c94b96441833510f94b8e1118326a53b1c447a38fdf02ca3f1494e84f8a5c30d341e452df8fe21f1296ec5a50bb94b6e00e840aa5b3)) (q (ReplayFast.packedGroup 6 0x184c30881ff0e0e1c4419d88670f7a124c2a985a1070e079499083070b0e19ec1a18f9e8cf7080419d88670f7a1ecc280871900a2182433e86f70cf6262237bc2010676219c3e087a90f7a14043d3926709fe268416792a9134519f638c8975250225ca2d0c1ff0531124e100833b10ce1ef43d9861512fa0a641c3899f0f4e44744c782cf06863f7c27f89d687e71c6410086150c261844386860906ee25541bf8957110e25dc4d788891316161c1d380cd0aa6450499889b50d6648e214fc051139508ce0a78201041e184c30881ff00a2182438882330e320b5c14f855305320e1c273900703ca0fcc1948b1b06760cd447189771112266c2c383a702fa1ad422cd29b029a05940f389b30cea20a21f9c051041e07fc1008299070e401c0f285530e3218241f9897713360e9c0be86b52472262c1a18e6a87e70144107824b03fe080414c838703ca154c30986110c4a182438883a110ce1f143de87f10f66116422b83f3060e4c842c385a109260d0c16f929b1fbe13fc0a68aeb1345124e3d985010e32182424987a70cf7473c88e89910cea0b3c95489928927268427f84931345168616689750f2e48b4884430784022204442817d0d6a1e9c529888283cb154c38c82010c1207940668977110221fc4ba833b0a02219c57286b512fe1ef441387b30cea44749618980853f080430a8711135e25f419d88670f7a1ecc14c838709ce267c0be86b50f4e44244c7829f068633bc8aa42338402185438888991376226c4c389db07420cec066855305ae4d143de8299070e26a4273817d200e1d14572814d02a64b344cc414f80a208cc0a783070652083c028861522c6236c46e81ff0e0e1c4414c838709ce401c57285a117423e7c0be8b3d074e014430a89d90aa608040ff8b7702a61de414b87b52259168619487070e220af41968f9f16410c1e10780510c2a27640a785a1060e08ca2d0c47125f10c1e107861522c6236c02889d90aa6237410081ff05ae0a641c384e7200e2b9418385a10de21bdc38e8b3d17422ddc0be815303ce1eac3db8b1f061d0c1e1a183071b89168610086090b420e9c15e8ba116ee05f435a815303ce03943db8829026e447433d8be3059e4aa45f445a184022cf45978b2107424b4c1dd44e78c221904994829723be0a3a183c0af25f10b5e1bb8298829f014410788dd0c2207fc3888895029e0ca447d8f47167e436c14c807d25d2174c32092bf15c9053e028820f0c2a27644c280cd046626e41bf871d074222542a988dd04020eec3e2814f08da401c57282010e1a1c444f581e702a64d641a18996829f014411989b906fe080438e83bb0f8a1fc4107861513b2261406683a10aa6182422c87bd0f661f14028820103fe182414c8387134e05f48e7911d03ce19642d084e7060e053c33e87a505ad27664ec8b57057a2f72119cb6513e1014e029823294a70d0c8aa49efa282161a4afcb79057a2c8a4abc343167d25461c38298841f083c472c1ff0305083e38392ed03fe2d7402882d312a2083c02889ed03fe0d0c59f88e516c6255c9978a9312be2e7a4d2c537217d257e02889ed040e1c6459d8f270f6e1dcc4af853917a5257e0be91c517a5255e1a18b3f040e0cec15e8a97165a0dfc43387bd0f662fc2472c2c911ca2a4c16482c106862cfc59281ff17e21edc4af877302fa0df44ab495f8a722cd24abd1c5166925460ff8b5d00a20b4c10789ef00a24d5c4f6935106862cfc4aa8951136e257c4c189a50676219c8bd8f2692a301441a18b3f12aa4d5c4f6935114a6255c4a8833b12ee3c9c3d988652692471c2fe8b5e92af2dd44ab4f2782fa1ad41d186090e22447488482cf053e3f7c1918b39029a154433a901e92a301440ff8343167e4d5c14b805112aa27b49a8827912a12fc686c910897cf1ecc8964a539f36266a4aac95512ae0df44cd420f8e0e4bb410748f98bfa471a107d06d00a227b4169820f11f20ddc1c3839b14a62d8c5f38a93173e2cec0be87a70ed648445e94be7857a2a5c5f880af16a5294e10382c90e3e0b0454988e514a62f9a3d3c7a70f66465c58fc29d221125465af85fd12a2255c4cd93491f5644224a8c2bf10ce3e6c9a7895094a702bc59a48f991f240f45f748f980a240f45b0420f91f2083a0ffc1ff00a22c7c9864a27944e0af45294b1f84222c7a791c54121a13c867908f2708623c8a58fc0b7017a2c7c00f9232a6bb00ec05f535b8a722efa9a4c9ad0a72255a998c9b502fe255a4aac37b06fe2552986c05103fe47fc919c99526612d7e5af897a963f2c7c1a183990e2a0a54110933b031648cc015902304e64c3484d4d059a0a4d245f05357841208044ab4b6391ca0af45b15349857a2d6a993d32713613ce679c86951e794c9e4ef82bf12fd4c561c38372a557062c95549ef93de26ea58fc3f50e224d0c13b827100b64bea47cc8f905922c7a50dca1b0055237646e8896a1371c5498a909b04914be65ea82bd16a94b4655a82bd15312d965b282bd17e52dd615f8950825f04bc25148f991f22dd2829c6150e22414c280935725a14bc615e935d25e2287a0ffc70703fe4bb61c892eca4134d2414a4ab3870e4822549cab305822a4a5f3c2c117ce2cd48d48b2497e3081c16482bd06762d8c54b8b53165a0dfc29c8d3d226a4d1259fc70d0e220e1c16d92f906e1) (ReplayFast.packedGroup 6 0x17824b1cbef16c10b0616082c9057e258a160cadb0582259a5b2c3e90566188499a4b638e5a15725afd1c90056422402d82b296b7082c1de4b59a36a03ca5abc26f0b5617625a9c57d25b52cfe2bc92fc898f131c77c8f0f0996382a03fc07f00ae01742344b318be210822a5c54b0dd92cbe38687030c8d2cb61cd86ec965717442e58fac965317342e98fac8c6b1cb42b0450f8822182c38d85fd0a5a1acc31a88490f761fc428781df08ad2c961bd8a8496470e4481e4b0395e22a241bc8af895df2a1c581837d15dd2b661bd8ad890f300c443c45e38582178a4d1c5ef134523de0e388f6963f081c9ab4b1b8d124a6a57ac68925492bb619a926695d71b248a04ab380664592551c68f24bd2a5e2da9240952717b48c94a538a9e45123f9c5530fe51e860a987a088c311847e24a41888a10ac6e14a33858a0afc56f4a2b9dc23b4c2258db293e3373c4f8843d088a10ac6e64a27944e28ac21e84451b8128ae6e2844b1e55289e79d8f2f087e372250ec42b1e51286e10a855e94271a6434d8f129417004c00d8080940b16942cb85dc93ef14540cc48ff91fe12fc2608e1093eb040414c49f193e210b421f8f5e93e3374c2148dde93df435c72549eb813e0da40958198803b005400e808091fb23f44f58b4b056e2f224f5c2bb058a2cca4edc2b716a5148e02d8960899307c429144c7898e38442628e06898f13242638efc93b30adc1628b5a93af2e9c5d2846f175926ee55c8ac108de2ada4dac21508fe406a4d9c17f02fa2bd24d7c0d3020d263e2d782428dbb1b7443d48d9931e23624d4caf916220cec50649a79426282c15f8a048f4b1e9443d49a38b5e47aa4d0cd5d1dbe095c75f42559a52095468f498188963f8a425c9811aa91b7642586dc933f034c08447a590961e924cdc0912445265e25784bd1f11264e26184bb095a388a4c7d283247d262e5708afd057e2c5a4c3cfaf210a26162558eb0930338dc12b8eb88e2b0bec38a82f292fb0bec18882f892ef00c40b7906492eb25d46a98d3b04aa350a4bac97504be094c71a49759c56095c73849738b26163c75c49618b5e09124afcea908623a624abce5312ab10c472449478066404a25ac4b51a6234d42598d38896b251c26584b51b1d251e6c284b71b0124de0038aec91ff3bf42618e0691ef0104267934091b334fc8238e2891a7391c9178e448ce3210432a867091a323f448982c511e1233615d8a1c9197232c46688f70576234a466c2c5056e2362465c8d111960afc46648fd95ba2be415f8b0e91d32c14587846f160d22661bc889891cb2efc19b8a5491c712ac25f8d8e91c323847b884ad1ed1238625584bf1f15237e1118a1a91bb013c0268ec0825f199409748db8b264062451c04f009a3b1a44fcbf714aa14045ff47a78f4e309a44dc42b087a3bd23f1c7230fc642ea443c887184d22660be816c912b37242168f36911711bc892488982fe05f45d5445988b20cec4fb4887865e0cec5194885a67a4cfc60a84fd1839220e38885ad25424cd2414c209040a27ea16bc82905ad21fe5b5832d148121ee39183be90db0cbc19d8a2e9053227c19d88a28f4f49c452f47a58e4618ea38ac12302951bde100913c8dbb1c8c31b467d909642e233dc6f906c108f61a192b90479184e0f581f702111686176804689cf0a0c05a829688bb1ad40be845c89270a041c7829488bb21b436e445995460cb450144378412081450143f385020e1c14a430794860cb45b642d791d222e214fcab305f508ce6be80e91b95083e2f6845d084107fe38a85ef051e4d2c04d81fc83cb150c372414f9bba3d7421b844d08923d7a072c5412151014647281ff16ba053c072870725da01444fc82bd13e901460ff820f01ca25440a7870725da3e540f2871106864ae402881ff041e08cc14b830725824cea0f2ca270e321854304829704f24d7c5248a1d145628e42a983a70cee469a0a7c70725da01440728933129e24f41bf8e97129a083c0ff814f0c2a250c2a98719126e0e9c43d887d0c261844304871104660d0c59f858725364a7449d814d128e05f435a9288829f014449e820f0c2a250c2a9894d0e3224dc1d3887b10fa07fc304893911f619dc9a287bd104e473c359893b1292184c308870d04660e1c4f740e58e0e4bb4072814f25a201440ff820f0466184c82981ff00a2083c119861325e2053e072805103fe083c119888b12c103960ff820f029e079402880e5053e0b5a183c05103fe083c2738611052e0a3c00c91df04de4afc97d42d780a207fc10782330c260144829429f84020cec15e850106fe219c3de82d726420a7a16bc02505320a5c1c3933a853f1ecc1198299070e2fc430986110b0e18543888b29254613fc59540e58466184c30887070e220b5c47e88ff0b0e0a641bb838709ce2e8c14f80e506520cd47cf895e81cb18545ef855311fe184c30888fd0b0e1c44072813717ca4a8c27f8bea85af080430a86130c221c441d0833b057a237c4708b590b0e154c06282d7268a1f1414c8387166205f40f3829f829a054c966895e8467401c14c838709cd07960a78201041e1854309861103fe01443048711046611b4803829f0e3207944438977135e22241d380cd0aa6161c14c8387133605f435a923913160d0c22c41e580a2083c0a7823308da401c14f83f30402)))) (q (q (q (ReplayFast.packedGroup 6 0x3374236841d094e243c37a85bf080611dc2ec91310e62084424f46f58c6a1a0c967441d983211b480e818119ba1bf42a9854f03ba1bd468084f503d6156c31a85610a521cc43fd8547083a2f645688a7318a2314c6278c2d06760dfc2fe84eba2020eea20ecd0108da060427a81eb0ac21cc4383863503ee4a7c278822f01d633742a7840308ce13ac2ec8d1109121cfc3e88d171a0e160c20e8fb3005a33e47ea91d3136933e6117903319f1341e80090dc8ff7153c3fd4d0188da1c1485587110a9e192c2754c45a26a0eea60cc46d03022f7c394856103d62fac27a86831a0d2fae2a7855118312f7e3948bea921f154c2a7890f03d607b427b8aff0e2211a46228c510a0229ca487c6350ac21c14383872909ee2f7c68441819a0208bc07585530a9e154423681810e0e1cb439887291832301c6108c2517f611a42fe84030bb2345a0c0c1811a0211b480e854f0ab242ac8698beb0a5213ac2a9854f03c21bd46038bc7184a2fec55f89c50c2a0dfc057846702da1dfc15e90971691060666e854f08da34348698181093f15342ac41818a9e11b466e8d01093e13ac686856103de0f6c2a985511832301c4878d070d06060430a8b2b0e2d341e2a78c111846140452e44eb9842341c5fd449fa156085438387090e5a1ca42ad81291a12153424f84a3207e11a42bf84eb1f4607f2686c72d0e521fea680c46d03da15843988d009a13154c2a785bf188934062a9854f1a02301c5fd80d51a0f11d44e24d018a9e308262bc4bf19f111de25384769887154c2a88c4293bb277423a8c5699f730e461d866b185d16fe2a9854f0b7d32362158cfa896710ec259843f0852132c6848c8d193633ae47b8d068d8b302c3358c0c8d831b043628586996703542344ca7808a0fc2621cc43189619ac62643fba42e0fea651c5951a19323e4f4866b13cd215605084268ff73044612866b18451fe600892f28fef169c34385868b7f31443358c5288ef34441f584b319f108be66e8cd9045e18b42a985510fee1fec2df885508821a5425d84770ff2140a3fdc55119ea1a5425687fb0a0516fe3fb85be97d3010c04c80be8b7f03ac66e85bf1017130c25690a3193d16fe66e869519b218b42c68c6f101e202c41a884f0b7e15a433748559a1e12b442a47f799b218b45f485b708da1fda5f4ccd919ba08bc65e8cd9088a11040758be9191e13341f54be981d63f52117c58d045d24061f784d8901b1cb42ac47f98ff2203242ac4c51a1d1fee79384888feb130c65144c589121ffc4058c6e88f7201442a41818e562fa2076c72d17d103ae26280eb19b218b42cb846d0fee33742c4856f01d613144808cd901da11042158ce719d6400429e90fa81db18b402185530d2a03b4638818108ee11ec220842b01c6334466280992002150405f41818fea1fec39c8837082a1724660824b1c6903b62a980ed04ba11ec0c085c89923006c0a54c7f9a2623dc6534c6f8aa231ba480c59708da3364645862d088a1fde2a98e22898b03ac2cb8cd488f3150481740eb81d632f2117c43d0aa212fc34a83e11202140a045c5530a9e022a075ccdd045e31fc2628c710f9a1fdc3e587d70ade16242a980331a1a336421e841308f203ac6458ccd23ea331263fc58918e200cc4308d0d20663242262c7d1103632cc6428c7f087a131429d4cb3897e1f4440d858919b210f429d8d2901da33aa318c7d1101e3b1a117ccdd19b210f42b885890aa61544659804900ba12fc1f087cb0fa21ce43eb87fd10360fec20984890a7633fc67e8d01045e18c27aec4cf20e532ce7ae91690c6108be267822e8c63336421e8553192a3f6c3e687f708ee18c4659453b8a9e14ea648c43b192134362598d0c9ebb12fc7ae4c91887e10a46484f5d81c61624694843d19b134361f29057091132462b78d15192234348fa8d128913153c2a88655091134a62a984791a520f82794c0990055218e2a785510966195479488628a771b4429d4f29a0ae1222793c7fd10113bf640787da8827154c2a785e708253b1e0b78504882b154c2a891f88117022c20a4ec1894e0fb274cc7310ab138d602e80809c472ff45bb8bf48e8f013c1fd41818ff220ca047cfc3011e09fc0c087368833179c20c4117822e045408c87469c230eb434287169c1719cc388830f044a0aca3bfc0a30efd373e0338dce9bbf17442e585868abf1cc430a855f03da11a26eecf990491373e2da840a9b9b1a2c27b4dcb8aee15bc2ef4dc98d6610440bf884721c647126e2c6b7030a43d48a983609b8705f4884915923893706544806f13f5363e0be916d22111f763ee80849afb006406b8247010934ee3038d3b08491976330865d0e2d13e634387170cc213e269dc0d71f9534e665585a925fa019c0424d358b56091a698ca55137a01bc5824d298ff21f3a68fc26920fd341609e8143211133be3958fec983b033484946f182a606ac3b7876d0ed21ea43df817707760edc12786f1061d2fc6340867f0b0d2fbe30584730c752e9e1058ba697d715142ac4be98d061a8a5efc1f708d12eae105806f05862e9e8da80f497470b2443d4b9f88fa2dde30a87310c991b9639286e496eb13ac032840c95ff1a0c27b4ae38ada15c4950926d0946006c20542c185822b8c4b782bd15fd2db678784b91df92dae682932696c316c438b4adb96ae) (ReplayFast.packedGroup 6 0x368474f4d078e62192a59ac7312131147628e8199073a41020ddc013002206ec0cc49ada2be3f1415942bb857625e24bdc97b166a0ae44d64d018cba128a56fcaf9057a2b724b5cadf12d533ee39890a899f30b6c19340a58326029267ac37b238d33ce6d180371d01323e2f98365051d2bee10a863495bf2bec15e8ade991b4c049474b1585022c525dec2c5136107561cc81d48d571c943554ad985de0a62555d32f15b22aac1bf8bbc95b30de456c4c65838e40ba59cd15f260631924f6c13d07320be2169cb3913da13fc1694c8988623cca632c607055d316639690d292e725cc745858b1d112c5e10a810c93bf277c62c8b1698c7457c3034c5985862f8262bc2c705922bf2629cf551e9d31460af84f496773cb42568f30966f387425d8e1884630a742f48231000a09f24ecc9d9166e0aec5f0497f92fe0ae415b89b092ff2cdc161897e940f38b41288e88936f3a741288e2e922f165448b49838afe281a434c869136e260a4bdc2c3056e25ea4dbc2b9056e26da4c1c98305862cea1c9c39320b5313e06a80cf08491fe605b87f8989b185c0284c4b8532025c14a4a4b9646292a621c72d0d061aaa618c0d3056530be64483ec8a1f11bc2874c2d88fa3f4a60cc72d24c9303e23a916e96631a3c93c4a07850a3f9a3ffc04d04a647f23cdc4270ffe1e6a417c89120cd145e2f88517084d208e2e88bf08fff1dfc84b8422813b027422f84228fb3181c14b466d8af215c42ec45f98a2e2cc21ffc4ad1e390f3e2fa82968017091c831805f1f95001e271859d079e1a5425686550ffe002c00383ff0fb61ce43ec8841105e208c2fc866c8ca7194c22d87e7001e004490f840a8fff19542ce859109c61a5424687ff0ffa1cec4268a068f23116c20543fb809e138c1fd448b8f22123a1fdc3fb0915211600983ec904b144425145e7846a0aca20cc0c5040a0e842a98ba3104a1f1497787c3108a1f143f8875d05921c8c1058bef0c1603142c5845701e6179c05486051f7610625f3d0b501e11e0629c82190ed62f9c14a422d865a0afc3d2421982fa0df40d641198222086432b81190f021cdc1168d1897d715e42b885de97b3197c1734b15870e0a4a53fc1f709e5076e32a811b23b903de5cb8a7e81e303c40ed80f682db1c740bf853102d92b462188fc094e71be41af4a6f8e5e0d341e142138426468a47cc71b11f10c262c79048854f089c184830b03c61bfc1534a6781a647b47e581fd0c3e35e2519c0df03b319740ec49e98d0a1aaa221c4430882374a362c2b70d89279e2e785d50b0d2796385837093b7276c57d8b3505762f4a4edca3313b62c524eec57d0aea176221dc43d087513ee21f844b1d5107764ae81dd187213f453741dd89f607724aeca67185e13fc61845db8aee15bc2ed49218ada103248fc5772331243e8588a971545224e1d787310c2e1c5a448c685064521862cb907c90172b9432347fb88fa453237ec45b241510ee1ee8877087e10ec6f346db9c4a13042578f688d8b0cac1138ebe8113086c04487368c3b453c4304619823612dc247c655091d16fe02180be8323064409844b3831a08442a081d08933030c3bd4477875e187c38b44678b52101a0cac1950b7d107601d8f2888372df41978bc2880709ac2f0422f842a156a0f0c6db21fe4d120eec50114d106060cb86c906e103ae2368cdd01d606040ee822f0ab2158429e81eb03da107420186fd07d6119c23287110c3a18641eb84f503c21264481858688071074236822f0ac207bc0f681eb0302156429e90ab03ba03ac20d84771242247c201441b91262244201c40308361c446c5849909e9106e360871708ce1a1c20d858688ef1074236822f0302156429e84751fa6304a20ec18108da08bc2ac853d0aa6300c236822f0302156429e80eb0aa60fac5fa81e199ba03ac0c0846d045e15640f08511101611da117c46d03020774382841d045e1ca43968cdd0aa61b14601441d8a7a039c0f5855a845f07740c080eb045e0fbc1f5853d09221362117c1dd030208bc29e923c845f11b4075818103ba1c1494f84030e621cb42ec822e880715e42be8403083908be075873103021ca42368cdd045e0774383872d0966345c3cccc170f322fda259c4a70dfa118c20183eb0bb2315a0eec18119ba154c2a8846d0ff60774383872d0e621ca46258c6518c230e423a85fd13ce085481f855b0a2214f462c8d1283bb154c2a88c05030211b42ac853d0aa2303c236856103da06042ac853d21a642ac80e80eb19ba154448783eb08ee3f342338615167207740f0c4b3191a33ca0eec1e103ba15445e88ac914d20dfc88891351349243e23681810ab214fc2a88c1e8ff706040758cdd0aa61544236890f12ba19ac3fd85590ac214fc0f68c4d0dfa119a3fdccdd12ba19ac487818101d6154c2a887310e52313461d87fb207e1bf637e847692bb06042a8846d13ba14f45ef8559205e156c398821517f215444ae8475183525762a889e913ca25742fe85391a2927762a88c0e921f1a4c0c08cdd0aa211b43838559215614fc29e8cfb188618544ee87fb8d2619ac647847518c51fd62618ca48dfb129c1f8804509761fd428884c3095a327a2dfc1910055127e25d87f488ef12fc25d84ad19ee144467a441d9b16118c234841b03ee37342c3418197d630640c0822f01d6)) (q (ReplayFast.packedGroup 6 0x230a462c06f01dd230e15e83be918315d42be85dc917b14bc94648bb8e5244521acc7c5076d0c163988ff486070d641818305203d22e60628ba6916f182c3d248b584120cdc399488f818a223a458c337175522be46a88ada52a472410f915f04423fc415681ed0e0e46b2011c0232641229e11082949143081c0378176861b29cc186489d870e0bca44bc215210d223e3908ba69103318c8f6487d8c424c0a2cdc6570b3619ba434c34b072520560e3809921d91d9e38e87670771200600086c30d8e377a3f9c4bf095a3d9a254c4bb097212a47b542c190d20b023e4cdb71dea112c78347c793be315c5de896c8f573a5c1db47338e46200238fc72b2131161630685848d5b1f2487c886e8c7b16dc3544585844a0a922c0c685064901d601980748af71afc1c790768ae73c345688f028a432f6c32544d79bd237847b084391ba9121e19483c887b30e8c38f83d887b7378c7a68f49085e3d4a1ecc60b256d0f5e5ed8c3087ab2f6c32343b3989a191a1c4c279059e4a120cdc38705b60bc2065c23524d5031e39990248053089460e40258712457200bc33b24ad00061eb83db002e13cc0f58001253e007e382855c802f00042c285730b0215ec00f88b1002e46dc26b892b0a02249a00bc00107aa0f6c26a801f118e16042bd85730b0a22c4000802907aa005c1ed8927029604dc7c88e190952385a00fc0011ba6229a000c001018e12046f3801f121a009400b83b3017e066c2908911120e23040658908818f007c063890c81970f641ed84870822032c2608e1e803f007c0cd8a52878b10a476b401f800218f494f8705004a005c05f903511ea0f5c1ed84f303d6196c68c83c503ee053438888c3014e15842408101117a007c8738e0b0f561dcc29488c11a7a23aa00fcd191ff60f5c1ed865b003e15ec124827307ae0f6c32d801f0af6092468c8ffb06a2232c76f8d5d1d7e095c467463d87ae0f6c27981eb253e1c443828d190cb6000400f80250af6005c05f8291216609242b084810d5a3fec13988d9119d142e26d854c87ff2cec25f84ab1e7d0f2e38e8ba6801b1c8c15f863c8003003400040cb87aa0f5c1ec83db11d9003606388a7120e14f425384811bce24444608909111e1044057800c818f248c48d872d114e129c2a2853d120e244448e8915118217f449484111212368493288d70bc6223a006c3d707b20f6c6eb84e31bb5000648380c7121a0f541ed8001001a032c44e88b71176151c2fe88e1115d032e68c88c107aa0f6c2808931125a24ba006c5490a8a22741ff88c4800324340638001059e21f41ff87f3121a000416780c710fa0ffc94f870507ae0f6c27981eb0ac207dc0a687111186346429480cb0a16080423683a507960f541ec841119e6003440a88190fde1f1c8918881066a239c46b4881926224bc861837f1bb121f60cd83d7253e1c441ec83db09e607dc23581f10e16149c46183a50ce63464294802907aa005c45c88b5115a22dc38f860b256e22841b88377218622ec2a288ef115d031e1eb890d253e1c441ec83db09e607dc23581f10e16149c46183a503d605343828d190cb600042948a530ac2120423688bd110222bc45a88ad10fa151410180c6910324341eb83db09e607ac45e929f0e0a158423684810002294c46183a503ee05343888d190cb614a410080cb0a16031c3f9c5451215142e1eb83db09e607c41ec929f0e16149c48840c787aa0f642088cf3018d032e1eb929f0e220f641ed84f303ee11ac48440c782fe153c1e5800d102a20643f787c70eee448c0628881112e4b94473400d82fe0874423850b0df604748eb87f3100e031c065800c94a722f4460c8c1121524b62fe88e0914f24b4453492987ae0f641ed8928925b13f448549299ef2138c7b9492389fe229a272c17f09c923be0a589868003000414c48ed9eb6138c7ab48138742294c3e2911089cb10441d391250c1e03343f687f31026139428548c18a8e2302473cdd924ae4d141bc90e711dd2326208900891870f5c1ed865b11cd0f1619483c4917b229c1ffcd190a02246a16bc6850d4d000671282ed1cc638940e483ff1cb60bbc16b8377026638bc2c0857b0ae6161445888c7117a0bb41ea8e590b2a38d432a866f202621340008cda917b080429483d507b214f42a28923125224b438c928b07071a647d042d79c4a072429482ef05da04cc1ea83d707b20f6c32d8d1905ae232444e88bd066a3c5c6df8f190866230a16bcd1907ae0f6c32d8e5705ae0e0c1ca88ed0d32398a476c8b9126223b410092b09cb70bb472d4e5f8d0a46f272dc3d71c6a138c72d4e3587b6397a717c029002e052a716d17b2239389683c890b07ff0ffc25f84ab07aa0f6c4c382ed1e3d0ffe1ea83db130e0bb41ea83db07fe3c6a338c67110791ab60e586ac878b0f1416b43b3804a005c1d94e2397b642ca70ec595209101d690380748b471c2c38186a680a7168c0294de787ae0f6430a847d08c5376659188f494eb029c53a44d787aa0f6c0a384d69ba70f541ed84d49b471ccc9764219815e0862149c281052514862a085209b4318841eb83d901be11aa694c1f103d6074268cc683253d14860c685208787037c7cb4347868e0f0a68bc3470d0a0c8c0f58dd8901715b42bc85cb101534560c3813d03a1344e87d91f7039d34367ac915e9a13) (ReplayFast.packedGroup 6 0x24320b3c68302cd40968e083d2a03f4744196833b1705406e01c8deca02b4c9452b500f9daa484c76b42d99c7e393416c8e54a013298c52289fb02da2972803d22117c221b45234be197c248727edc0ff1fb5366e0b881751a5d0c8e34683229a37346c6cd4ffd83ee180c1594d1785da345a7fdd17501093fe634683269fdf17dc2c34fe79f8209ba7f2c49509e538ce1278e329fc716ac7cc8f569fb703e47e8890c91b7165446d8ebc9c4f12f47134fc5813211aa7e0c5ab1bb93ef632e84da9f770aac1374fb585d20bbc0984fb38b523732361c3ab0e2e3fe436141f98e2607e427b4fb18bee1fda730ce611d7a0b647574c93828200aa16cc2d91926475a7d6c70b1f593ebe5de86a283770d9c28d81ba8d4b4234352868504913eb62fb868c89bb47a426e43758d920dd27d5cfdf07d13ea632e906887ab1c9c1ea4fa39f364c040cc4f9f841a073a371d06f1bb91b8637086e29f37040c07d81fc9f2f1a3438b4f9580be091a78cc0191e313e3e19282e9064d3d5630b829b115e0ebc3958bbd0e2d26c68378246931324ec1968988932326c44a2832d13211b0e36185869e33003c7aa4bf3a24e1a2c2c34b7996f22fca6cacb6f17963e3c5224d3782ea05c469b4d1b9b2a05c468d4e218cba386e09490688dc71b8c38b4d9b9b2a348a5f0cf1917c1366670d8e209b2f365c6cd84311b312f8619a8b7097272f8453c832d172512f626084c3097a3dba7c8c5ad08151a3634686890b0d3e2e0ca85249ef317c438b4f739fa20bda7b8cbc91702309c4678a5e89df01942774b2181360382512cb21065a28927b5c9111fb9198e91d86629ed33df48d94f678c0e27c2355cf5f0e161aaa5bcd1e316f13d8611282d103fa24546ee4f5f8e4a1b9a7adc4ff17953d5e1238189122a07f27aac01b16bd3d4e0f981ed03a13d3e0e181b903f93d362188e789e97197c17c4923875e0aac2d585d9177a248a7a4c34324092d365998a1f06762d32326d23b0c993d16091802a8daf1b4436b8ef283f70eac1709301005504360f781fb02193cfe14485f68a3f1b0428f4b978e0a1c4432540f7972e478407b483f8dae1b547c3470f8e1e149240ec81d107d3cce4e182bd17893cc648884f28beb17d44104efd9dfa140a3a8c80f0a0502c60428a050565022605880890ea13cb64bc89ab056e25a2338c6c10a4915962c886d10ce21592794c36d051d3c9e2ef8dcb072e0eac14748018756200438b4de989c6046c32a92191bd13c7e0869113026224c278ec2e90531064e0c9818f005513be27791469e37156c2ac81eb23853c66196833b171d37966f2889b91363c1c2148efa82bb05740984f178ba6161a781c72b0bae426203fccb300fd3b163fb919a851b0a340c9910a803f14f400f80e69d7f1ca487b44e989d2144c28a871719e6118274fc5371c3d3a062c68fb49cb7165484e48178996205c82290ca9cb306cc0fe4e57813e07f271ac5d71c5f0d3c3544a538686294a6f7c103125934b6696817502de37ba696cd4302e234b2712c3291e8a440c69f4e1f8e324a42622c20506f231148414e198cba48323a1cbbd0d4d19be679840a8b8b163433787430b8930e634a858d09c6001c61c49178af215c42ee480b82de245a064c26901911d2e3a5880a9c2f138c6f4921723ad382e2d585dc9bd3138c7f74dd79bae2b126f3c04f0a09378e062860f057a0a8a519c621075e28ca6f0d0071252192a6efc7270c95376e29f8a1a9bb31c4438386a69baf4c4c55645218e4e14826eaca9721611416271816f0236141440487390ffa486a6e9c2e705d21cf26dfc44d1df5303e38d85fd181d368634186a69b1717f43d24b618a622d8210cc2030a72086268cc49109e5231e8f887d71f79008e46380229a0b02bc0b64cf5a2562322679c0651e95336e05790049993065c36483872575315e05e80b712212d860bf904b24a6495a35dc60f2101128626784a08b93161c35d85d88b8f14f42ae81eb01cd158e2e485630b8d202e018920e8b5b16b45b040018002202a5f8c00122c1208e0008822930700044c149e78002279a20ec00108391b0600086c08fef00043fb4195800206525afc00116bd06260008188965300045944b2b80022caa5dec00117e12eae0008d04974700048784b3b8002377a46fc00111bd08f6000823c95cb00047624a7380024cca529c0012685277e0008d8a934b000480a49978002455a498c001237508e60008238925f00048cf492d80023ff230dc0010c3524ae00090ee92530004572492780023f9a377c0010ddd248e000902a923b0004807491b80023eb248ac0011f61125e0008496922300047d9490d80023ea2015c0010055161e0008586861b1f043de87a90f660c32485c6610a2612922b2c6d10ac9196632c821c921307d438b48c38416230a3f9c4bb0fe5232629688c8920f1c7467a400d8c1a00320b6c37f02d910ee236843a83cb1af40f248eb812e4c62343c68711d50d1e39783468bcf185c2f348f584162e8a2afc47d0abd03ae0758cc891df000414d88af21111e861d2923888bb0df422e421d843a1e8222cc3b108b123b610089a491d715e495148e78e3a4a4a470c21b1fc9235e26189968b5f16bc84d48d58cfe4ab2467c32d2399232e7148e4104a634fa463c399114d1bce10587550eb61e4c3e1886f0de6))) (q (q (ReplayFast.packedGroup 6 0x3856093802a93d31cb44f44d998d0a1a8a466c2c51199365e6cb8d990872112c70a4825a19215fc4124dbf8a2a1292213cf01084d2fbe3af8bee986f29b461b84ff187936d67bc8db51b7e3be27bccf79088e11246de4f799e1a112c6dd47c9a2521f222edc5ed0be2409c2ed44fb9d0613ec6d24f099da613047024f018bda3de240fd303103d364e8858039006e364a12dc25b1d4d36e6232846322fa07b40fb81fe9b6f18b47294a119fee284227cc351053d077685e84f88103020c0ee80812322462450591d30ade01648a48183053220841c383af1e32426c38392f50331043627984f7099a1c1485640818106444c08681dd007e0854040442d9b7236dc2168dbc9b6f11142158db69b7336e478084391e1110b62168f0683bb020c0ee829721ba451e3038d0896172c2c58884ff1419451629c86b521e140d61a88bf1206945060fc8bf29f2f0eb47cb51319672166a894d131225236f240fc81f0e2d44c62189130a27b37b471f91871ca93436686917ca26b41a44c347418a9a1d0426d5131887236d2848c36916db424417349d98d0a24ba0eec1dd13b22db2671c5770ade17725b6cb6d19c544b630390b29f1f462465b8ba299c7077472088e591ca2c1265acbff16e713fc52a49d98782020a4c5c9d9131521ce8c48a0b16be23f20eec87303ba0d345b64a119c8a0f9c72a8ce31c7d21ce14b8299070e0774349887323ce00fc74d918914162d7c65a828e90e73fdc17482ef11fe39146ce8e531caa38fc67188728b371dfc0c08c8683bb0a648c4859b03ba32d441041dd941646242cd82ef05d22fc46ea81dd0afe20822cdc2ef05d2020c8c68351142200fc2cd8b6d92f60cc2508ca0b231222b45af87111f1d166e17e897b0bc239147fb88ff1ca2395471f86950b350cc65828bbf058a2ff2195ca1106562dcc1988a4a95a70dfc5cd48d1915a2342558cb6d097e12ec77c4aa995522b4c1bd8ab09427284c76f86951dc544ae4ef8468a22b186c159510b9b6a00d47035101806e367287fcb0517fe16f45fe506f86360bda4d4c3fd13513dae8bc899686e30b6c1b8870b19f1274e40b8e3e939f25044e984ff139d07760ee8e2789be136c29e84a49bdf1c7445c43f987f21d825f8c39106a107360f581cc90031cac40044b781f637ba1b3c367096d08b6104822c96a72d4c7b548178072205a379c2bd0de52cde8e48bf0930715bc4c149278a722cda11cc8ad04710a36456892681af035c1464ddb8e52376a6e1c511099a15bc21380210ae2128a409c22520dd1bc619b86f08c3b14c4409441988e6106228ec0330c3912de096851c83b712dc0ed4a67875e299a116c60d0459001e2c68006811f086c04747dd875e1f7208bc3a5022d1ab615e86ac9b1f1cc46164c8986fa363a59bc37d1b8524be95c892e92f71204041496b92f625aa4dcc33d137110a6214843d191110a679b84291e7512e625c8e26897b12f459b43819c8e39247148e4b070238e26c4c48100463622713c4bf1c4d2b864bf8afd12da0af45704f2d9e5a0ae41618b32a1f30b0c5df50f7a532282c0cc902286470c8c10f831ea15f15dc4105047852e0d8c1474ef79dee36f48578db89def411c77b844b1e11411e222843f1df51aee3c987eb0d76448c13c840f0bed0d8e14b8363053129de19c833714ed078638c81e08943149c250867097474ae45d14fe18a4e13343384d7b9856298c19d8bcc8bff3f842ff4d598cba13d251bc33b065e28da592c39b1ebd2bde325861114612ba63958b970d4d28465748a1094631cac823432b866e0cac5184aef8e561a9a548c8a712612a1e5448b1306fe2be2503cd71089635ea362c6c5177d26866ac89a093df27bc577837f06f22bda4f7ca91164a2a1a4dbc9ef136e10a4503436f831e24aa170c2e106dd43c610284eaa1df382421c8d9289d71c7427546d98e3a1b6443350e980123d2a86dc39b07aa229c5949322a1af4cec00c92fa89bb137417c451f8cba147a868c91109e942fe1bc8bb09fdf02e405a89111f3601a4279812d125536264948fee9a57033c4104d279b12349c2188d2a9b13112c2198d88a17704a4495490b9216137a85cc72b1d36191a85acb290e2d428e167911ca13b32ac90590e8a0834104551509b820a03f40fe4bf397e61c5a595cb2b204d00063958000a1270894168805b22963e62715ce411a86093c715508d8c2e263a050c0a1084542267cc82449c6738cc6a85085840a0efa840c13d028600aa83ec72107713ec63858fb0a0f300f4505814aa0ef0894121906f85a241ba761cfdd152e46bc2034dd59baa2cc21fec3fd148a0ce4530470f9d86095c6b84081a0460202084c215021107d60fa870ea0e70eb448a802b03fa04ac1934855832a215278fd2c51e3d3e7e0ac8f9e95d32bf41968ae8a0db3f440a55065844e3072712ce252341414e5829053168113e627c8dcd0b0d3f960af8fe48a47185c29146c596822c143628b7aa0b73f4409484daa0af24541a84f8f996e3e3a229c91108a517ae04c85190845114e48a869087fb0cf419b8bca870317ac048845307020ff27c7d189122a3e3a829c22716f5411e41186a69483195c755489594822252822cb312083373c858503397b20bda485c90b09b51a462d38690a05f05240a0823f0055407e80f8a61145a0cbc522502b85c2) (ReplayFast.packedGroup 6 0x15dc1cf494d929a259a5cacb95065a2f8a702cb291fd5359e4de8bbf057a2d026a7cbcd14c60cb45c24c5186d63a12340c6811a9d2ad67798ef10da23bb254dcf01200128ae0498fc49343028c898496b838e43b23a5c9c9067624fa22cc459153627e419a8ab485eb197c17a447784de11da322c04d0e9511de322847723820f4c1e489a88c8b11dc8e083d3165e191424087310792224c3238adf097a25ac4b0888514563fd48ff464588ee47041e983c9135211dc8e08b2f11260f241e989a10e6211dc7158ff50c892bde17391e918a12ba62a286ec8c8b12045828b1115f225a456e8a89015e1c8446187c50eba443c23684710c8a2c1a554c0bd016e2e8a2d9d301017d1606240802312364c8a282c58120cd11de1e4850508ee46f434290668a0b141423b90a10ba21f9c14b804500261cc424080230e8615fc30885f31c220a7a282c4770b962ba423b8481004614144c18a308a0b0f24240896b0b6611f41e484770902289c2338adf1da63b8451584311dae404455488151e1214442824adf9e5a2b7a554c4471db9289e34191bc8b6711dc398848100462bda23bc5b30b2e1cc424080231b962fac2ef907f1252169c1f58fd50fce11dc00882970532323c79345059aba3b5476d8e0511ba14122d9c3c9135216ca4e7d0871acd16ce7e98a2708fa12042b689cf20f234e46e586411a760ebc1e487310046221471590b1049a34d46be90f70b66003c00d805f042242a468085151fc5273e3988ff51fa6289c5f58dcb08fa19041e484811e5634e469d90bd21ee42c48bc8aa916163e844e74aa9a44e3cbc71349cf939e13ec6988aa8a1ef089469a91ff05323e841bb90c994aa2dec5df88cf17fd42f61268ff1160a0a047d08b0305223c82795c56d12d642f41268f2d1e56091285ecadf1c813f4e5138beb1b96190439884810046177c7e9909b910a16a42d38fb324da13c48a081eb0a2615727e9d07f1fa6426a23bc7311fe211dc159828103da1574843853d0d95426e1268b0a92d725ac6988d5c9fa71cc42ef85a90b4e2fac8588fb309e23f940f5855d099e0a7a513c731090215647f68fd3144e41e67158885097a0932513c3c90a7a289c4b58e409ab33ecc2c387f71ab1289e5139011085126e632e849c929b253419b89b8929b24f419c894ca09f29dc5244ff78c2e3daa7eec28926293de67bc80be9e0f0a242c34ae995d219047834d0b85e6342c17d4f078e56120401185a30d4e38444118f0704852b7e56f89689f5b04f43774f8f85da312a7bcc099051617da7b6c2591a993cbe0209055017e04fc4cb45ff8b2617fc1f24f2ba3fe28aa783c2850015287630b8b368acb165c65344b189621592214c4291e5e28747954ef9a3f61572709c01b1b5d35d66ba816f1c25359e29e904280ab348402a8d66885f10bc7834ed99c4e4b5c70c4e858be61b2a715cb09141a14045884dfb9626430c58644ed89da386a4cfc215133d36fe6e78dbe9a9f1c2c33f8d889a9335242718d4e9ba334d41264dcd88d2232e06e90d4849b232c1268e2a9b8f1a341924dbf9546101c7ee85b1064925c631089709b63168c70844ef864213bc18f497181be0ad24b3c93512e20cec4b34cf9a22e161a12accf904aa097c1298db09b37366c827400b8b56002a4fbc019003627dc6794daf803206647cc4d79a49e418a038c03300e1348e52f85bd14c1243e858890e99f3371c69182571b5d32de7af870b237d324e09382e686d30da40cc47518fa21a543a84c539fa24a9a5dcc20910f52e760278e1c96bf05246494aa985863572487cf591af22bfa2d9cfd71eb213c427985b31af112f64878241152e090c0b18dcc897312e425e4a4189fe2fe2505cc01177e0dfc55b4877979616f45e4444394162aa45f2837d173910ee43b843b0885282e554837f06f22ee24dbc38724ed110e2218f6d088a3742439c4ad098637ea362c195014117ae5ee8b3d17da4a345d044fb97a2291c27f8bd489f3290472e41cd824e0be2040ce8d095a3a1203fd1e509f501ee0f881cc803b020c00e83af0752120447e8cb1003b020400e9299010601fc07f9023036641e42698101045d0076041807b078201ec00e84f9010200ec04184811bb221ca03dc0810106040407f85eb00f61a842b0407b8106020400e929900fe03fc2f591a300f517ae03f82ef207a13e604184810bc201fc0409299003a03fc03dd023036601ea00ec081010603fc94c8059007632dc00e84f9234616048338e4089f300740418e41078226a200ec0810106040457d807f05de40f400e407f8102020c03f810115f501ee04180810902040401d8cb7066223f48f6807b11020a444db8b0f1606314a1e2c4df1b7e136a03fc07f0102020c080901c80ff01fc04092990106120408080ff11fa15843838f1880ff020c04080bb2532016407f8101007632dc505918900fe3f5487d85710ac2156c382853d21ee33e427c407f8106020407f929920460174080803b196e282c8c489a90ac2156c382870700fe2d7c2f5801d1da63e3c76c83c50d89007600e8081253201748c4803b0106040407f8cb700b21584382919b0ab602ec1a88cf921ee14f444243819bca0e0203dc08100760a0403d4a4f832a149a511c3ad024e459a466cfd11199269e3888fac919b049c17842b7934e233451182b7149d)) (q (ReplayFast.packedGroup 6 0x3ca43178e951d5e09447004f299d263ab41288dfe9de735543178d529d2b18bc74a4e8b84e611fc6e786d7016a02e405d834f0686040c07d824b1d160be41bb839b070e3bcc00d8f991b5e25dc23f8dcf044a087c2408feb1ea23bac2fe8f150a7a14547c44f15a15a3ad4382853923363c3e5618abd09fe27ea779c0bb020603ec10f846d090224ac12481290ada3f5482d89871afd3a2e10f82e9024e3a2c14a4eef91fe34fc8248e449dd712047b84ee79ade0be2745cf6300c624aa4bbce511bda34fc72a89771c8d39e68688e509b2f001c7264309a09248dc75c8e951aaa013c1844d939d1618bc7444d818e1a0a4485946d79e921b5a166c62f05991b5e13983431efa08540838ddd019e42ba36ac6d50dae3c52692cf0d0da63c3a61cceeb1de23b9c7778c391de5314632f8c510e2d2dfe692816f1b2d28b65bf8a5b02b628b26bfcbc30f323ebc55d4d578176042a548d14b217906de0e48a91036d35268608e309a4f15bc8954c619cf210ac73f49858d7e1ca437345ad84ba35246aa8d570c5e3182040c985010110362d6840c9423364c3e48a10895b12b46c0495f92be3a0a692cd271a49199e4568311047e42ec33347339afe391219ccbff168243fc5df8bfd156e183419c87329213027c48485f31e5140665448ac30b7a2b027f3c12705ed3b667f38276946f30ac51b8bcc91b7236c80c47b9843e019c015406980d21ee26afd30525b91ee6971907287b7120407183db1dca357c1848eee87b70f6c7a8407180e200cc3dc45199c7a38c414e8e4a89af0fa4233827287070e0c26b40a18a3202824b8c3e9056a25c499a4cbb9db2136a2c6c58d197540068008eb28b1716342c58ebca1a3394c72a8e4d000e391a1b4c09f06d1430e560853918511cce10287329fc72c3c7f0c5fd16253e56148922a9ec707f40938fe09bf7308c6158c272186302a367cb07161e2a246fd8b048c4f189c3674d8385120a526a3cf631a8d35fe7f18e889a4b360c6bf84391a493a5e34a8e54892b008424a90d09caf08d48af4005800a412246ec8dd2091293e72b8dac939b307443789cc93a739144e98e54855f42947ca82ae93a7274c6f649f99d2e27e250ac70b149d198650a86612281433e7258f6d9eda39aa12dce4b04b639aa6a4c25d1a9142464098248976b1ad43598bb49bcf1fe44b54b2185522c82128c4af1bcd08c61288230883b47fc20e4fe1813e42424ecc34513b13f7645691148afb1b1c7ee40018afa00024c1c8ad13053ec61a1801c9e8b088c7a24fa38a5210ea492c02309022492181c3a306053d5e10f8f5689431b042504d95a03e36527b0c1031f45248e10f8922997f163465f477184061dc2378c2050de12cf63888fb0944b1b047f041fb844607ea30ec21f1ec11296102861c828b289459e413f828a04fc015418783a2061c0c684a4930b12fc4c24d3382e205d46994f39846a2a8a758c5790d12493a67cc61b1f951bbe11282d10ddd28563828cf893ab3ce434c869b1f0907068688911038108f6346823c93a30a0c50a495b8a7a433a439c9d512b614c44e8451f90e63ac42578e0283eb15e40fa851ea2b30aac86a40dd9f9a2a5c06e5157890a2d828aac61b05ba2cda78dd155099a3c6a8aac4f109e61c1492c504f846e413a8a9c237132d408e4cb8248837f09b400e41b5837e06d4811514f8026496a8a6c9bd177e0b245fe5131a0b6389a330c66109e144a61bf931b1e59445e0ca8526a2270a0c83c446180ba11820e0c7050381442e45c8ab892270d3c00e48f1915e244c15f88f0883b008c913841ca17f0a349024ec384d2382a122ce1304892d965988ec28813135485f84a4851b425c14640db96ca036c06f8408851b0a346e7856d249940868108d60a1ef2ab42978bc6a1cb07b42ae50c1849e35326dccc871b7142fe99684de98c7318c6434e1d9d06387475550bd9bba09ca83cc8ef0559413e1558996942b08dc01544dd89ba430450a500184ba35427f5cbcd18520afc5a74fe384ba351a7e9d24314bd251653c89450592292a7e2c2eb03013ebe5a290e518253eb60b789fa9f133cc44424f6f8e5a3eba7a4c215135d305660a8b090b7a304a6abc6951aad2cfe8af8c31090525864b08b3f138e0b144d54f2f9786304c16489c09db706dc6484d6f844a0b4411082a9046e0a0c70a4d5b816e02f40154d45844a0b447d64d2f9e922a5a4b0c96915f20b245874465a0923512231c3e91fae481206ec46508c603744b04b3f858e0b0c5e4428da12e373c1468b3f0559205e6978d611ab6205c6b74dd7844a0b42569d2691c950df66eb8edb15a60d4c1be8dd69e5b2f24614837f15813cae02f84689ddb2efc7768ab693bf277c2414a15942a0be2784d0ad0905070667c84f4836f07040db81fc9e0f0dec3b34eed86f22e92573c915064d2b764e58c2908e63032255c9cb08ea30a2116cae7141a2c3c57c822d15b912a625484aa9db742fc5e647f394b22c2403789c089571fcc7b784ab1f1132460078c9089330e9c24c4e85815e03c24dcc49d25ae26e272bc6951b5133e638587110e262fca53bc5f11ec90cf653b8bdd067a413a0e1c1c303723232293c6c10a4d259e8908f0712cd2f8e8ff91d89237246c37340d999e607f433780d90055026e04d8e5692cf448467c4335866a2d9a1cfc4070812) (ReplayFast.packedGroup 6 0x342423245ad8a1e479c00e826d0b9e17542d6872d08fe120478480fd0202475400e807900ee0854333860704421b5c486828b0e272ef48de46d78252445c5ae81830a99199e110872d0e860a2c01592ad0e26416a2d6cc690a1f16b428782968b5b02d400e84810b5a243457d89dc8b5b16b407c8215003a09b430dcfd11fcd143e28785ad8e1242aa287c01d0b5a03e410a82210a1e0a4413688cc8b5b2bec24085e113ba143c010891f042a40e4410450f80f224c44868097162d13ee27d84810bc209b41e484d689f711fc08091e709bb1f643e444d7a4963902232c3c906d6401c72043db890225a21c5c5a90f210e0635086430bc10da629e84910b8e1574385927486a7175c442433985de3f1218cd2051e560922189cbfd137a11cc5fa40e180ae0382184cfbd1c4d0ade7998b46848b2b140db8ab683ff287c9aa893e83530e941d08b6e825b29147ad8bc4821b0c641214103840602bc0d4406980d202ec1cc8f6880d301a4086829880d32c8c05a80b9021a04b415b88a705b2415c7cd80b9114e02d482b8351020603ec236848105f20a544be89b705ba0c5468181ff11b20da4034857712120c2445d801f0aaa27bc122430993ae101a15bc2d9231a0d4414c80b9114e0be42cc897d05be4552096c10d05f204b478e82d91faa0a542b78d03136e40d439a8350825b0be416c80d307e6139c8c6829505320d4405c810321f625f416e8313062a318c6188f6100d21c344ad80da821b0c24096810d05b20e441c38481052e321c15b87c921fe394215bc48113b62dfc15b4309825a043416c8297070e321c1cd83771efa4c842408215136a2a442bb856f21120fac46c8a250d9d04b67a4810d85b22fc41c8839b05d20ddc07d8103021a166409683090aaa040c07d82d913ae12046ea88850a7a416c65d430988da0b6424084df048b23f42638d7e825b0a444568d8123da42cc18c86670c35043605a82d917e20e441cd838705d20ddc08682d921f60c240818fd50ada275c240853d048a04b2184c2d906122a5c4eb8b6486130b644eb8fd50ade11b42408425061225dc727833921860d4c2de90190a7230aa1a9cf11086a3c12184c48111f904b646c86ce821b0a4405a80b905b22fc41c8839b06ee22b48f69057047e3e6c4958195025a43ec84b80a709020a3408683091ca2406487f8dfb1a5e16f4367430989021b3c2d68f291aa50b661a78048836f14e42968abe828708340e9813d028606da024c1fb15b20124184826903f60e041758295134202ec05a88a70082085408780d112622d7c09282d90aee15bc88b84530a9a08ba16cd0290176452c16c4309809207ec1c08295229609cc05d80b505d60d0c4538215113640a4849857716be0b6646e8d0303020e2c2a6404993ae07ec07d81031fa20d2c17583430702229c02080a70496120407180bb1256052c0248295094e181c18485b704d2428446d908708ca3cb4505837d06a60fcc0c083db09ae0b642678e8689af092c24080e309c2135c45184ff1fd627ec1bf8a4487b73a2c1ed8c2a85b312047308e9505b111962328e7687b70f6c5ee850f17d90f6e15f837f15310c264eb80bb008202d414a860701f6040c7e8814b094e229c4958049049612040718273044a27443dc8063210e1b5c4b988d307b623dc798830909b90f6e071897311a6229c24083db1ea213ec79646d7914e010424084d309a2043426e8f2d141639e427dc4811fd63a5478a44dd890239fc61c8e951dd50c267a88f2d0612364a1c0c2ef03f70d3c0fd83810531114e453872912350dae27d836b16aa13fc510436b89f62d420fdc4dd0dae0e0414a80b913ae0854240891f114e0d0c17c836b258e043c7bb80d103f6340a1b5c0b9016a0854240866d01f6155409382e707e60dac7b1930708a61c5a26ec6d70702120414a891f09ba23768a580b9114e08548148a1b021e340c381919d1261137636b8481123e275c7b2810301f60e0485082950cda229c1a182f9024e24ac17383f31ec6058c26e888487030e6c1c048a39a7e237472244fb890230dc15f84fa87030d3c36b83810902247c548438186960d3c36b826904960ca48508481123e0ddc1c38399052247b410a89d71eca228c695909d070134ae850848113ae085446d866d13ba038c07d8d2b1fde32ac0248eee93af085406a847f021d228e8508ef3258e12040718215045e42ac84e85290e0a13dc7f58f51110a129c29e88a31376275c6fd86b51fa63d447f58e9508de43c45e048a39a9a228c70e4ef3816a02e485084810cda277423680fb020634ac4888fef1f3632ac00d8f61003e3bcc4c3851509713bce2408d7e9a5744c44424a91a4aa3d24695492192421f9a44dc21520522a4236bc89b05d20d0c36b8ef29ee30df47214ef3842a40a414a92c7021609cc8798a91212607ec2bb8d029d172b0c5e58c2302da30aa697cbc9158230840b68c2891370be436b902904e634bc36b8225043e4b1c1cd914b21e60ddc1a5834f0686092c07182151522043c2b685771262313c7da822f1d1625cc7758ef32462226c4698bff180219ac72a4ef389023aa47258e959fd617f47a84e8b899a0fc236bc34b0dad035e06b802a91a7234c69f46d7869e0d0c36b810301f609cc112821f049611fc6e78e8b046e24ac094812705f20ddc4bb8eeb1de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8547be8e5f1bb90a760f08481069e23f20ffc1e1090223f41a781fe843b287c15f8a5e83ff078424088fd04ee01dc138872d0d4907864b18adf1c6a05ee0ff90510e42258c56f8c4d07421cc46b3864b08da11f410e829d12f226fc4ac85530c1e15244e5817b138a4494359852d0fde4a345a88701133a07844c6429d843a258c56f8c4d0e6207fc01182bd152a15245a7849d07322c9c0c583b30ba617344b3421d92c62b7c62687310c9611f42368d6703fe087414e82bd071a02bc5a18b49169e14bc208857b164e34f4871903a853b258c56f8c4d0e62192c236847d043a359c4bc89cb137e15ec4ce829d117a271214ec96315be3134398864b08da11f410e86f9139508766b381ff02f608744bc89bf19ea271210ec53906fe0af45a18dc91691066e1a1819a83ff258c56f869d189a341c56f869d12c631340ff8bcd0e4e191c2e985cd0b0107fe236869d20a22ccc1d38adf12c61c640bd847d1ace2f1c5e0854f0d6614b43079125251a1fbc5cd8b510e022dbc0f0c675068649ec15b417b95be258c6b38731004615f41cc838702f626ac5998aad1736249c10c829d0ede1dac3d4869d189a0ecc616864b1b2a174c2e68bc108da1b0435d8f9682f72b7c4b18e350afa0e1c1c6899d073225641028adf12c6359c29c8979111a1c741bb873120a207fc19d8017188a07843e287bd026a19a43b987b3185a05ec88e89bf043a204a2becadf12c621743fd89ab12c62b7c42e90511ace008c0ff82070fee2ab405787810afa2e6a3fbc4b3028e4baa2becc4d0e623fcc0cb8cc915d615f41d985d30fee1a4242ec5d7069e09dc50d82988ff70e344b18d670e6241440ff80e512b20dfc29c8501138214f473e438d92c61cc415e869d0df22d3c24e8b2719922c741c681fe8df30e6c45d469d95be38d44b141e186fe1c8492b81e10f821be442e83b30b6e1a7224ec1ff15be258c6b3837b0d6a414410582bd06760e349a28b1d0f8a1efc1a1877310a6086454a821107322d542948533220e1fec24e8b4496ab3c9470f9286871b2b7c4b18d6720a2313415e838d16aa2c9a1c6c15306760af41c68a9524ae0dfc29c87c10f8a0e1c3d4877320e24714167817f03022d221c6c2bd0046062c1c691211bc211f424e850116892d566b3833b04160af41bd93450f8a14043b98b4504323fd454a4b51874a1c6433b870095c703140bf841102061dac3f5881108ae1bec42345b3808207142d9493d8402080c102893c8b6340fc23f8ddb0efd0a1e11082872055102e27a84f30b62102a55acab50e461c7461f4ab597a61c6c5eb4aa9894e44d254cc34f04e12a464e38b4b05722c3a251d1f50a2215fc04e84a3206204a2512c1011081288660d8bf90bfa307a50cc24b003926de052808287671cc41d94841932a480402b80591e9d20d611282d123fe017c0318f4e8e1320d4420858c8dab004404c91168563429415889b7049110be55a86d51a4905860b0831e83df111c2174009814e002438481ef1df11e0e00e847684af095c3c18a189437265402d889a942b034c1b24767976a1d9a4fac0db22f9276e6a18e67173a39d24e8c2d904ed23760938c9311ba0c6c980491b844632740518e1490270804964410d8e161c14409810c920319546634123914e0bec48082f30532048c14a8c4b16da24ac11b8c309203229c17d8f4705e60a64091892a865f1c8c1d0832f0cee472c47a46ab92361aaa26ac90109a90c668be8318939f391c7148e4d1c2e38fa4dbc5cd04ed26863a985ab049925de2658e5a80e7112c039497184ce0072466c269119925766558269212e43524adc26b003924c6288877e8a970b245f388f4864b2aa47d2832480f7229c62b807a873b0e7414c839d0a9643ea48dc8a70e4a173c2ea891a91bb00ac11d82e691b739a42188e7291a725c41e148cd8b2e382a451c5510a9e30d244dc27100391e4608f8f9a8ea7092c00e8e248e6b1c8488546d789ee13cc382870b0a4a3402276c4ed03f919f616c8dd704e5199e00e8cd704e117ae3108fcd0efe3f2a2d6d15f1a71143e6a48e4a82cf38440b344fb838e314a254c55b0aba1cc4241449d860a120a232c2c5066e0efa1d6c60b08de362a1c1c7a50f8a1d743f8923501e50dae03b801c86cb0074087427f8bd209fa059c0370ea602ca136ce2d2221003615f867d0019052e5808296828b0a4468540a5890216b44ee866d123e143c23f920b23ce0074136826b09f60d944fa80fd08fe040410a801d00ee01e40a580a5075e139c82d802a814b00741e48101052e11fc07e89f5029602943038d0906d502962b6847f0c0e03f4080846d09022a8c7f2890d0506029431183ad0e0a3c241b4852908ca401c07b83830bd60afc0a2446589023e847a843ad83f20854843918f0d9611920a5c2970c0e007403b8079110a2a8c0a590ad0e0a1c0c7c58ae2829707e400e807700f2060c1cd854d02962854278414b842a01e409484a30a82052c14f43658a1e11fc080829713ea16b424089dd0cda247c10a85d9255e0eb438183651e12273c84d43ad890216b42ec85a70cda143c07e801d04d63f74957847f0c0e13ec4ee891f2416479c080826d079201dc03c83ad08ca1c248a044658202120438b8555029e3d421d6c48113ba19b41d687170aaa3e2c0a78409093a12a44ae43ad875a) (ReplayFast.packedGroup 6 0x22a44558a2f147a29941d08721268a05f42a980c5188a1f143df81e7022e1dcc42981571a7a029c05480ad0e6e1d845ae8a3d14e2239c09c488d8fee2efc3fb885d200e21ac434847d10be3bb41d783a1268a1f144de8b7b174a2adc5fa815302fa154c06281e690d721745ff48698f16219630b8d0690bf0fcc3c5485d858e3c0c3c5438f871e0a4a38cc235130622b430b87270e32174c34647fb840a291a1a4c2c70f160d2411a86850c9e43f440387fa8fef1e2c8c6878b058e0d2c3fb429381a622b41494825971a233c61e461b87521e2c3fd80d3058e209430d882d850622b448689af1f7602e41984825858e1fec3c584e78752034c1568237216622b414b84e7017224ac46f8f72853b1e2c3fd82c7079208544039007053a204e859871125590a761d4878b058e1fec10a80d3115a0a0c14e861b12190a763c582c7135e3ddc05c829104de08dc6b7829d05e1201e06988ad225e08d45118283186224347dd47fba29a0b1c3c587f790d24bb41c88fa71ef643b417d47ef846a44bc1418ba28fdb48a4163826f0f5b35140c147758042444a180c20507421ad49598537188a420c18087748663454c59b42c7858e2c8c19847a18b2e41fa163c48116460b1c5824791872201423c5cb2300a107361d488a7001203e40e6476f870e360a3a4c0a703051c9e8e0871987521c9c85a86468e0335b40818d6517ee10f42228d6121f63482081c10317ee35b43cc84810e62270438087191a4202bc2258439157635846b1854120b2083c32347198e0235b408187991b1e12044e08c1708da029c38c80f10a821d6c55d87c322222c8c5e147018e0235a2081cbf708da152455d87011ad214fc608874902fe029c38c89d708fa270460980f125ce1d5c3ad8bc30eda1f0c2bc810302e2296238ccc1117ee300c80887188e9330445fb8d21015e27044eb92551806027438cc4111ac51c065fb87011a4211346b64701a1f635842238d6c873f116c1cf46f7897e130470142bb84960aea163d0f913790aee54882c705751b26125801d11b11aee2bf8a3117d51aae30a917d1b991a762c984310f16216a118cfc31f6e08c2344c5971faa0a620e6c0ff039a24321b9d0b300a10dbe43e90b285270a047e582ad046e1c34149836f06e519f635a871d0cd20ca42754669a38e117443281330f66428c17b4659871e26122fbce011bda18bc6ff42578b3e095a2e1c23720f116c6625935d0531106e20d8b9514f5014e3a48052875f24f458f89f887530ebc1d480511961163e8f3826e8b0316ac6bc457d843e24a430b8eb1211915e6391908487b70f6c4b744e389021784034448b8236122a270cbc316120b0c4e044b7840a04ea24ecdc112b1125678986571da1123621890fe88a737e40188d4c854b1834152442b9b8613341f8801100262092203c465254d0fe62299148871b3a7421a838d1d650eae34c8a82871b3a742188e891d3a10ac7538e9d087236a41c68d5319a628921c6d1fb1d3a37fc21c8da9091a15b41c68e931d7643ec2668ead0caa046c2618cd300d60fe427083aa87f3010c490840700ca01847a789d723fd0e3621c8da907f20e3475643f99d76130c1fc448d88723f546d443f9823600c40b784e307f204e2038c16f00e111960908791244d114e080814724010eae2468a35100d0e3626690fa801300247ed4357942a217a16ac59305a90ce62c785c28607082423242e181be234a168c01309290a86344932a853b002425b4287801224b200fc3b1003d087615590d6831f063c17041ff80be2c820fdc2470af2087c2b68cf9048107e60de80091cb107861ab830283bb07e40ee40718982164c49b8070826b065c3649314824711d42388c0880a3007c091805103c2120459988fd1ea20a6405d90f7178e2ab40bf80a7148a12045e4813517b607ec5e0846f224a1fb43b68ae90dee2f0a0fdc5b1052904d65e3829901762ab40bf8a45040202d4053854f09022f2430688f1179a1c6c3c086b317360eac0fd8bc113ae30647ed819b026907ee2378cf4826b2dbc1d38a45179619dc3d0882d05421eb46ca412383c20854028801f148a120447e8299014e02ec5568f51040222ec5e6878117360eac39e8181032e33241438ed9067207ea028c399003e01441cd8bcc80a3007c556935b003e2efc00f8051155902ae10a853d16c501460f08481003e2f242fe871b148a08041bb8b330c1a0e9c4798387173623e435a817d08ba4384435886510a604d405380ab0f66447486e8bc10aa644ec32c882a803f078424088f1043a08240ff931f26120cec0288feb25960a7498e88670a0213fc3e287bf262e4c443b988531ea214e400f90dd05320e1c0918b4b175a30240be8c4502d244ea091c2bf11f22c9a00fc2150902087410480a7017202d40d6891102fe007c5a482bf184101465ae82d103c212041cd88fd03fe01443748985052a12040918d03123e19f2168c1e109020e6c47e88f1052a0b4468185770ade114a168c39b15ca0a1c83542bd96ae09da15bc34f07361aaa14ec1e1090244a47f541ff853a078424081ff014a275c47e85d50b9e0854478826f056e02ec05c80b5057a0e3412491bd00360894168872d0e161c4433f8bbd053e157464880a10a7a17dc1448dae871b1a1452942bd844a0b446ee8f9913b10ade11282d1014a)) (q (ReplayFast.packedGroup 6 0x214c55d87991752305c29c890689cf034c10a834f09ce20b4093840705ed23ce38d91a88e2f1bac38b48838902029416c85e090bb034c6e7828d186226b4140885d110523c65e1918d168923b606982350686032c61882ad014a3eea152c2bf054a40342bc48d78b7a22d2251c8d71326380a1d4c3a90945239e1d48a2489c70ea42714465875211922d9c3a90b65237e1d48c9291bb0ea483642b187520ac246cc3a911b9234e1d489d090830ea442044fb875213ea0dac3a9036913b61d484ec81370ea404d46d787521b5a16cc3a905b1050e1d48142881b0ea420648bd8752314a184c3a9061101a61d48068915b0ea44dc48ab87523142454c3a91db122361d48eda90ef0ea46ac487387522a6a0e1c3a9038521b61d48f4e81b30ea406c42f587520bd2435c3a91f5121a61d48e1290bb0ea44fb44278752109a412c3a920b5049e1d481268bb70ea42ed481f8752386a409c3a9103d201e1d48f0083b30ea40ec47f787522caa3f6c3a917e51b861d486e08ef70ea47de477587523d823b0c3a91f811c9e1d48f9a8e330ea47c846e387521b8a38bc3a9136113a61d484e88dd70ea47cc468d87523d5a33dc3a91c3119be1d4866e8ce30ea467945c98752172232fc3a9191919761d48d008c9f0ea45ec463f8752449a30fc3a92601186e1d4865c8bcf0ea46ee45c78752456a1cbc3a9072d13261d4865e82530ea409444b18752409a24dc3a91239101e1d48fd087670ea438b41fd875207f21c7c3a91c41039e073849109910e260378a4487070ea40d99081037a33ca03ac04f00e90d6e834834987524b5c32e43218406031424c877b07462c9a185c20b0592182c062838311e90b1e0098149053d0a7635f8b24847b21dc57c41918752101a08bc01100420cc2024c78b022e185c02481910fda3c642408233932a060a0c8c3a90f16045c30b8049058e22b40c88983010a0e645d582330c8e3d2c2e68f1684671cc408b4191858e09a43c58b35022d04e63988646822f1fdc02492cb229902b6008877481530a0414a4049809202a41a48b7a815306440248139015212043fb80ad156a1e2c08b8233074608f4100817d053a2dc45c88b8f23162e2435a80170aa219d43e287bd03ce473c3d9863e853b06443fb80a9090202b409c8049022e08cc11e8201156a0b1c3c58e57046a30c4304829d0f661ed43de830b17aa0eec194864f100d0c2e1d1830b17ae2f3c5e886b50aa619d4415430b86764d1214ec0a90f160b1c11a8c310e2247b413c82330fee120405681390092064408b823d02fa0d6c1678343064108f655a82c70f162b2c5578acf153e2b3456482091cae0cec9a285510cea2b1c8ca87bc8467045c0c880a9058e1e2c119823523da0a045db84ff176508ce02480a9058e1e2c0fa8b68822f012405482c70f1608cc0fa82c70f16045c5b4423386161fdc0c88233009204e40548481015a2ad4163878b047a2abc10483bb153e1ef411a8b310f660e248f6423d86161fdc0c88233009204e4054823d05390c2e02480ad058e1e2c08b8b90853b01243fb82c70f16045c5b8423d82fa0b1c3c592570f8a1ef43b987b311da442413c9097216647b438887070c3e08d45c385c71716455c9504233858e1e2c1948f3917c1064602480a909021fdc0568ab5058e1e2c4fe8a6d148e28bc53883a11cae08d41a48a6523da29842a9860b04f20a0451e86b522121ecc3da87bd1056495c33a83291e7229a2024c7f7015201244fe87fb015a29c4523848114da04e455a82c70f1607d451e819114c20d3c14e934d0f7a1ecc8848279102506462408a6d05fa19dc43681910f7a4d320fac387052506463d9878b221209e484b90b314ca18248f740498fee2efc16380a9090204e4024834f042a186a0adc4810c42268c7dd80a504e104e605487f7058e1e2c1bb82931dd901261968209015212043fb80ad156a1e2c1dd87bd0f6601248af91ed186209e41408609027219dc6008157154e47bc5634157a2122e9209ccacd188244245db404981520ea424082c7042a186c1338048815b02a43fb82c70f1622b41c78eed015a0e6c71183d7053209e41128237014e24ac15b813913fa2abc4678acc82730bf4803848102ae29b45238a61147a1fec9a6867702fa1f043e287bd02721ea43b987b3029a056c18581a721be29a4167813314d6126c0c8415785fa401c240820102a62efc4678157176e05f409c4157a69a209209cc7c10f7a1ea43d9867b061d02b63fb878b058e02a41c78eed07360f5c14c8235014e0adc8038b69153e2dc45c78205268a1f143b98d3d0a521bb2054c7f7229a0b1c3c588ad0c2e217c43480a90a5202b411a87190bce260c7f88c6303e607dc06583a90b9a174c32186710d1a31447fc40ad815214a43c58617058e22b439880ad0e4e2ca41cd86ea815b0b1c398878b015214a430b80ad058e21741d983a9058e217409c886908fa1cc43c587f7200e02a4294885f0c2e189445685cd02ae0a5c6cf82850c0e161c32e865f03ea39cc17b887301d208cc78c9168846708cc2588d7682af0ea43c59055244e43b481941398ba60eca056c64704d2439404240a990ba0b1c3c580a9046a260c056411786863ce2056c78b058e179c0fb88ad0766174c11e40a990d621a423e87f710be3bb41d7885d200e22344fe8941148e) (ReplayFast.packedGroup 6 0x14464383ef0f92492a04bc2ed1fbd0256240849923fe126424090ed0bae174c68f826b0b9a12040118093012e0ac404a86d5012a025c2e98481004602644d38093214a126405385d71a3e09ac2e681250b920f2409041258126025c85280a70bae174c68f826b16360a840f586b9227204860288e411a7e05d480440958ba612040118099012a04842eb8d1f0b9a04942bf8665064623dc0f581650e0e19042ac416587d2120451584a8824b12843b241218932175c2e98d1f04d604840f6812502ca025c1588f8f1fbd059624090ec824b126424091fe8243126402085d70ba6347c13585cd0902008c09281f103e6048404a88dd0f7200ac68c8ec50ede21a2092c0410902008c37581250126025c30f81650561049637589111e8a00ac0fe8fdf024a179c06f840a8933071c67d449180923902127c24f1bd50c5618a831d04dd0c06138827700b6424201bc03706010c8601b8320865f00dc197448b806e189a244c0370931078601b81e0882f00dc8e74415806e1de20f3c03703cd104e01b8744880300dc3bb43fb806e20aa1f3c037104d0f8680d8e44873b381c70484311c1d016602c916884570aa434641f98dd6091a075c7f30e01039e7d590be8117022c8b4403986d21c1401c408d814217e42ab85550ce21c6201cc70301cd00de01b8c8b0072010c760803900860fb401c81f9099a08ac66e8c6f10121f5c01c80eb073a194c6628cd9011a33421ceccdd082a3302115c039214233520fcc1f90072428466e854f04560e746528d11006205bc245439d99ba31bc40487fd09123332115c1f909b203ac11588e718f908ae0758cdd09121ff442688e719ba19540fc80392142320c1158c6c83f300e48508cd503f200e466e91f7094e13120fccccd07f600e2046c435082500e665e8cdd097e00e2045c05900ae07e201cc03919a2336466e8595088e022c40d87d107c1022e223853a807332f420b808b19ba023401c88f718e200cc6518ccc80730e7466e8039080231ec1f38c9a807300cc01c8c6c8803120466e84bf0aa21d4465190cb0fa2203c281869908020f9c3fa8c9f192e47d416c85da811b105c045839d011a31ec40a840198da337425f80390ea2320c075855112ee328c3e587d118fa1ce4407851123ea140c808856f0d261a6422d8c7718f2100468f8c72811b03ac66e803315660f9c3e58ca30e721d1c248849f1936023464f449f902a33aa1ceccdd097e127c01983e7073a328c63f449f990a10c40248c74892333f440a8c98882f03ac473808a87cf132c2a8863115650e7632f87df24c1022e645803781d6337466c839d006e112c431896f19ba336424f839d006e164422583e70fa2206c49b8cd119ba336424f839d0b22112c04584170092339a20bc54f0a222fea1cec417197a0e746628485125a127c66c8cdd0aa21b442268937103620f43f08cad0efe1be424843fb89a247da1cec417198a32f420b849f19b23374329873f073a196c329855307f5196e2a89059229230bc688896718f9154e8c7870506d10fee37c8cd9014e1f642a8847d14410e762a9854f0aa20fec4518c4908fa11fc62e89e30bfa02bc62f839d15a90fee3bf865307f6153c52e43fb87f6338432d87e1103a24da1fdc4f309e207ac382855d23f632542a9854f023633041fd841518e2479c66a465b8cb6343c67f91fb0802327c2788cdf02de05c43458c7d198633c239fc7db0e7e206c24489371259124661984911875105e24f8cdd19b210e44188553082e1f9439f84890872258c66684cd17ed258e21c8553082e1f9440d853b19a1127e66e84a712c6262c25f849f23ee33da4c5ccdd097e262c8fd8cbc9317130c64a496f809233a2200c5530aa210024b3d1db19fd258e25d8cdc882b154434a8efd082924f62688ca6926f113429d47f58aa232943fa8ec6925b3314668842b199920c60248ce48ea315443a8408b8866022c3ef8ca88ad3165486590130f9a15a441847518ea2432a3b1c0370b261d8a3a3c5530aa21d1a32fc4310825076630f865f0cba49f40ec465f8a8214548ff865e9243298c19b8bcc809f013c72040739b3e39942258e72809f367c6a180e91cca399c739804f00e51d8605289af0ec1247e26482f6923b1c345498f22920f2f9462d830b188d23f647a92df1b0d23e61058b5891e312c46e547c799da0a5a0cac98b0f8e0a6c0ca48bd95c2175c5b548af922e19fc577482d989a192a3ccc67119551c561c882fa888716dc36443d782be24aa0facb45032b07d44578195035b0f5c249839b01a6007499b82151e9222ec45e88691256049c17c419583ea23c445783b1035a0652195c60b116906b600e80d3042a4cdc1bb844320be443438a4195803a034c99b81ad032a2aea0d6cf4909020a443cc8e7e832b034c00e82151e9202e405a80a71f960ab4383882d215a14a40d68915047e06540fe41ad840a0ec4240832b14ce05e40d6876d0f7e4d344338c5a905b034c7e58707003a085499b87158a9a15720facb4511e20ec40fa837705264b2c221829907ae02d405c8715039a09a446944e7829e01220adc0d31862056c15641f5968a034c96581f51c460f5c1cd82990172085445e8ee683eb23c45a292cb03ea23b424084e717ee20b49398a78905b0ec420d882d14fa27fc51f85fd228920b6104934d0f7e))) (q (q (ReplayFast.packedGroup 6 0x404400580e5083a11da0e5d0b9069a00741a2872b0902008c05385cb0ba2428432084b10d3e1fdc36186c103b2077412883990522153415784b9117a072a128c29511560be20eec04105de06443fc813d052a351450e911883b3120401187f709620d3400e8345014e076402082ef028e48220ecc481004617442e586c10e56137c3bd8b3b0be60abc3e38051039734fc8059008828b174424080230cfe208c342869f0d020a240a241b9847e27620bdc68520ed05960b280be80c3018439581730d4601846c78caa80cb193c17c406180ca12048ff806110da1cac85441738e161a0c206414b897a25d202bc05708d501d603a804900ea175c44f8173203a052a0b9c1730652175c03a87311fea11b41a58d8f0e6212041d789bd14aa2ffc5fa8ab7177e13fc39084b7018a0e845fc8ba70f8a0da40b58bfb02fe079a0b9c5d700ea075c26b414b80ea363c3988ff50ba612040118bdf0ab2192c29e89290d0e04860248103977e30044de8bf9156e2fec5fa8095818a129203dd01f1c8101d62e9817b1faa1204398807b1fea052c2a2812100ea17340118095052a312c0b9896b0ef6161a04ac5d302f63f54240873100f63fd40819227024206e4177809483731cc418441038ba605ec7ea8d8f09021cc403d8ff523fe32ac0a5853d2022151409080a700ea173401186870b0e21040b98b3d09e23d74081839c82e70a44144903d1ee1040e858864b08da120401186c315ee13dc0a681f71a7e08e44e9816f111224fc1908a5680f712040bd87310ba63f54090864b1b1e052c2ab846d014e01d42e6802306a601ec8ff92271956265495390b1079e161c0dc840b254205340f881f7047222a40e58b3d202223fc6e98a5913822d140818abb06ea05cc244817d1751072e2f28fd50902489c95391ff132a008c31286070a4e1534366898707c2296472985ff204106e624080230b0e489c1d4865d0d8214541d98d891ef213b414292fe80f7008c0dc81cb038e1f1c03d80bd016e19bc43688771e6207fc4c181d882f701d46c784dd1b1e052c03a85d323ce3ee41f79059099a003c008853d1956108c02a817b1dfe383c1288f0a82f743bc72382511c99052e39880750ba642a40a58db523ce0fbc0bd81a59c9e11346ce417b9b7a3c346b68e0f034a3eb20a5cfd51ca639142238e4e81b3364470084391bed01d606c8d8f0fb2175c3988d8f00ea09a40bd80d9029614a462685d30b9a1204011829705320ddc3c582811ffa2c8c4c185ad010a0ebc2c381dd018207cc30d84c90a4e3fe40d48a2d1e1e070e4448401082620643b591c5138a26fc87a899c82f7060c06cc0d900ea052c0bd911f017a175c62681c300360cc402841c3817a02dc24080230056447c0e585d304d217341b182f905ca161c4c18d8f03850d8e2eb8c4d05173ff4028417b8ba63f5405380d900ea175c62685cd0902489c0bd834305f21204011873121d2193c6c1858682f701d413482911fe21e4206cc0750296120406c896b02cb0bbc62540d995b201d204bc39f0716116c007801b02c602842ab80d880eb175c03a8731105902562e98fd509020254045847680eb052c04b85d31faa239c1378d8f00e9025e14b814b0bae31342e9873116ba025c29e80e123ce3ee41f7801305ee059418a88aa81c3363c8a38296812f0a641c3818316ba052c2eb8731105a155c6c78297189a174c2e68481004641642a680970d820d4c23b87ed0c7e2a8c142828b01c2237c17b803d11b9052e0a585d32142479c2eb8481004638140bd834b00a209a4240915f010a07b42544323949a28e46e28a4882f70fbc24083231d6e3544737817b1f910c8e2408d2d06463af46aa8dab242a39ca191c44d1b5a367c36883aa8297052c0a782971b1e181a0a5c14b04d20d2c19184df06c6026459c805086c7175c626848106a61cc46c790a90aba47fc91381e903d632ac36b432385de312c2408cfb21d9052e2408323012a11dc0a5808b811648020a5c323012a11dc2eb8c4d0ba6173421d814f0c861bf41b184d50c36052a1b1c43b0c86175c62685d30902008c1a98363079f15fc3304363829e174c2e6814a8647120401185cd0ba60c8c2c384810e62363c74c90a900ea11dc90083cf029d0c8e2eb8c4d0e62247a090c5d70e0e190430a81208563111c21e8ea4854302f4023417b9b4e03a4727416586c6193a090c82d0c964bdc6f240758bae174c68f848100ea059473940758bae174c68f826b012a092c6e781210b9a34b43218c4d02f6350c03a8e6482f7174c2eb8d1f090205961e4817b046a407a03ac5930902008c312803300ea21e426087d50f9e29643a7883b0ef621c42c38e910bca111c30040758b2637f46fa844700e904862eb85d31a3e0f242408121046a05ea090c5d70ba6347c04b83c9090220d40248643189a173412490550242407c46d8e648243120441a8dcf0bae174c68f826b0b9a3d948088607102615fc28882b114fe1a4204bc5d70ba6347c135824b012e373c1e4901f009d025e2eb85d31a3e120411a83c902f502560908565012a175c2e98d1f04d6092c04b804f1b1e373a04bc5d70ba6347c0eb901f012a0a6409085d70ba6347c04b83528243048404a85d70ba6347c0a08149052e3dec827812580a23902090c0950bae174c14b814902820a647bd8387209e) (ReplayFast.packedGroup 6 0xc6e0628362807314f401c42c78aee15bc1574173a0860e5a030c0610c86190403a83210b2e1f9c00883eb2142006c3448297191e3c9c70888af058d018619a831d0e5a165c19087e7002a474c85087430afe01841ba8173042a3df46d8876082e7165c3f3801506420c7439685cf0e8615fc0308375001e120c2d186a7063638440b98b0107860922030c5970fce005403089de86eb0c842c743358642165c18e87e7002a338c38943238e4a079218ec31d0643165c3f3801121420c841578d1f0aee16941918b3f10410c8e344859706420abc321839700ea169c68f87e7002242841748297191e3fec59183508643165c3f3801121420a6414b8321096219041a78a0486431c3464780471d862cfa18ec59723a62b6a18dc483237a1cb484b868521210b9e2618de88207040c17382f3978211c44d542e785ce26fc4e289cb12b205b4208837f088a3502173c4711572301c6828c0c85bf35145d582b2848b0e347c641b7836e0914298852f180106de5fd81b718490b2e06d8d028587474c2b691f2855f177c03a85d885430b7c150428d808648220ffc1ed0471075e69a90d51ed63fdc94b92b4838745f46dc41bb8da239fa0b4c8cd1a3e26948b984b0810b36fc53940559f6e0444165917680371cc403a801d00aa05a402a84810036037c0ff920308ed006e03a8283008e372c00d8481010a1e840eb82f30522363c21289a91f4234c46a141698902429414b829503da07dc2d9405585ee006e03a861700aa04840b48013003634d47dc847682d313241f982e6824301d44db405580ea26dc03a80470c2e12040118dcb00aa0acc23b81f70b2e371a02ac075008e185c3d0831b063a0ecc16e8f6b00aa048414c804112f9048614885a080ab0b74023828d052a13dc176890b1109011e19a8b230e3e172c2e884810046185c25886c10d5e1a7c40087f71ffa011c677800100ea1cac157829704f217cc59d88770c36244c1a283af05320ddc177877b09b2363c3bf87e70a52155c0dd87dd01820154024812107160c841918169038625641618aac86470c8c16189431292371449d436382fa079c3db836086430d8c1ba878506410e2e1d283a107462d9a1baca8b151e371454243219366079c19087b7015e0d844b2436393e624d450b892714110abe8dc8046826321a412340478e3e174439586170902008c19a8ffd0962172c03a8363055e17cc59d861b0d3e20043fb86c1115635f4677800103060a641778131008e091c007886907e2109c2ab84e6808f00740234131866a1c7c67780010c2e1204011869f0b9601d41b182af096217cc14c82ef003a17443958ffd1676186c3fb86c1115635f434983751a6a011e15981f3026223bc82c804686eb003c1f88427130e28421b1c345066903ae00e84e101d50cd619a83538d0a2bba19ac71f0ba2172c03a8617055e168c1428f5482c713d4278816319550cce289851b0f3213c2187d0b11fae13a40978dd51466411217ac0c301ea429c891423b899a452201fce75007e08ec32982f5092108ee11d8491060f39cc73484391b3d0bd68a484cd23ce39b47338e71000e39ca01fd1d30aea15b411d914923ce00fc26c82f5020a03f400e8077113604a448690ad0e0e0a5c811906f01350bd68f38243807e199a11dd0a10202286a056c0ad167108ce0578048844f17f402440c7844e21bc37f830e801708ec005927f0652002c240823b2382031c7a38232818f090c19480c7203d0b7e514833b06690a861838ba08487002c194902484770ca400590250652031c4d4422b9f021b4c7c1400b80ea0ca4005839904760d4c00e833312fa11da005c36306a601d400e8329066611dc2d5854900160b7c17a823f04860a0c150822a84871cac708824322e50bd6342807505ea160216fc00b0ba20ca403a801d066611dc240802312520b7c2be43638ba201d400e8329066611dc24080230a9207ac005889105ea22bc49442f58d0a174439585ab0902008c70886c122e622ac121c00124c5002e2e8872b06a60ca403a801d066611dc2d584810046090c846800b050a0e6417a858686a701d400e832906661eb423b433387321a2211dc32907260cca0b0c23b02c10c868a1841485cb01d4324428981be439a128c9d7137507ee5fd8b61156d077677d8ad11de906a62de801d1ad5048606c804880ab0ebc02a8a2d035204840e1849c83b307ec3644061814a120403041cb814a1204030821508fe1c1c24081d90176072c6e781dd1abe21742ae41dd814a0b6413741cb83b202d405c80fb042a11fc2d28711014a12041288dd913ba17843369307233609bc14d823703ba101c0e5425183b203ec23f92f70176085438380a509020b6444188c1122e357c0a2829b03ba0bbc0c883c724a20a541f980ab13460b947b8804904a20a2402442e593de1b3a144cd47058a2aac7a68e7e84a312041be8e7f179a17f45e441dd842a07740fa88251c4d0776253881f130d076610a847f0e0e1c440528481135e357c98382d90d4d072e240892b135e4c3c311414595fe48ac0b183d680c34ce450282d91bb1000600080750cc60d3c000c1cb00c21cac2408023000240942e890a10c82051451886bb0f06076440385f108be2c043428fcb20ed076623583c3119505160e590250c82428424090250e5646f434281450c0e)) (q (ReplayFast.packedGroup 6 0x229c020838323350e8e619890713c101ee471807a856b1a6c58840c18182077c7f482b4873f00ac11b8b36836b06d464842c5870e0b121cbc6c71e7d0e561a5871486a701d4355430b88de0c2a007c00f0b850c0e23883528293052400e420184021fea168c7230605009e01382d08447088c46c416782ce0eca1a9c52f15c5050e0a191b2849f093c6f64125a03e04921a3c03916190ab638d85b7055a122a162c18b05b621d2156c6730d450a7e1ca8a6e84eb01bc447410384ea040c149c0491c96018412441ed80922732081c46d052618944928481012a012412487311d32158486981ed08da40742cb905917d62f7c78d853d2256040a149c09504ea2184124427580ea092604a804914262ffa0ebce11076619fc14f409580921aa403091e71f72480c82c800f101a2f7c80e91830e5a2bec31a84cd0a7a2adc0f686f50d4e37648ec846903ae0cd45238a71128229ac534809514c9075e0308b970625057e3648b04811b116c046415d8bfa23ca004c03b0132107405280f900ee040407f814907ea09c4015800902ba1dfc30380db0b8e057c4fa415d81ce057443e8fca82bb05742bb857f0c3a349c362415d8056109442a8cb302ba16ba0a4c0ff044608e206dc2910b3501ee2568d84801b030c105872316b600343de85b70f26161413a404f815e267200ac347007a036c13780370292013c11a807b007a036c0208297009e0a1413b85d5002a1c4a027c03d01b609dc13785ab001e092472f803d01b609dc0208011009d05260208f7a81b700f400780db1c4a093486a8d3502920a4c00d85e08293010414c82ed029201040228037007a036c712824d001e34d47ef8e41052e456400983fd03ae03ac040906910d61cac48b40db80820a641c38b5d1ef6003c00a801121022d7c14b8279006e04cc7208a0d16122a245898af103ae2c7c06d4097812e11da0ebc03d00820a6491583c105da20bc4d440f78bde17cc2584037868e00f4020803707823d24028404f858e208201bc041007a0d1c1a9803705320e444b0804f00a1036e29b8c88809f08d4137403786a60d1c007803d01ee4b841568037144e036a01bc041001e00f41a3835301ee4b841568b15006e075c022804e83af092c1624037801e0d4c07b92e1002a004484083af16be010409981d7072e00dc1648b9316ba0e8c1968aa1073e2e621d1ca01073e2a0201bc3b525c20ebc4c883a31272252c4998b5d129e14dc01b862908b90e8e97083af065a254c5ae8999073f14dc86c8c88872f003c00a801116be0d1c1a980f725c23cbc9708a4509fa289c5e241d7a5c22e6c43f82c9131103de1a98347001e0054008908116be00f40208133072e09dc16388211ef60a5c5ae83f3075e09e40eb80f708b223ec20d82c916f214dc64482a083af01041a3804503ad0e5e1e4896086a70d1c007801500222d7c01e8045008211dc1cb829905da0d4c1628d35204a38aa1a9cfdf06a622121cbc07504ed0d1e0208ad8858b374488142ad858209dc13785ab04910a4e68b8346839b01d4041406d964601b408b81cc80db01b41bb8b23117e0a54140837d01632ba40d6406d96462ab42408ac115120b147218b23155a1204560872313f62a2418187c10f520b1400e80d3065201b41a882ef05d20a4c15680b12016205a156ca9d044a3d642d591ab121e2af2149cb2306a22a74556848115821c8c4fd8a8906061f043d483290d9208948d580ed157901b65918aad09022b0454482c5003a27ec17e82ef05d20e6c1a28ac51586220c80c8e551c7e35ac24a8e0d0cd601b481641cd839a09a413388d2839b2ab4069832909022b04414934d0f7a1ecc39182ad186209e41408609154a437c55f86f9158a0d3c20b8343158619dc54e411786ee0a4c1be834f17b60a644418117039a234a083c407050e243408343939caa390c3698e5286cb1c1c9a9433f9fc62c12129c46d09020d9406a88e882232a5c4c7846880bb0124725405780ba015a001c25302ea1a6417f833f0f5e1ec4088874d00061ffa1c5c24b003a2b4a1bac6970ad10d8e2d482ae866b34cc6ba42bf865a2632135c6390ebe3a12123c9c9184e0b245e54239921a03e4093411f823e29e415f8a4a823f07d44a2406385220bea002c00500c6180c2d5811f20de091a08fc0050c0607dc0f580750472047c11a82f7024e19b414f411f8c0600140f581f10b56047a11cc5d50c0600140fb85ab04d608e433f91bc84d707ac0f8811fa0de179a04bc01b21a900b62d582ae800b018c00290d50c06006c3018063023e00140168097008239040ebc0730091025e08f80630c06001486a89971bb21782016c597008a075a002c0050c0639d2002c063023e180c13583632406087c19a802b0082092c01680750b560e2c5ba83ff1cda19541c986930bb216247328d430c06367c0748097000a0dd21c9d0131cc90e2e301826b0496013a19ad20306c6047c031860303ee07ac0f885ab07160a1c19a83930bcd0cd604c826b00ea018c30181eb043e425c19a8049090610a21c9c235079201421c5d20306c609ac301838b1b3e281c301824b04d6480c6cf8363071603a473280978c06367c21f84490c0616ac10f84bf13b639ac7d080971cdd0e2e6cf808706eb350c73280e90b2a14721b1c6031c810cd649589ae86433ba477284311de1) (ReplayFast.packedGroup 6 0x178423680d903623d0412e8b070822076206cc38d086218bc06c8d70823b12042f089a91dbe3b4c770848d1dad021623f8a932259016e6ae8ed3201e3b82022c03f05b2011202ac9090529011601f8277017203ec10a848100b60154042866d0089021602d8055017203ec10a88d50089016e01f826e80ab11fc01f826f04ee072c96c80b9016a02ec07d8215032211945af839f010a1bac02d853d00aa27ac176829480b708545918b630249015629e889d10d1011617d82f7070e088a001c0031d06041c02291f7094e134c2688e7b2406015402d8ecf1d9a3b2c76486950b2219542c6884f10a21cec41d8e4b0c5e159a02dd1f709a6129c2688e7b00aa480c3768e4b0c92016c7c28f870c5e30a202dc0551d4e167c2c586951d4648c432a87090b81015641f822a808b01548fb80451c96229c2698c4b101a40741178e9906a240bc1604055808a32e416c8164808b01141f6804500aa0474588802d04ee050402d9245114e24ac14c411d8d26053a001ce83020e000c08e869305de053e01689d4823b04748fb84d3029e016c1179244829f0bbc029802d8b2e00b2093c597055d047602282ef00ab3ee4354405384ee2c42001c10700063a0a017c62f161d000e00182ef0d5227541388b1080070bbc17690a123ce00bc6a68e6b1c62000c72e402fa3ce165c2db8f3d1b1a3b3c731802f05fe015434981dd1eea014c81b405582ea015408e893d1efd041e7418107029e0bbc093414f820e3a0c0a7838b024e229c1758597127a05a20a7ce830716479c28741279c96096c8f38f6c820f049c1258e8314322b4c28785970b56041a093ce83049637e40938ea723ce433c2878d4d08a6418c75582fd062205bc7df8e5c824f16dc2218ad312e2096a083c5dd008e0aba082c39105290406118879681fb452c7bb88a881b3097458740a388e244ca04fc6f71be6130c746407982fa0d8a03bcd09009100fe08082970442007403b8079020203f40828299070e00fc48d80a318c6041c4b882f6807f0404093809f23f6053c06c80a5020200741258079024e1f9c04f823b23f6053c17391490a5238bc14c8377070e09e4240803f071a18bc23f853d03b61a5452784391d41076e5dd8c671b8a315201fc5891d7a3f3c6d58eaf0d2a00d40ed890102e2213c01f873b12e23a0471b42e787ea36720a7c127020202941248fb10652007403c87e7013e47ec0248ded25962adc8a4856d0a5238bc14c8377070e3dec1f780770a7a215c7238bbf18021d9c5df8c0117f643241738b60824f029400e8e2f024e012472a92251ca1049e00e80a5020238bc08280fd00f201dc1f792cb013e049c14183fd0f91049e110802b104a153423f85c716a60fe204fc01d02020a641c3822100ee01e407e8105013e00ac083812702520bdc26c84a312e20fb45fb8c63029d0ff67bd8050813f0a0c04f80a302023dec96583ef215a1c0c2928051036e393a1fcc02b025220947c443f59ca610e472443ef82022d720ecc1d91c550fae560895905922ab21ebc28d053107ce0f98a62879f10dc52843359a360cd42228d36878f19d452d43b58186230c47c83b50f790d6666d8358878712bc28643ab8c163f1c8664241840e090211fc39b047d0aa624091ff012d08fe32c85710ade4944374823f04d20a6414a8c4b0756340a11fc23f0dda0a6414a856f0cb2340c1548c4b0dd249442b885490756180c63582f9002a11944b589970eea150c44643ab9a1645e41d5423f847e1bb492886590ade377c14c82951896015c68182f9205225aa11fc6e90cb215c42b78c6b1a160a6414a8c4b1a0608fc1d5c3ab002a24ba1e0ca4b147e0de44ff43ab873625f21d4cbef03ad0356242904a807b035410a84fb11ba00f44da4363815e0712120c0c31189083689e8e4483e729141368a3a8247048c18941efa002393a0eec59706c504ae0f981e9080e04ac17c413584f204d20ebc473200506fe0df8f651b69017e686805e822307cc88d405f8482017c08841cf8e5e1d0a02ac2ff00aa200a0dfc1cf0ae5015e02b81bf014a022c914920080af02948f381dd03de02948ef829712b6457c14c8c8f229e06fc41085f5058e015c396916903ad07be052895b23ce07748af829723be17bc41041dd852e120c0ee83a90091077624183ab1c95073e0f781dc827f08340f980cf01a204fc0e741c7838e44421dac79314ea0a8a1d9c5010e623fd460b43ab9ece0c4a1d4cf67052d0d4e03a8a9706a50d9614c836510b10e96177816582ca0a621d1c62d184d0e0e7a186a916210d56613833b17910d1e35a8f06864714e466d431d84060b6e057815c85a72a24147853916250a3e544853516122a242978b0d064607661a38b0a838f494c863419b8d0a0d148de4193849607620b0c38705b6066c1aa81610082064c4f2892e838b14e492b837f226d06f6729825d1aa905960d9804102c906ce6a281b30696071c67d91b7036631940de831d07f209ca0dec1c7037a15748db80b7074a06cc0e2829505a6457c0458273058e0a3c1758f9c85a7071c67d81bd0aba1c1c38291b7016e0e94632846d038a229c1d1838305be0b4a1d1c5490652051c2178ab107450e960d98c6502020b620d9c1b3038e46da0d9c1c7042e02dc0de81b3038a229c0e3804106a20bac84086eb15ce1c148544383838a)))) (q (q (q (ReplayFast.packedGroup 6 0x313c3e4405b805e015400c8005164600fc13b89a900e500be00c803f00c209dc03080550032011410a8b2308fe00fc23684811352016c0a58885210e00bc52f8d2314c617f47a0402f80a201b45e58c27181600bc615406d80a213fc6028b47178a306c30788d680b726a4028821509022c3c57c8b07141a38ac10483ad210e2c4a02acb23008a014400c8e41000a11fc01f925501a248ac3968b23008a014400c87d90f92018435282770a09006601f82d900aa006402d806101d9016e02a801901da2c8c022805100aa0064341821516c6001423f803f08da12042db81cb122e12c40b18069066617e47ae8b7f148a295c52f8a1f14ba1c8c06684110755006623f821500aa1cb45b1805b09020114036852906522c8c23680510032295455a8069160a2d045fa8bbf17fa2fe460085bb074e18340668209177216e43d287c50f7a1fc43c982ad08ae0a8c1a388e10d6219e41f34019890211fc02280550e5a08545b1805b01020d240028b2300a2021405580191a1102160028c810f910206266884506b501b68438ebf1159016e10a805516c614a43968045164611fc236848100b6225c8dc80ab01021a8c6cc810d010a01b404e85fd179a298c104808d158902760228b23007e11b4240884b0459023651085fd181a2d3c2728c24810b011404080550e5a1a8c086815e803317e40508423041e02740fe80190042059a040c05500b602ac0228005164611fc23684810b6e338c030842100a21f24034406d98122b046108b4b19ea30a202dc21506522c8c23f848100b606540fa8bf7182629646018bc304122ee41d687c5182e1fc475f888b182101a6028848114aa01a4582405b80b60202034cb41177e2ff430688b480b747dc28f405580aa001414c405585de01b2022c005042a00fc4d7402f84120eb2002c215000a047401787071df20232017c0051faa15b402d8045164643ec05c80b5017603ec61890e721660c5c1488727025606647b580ab06a1001602a8045000a02e405a848116462344024805b01f6085423f803f00d21c9c48a90570e5a021406c8f950c0e047461890e701621bac0fc871712560a1c8218129015600bc0ca411d8f16001206cc08516460dcc002408580d21c9c022800500aa02e4591848111a2016c05a8e9b20ad01a602a8045000a02d405d84811646234402d80fb042a11fc0f8806905de101c17581910b320a54303808506a2047438880d8823b011402d8b23000a120446880bb016a015410a80fb00d2101c0c8859908fe0bbc14a8607010a0d4405c8f6b00a102160558f6f1d360e5c0cc406980aa03ec10a8069011a021439680ed0ef620941e240d993460c9a046c7070e220154351808580b60114036c03f09c501a624080051646011404f8194805f1b6c25a802f071901560228005017202d405d84811646234402d80fb042a11fc01f81cb0702338c48b85e100c21574258869f00aa051403487270a3619ec036829505de1b8428540698396001402d8b230515001602d8329008a11fc24080690396338c46080611eca02d405c80850e4e24540028ffd1c52414c72989551c89021601f8481008a01a42f088c108fe085402d81cb070212c434f80b5017201540a2806101761a4c2ae891719c6146c036829505de1b843a0820c80db12041b689090d9630c411f892280ab2304671879908ce373c5a9816310ee2cfc1b3805480d3120401f806917fa021405d80a7164601b444b8d2f218614f40f7406d890201a452f80bb158206440468c1280d3016c04280bb0d92089410f8329008a2c8c23f806914aa291452b89fb105215e41d687bd14c61e4c44b8c1d035a287a034c0850d92089402d8b2308fe01a455c8aad05a21ef43c98c1d00da2a52034c0850d9200fc02d804501f6085459180d9112e04747ea856d062e1c9c092806901560d1474d88b321ce04c2092c2ef23f6390c0f7837d032e06da08ec05b01b2225c042803f164611fc08e82ef0e66390c14a8a0b0c0e255a08ec0d9112e00fc591811d177e2f342fe8d6d02de383a08ec08505a21f043c3805b0d920894194826102de17da06cc0850d92089402d8329164611fc0c8808d03ea300c5e180cd0549021602d8329008a2c8c23f846d09022c3c5068085067e152444b8a8903222c24046c1371bd9021657c8a0d160e082445b405b811a18f404680451646021406c805b1dbe3c441c688e480b70364046808508fe018408e805b008a02340e5872d164636c4833405b964611fc01f846d0902038c7708ed71da6164c218805b14aa2fd45df832b17f903660468085008a03ec5918481009202ec06c81cb00c2049402890e7167e42cc7058291047e0df47904125808a02340e580b9016a2c8c240805120ce06e459f411d944e119a06cc049071a3d044f49066810b1cb40228b2308fe1204549809914ee10940428e1119c601448338ede811b011459184810bc2023406c89a91dbd036659180d9010a0142046c0b9016a036404280451646023402889a91dc10236022848121fe0214591847f00a210942b787e70b06108c4d48ed3088e3b74046853d0a223e2206cc481008a178410a846d01b243ec1498753210e2c3c7f0838281b3011459189a9007e2c8c022811d0902178406c8f371ae63cd4017c25d005d036623f803f1646011408e80490902) (ReplayFast.packedGroup 6 0x2dbc00482470cee2584028801700460fcc5cd8045155a15240c18399179a012405e81b3016e08442598bc70a5a0f645e080df22be1e7411b849a808b003c591801900a20fcc5cd8009048e26ac00b8045179a0e6c5748084808b081c01dc2db009100265918961069e0024591896100a24ab43548b630cfe17540ff4009964625840078017056e2f3411380171646003c4b082b7179a1c6c004885f06fa14a41f589ab0032081c3348b9a80132c8c4b08051001208dc0118399007600fe6a282fa8077498c141908124510026591896115322c8c4b0834f0011007e591805112c208d406583430011005e0078bc9020a003c5e4801725ce30a200bc9c7001e2f2492e8b0f05760e145d6827925aa2b044938048801f008c1d8801f12c2003c10582c900ba00fc00b8045185201fc01d87b30f7a219c04e8285011a006201dc07f001e0b241d88961003e0254039803b225e3764443403b9f760aac01d409d87620282039c023003e0ec44b0800f059201cc03f809500ba00fc00b804518520274050d12f2491027635a8279052244241ae8ac1059e0b7c17840958762003c02e803f0592011461486b5002e007c04a836104f2425c60480c5003e0ec44b0807f001e017401f82c9002e011461486b5012a082c38e83bb0f8a0e8400c81e706c2054c13c912f1701025603f800f0592011461483b100ba00fc00b817d030a2b0461083990a8212cc0248f25028e14cc797407f8762003c02e803f0592011461486b50e3a005c1058961003e0e841948343069e0eec00c8b81048e1f143de81530cee233c3d98417044a49cc27f86091836030401c81e7030a3082039c00f05920114614871d0762017401f80170416060c1f5807306520a5c04a83ba80e7003c16483a1003e0ec44b0820b00ba00fc00b804518521ad40c183eb00e6027403f92491b3d027611a8e57225e0c7c6048279029a0c6a046d24906aa032c57a89e680ff08cc0074045801e0ec42a483eb04660e6c00782c9008a22ec61040458762003c02e803f0d6e15241f5817d07360b2400b829504f20d843db877315d234f42958f2e802f0dec1bc8c290a922b02007c01f001e0fcc4ce400f8762003c1f5808d138e005c053807f008a272a03fc0170762003c1f5817d06f2006404689c712c20e6c01b832906860d3c9a6898d00fe054c8d2830c806f0e6c17d80372411005e00b8b5d1395005e1d8800f07d60de40468017009214e433e409584f24d3a00bc6b50762003c1f58019138e1c8c4b083a10c520a5c13c91090f661ed43de83fb002e19cc9568246801f0ec44b0801f0046003c4ce80950091003e58a80bd001d02564e38549139617f41cc808d0d6a0dec04a832909d606ec36c40958a92272c1bd86b5138e17f41d88019011a258400f9229006e04f40a383311e5e1c4429987ef057e13aa046c3b10412006203fc3b1048e00dc0998961003e008c007807f007e082c1648887011a0fac1bc817d268a1f143b98233034d01fe1d88247131a23ec03f8959011b051c046407f8046007c1d88961006e003c4ce82470cee4c7c1028379268a1ef403f83310282023600c80858a023cba03fc609082e2f6c4e5400f85020e1c0c7800f01ad01ce167837902fa46c43db87730432012202ec3870152007a01fcb9b05922eb201dc05704e100ae92e80510c2e01d409c4019948a297c164893e8013015c13740078242015a001c005000601ac08580051c96012405a800300d61204003829100322b4c9188b0f0012257c591836f00a10066002800300d6001c1488e4b009202d4850895f06de01440028fff04260b1c6274007800a392c02480b5017602e44538e7b1646001c8508e8300a20a54754895f05020a141588607126222040e182cb06fa08fc0e040079646001473d8e4b0176000c0358ad3000a452c0288007022e09da004d0a111a5001e0288b0319962a1a001c05d000a002474180030032452400384cd1b4a3aa42268ea4800f001474191d30ada479c7538ea91d563a8c0038e8f216e460200cc055000700140048d4d000a3a0c7ea85750b1215b487d84a7214202d4083800301fe007407c8149121a392c08981291d4e48c47548df91d5613e47518695000e00fc65f8e8f0a0e167c16191810bd60064718400987ba01cc02e807f007603fc00e80f906d602ec05a8085011a087c133802b02520022046c3dd143201fc04280b50292001472580a501c62ce406d8ea71c62146471e8ea902020b32042c00512bd01fe00283dd00fd0176002805c8103132c1ba4073800a3532036c00515f501a600289f100d22fe457d8cb480d300144f890dd177e01a406881f715f6492c0028afb045e44fc2058c01090a227c8c1853d03f501a60028b1680b70014650899f16810156002810a806700cc1f2404582ba012201fc90108f6123a017c1bd1d71006623184f11fae13cc34581f10bcd001600c8045000a2c8c23f803f08da1204028802f14aa2d045fa8bbf17fa03341048055160a01a447282d10b7a16dc2dd90ff0f821f143de8c43012a1da43f8879317f2433460e8ca120ca05541128257012244ec387825502ee0674059405588da2c8c0028019008a01440178b4108fe2fd43078bbf09022ff401f829904ee4b2c1bb85b70fc62ada017c05500b600fc0028b23008a014401782c724aa)) (q (ReplayFast.packedGroup 6 0x6c88887bd0f660b94236807523822cbc71a83b10056120409c88930c1200dc0538299052e0e1c13c9109009e2e9201bc37f0e3a00dc4de90eb168100de004816d22221ef43c987c5040a0dfc38e8539038a0c8c44c81df12f227144ce81350545006e86d8da300362ab424089ab177e02bc5e6853900ea00241728b2f238211b401b8377070e2e6c0be8b9f1126005c3b8403780ea2cbc86d8da300362ab424089ab177e02bc04d8bcd0b620a643c0827704e647fc5cd834307e61cc4848401b80ea2e7c2408da3177e0bcc0098731006e2ccc4d5809b0272060c48e80a700362f1a04dc207148902562408305138100fe52f8095008a00fc6098a2709fa306a04ac03f0f4d01160228095069a2f2204ac095008a0e641bb8329007e304c0048ac1040a0edc3e08769069e0d145878a5f170204dc0a988a100da271a022c0950736309c1948009012a0ddc04d8bc920fa1efc429803f182630a41cc8387158201145d6409b8722025601f8a5f24e602546148549158222ec610817f007e304c2958a5f026e0a7c1a783451ebe2f245878b810d7e1bc41bc8bac812b297c01f8095179229bc9394095807e297c9398a5f17fa0254194803f182614cc1a78345161e2e040a9872d0412002438e83bf0f8a1eec3e08769007e304c62c80e508da001461089c7114222c425781df209500fe0548c290a8a02a4614872917fa156404e8b231792026c61080a5158214bc6138009015230a401f84b70f8a1d743b9817f08da00144e391c5015e0de4843910f175a07a46658b4a81532c8c5e480a51582026c61080090a62028c5fe40a58a8e02a44e38005010a029409980bb1f3d02a604e8c2716462f2452f8209001200fc09d87c50f761d743e087690a9230a42a3809b184213fc60d8ff523061c1423680a9079603c40ef81e3014e05dc0998bfd1fb214b406a84f48153297c0b780a596462f242a48c290a8e08440a3802507322eb41bd8df0813b026c610800923722b0404e85290a8a2ff461480a316462f22051c20502da071c1bf84390ad502768dc821714be2f2404e80951851027639690ad138e085c5e4880d08da46e4560809b184200245fe852f015e02741948ae906ee40143e287aa813b1aa48df8da100c219fc204409b8a7a027461486bd0dca297c01c809b1835027601c8c1b013a46e404d8a5e813b297c9238bc9012b0024560809504121c7436683b11e5a0ef43e28003138e0c8c5fe409584121c7400486cd07623cb41de87c50ee62b0404a80a1013a304a050c537035d0276004809507621b34697846d007214f460d880d013713fc6134095814e11b45608bfd015e271c042810a80ab021402a408d83e627ea042c08d003a026c042829704ce2c8c04a80688137474c2b79149010a4c8400e8297000a43cc9628215045e40e404d91fb099a411c78f409585320e1c631408d810a0a5c0028009011a10b486e8606811b02340528248811b00240428e41000a3bdc052897300123954722801d049602140018009014a44041f18e510f9a1a5c39d8db70ac5021607f80030012029400284810c6a394472a8e530d2a0e8a03bc481039a01dc324407f806e01d4597830080ef01dc0308481048501de1e4807712f601d48e083d3005501de090847d08da0f2439886252382191c1e984610c22002476a8ed31dc23b7c03b824b067220dc41987d310761d8c6d98f6505aa3b5a03bc009090201ac29186c916222c1c57c888f12d101ce4478bfe80bb120401180f71675012e02581150e6d015e2668f9280a302bc05140458d6a3a7a01fc02b261500ee4d48329203e08d4015826f00ae032a01bc075213100ae015812d09021d2c00f901f135200dc5a6807506522e7c80a860f24d6089413b806b0d5900de03a80ca805726a403a8b9f203e0ca4820401f80560cec23689a9003e0b9452f401f803e00ac01b833b127e11d492540378676298c45289a9203e0ca401d8037147500ee19d848114be407c4d488ed169a1834390832900120dec965882913f60ef413687bd059e105c7ef83c68057007c0048a611856082401589c90902309c92585fd00762ebc1bd86b5220a14e49658ac28077407c4d48919065200de0b08950805729844d4924b08da11d42388355181601d45bb401f935211b400f913f0e95007e00f924b08ea4c2a010c0e30245007e23682e480372f0400482f3224a429c05140198406082c5564017818603145a140139c9600263c58009000a004c125801d2051004e00982990012004c5918051000a012400b80190006001482e8b230902457c05688e9022e318200bc009164601440018481002e457c0ad88e8802f005c00480131646014414188a701a6001410a9029142a424c143823905e100664b8902880272c8c009801780122c8c0288005268e42ca009c00900a2034c0028291162d00265918017001200ac028804706a2185c39881391b1e3fb40308beb058e34e469d83a521620064009802100ee0b744f680be80330c2455480ea802f0144004873100364262007c01b0ea5002602280090a9200dc5ae40099646003c02883f3173600644d58207002e2f34004839900750026591800f179a01441f98b9b13560064103801f0012407c0228017007e00ee01d83ea807f0a6402484750bfa3cec241803f22bd01160078b23003e) (ReplayFast.packedGroup 6 0xb6480c80a11829016e04289d700ea00d452a82090012013c1948bf50c161b740028afb1206295410a8085000a12045ff90ff0a0243cc5fb810f0a7a125a01ac0750e460154004804f0652000c039807700b601fc52a8bf517721f143de87bf0f26214c01a80bb17f6240c10a8b23010a00140848159019e108c041917100d214a409f8d128107001404281590c260ddc0a1407f80060154039807700ea0024240846f180e14b405192cb137501de606846f1801016e02a807300ea00240278329010a00142fe8a5517ea2ee43e287bd0f26355c01ac7bb0ee62fec3598a55041224141d08009009e2c8c1948003010a038c0db8ab71416211c0b6817f16c206ac22a80a7006a046c0f3805b02a2022203acb23000602145df846f13ae2f0202ac005227d01460048e40809f0154028804f043e0854042800521561c1487980b514a603f2028c04f042a02140028357134208541298002809f013c10a800300a2094a039c08513ad0146042826e809f02141264037810a4802015c08522d100a639583d3209a42640bd4025a5ce2cb41ea85451f26152424091ff00ea0074290846d0002003c1a88096801f0d0400d80030026003c041847d00122be44d58a45177e2f0404d806f018a03d43ac87550f0e1e4c0128029005601846b68d61089610c469082f51ac62ccc8088f65083e2ce2015c003001e004c00d847d17822be44d58a4500de0314004809b01ea1d643c387550f26009436480298652006c57c8009044a30741328b330b6e2cd2012c003001e26ac009847d17820314004809b00362be4522806f01ea1d5c3b6875510221fac5df80250a922f340148bc70a5a449487a8b33058a2e6a014c399042206342a0802903a2051c8b540298732074c0e88d150dde0c92012c9ab177e2ab40128bcd119208645e38cc9173500965568731004a2f0c0f2857b178e43dc87a8b9a804b02bc09b8535035e0c0c1bb88bb178d005e0048d5c801f0ec40018025075e003c194801b0012004c23e8037009e00ac00b875b0f8604ec01440178012000c00b849d20062ae200bc009002e3a12027c00f068a00dc009847d004a003c194801b0012000c0278ac3093a1cd2027c01b001e0ca4009847d006e014437c80250012013c297828f14ba301c13a8c2280a300240018d3100e62fd2027c00f076200dc0018025075e0ca4004857b06b20ddc1bc8ae9175e28ec2808ba8806f004c23e87310762000c01283af001e0ca40048959137a26fc01b8345139204ec3e287bb0fe2013c37c89c5224a43d44bc84931339013e2978535138a07944e04037937a25643988009139614e40518345138a24fc4e4850113820da403f4025801e0ca4004801308fa15240128037009e1c84028874911f10146012820b001e0ca4004801308fa152401b804f02761f143ae87c10ed2006c108873103c6031452b8b07114201bc27f813301e230140538305061e075201bc345001d00ae00480031a622fd46f78c00804b1524009847d001e0094014c345009d0096001854913961c740078329001224fc10483bf0f7a1e4c009847d137e26f4108873100361a4c01282c700c213fc0df89c30a8e0c3a012c01b12d2002484c86c9005225e2007c3b10036000c01586930e4226a400780770a92009401b80091dc619ac04a403780061c84009847d00360ec434989a9001200dc5d388f91a62029c77084390fb23b5a01bc01b001211f40628a57006e2c1a00bc00900a2295c0378b06801f004c23e802b00360ec434989a90012000c1d7813b0f8a1d740418d5d1a6212748208b0b013a003c0578016805700ac00180a515de2722027c3b1003626a402740a5803600240018083014a2c4401b8a60814b00ac5774037866e4252015c01b07621a144d4868f0e0a0024009800308fa00dc0278721004a22147fa83af1e1e04ec1bf87c50eba0274015832316e5027649f807f89fe270a027c00900062c444e48c2b20ea37bc60540378d0a1a3c442854520f5009601289ca805700246028bf900a22af2012c20b00120ec400d8b1312420efc3e2875d14c600ac012872b180200dc56280af04823fb45a740378e56434a015c01b00562c4a012cc2b004a0ecc531402b88da11f453188b1018a3032012cc010416002400d83b113520efc3e2875d09022b140288c0d004a00ac29485350abe2e7c23e8c1710c200e45f18fa2805700246008ac5015e22645d88387004a082c004801b076226a41df87bd0f261f043d48b130302417c39e82cf169e09e41538cc917090096004820b1802006c1d889a9077e1f143ae8ac500a2303430a80af036e22645d8802505122d3a012c01b162600241208a62802f002400b80f28037120486d80251396006c0538183158a02bc600401ba1b638d4615801b076200ac00484811396082c09d87c50eba0b94236807523822cbc8878893169d009603a91c1165e006c240871d006e1cc409c88930c12013c1bb82950532312c99d809d257a062c955821100fe0bac01286e3108209ca04ec2e508da38d400d83b1005612040048959076a2a52027c07523822cbc4498b9f006e006c38e8e35076200ac240800907721ef43c9804f03060a5c4ac8a95157209e46f1404f80ea4704597889305ca00dc00d871d08da1204053804f073225648758a94809f002472140378012))) (q (q (ReplayFast.packedGroup 6 0x1eb40314075803a46e496a80090a92000460b8bcd1626013c01989211ca6300400b804d0bf635842a583df130100fe00b8db48003000401f407380020af2038c001067d01be00080a880cb000408f405d80022b6a010c0010041015e00088cc80a7000411e40518002382a026c0010111012600090fe80870004671404180020652017c001080500a60008ad6804b000495740238002177200dc0010045005e7298025002e36742228e4b0872006c014802f1caa365c72486531c8d00be2158e4880533944012c0611c9611148508d9c8037006c0308e4b088a11048508dba8037069400bc017001d00660008094802f010c1f687e7008200bc2b785710156151c7a98d2904223fd426c809703fa061c3838077080a0442007c0030d52284c712805280171784000c01723821cc435180170c9211b400082990016006c0078bf0802f005c01280010032018402840198002038400bc01700020a641bb829704f22efc024800b0652060c5ae8387156e08041db87bd0f66055c600401780023dea005c00b00320f2400d80168033009400c8001060d006600c85b7204a006c014801904be0ad200cc02900320094000801b0c4a0134030838d1b523c4412c80e9014101360008d0880530094005800100ae355200cc02500360f240058001003227c400bc8e5010a005a00cc0250036013406e87310ab2002c01483c90026000408191fb00322252026c00b004a00040268051801210b2012cd8f00021f6200cc0130002006c041833508e20cf4507400b80360072000c01b003a0004005802f10ca0174005801b00a2418c1888353001208941948025014e0d940328c0d009e2f345a7873121a6031400c86f3006603ba032c0090725017680e800b005e002c028801b0e6215840f481eb00ba0b1c1a88371052a3fb4681405d8e6215840f4800b00a233bc14a864b1896017499d82e311d501463248001801600bc000846d207a006c00783508017002c000872b0c9a002c0008029214211da014c72b00363fb401482d720c5002e00d806500de014400582a880df1924236806508ee006c007908d0271019600490a11c4a428400d8a13162101060d9804105de02d202bcd1d0872352a026c10308ed012e1cd925115d2152439286ed196e0a741a28299017601a4032401f8762007a023c075079d0116105809a807b0ae4063403786161062010c021007d00ae0da802a8067298c589806f009d0086010809d08de00f2017c39905de002401b802f05d24284018c0311bd900be174802f00120bbc019402f801200bc13482ef006e092c01ccded1c8a395469f8e290c8a25da019ce511d2e0832018ce511a7e38fc8478e54805f00240178329070e0e441cd8b05008a2a245898af115f2006403c402f9caa0bbc6f6801d1a7e0a44039802f006202cc722880b05d238fa018ce510d92024c0c982fd0622333c71f402f9ca600741778ded052238e40178073008e01c404380991c9200c4850803280630f4469f8e29009a37b401885e90436029c02b8e45007210c40254071803a34fc039802f052238e41778ded008e38a402680311ca617a410d80a70166391401c83cd006601f472484310122012e1fb9261156e1f2c3eb804b133601c4101808f0d3a11cc244407da3ea145c2f688f0806739141e68d3f007238a472985910bd2086c726865500661e3c3be822910b6392405684db168900ce7228d3f0fa600ca023c5b71ca617a42948329044a43540648d3504c60a6c71f82fd0f1245fc3dd87a30f3e20143c6885b04fa09ec724903b010e1e6c30c85111c9900e61278d4709963952017c01d05de0a441bb802f007201f405980871ca6393c69f8e391bda392471d821b00620f4421a8ab70342067c72a85910da2231c302850910723f0c3eb804b04fe09f44cd84512276183c3ca87b7016204641af4039898e393c7298e45088e137c5fb402f803a0124017803900fa011c850824500fe2c3c85c8b110d2a3ada03fc62f1d69011e85081ee807300bc024801d05de0a4403984df097200e40f78e3321aa34d410b8195008e22144ae90b08073137c25c8a8d0072080c194838707222cb45798afd00f22c62017c39100920b4c00e829105de01fc03e90a1005e0e3421a825d1a9501fe02482d3013e137c0ca807f214a1cc487240038006090a05dc0031bcd02e600183d6816b000c90440b3800616fa002c005039d02c600181ec8157000c14640a980062582045c003011502960028d5a80b3000c02c40a3800616c2050c00307b502760018312812f000c254409580062b72044c003095502160018d308107000c4a6407f800625fa03ec00317d101de002818880eb000c58f4073800647fa036c005233501a6001922680b7000c03e4055800626aa027c003139501160018968807b000c4df4039800625b201ac0031391008e0018482800b008c001c003090201140274003806a000c00285fd14aa01b45ff850117ee00e4520400380aa000c04289d700ed00160028afb00b600d4002822f215611e429e870700e6437401e903f21f601a428886db14b101ce01a8005045e14f423c800308de01d402783290902302c4dd86df180501a603a8005006a11e4414822f0a7a14a400180850902029c034837f04a101a6004804f065221ec3e28773010a120488286fb0dba) (ReplayFast.packedGroup 5 0x3ecc7fe8820803b394c266909e800b480c002834d072a002a002c0130b2e479c02e826f0009004e02b802d0026289c1f4401380c2015c016920305ee479c2cb805100260c548de401380ae00b46ec85ab00260c6401040058086001200bc01715f20e2402a4017806e0024000802b177e00cc01e85b700aa0064022871b0bfa0ea45e0801723722ab40578e850bc60c7429c801c802f000401e8bbf005600642fe80550e3600dc004804507522f042db8033178614cc00b8aad015e3a142f1831d003b1d5c5998b9b0fd20a04227840f01da0b8200bcbbf0056000401e8019178614cc2fe80550e3600dc004804507522f042db8033002e0f743968211003a009c4248c0f0c762ccc30480df01da0e3c03d402780aa011401580190eba1eec078802701e900f60008bbf006600dc00b80090056015400c80450bfa00f431c8aad109246e43ae87bb178603c407a8533004f10cc0ef80c3218a2ccc0138bc6807b00cc2fe826a806f002c00e805300de35aa00bc0370012005c5df4037803a00246b0403388ea0152015cb2d006600ac05d8b5c80671524019839b017100ce591803700561ca42a4839b05f21b9c019804116ba49bc034908a806715240158b2d0a7e00dc1cd89850dd21ca45fb8b5d014621cc190839d006634fa01bcb2d0a7e00ac4c3812f07360be2019c16f078100ae2a28b2c804f1504108855b031a1504108839903a6345425980bd1a8a247459b401b8c6636da00cca630032006c6bd89211a9e2c4c34292ac8037121c00cc01b00320d3c00d824b009e00040138bcd11ea1f043d48207185613fc0158b8502a62bb48cb822500662d3c0d1915f11fa3032019c04f000223d43de8723074218340619017065e104c13c81e10d5e05e498a8bb08057006c1a18018803700040048b130066006c00c83450012013c0008027179a23d43e2875d040e00cc0eb8c0d16261ef43c987c10f521da45c28153114200f45a7862101be00ac02f82b2805704cc396804f000223d43e287bb08da152c60080a7015e2b141088ff501ca46dc8c28c17184a14a41e18bb0804f4b8400c834b00662c4c0008009003730ac00581a880330f2400d8001179a1c8c0278009158a009c00c8c0d006e05ac45c4027958a013c0008bcd11ea1f143ae87730e46081c0048c01015e0134742910f11f205bc5a781df034e45441be401b8a9200ac61580630012152400d8c010a0213fc60b8c1f0a8e3fd401f8705016e02f40368027080a029200dc5490012006400d8e4a80c71524531402ba37200242a48c1700c6300400b88ff20c246e4015808b0531018e0358075069e0e6414a826f0306)) (q (ReplayFast.packedGroup 4 0x9dc7208e511bda092c0018e4507c2020472a40178012012c00b8019003a0bbc1c9401d803a002472092e10336419a00bc04b0012006400b891307260ba401980050061005e00e92e1002e00240118e4105f60cdc012401d801238bc0028e451caa12fc00f92e11786002400e8015069e390452c8175065a34fc5be805b0d0a3d1a00fc01d002a012c00c80091c5e0014722834f0b6e000434984a70282376472a802d0c1a007c4a380071a7d007e72a871b195e1ac432a86511c9a0f9c2678843213e18da00ec009069e39046f6817100964b8400e400d800200d45e5801f0019009e17b8d2d013e019401484db004e47a2019ce451caa37b471f880b1a7d008601d8020805b0cc4010402ba2be0082014c29b0051009e11a8020802334b417b82cf0021004e00480011ca600ac009402587220e6c00e4023801200ac0388e52804300ac00c80010012394c2fe8b40802329445018a8304da290a002c0110b2e0014350802121420d3c0118299070e05cc01280611019009629e90588043012c008401d85ee0b3c17d80090039001690182f7059e0bec8f38009002200140259229070e366c046401da4520e1c04640138bfa0062008c59723ce01748508b5d1e3a0774009800900320044253801d139d00462cb8025058e049c1f888850022) (q (ReplayFast.packedGroup 3 0x2472a8e290002005c17682ef1c7e09bc72082ff00b21a6418f8b828007002400180011caa001472784bb0b6a0fa40338015002e0bb4177838707223f7c0738e41043a408c0a0841a800b39540008003039214a41f48133002e0bb4177838707223f7c0738e4104f21a6402382a1146e322422c40038002005c17682ef07223904277901e8003000400382690006001412580090071001e17d8001000609bc00b8073047e0e541cc83870002001400b826f004e390472a86990021000e0038001801239440018e53000218ac00d834b065237b400b8e550d2a00d45308bcb02de22e469f8ba71816099c061802a8007) (ReplayFast.packedGroup 2 0x9002e00040058e510002005c00980488003000c2a48001002a2d741cd80b48007002400183930031000e0048003000a395400083770496005c17682ef072238fc72086570d32001c017800d0041001e72a8e410d32391c0078e511c8a167425f85c4800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28574 : (runProg 6 (evenMask 217) (s28574,get4 s28574 0) p28574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4918 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1791,Z1791⟩,⟨(R Z2776 u22 22),(R (R (R Z7051 u18 18) u82 82) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3992,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),(R Z5055 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u112 Z2076 112),Z6018,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3049 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z392,(R (R (R Z4553 u36 36) u100 100) u102 102),Z392,Z392⟩,⟨Z1345,Z5266,Z1345,Z1345⟩,⟨(R u44 Z2258 44),Z6587,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),(R Z7539 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4807,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5614 u36 36) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2535 113),Z6842,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z7828 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4957 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z5780 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z7150 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4076 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1135,Z5124,Z1135,Z1135⟩,⟨Z2133,Z6154,Z2133,Z2133⟩,⟨Z3115,(R (R (R Z7271 u18 18) u82 82) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z437 65),(R Z4596 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R Z2343 u111 111),(R Z6717 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3271 63),Z7633,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z684,Z4842,Z684,Z684⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5661,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,(R Z4999 u76 76),Z964,Z964⟩,⟨Z1938,(R Z5816 u102 102),Z1938,Z1938⟩,⟨Z2891,(R (R (R Z7203 u18 18) u82 82) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z300,(R (R Z4152 u36 36) u100 100),Z300,Z300⟩,⟨Z1192,(R (R Z5154 u36 36) u100 100),Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R (R Z6199 u18 18) u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3162 127),(R Z7311 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4742 u76 76) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2378 112),(R (R Z6751 u18 18) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,(R Z7685 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z710,(R (R Z4861 u36 36) u100 100),Z710,Z710⟩,⟨(R Z1653 u88 88),(R (R Z5709 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2669,Z6972,Z2669,Z2669⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z991 u18 18),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2009,Z5860,Z2009,Z2009⟩,⟨(R u113 Z2955 113),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z4368,Z349,Z349⟩,⟨(R u90 Z1267 90),Z5215,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2189,Z6327,Z2189,Z2189⟩,⟨Z3213,(R (R Z7510 u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),Z4766,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5506,Z1471,Z1471⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6796 u88 88),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3412,(R Z7747 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z734 15),Z4888,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1733 u36 36),Z5735,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2698 u100 100),(R Z7015 u122 122),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4925 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),(R (R Z5765 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R Z7087 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z4008,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),(R (R Z5063 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,(R (R Z6034 u18 18) u82 82),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z401,(R (R Z4560 u36 36) u100 100),Z401,Z401⟩,⟨Z1362,(R (R Z5270 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2303,Z6615,Z2303,Z2303⟩,⟨(R u127 Z3252 127),(R (R Z7550 u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4826,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R Z5619 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2541,(R Z6861 u118 118),Z2541,Z2541⟩,⟨Z3514,(R Z7839 u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R Z4979 u76 76),Z924,Z924⟩,⟨Z1925,(R (R Z5787 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2863,(R (R (R Z7174 u18 18) u82 82) u88 88),Z2863,Z2863⟩⟩,⟨⟨Z249,(R (R Z4085 u76 76) u102 102),Z249,Z249⟩,⟨Z1167,Z5131,Z1167,Z1167⟩,⟨(R u44 Z2137 44),(R (R Z6170 u18 18) u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R (R Z7276 u18 18) u82 82) u118 118),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5447,Z1394,Z1394⟩,⟨Z2348,Z6728,Z2348,Z2348⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7644,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z693,Z4848,Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5665 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z969,(R Z5004 u76 76),Z969,Z969⟩,⟨Z1942,Z5823,Z1942,Z1942⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7207 u18 18) u82 82) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z4184,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1202,(R Z5159 u102 102),Z1202,Z1202⟩,⟨Z2155,(R (R Z6207 u18 18) u82 82),Z2155,Z2155⟩,⟨(R u127 Z3166 127),Z7377,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4746 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1429,(R (R Z5468 u36 36) u100 100),Z1429,Z1429⟩,⟨(R u112 Z2390 112),(R (R Z6755 u18 18) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,(R Z7695 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z716,(R (R Z4866 u36 36) u100 100),Z716,Z716⟩,⟨(R Z1657 u88 88),(R (R Z5714 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2673 u36 36),(R Z6980 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1005,(R (R Z5023 u76 76) u102 102),Z1005,Z1005⟩,⟨(R Z2028 u111 111),Z5872,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2966,(R (R Z7230 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨Z365,Z4464,Z365,Z365⟩,⟨(R u90 Z1315 90),Z5240,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2229,(R Z6379 u88 88),Z2229,Z2229⟩,⟨(R Z3226 u122 122),(R Z7514 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4774 u36 36) u100 100),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1490,(R Z5589 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6802 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R Z7757 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),Z4893,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1758,Z5741,Z1758,Z1758⟩,⟨(R u49 Z2707 49),(R (R Z7036 u118 118) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4930 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1873,(R (R Z5769 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R (R Z7094 u88 88) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4022,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1110 86),Z5072,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2110,(R Z6095 u118 118),Z2110,Z2110⟩,⟨Z3068,(R (R Z7261 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4572 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,(R (R Z5275 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2326,Z6663,Z2326,Z2326⟩,⟨(R u127 Z3257 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4831,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5624 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2546 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z4984 u76 76),Z940,Z940⟩,⟨Z1930,(R Z5800 u102 102),Z1930,Z1930⟩,⟨Z2875,(R (R Z7181 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨(R Z270 u22 22),(R Z4098 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1179 u88 88),Z5141,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2142,Z2142⟩,⟨(R u63 Z3125 63),(R (R (R Z7282 u18 18) u82 82) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨Z1402,Z5453,Z1402,Z1402⟩,⟨Z2358,Z6738,Z2358,Z2358⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7651 u122 122),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z697,Z4852,Z697,Z697⟩,⟨Z1606,(R (R Z5671 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6929,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3845,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z977,(R Z5010 u76 76),Z977,Z977⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4244,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1248,Z5167,Z1248,Z1248⟩,⟨Z2171,(R (R Z6219 u18 18) u82 82),Z2171,Z2171⟩,⟨Z3194,(R Z7498 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z517 15),Z4753,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1445 u76 76),(R Z5475 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6760 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R Z7716 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z720,(R Z4871 u102 102),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6997,Z2684,Z2684⟩,Z3637⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3881,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5028 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2034,(R (R Z5963 u18 18) u82 82),Z2034,Z2034⟩,⟨(R Z2990 u26 26),(R (R Z7235 u18 18) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z376,(R (R Z4514 u36 36) u100 100),Z376,Z376⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5248 u36 36) u100 100),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6471,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4782,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1496,(R Z5599 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z6819,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,(R (R Z7768 u118 118) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z747 79),Z4903,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),Z5751,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4953 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R Z5774 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z7133,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5100,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2121,Z6135,Z2121,Z2121⟩,⟨(R u44 Z3087 44),(R (R Z7265 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4582 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z5297,Z1376,Z1376⟩,⟨Z2330,(R (R Z6710 u118 118) u122 122),Z2330,Z2330⟩,⟨(R u63 Z3265 63),Z7570,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4837,Z669,Z669⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5651,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),Z6893,(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z950,(R Z4991 u76 76),Z950,Z950⟩,⟨Z1934,(R Z5805 u102 102),Z1934,Z1934⟩,⟨Z2882,(R (R (R Z7188 u18 18) u82 82) u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u86 Z285 86),(R Z4116 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1188,(R (R Z5149 u36 36) u100 100),Z1188,Z1188⟩,⟨(R u44 Z2147 44),(R (R Z6190 u18 18) u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4738 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1412,Z5458,Z1412,Z1412⟩,⟨Z2368,(R Z6747 u122 122),Z2368,Z2368⟩,⟨Z3318,Z7670,Z3318,Z3318⟩⟩,⟨⟨Z706,Z4857,Z706,Z706⟩,⟨Z1628,Z5692,Z1628,Z1628⟩,⟨Z2654,(R Z6952 u88 88),Z2654,Z2654⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z987,(R (R (R Z5014 u36 36) u76 76) u100 100),Z987,Z987⟩,⟨Z2002,Z5841,Z2002,Z2002⟩,⟨(R u49 Z2927 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z5191,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R (R Z6227 u18 18) u82 82) u118 118),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3199,(R Z7505 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4758 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,Z5487,Z1465,Z1465⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6767,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3394,Z7741,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),Z4881,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5727,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),Z7009,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3644⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨Z1023,(R Z5039 u76 76),Z1023,Z1023⟩,⟨(R (R Z2052 u36 36) u48 48),Z5995,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u63 Z3030 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z380,Z4546,Z380,Z380⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z5258 u36 36) u100 100),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R Z2241 u111 111),Z6559,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3237 63),(R Z7527 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R (R Z4803 u36 36) u100 100),Z618,Z618⟩,⟨Z1503,Z5607,Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R Z7806 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),(R Z4910 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,(R (R Z7046 u18 18) u82 82),Z2755,Z2755⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4919 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5761 u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2777 u22 22),(R (R (R Z7052 u18 18) u82 82) u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4000,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z5056 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6019,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3050 127),(R (R Z7250 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z394,(R (R (R Z4554 u36 36) u100 100) u102 102),Z394,Z394⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6590,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3248 127),(R Z7542 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4810,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1527 90),(R (R Z5615 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2536 113),(R Z6846 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7829 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4963 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5781 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z7159,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R Z4080 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,Z5125,Z1153,Z1153⟩,⟨Z2134,Z6155,Z2134,Z2134⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7272 u18 18) u82 82),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4600 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5442,Z1390,Z1390⟩,⟨(R Z2344 u111 111),Z6719,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3273 63),Z7635,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z4843,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5662,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z965,(R Z5000 u76 76),Z965,Z965⟩,⟨Z1939,Z5817,Z1939,Z1939⟩,⟨Z2902,(R (R (R Z7204 u18 18) u82 82) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z308 15),(R Z4156 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1199,(R (R Z5155 u36 36) u100 100),Z1199,Z1199⟩,⟨(R u44 Z2152 44),(R (R Z6202 u18 18) u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3163 127),Z7333,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4743 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1422 90),(R (R Z5465 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2380,(R (R Z6752 u18 18) u82 82),Z2380,Z2380⟩,⟨Z3326,(R (R Z7687 u118 118) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z712,(R (R Z4862 u36 36) u100 100),Z712,Z712⟩,⟨(R Z1654 u88 88),(R (R Z5710 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2670 u36 36),Z6974,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z992 u18 18),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R Z2024 u111 111),Z5861,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2956 113),(R (R (R Z7226 u18 18) u82 82) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨(R u90 Z1268 90),Z5219,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2191 44),(R Z6346 u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3219,(R (R Z7511 u88 88) u122 122),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z556 79),Z4769,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,Z5507,Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6798 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z7750,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),Z4889,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u36 36),Z5736,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2699 u100 100),Z7018,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z766 15),(R Z4926 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),(R (R Z5766 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7091 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4010 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),Z5065,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2105,(R (R Z6035 u18 18) u82 82),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4564 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1363,(R (R Z5271 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2317,(R Z6622 u118 118),Z2317,Z2317⟩,⟨(R u127 Z3253 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4827,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R Z5620 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),(R Z6862 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z7842 u118 118) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z4980 u76 76),Z936,Z936⟩,⟨Z1927,(R (R Z5788 u36 36) u100 100),Z1927,Z1927⟩,⟨Z2870,(R (R Z7176 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨Z256,(R (R Z4087 u76 76) u102 102),Z256,Z256⟩,⟨Z1168,Z5135,Z1168,Z1168⟩,⟨(R u44 Z2138 44),(R (R Z6174 u18 18) u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3122 u108 108),(R (R (R Z7277 u18 18) u82 82) u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,Z5448,Z1399,Z1399⟩,⟨Z2355,(R Z6729 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3295 127),Z7645,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,(R (R Z4849 u36 36) u100 100),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5667 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z970,(R Z5005 u76 76),Z970,Z970⟩,⟨Z1943,Z5826,Z1943,Z1943⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7208 u18 18) u82 82) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z4196,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1203 u22 22),(R Z5162 u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2156,(R (R Z6210 u18 18) u82 82),Z2156,Z2156⟩,⟨Z3175,Z7380,Z3175,Z3175⟩⟩,⟨⟨(R Z507 u76 76),(R Z4748 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1431 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2393,(R (R Z6756 u18 18) u82 82),Z2393,Z2393⟩,⟨Z3352,Z7708,Z3352,Z3352⟩⟩,⟨⟨Z717,(R (R Z4867 u36 36) u100 100),Z717,Z717⟩,⟨Z1659,(R (R Z5715 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2678,(R Z6981 u122 122),Z2678,Z2678⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1006,(R (R Z5024 u76 76) u102 102),Z1006,Z1006⟩,⟨(R Z2029 u111 111),(R (R Z5887 u18 18) u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2977,(R (R Z7231 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z366,(R (R Z4476 u36 36) u100 100),Z366,Z366⟩,⟨(R u90 Z1317 90),Z5241,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,(R Z6387 u88 88),Z2230,Z2230⟩,⟨(R Z3227 u118 118),(R Z7516 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4775 u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1491,Z5595,Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6803 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7758 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),Z4896,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5742,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4934 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1892,(R (R Z5771 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u127 Z2837 127),Z7111,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4024,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5091,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2112,(R (R Z6102 u18 18) u82 82),Z2112,Z2112⟩,⟨Z3071,(R (R Z7262 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z406,(R (R Z4578 u36 36) u100 100),Z406,Z406⟩,⟨Z1370,(R (R Z5276 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2327,(R Z6667 u118 118),Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R (R Z7565 u88 88) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4832,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1538 90),Z5635,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),(R Z6887 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4988 u76 76),Z941,Z941⟩,⟨Z1931,(R Z5801 u102 102),Z1931,Z1931⟩,⟨Z2878,(R (R Z7184 u18 18) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R Z272 u22 22),(R Z4100 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1180 u88 88),Z5145,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4733 u76 76),Z459,Z459⟩,⟨Z1403,(R (R Z5454 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2365,Z6741,Z2365,Z2365⟩,⟨(R u127 Z3299 127),Z7660,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,Z4853,Z702,Z702⟩,⟨Z1617,(R Z5674 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2635 113),(R Z6947 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,(R Z5011 u76 76),Z978,Z978⟩,⟨Z1978,Z5831,Z1978,Z1978⟩,⟨(R u49 Z2917 49),(R (R (R (R Z7213 u18 18) u82 82) u88 88) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4328,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1251,Z5177,Z1251,Z1251⟩,⟨Z2180,(R (R Z6222 u18 18) u82 82),Z2180,Z2180⟩,⟨Z3195,(R Z7502 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4755,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z5478 u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6761 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R Z7728 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z721,(R Z4874 u102 102),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5722 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2686,(R Z6999 u118 118),Z2686,Z2686⟩,Z3639⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5031 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2040,Z5967,Z2040,Z2040⟩,⟨Z3018,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z377,(R (R Z4515 u36 36) u100 100),Z377,Z377⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),Z5251,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6539,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z7521 u88 88) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4800,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1497,Z5601,Z1497,Z1497⟩,⟨(R u113 Z2528 113),Z6821,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7774 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R Z4904 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4954 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z5776 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z7135 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5116,Z1129,Z1129⟩,⟨Z2122,Z6139,Z2122,Z2122⟩,⟨(R u44 Z3091 44),(R (R Z7268 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4584 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z5432,Z1381,Z1381⟩,⟨Z2331,Z6713,Z2331,Z2331⟩,⟨(R u63 Z3266 63),Z7591,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5653 u36 36) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,(R Z6899 u118 118),Z2594,Z2594⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z951,(R (R (R Z4992 u36 36) u76 76) u100 100),Z951,Z951⟩,⟨Z1935,(R Z5806 u102 102),Z1935,Z1935⟩,⟨Z2883,(R (R Z7194 u18 18) u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u86 Z287 86),(R Z4120 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1189,(R (R Z5150 u36 36) u100 100),Z1189,Z1189⟩,⟨(R u44 Z2148 44),(R (R Z6194 u18 18) u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3152 127),(R (R (R Z7291 u18 18) u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4739 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,Z5461,Z1413,Z1413⟩,⟨(R Z2369 u48 48),(R (R Z6748 u18 18) u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3320,(R Z7671 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z707,Z4858,Z707,Z707⟩,⟨Z1629,Z5705,Z1629,Z1629⟩,⟨Z2660,(R Z6955 u88 88),Z2660,Z2660⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R (R (R Z5015 u36 36) u76 76) u100 100),Z988,Z988⟩,⟨Z2004,Z5851,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R (R Z7218 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z5211,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R (R Z6230 u18 18) u82 82) u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3200,(R Z7506 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4759 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1468,Z5491,Z1468,Z1468⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6793 u88 88),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3395,Z7742,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),Z4882,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5729,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2695,Z7010,Z2695,Z2695⟩,Z3647⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3974 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1045 u22 22),(R Z5040 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2055 u36 36) u48 48),Z5999,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z7241 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z383,Z4548,Z383,Z383⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5259 u102 102),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u44 Z2245 44),(R Z6563 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3238 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4804 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z6827 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z7813 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5756 u36 36) u100 100) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2756,(R (R Z7047 u18 18) u82 82),Z2756,Z2756⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R Z4922 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R (R Z5762 u36 36) u100 100),Z1809,Z1809⟩,⟨(R Z2778 u22 22),(R Z7083 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4004,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),Z5061,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,(R Z6023 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z397,(R (R (R Z4555 u36 36) u100 100) u102 102),Z397,Z397⟩,⟨Z1356,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1356,Z1356⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6598 u122 122),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3249 127),(R Z7543 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4811,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1528 86),(R (R Z5616 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2537 113),(R Z6847 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R Z7831 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z4964 u76 76),Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R Z5782 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z7161 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z244,(R (R (R Z4082 u36 36) u76 76) u100 100),Z244,Z244⟩,⟨Z1154,(R (R Z5128 u36 36) u100 100),Z1154,Z1154⟩,⟨Z2135,Z6159,Z2135,Z2135⟩,⟨(R Z3119 u122 122),(R (R Z7274 u18 18) u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4610 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5443,Z1392,Z1392⟩,⟨(R Z2345 u111 111),Z6721,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3291 127),Z7639,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4846,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6910 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,(R (R (R Z5002 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨Z1940,Z5818,Z1940,Z1940⟩,⟨(R Z2906 u118 118),(R (R (R Z7205 u18 18) u82 82) u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4164,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1200,(R (R Z5156 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2153,(R (R Z6203 u18 18) u82 82),Z2153,Z2153⟩,⟨(R u127 Z3164 127),Z7340,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z503,(R Z4744 u76 76),Z503,Z503⟩,⟨(R u90 Z1424 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2386 112),(R (R Z6753 u18 18) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,Z7689,Z3327,Z3327⟩⟩,⟨⟨Z714,(R (R Z4863 u36 36) u100 100),Z714,Z714⟩,⟨Z1655,(R (R Z5711 u36 36) u100 100),Z1655,Z1655⟩,⟨(R Z2671 u36 36),Z6975,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,(R (R Z5021 u76 76) u102 102),Z995,Z995⟩,⟨(R Z2025 u111 111),Z5862,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2958 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z356,Z4428,Z356,Z356⟩,⟨(R u90 Z1271 90),Z5236,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2193 44),(R Z6363 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7512 u88 88),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4772,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5508,Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R Z6799 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R Z7752 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z738 15),Z4891,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1736 u36 36),Z5737,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R Z7020 u118 118),Z2700,Z2700⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R Z5767 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7092 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4011 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1063,Z5066,Z1063,Z1063⟩,⟨Z2107,Z6071,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R (R (R Z7256 u18 18) u82 82) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4568 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,(R (R Z5272 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2318,(R Z6623 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4828 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1534 86),(R Z5622 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),(R Z6868 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R Z7849 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨Z937,(R (R (R Z4981 u36 36) u76 76) u100 100),Z937,Z937⟩,⟨Z1928,(R Z5791 u102 102),Z1928,Z1928⟩,⟨Z2871,(R (R Z7178 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨Z258,(R Z4092 u76 76),Z258,Z258⟩,⟨(R Z1176 u88 88),(R (R Z5138 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2139 44),(R (R Z6175 u18 18) u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7280 u18 18) u82 82),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,Z5451,Z1400,Z1400⟩,⟨Z2356,(R (R Z6731 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7646,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z695,(R Z4850 u102 102),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z975,(R Z5007 u76 76),Z975,Z975⟩,⟨Z1944,Z5827,Z1944,Z1944⟩,⟨(R Z2910 u88 88),(R (R (R Z7209 u18 18) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4212,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),(R Z5163 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2167,(R (R Z6211 u18 18) u82 82),Z2167,Z2167⟩,⟨Z3177,(R Z7381 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4749 u76 76),Z512,Z512⟩,⟨(R u90 Z1433 90),(R (R Z5471 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2399 u102 102),(R (R Z6757 u18 18) u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3357,(R Z7710 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z718,(R Z4868 u102 102),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5716 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2680,Z6993,Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨Z155,Z3879,Z155,Z155⟩,⟨Z1016,(R (R Z5026 u76 76) u102 102),Z1016,Z1016⟩,⟨Z2030,Z5959,Z2030,Z2030⟩,⟨Z2986,(R (R Z7232 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨Z372,Z4508,Z372,Z372⟩,⟨(R u90 Z1320 90),Z5245,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2231,(R Z6446 u122 122),Z2231,Z2231⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7518 u88 88),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z579,Z4777,Z579,Z579⟩,⟨Z1493,Z5596,Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R Z7764 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),Z4901,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5745,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4935 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1893,(R (R Z5772 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u127 Z2840 127),Z7129,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5092 u36 36) u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2113,(R (R Z6103 u18 18) u82 82),Z2113,Z2113⟩,⟨(R u44 Z3085 44),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4580 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,(R Z5282 u102 102),Z1371,Z1371⟩,⟨Z2328,(R Z6695 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3261 127),(R (R (R Z7566 u88 88) u118 118) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4835,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1539 90),Z5636,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2549 49),Z6889,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R Z4989 u76 76),Z948,Z948⟩,⟨Z1932,(R Z5802 u102 102),Z1932,Z1932⟩,⟨Z2880,(R (R Z7185 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z276 86),(R Z4104 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨Z2145,(R (R Z6182 u18 18) u82 82),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z470,(R Z4734 u76 76),Z470,Z470⟩,⟨Z1404,(R Z5455 u102 102),Z1404,Z1404⟩,⟨Z2366,Z6742,Z2366,Z2366⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7664,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z703,Z4854,Z703,Z703⟩,⟨Z1624,(R Z5675 u102 102),Z1624,Z1624⟩,⟨(R u113 Z2636 113),(R Z6949 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩⟩,⟨⟨⟨Z113,Z3848,Z113,Z113⟩,⟨Z979,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z979,Z979⟩,⟨Z1981,Z5835,Z1981,Z1981⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7214 u18 18) u82 82) u88 88) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4330 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1254,Z5178,Z1254,Z1254⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6223 u18 18) u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3196,(R Z7503 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4756,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R Z5479 u102 102),Z1452,Z1452⟩,⟨(R u112 Z2494 112),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3392,(R Z7730 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z722,(R Z4875 u102 102),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5723 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,(R Z7000 u122 122),Z2688,Z2688⟩,Z3641⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3884,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1020 u82 82),(R Z5033 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2046,(R Z5975 u88 88),Z2046,Z2046⟩,⟨(R u63 Z3024 63),(R (R (R Z7237 u18 18) u82 82) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z378,(R (R Z4516 u36 36) u100 100),Z378,Z378⟩,⟨(R (R u90 Z1337 90) u122 122),Z5253,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6547,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3235 63),(R Z7523 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4801,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,Z5605,Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6822,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7781 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),(R Z4906 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1784,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2745 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4955 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R (R Z5777 u36 36) u100 100),Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R Z7136 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,(R (R Z5117 u36 36) u100 100),Z1130,Z1130⟩,⟨Z2130,Z6146,Z2130,Z2130⟩,⟨Z3093,(R (R Z7269 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4588 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5433 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2340,(R (R Z6714 u18 18) u82 82),Z2340,Z2340⟩,⟨(R u63 Z3268 63),(R Z7596 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,(R (R Z4839 u36 36) u100 100),Z676,Z676⟩,⟨(R u86 Z1546 86),Z5656,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,(R (R Z4993 u76 76) u102 102),Z952,Z952⟩,⟨Z1936,(R Z5814 u102 102),Z1936,Z1936⟩,⟨Z2884,(R (R Z7195 u18 18) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u86 Z290 86),Z4140,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1190,(R (R Z5151 u36 36) u100 100),Z1190,Z1190⟩,⟨(R u44 Z2149 44),(R (R Z6195 u18 18) u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7292 u18 18) u82 82) u118 118) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4740 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1414,Z5462,Z1414,Z1414⟩,⟨(R u112 Z2375 112),(R (R Z6749 u18 18) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3323,(R Z7672 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z708,(R (R (R Z4859 u36 36) u100 100) u102 102),Z708,Z708⟩,⟨Z1630,Z5706,Z1630,Z1630⟩,⟨Z2665,(R (R Z6957 u88 88) u118 118),Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R (R Z5016 u36 36) u76 76) u100 100),Z989,Z989⟩,⟨Z2006,Z5854,Z2006,Z2006⟩,⟨(R u113 Z2952 113),(R (R Z7220 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4364,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),(R (R Z5212 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2187 u122 122),(R (R (R Z6231 u18 18) u82 82) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3201,(R Z7508 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4762,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,Z5492,Z1469,Z1469⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6794 u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3397,Z7744,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z4883,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R Z2696 u100 100),Z7012,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3976 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R Z5041 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u112 Z2064 112),Z6007,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3042,(R (R Z7244 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨Z386,Z4550,Z386,Z386⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z6571,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3239 63),(R (R Z7530 u88 88) u122 122),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4805,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5610 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6828 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R (R Z7817 u118 118) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4912 u76 76) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1788 u36 36),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2767,(R (R Z7049 u18 18) u82 82),Z2767,Z2767⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4924 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),(R (R Z5763 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2779 u22 22),(R Z7085 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z194,Z4006,Z194,Z194⟩,⟨(R u86 Z1057 86),Z5062,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2084,(R Z6026 u122 122),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1357,(R (R Z5269 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2295,Z6607,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4812,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5618 u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2540 113),(R Z6855 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3510,(R (R Z7832 u118 118) u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z4965 u76 76),Z922,Z922⟩,⟨(R Z1922 u102 102),(R (R Z5786 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z7169 u122 122),Z2860,Z2860⟩⟩,⟨⟨Z247,(R (R (R Z4084 u36 36) u76 76) u100 100),Z247,Z247⟩,⟨Z1155,(R Z5129 u102 102),Z1155,Z1155⟩,⟨Z2136,(R Z6163 u118 118),Z2136,Z2136⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7275 u18 18) u82 82),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5444 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2347 u111 111),Z6723,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3292 127),(R Z7641 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z692,Z4847,Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5664 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z967,(R (R Z5003 u76 76) u102 102),Z967,Z967⟩,⟨Z1941,Z5822,Z1941,Z1941⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7206 u18 18) u82 82) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),Z4168,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1201,(R Z5157 u102 102),Z1201,Z1201⟩,⟨Z2154,(R (R Z6206 u18 18) u82 82),Z2154,Z2154⟩,⟨(R u127 Z3165 127),Z7363,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4745 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1427,(R (R Z5467 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u112 Z2387 112),(R (R Z6754 u18 18) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3342,Z7693,Z3342,Z3342⟩⟩,⟨⟨Z715,(R (R Z4865 u36 36) u100 100),Z715,Z715⟩,⟨(R Z1656 u88 88),(R (R Z5712 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2672 u36 36),Z6979,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z5022 u76 76) u102 102),Z1004,Z1004⟩,⟨(R Z2027 u111 111),Z5866,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2961 u122 122),(R (R Z7229 u18 18) u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z359,(R (R Z4432 u36 36) u100 100),Z359,Z359⟩,⟨Z1287,(R (R Z5237 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2209,(R Z6371 u88 88),Z2209,Z2209⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7513 u88 88),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4773,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1483,Z5587,Z1483,Z1483⟩,⟨(R u49 Z2514 49),(R Z6800 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z7755,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),Z4892,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,Z5740,Z1737,Z1737⟩,⟨(R u49 Z2706 49),(R Z7032 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4929 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R (R Z5768 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z7093 u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4012 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1075,Z5068,Z1075,Z1075⟩,⟨Z2108,Z6087,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z7258 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4570 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,(R (R Z5274 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2319,Z6659,Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R (R Z7563 u88 88) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4830,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),(R Z5623 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),(R Z6873 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R (R Z7852 u118 118) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z4982 u76 76) u102 102),Z938,Z938⟩,⟨Z1929,(R Z5796 u102 102),Z1929,Z1929⟩,⟨Z2872,(R (R Z7180 u18 18) u82 82),Z2872,Z2872⟩⟩,⟨⟨Z262,(R Z4096 u76 76),Z262,Z262⟩,⟨(R Z1177 u88 88),(R Z5139 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2140 44),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3124,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4724,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z5452,Z1401,Z1401⟩,⟨Z2357,(R Z6734 u88 88),Z2357,Z2357⟩,⟨(R u127 Z3297 127),(R Z7650 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z696,Z4851,Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5670 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6920,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z976,(R Z5009 u76 76),Z976,Z976⟩,⟨Z1948,Z5829,Z1948,Z1948⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R (R Z7211 u18 18) u82 82) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4216 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R Z5164 u102 102),Z1235,Z1235⟩,⟨Z2169,(R (R Z6218 u18 18) u82 82),Z2169,Z2169⟩,⟨Z3182,(R Z7382 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),(R Z4750 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1435 90),(R (R Z5472 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6758 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,Z7715,Z3359,Z3359⟩⟩,⟨⟨Z719,(R Z4870 u102 102),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5717 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,Z6994,Z2682,Z2682⟩,Z3635⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5027 u76 76) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2033,(R (R Z5962 u18 18) u82 82),Z2033,Z2033⟩,⟨(R Z2989 u26 26),(R (R Z7234 u18 18) u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z374,Z4512,Z374,Z374⟩,⟨(R u90 Z1326 90),Z5247,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2235,Z6467,Z2235,Z2235⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7519 u88 88),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4781,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1494,(R (R Z5598 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R (R Z6805 u88 88) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R Z7765 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),Z4902,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5750,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4936 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1894,(R (R Z5773 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u127 Z2841 127),Z7131,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5099,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2116,Z6123,Z2116,Z2116⟩,⟨Z3086,(R (R (R Z7264 u18 18) u82 82) u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4581 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z5295,Z1375,Z1375⟩,⟨Z2329,(R Z6703 u118 118),Z2329,Z2329⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7568,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4836,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1540 86),Z5650,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2570 113),Z6891,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,(R Z4990 u76 76),Z949,Z949⟩,⟨Z1933,(R Z5804 u102 102),Z1933,Z1933⟩,⟨Z2881,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2881,Z2881⟩⟩,⟨⟨(R u86 Z281 86),(R Z4112 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1187,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1187,Z1187⟩,⟨Z2146,(R (R Z6186 u18 18) u82 82),Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R (R (R Z7289 u18 18) u82 82) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4736 u76 76),Z472,Z472⟩,⟨Z1411,Z5457,Z1411,Z1411⟩,⟨Z2367,(R Z6746 u118 118),Z2367,Z2367⟩,⟨Z3317,(R Z7665 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z704,Z4856,Z704,Z704⟩,⟨Z1627,(R Z5678 u102 102),Z1627,Z1627⟩,⟨Z2647,(R Z6951 u88 88),Z2647,Z2647⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R (R Z5013 u36 36) u76 76) u100 100),Z980,Z980⟩,⟨Z2001,Z5840,Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4332 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z5190,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2184 u108 108),(R (R (R Z6226 u18 18) u82 82) u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3197,(R Z7504 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z529 15),Z4757,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1464,Z5486,Z1464,Z1464⟩,⟨(R u112 Z2495 112),(R (R (R Z6763 u18 18) u82 82) u122 122),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3393,Z7733,Z3393,Z3393⟩⟩,⟨⟨Z723,Z4877,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2691,Z7001,Z2691,Z2691⟩,Z3642⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5034 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2051 u36 36) u48 48),Z5983,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u63 Z3025 63),(R (R Z7238 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z379,Z4544,Z379,Z379⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5257,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6555,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3236 63),(R Z7524 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z586,Z4802,Z586,Z586⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6823,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7801 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R Z4908 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1785,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1785,Z1785⟩,⟨(R Z2750 u118 118),(R (R Z7045 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R (R Z5778 u36 36) u100 100),Z1917,Z1917⟩,⟨(R u127 Z2850 127),Z7146,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4072 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1132,(R Z5118 u102 102),Z1132,Z1132⟩,⟨Z2131,Z6147,Z2131,Z2131⟩,⟨Z3106,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z434 65),(R Z4594 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5440,Z1388,Z1388⟩,⟨(R Z2342 u111 111),Z6715,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3269 63),(R Z7622 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z678,Z4841,Z678,Z678⟩,⟨Z1553,Z5660,Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R (R Z6905 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R Z4995 u76 76),Z960,Z960⟩,⟨Z1937,(R Z5815 u102 102),Z1937,Z1937⟩,⟨Z2885,(R (R (R Z7202 u18 18) u82 82) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4150 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1191,(R (R Z5152 u36 36) u100 100),Z1191,Z1191⟩,⟨(R u44 Z2150 44),(R (R Z6198 u18 18) u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3154 127),(R Z7308 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z492,(R (R (R Z4741 u36 36) u76 76) u100 100),Z492,Z492⟩,⟨(R Z1418 u26 26),Z5463,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2377 112),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R Z7677 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z709,(R (R Z4860 u36 36) u100 100),Z709,Z709⟩,⟨Z1631,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1631,Z1631⟩,⟨(R Z2668 u36 36),Z6959,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,(R (R (R Z5018 u36 36) u76 76) u100 100),Z990,Z990⟩,⟨Z2007,Z5856,Z2007,Z2007⟩,⟨(R u113 Z2953 113),(R (R Z7221 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4366,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),(R Z5213 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6271,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3203,(R Z7509 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),Z4765,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5496,Z1470,Z1470⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6795 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3399,(R Z7746 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),Z4886,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1730,Z5731,Z1730,Z1730⟩,⟨(R Z2697 u100 100),(R Z7014 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3661⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3990,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),(R Z5054 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u112 Z2065 112),Z6015,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3045 127),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z390,Z4552,Z390,Z390⟩,⟨Z1343,Z5265,Z1343,Z1343⟩,⟨(R u44 Z2252 44),Z6579,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3241 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4806,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R (R Z5611 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6840,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7822 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z4914 u76 76),Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R (R Z5759 u36 36) u100 100) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),(R (R Z7050 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3699⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28574 ok28574)
