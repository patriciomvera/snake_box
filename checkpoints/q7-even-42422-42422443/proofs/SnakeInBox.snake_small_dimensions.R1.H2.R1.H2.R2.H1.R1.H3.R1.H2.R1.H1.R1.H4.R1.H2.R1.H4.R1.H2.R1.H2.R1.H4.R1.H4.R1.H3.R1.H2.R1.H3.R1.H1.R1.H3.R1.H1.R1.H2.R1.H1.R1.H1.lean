import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s30221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 97861904138290) (lf 57349)) (node (lf 352291) (lf 12080021544) (lf 352291) (lf 352291)) (node (lf 118211661586583) (lf 1008926171352268890) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 666607512983797768) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 109960827576454) (lf 819734300642836496) (lf 127550328700988) (lf 109960827576454)) (node (lf 1387141674136125460) (lf 113261375242286) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1135030266232406172) (lf 1004393986301149204) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023615) (lf 972858889278226444) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 85769960259608) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 13691732026) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 134153237332010) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 101165002211348) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 927827290380107804) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478226456770) (lf 1008923977697722454) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 70926084186217) (lf 127558314950724) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260743) (lf 91266713419814) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 3441023) (lf 9002983983354093436978) (lf 1597575)) (node (lf 126456052433063) (lf 12885426216) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564376776) (lf 105015709597704) (lf 14564376776) (lf 14564376776)) (node (lf 16846315707) (lf 801715503818424328) (lf 16846315707) (lf 16846315707))) (node (node (lf 1206973497100812292) (lf 8264952072126085890064) (lf 1044956066809086012) (lf 1206973497100812292)) (node (lf 11437512784544503480342) (lf 8855301945472603127860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 106390194929471083827036192) (lf 1044940126843371540) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050849) (lf 101167015542796) (lf 17249050849) (lf 17249050849))) (node (node (lf 99516339626131) (lf 1135006070465789976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630403) (lf 927851487286640704) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 97863783145522) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506473) (lf 101165002424340) (lf 3506473) (lf 3506473))) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (node (lf 100949364644900102929465358) (lf 15034056800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 111057050402890) (lf 7718199347) (lf 7718199347)) (node (lf 3162451) (lf 108863999754282) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617319431) (lf 117653515862051) (lf 111063023042628) (lf 2617319431)) (node (lf 11745419407) (lf 138552156323880) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 105013292728332) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 891813890416492552) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11745222795) (lf 1008916277358231568) (lf 134148204101700) (lf 11745222795)) (node (lf 12416630964) (lf 123157382692916) (lf 12416630964) (lf 12416630964)) (node (lf 1892581) (lf 122606687125542) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 134152767569932) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 123158724870168) (lf 5838921751) (lf 5838921751)) (node (lf 113812943986823) (lf 8265069192104676802624) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 134155385372788) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 1098959680724041748) (lf 3424565) (lf 3424565))) (node (node (lf 1319055) (lf 1008916278163537948) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 138552156323960) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936103172250681444) (lf 7248535632) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3408225) (lf 118753161936938) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7305658333200028598407) (lf 864770297587499024) (lf 134152767570000) (lf 7305658333200028598407)) (node (lf 102816619602099) (lf 131949449314344) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567320846287716380) (lf 122608834625548) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007711) (lf 74774039003144) (lf 1007711) (lf 1007711))) (node (node (lf 9731956873) (lf 9664659472) (lf 9731956873) (lf 9731956873)) (node (lf 33539064504349) (lf 119858981978166) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 12818350122) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 118753162035212) (lf 3490065) (lf 3490065))) (node (node (lf 10330573015638421454856) (lf 15033171992) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1044953874296258696) (lf 119860459274330) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449731119) (lf 7248535612) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 91264834158630) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 117658213859356) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970752647314) (lf 138552827412566) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 1098997069152944216) (lf 8121147479) (lf 8121147479)) (node (lf 3244397) (lf 134148204101674) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 548869) (lf 3506553) (lf 97863783186482) (lf 548869)) (node (lf 15302295684) (lf 109963377033256) (lf 15302295684) (lf 15302295684)) (node (lf 9076798002144061571222) (lf 122605479125012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710125199448) (lf 74772159496200) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1812045835) (lf 112159850037264) (lf 108858899480636) (lf 1812045835)) (node (lf 134702591025331) (lf 131953073193006) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 122607895740436) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 91263491948556) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 13422100504) (lf 14161436819) (lf 14161436819)) (node (lf 1441187619047702560) (lf 113262180548666) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15503777959) (lf 122607895986226) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 81369229508628) (lf 3440927) (lf 3440927))) (node (node (lf 15944730714125) (lf 1134992876326158364) (lf 15944730714125) (lf 15944730714125)) (node (lf 8634058124478159274122) (lf 119860190183514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 134153237332036) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244363) (lf 1098969576328790054) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 85764591607836) (lf 1098976173398786098) (lf 872488965)) (node (lf 57727112241161) (lf 13691846696) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 122604673794056) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 909801896485928968) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 918836588229115920) (lf 972886377069330500) (lf 1171471)) (node (lf 135802102669479) (lf 1080973873812209716) (lf 135802102669479) (lf 135802102669479)) (node (lf 1013431976714764448) (lf 81371108990996) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248821441) (lf 945853783786012684) (lf 17248821441) (lf 17248821441))) (node (node (lf 98966516703378) (lf 12482723864) (lf 98966516703378) (lf 98966516703378)) (node (lf 178125514752004) (lf 1080973874617516096) (lf 178125514752004) (lf 178125514752004)) (node (lf 128108541542600) (lf 1099000916571226162) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244331) (lf 1044936278552674324) (lf 3244331) (lf 3244331))) (node (node (lf 120957017759898) (lf 918836589034422300) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813078204559) (lf 981902380201885782) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1004423676739420234) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 127555697705002) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617434119) (lf 138546787147816) (lf 12348915780) (lf 2617434119)) (node (lf 1433745) (lf 113257751363624) (lf 1433745) (lf 1433745)) (node (lf 138003407855771) (lf 12818137100) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 1044936277747367944) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892968591) (lf 927853683088670736) (lf 1044953867785797712) (lf 13892968591)) (node (lf 33539064487979) (lf 8043744285419708792884) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1004421475300212774) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 118753161871372) (lf 3260681) (lf 3260681))) (node (node (lf 14429642887) (lf 113263388508184) (lf 14429642887) (lf 14429642887)) (node (lf 7896134315035445444742) (lf 131954281152576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 14965833788) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 81371108868116) (lf 3506487) (lf 3506487))) (node (node (lf 1269903) (lf 927853683893977116) (lf 1269903) (lf 1269903)) (node (lf 50033618214931) (lf 131955220676686) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 1004421478253002834) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3514795) (lf 909835981346619434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 702640709391581200) (lf 1044953873154637912) (lf 13745036271621)) (node (lf 133603213615283) (lf 102266258800686) (lf 133603213615283) (lf 133603213615283)) (node (lf 139103053766861) (lf 118760074313740) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457138689183988937637950) (lf 74774039101448) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1543675923) (lf 1008885489422041104) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311925) (lf 8855401025763917086774) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 111055640977450) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 134148203872268) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 1008923970718318616) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519692063694914) (lf 138552156946556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 134155384815676) (lf 16175194319) (lf 16175194319)) (node (lf 3506497) (lf 101166210318374) (lf 3506497) (lf 3506497))) (node (node (lf 6509830169) (lf 10469965852) (lf 6509830169) (lf 6509830169)) (node (lf 65426915254343) (lf 138553095848026) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 120953527591004) (lf 7986667575) (lf 7986667575)) (node (lf 3285391) (lf 972878686527881266) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 990889780731052082) (lf 548875)) (node (lf 56628540153895) (lf 109963645501480) (lf 56628540153895) (lf 56628540153895)) (node (lf 66526963769431) (lf 122609640030271) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 1098953083653816328) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885902347) (lf 1008885487810969616) (lf 7248412732) (lf 2885902347)) (node (lf 12416622741) (lf 7084387492795500675124) (lf 12416622741) (lf 12416622741)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 12348375052) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944596496389) (lf 123151745089560) (lf 15944596496389) (lf 15944596496389)) (node (lf 1441222253865320480) (lf 131953878499386) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 62129454243881) (lf 1004411580500721714) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162407) (lf 801722101559345172) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521677) (lf 7084360458003596869660) (lf 51129505521677) (lf 51129505521677)) (node (lf 14765629642) (lf 13826097230) (lf 14765629642) (lf 14765629642)) (node (lf 140753663541480) (lf 108858027147334) (lf 140753663541480) (lf 140753663541480)) (node (lf 3457359) (lf 97861098684458) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 100060054863912) (lf 12348686396) (lf 4630618117)) (node (lf 162734700568584) (lf 131954818023464) (lf 162734700568584) (lf 162734700568584)) (node (lf 51133398212635) (lf 1004413776705437704) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019293) (lf 801715504489578504) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5301739535) (lf 900825488254566416) (lf 134148203872324) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 1008918478797406260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 105014500868134) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 12348522508) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 112163071459352) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 13691781184) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 122608835559494) (lf 7449976939) (lf 7449976939)) (node (lf 3440943) (lf 891794094777925652) (lf 3440943) (lf 3440943))) (node (node (lf 270351) (lf 900825489059872796) (lf 270351) (lf 270351)) (node (lf 1071978770998018190) (lf 1135024767532761174) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699)) (node (lf 3391835) (lf 111055640952874) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 1671203) (lf 1044943977549987910) (lf 10134560903)) (node (lf 1974417) (lf 16107044904) (lf 1974417) (lf 1974417)) (node (lf 9224371956382669815962) (lf 12819300364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946164) (lf 74772159889416) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 44531361898509) (lf 112159850692624) (lf 127550597431376) (lf 44531361898509)) (node (lf 138001260109979) (lf 9297996782744185028662) (lf 138001260109979) (lf 138001260109979)) (node (lf 1089999768121016514) (lf 1098983323579875366) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195149) (lf 5369266188) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 123158993305624) (lf 48929945346069) (lf 48929945346069)) (node (lf 128107668906183) (lf 8265105220901695832128) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441600868458) (lf 6375997500) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440955) (lf 972858890620960788) (lf 3440955) (lf 3440955))) (node (node (lf 1564823) (lf 1080976071224852508) (lf 1564823) (lf 1564823)) (node (lf 12470404365078690807826) (lf 8265123242996786741326) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 138554908754148) (lf 115455969452114) (lf 138554908754148) (lf 138554908754148)) (node (lf 3260771) (lf 1098989367538040874) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061028098481635332) (lf 900805697044971536) (lf 1098999267706437724) (lf 9740061028098481635332)) (node (lf 1089971177462849682) (lf 8265006131814288850990) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709890863261) (lf 127558314950668) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105567) (lf 990866692060708872) (lf 2105567) (lf 2105567))) (node (node (lf 5570224147) (lf 1134986279257047056) (lf 5570224147) (lf 5570224147)) (node (lf 11658900736126696767540) (lf 918839889582620730) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7449927751) (lf 14965932074) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 1098997064119549964) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957988797898440714) (lf 123153356161048) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 120410416455883) (lf 1080977173689270350) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 6375997508) (lf 16040911055) (lf 16040911055)) (node (lf 3195205) (lf 990893084232089638) (lf 3195205) (lf 3195205))) (node (node (lf 10805813393) (lf 8855446047466539712540) (lf 10805813393) (lf 10805813393)) (node (lf 103367511432038939215151174) (lf 16107110512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 127556167499880) (lf 16577781943) (lf 16577781943)) (node (lf 3482023) (lf 97861098766386) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 7969939293626715226162) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1135009369000722472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1549304248956297302) (lf 1004384089891045384) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599019) (lf 8559955857719852957704) (lf 16980599019) (lf 16980599019))) (node (node (lf 111061010333835) (lf 95667175669776) (lf 990910671452045372) (lf 111061010333835)) (node (lf 1098979476296319124) (lf 9297996781644673400884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095537232) (lf 1004418175557320724) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969249) (lf 5369053196) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182836931263069331474) (lf 12080021528) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 565315) (lf 8855446063959214129210) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 972882534818578482) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 8560090972305744085012) (lf 3326247) (lf 3326247))) (node (node (lf 51131384569869) (lf 98966515908636) (lf 51131384569869) (lf 51131384569869)) (node (lf 61028331806791) (lf 1080977173957705806) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 108858899685446) (lf 7852679251) (lf 7852679251)) (node (lf 3211601) (lf 97863783039018) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1220741) (lf 13690757160) (lf 127555697705020) (lf 1220741)) (node (lf 1433647) (lf 117661435084840) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 122604674187272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 801715507710803976) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9731956875) (lf 9298023783451228373008) (lf 1098997064119550020) (lf 9731956875)) (node (lf 106115288719541) (lf 8043708256622689763380) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 105015709843494) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 118759604551692) (lf 3285391) (lf 3285391))) (node (node (lf 5838675991) (lf 13691846680) (lf 5838675991) (lf 5838675991)) (node (lf 12027736546106338197510) (lf 112163071918144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 118760075100248) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 81371108704276) (lf 3227955) (lf 3227955))) (node (node (lf 778263) (lf 8265006121918684200988) (lf 778263) (lf 778263)) (node (lf 62127843434513) (lf 123158993502304) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 120952655151184) (lf 68727597867123) (lf 68727597867123)) (node (lf 3244381) (lf 7248248874) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 115461069619280) (lf 13355835527)) (node (lf 92484965266054652776169490) (lf 1008923970718318632) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725718605853) (lf 14965768204) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468896988) (lf 74774038937608) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10035389073414974177288) (lf 117657408552976) (lf 1044953868054364248) (lf 10035389073414974177288)) (node (lf 137451705688218) (lf 1008918478931623990) (lf 137451705688218) (lf 137451705688218)) (node (lf 7047258181) (lf 12819300394) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 108857020432396) (lf 3326221) (lf 3326221))) (node (node (lf 10330320810210796666888) (lf 963883575726948376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 127557845983430) (lf 9298167925027583557696) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584211023) (lf 127556167467068) (lf 7584211023) (lf 7584211023)) (node (lf 3178813) (lf 1098959680724369428) (lf 3178813) (lf 3178813))) (node (node (lf 8191210140627507527822) (lf 7896134290838605381660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953375891) (lf 119861129461846) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 1044957723592818776) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3211625) (lf 7248412714) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110510650499205) (lf 8264843985735028801552) (lf 108856349327420) (lf 110510650499205)) (node (lf 33538661834773) (lf 13691633710) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008927827197264028) (lf 134153237331980) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056415) (lf 801722100888010764) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 864776894657298456) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 8855301948771138011194) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 122610311200810) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 134148204101644) (lf 3522841) (lf 3522841))) (node (node (lf 14698127515) (lf 837755296490520604) (lf 14698127515) (lf 14698127515)) (node (lf 120410282221707) (lf 16107765872) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 118753631862852) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 91264028999718) (lf 3342661) (lf 3342661))) (node (node (lf 15100813457) (lf 11677319208) (lf 15100813457) (lf 15100813457)) (node (lf 135804250415315) (lf 8855419057754612645974) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393817) (lf 1099005860212703327) (lf 66528440393817) (lf 66528440393817)) (node (lf 3228021) (lf 990889780730888242) (lf 3228021) (lf 3228021)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 972875381953036338) (lf 90117)) (node (lf 417827) (lf 963869282075574312) (lf 417827) (lf 417827)) (node (lf 135804116066455) (lf 1080987063925211232) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515480) (lf 101164196659208) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 109960827576452) (lf 837748699420753936) (lf 7248314428) (lf 109960827576452)) (node (lf 1387172460931489842) (lf 117659421818926) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1826911) (lf 122605478952980) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 81371108376588) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 1134992876326060056) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 1080976073238118458) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 134148203995178) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 81367887331348) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 10469310492) (lf 14698373275) (lf 14698373275)) (node (lf 8043708269824413548682) (lf 1080981571735781462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722695761) (lf 12818677828) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293511) (lf 7969885243834116915238) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 3506559) (lf 990889781804892210) (lf 1204363)) (node (lf 126455515504774) (lf 1008911876090232872) (lf 126455515504774) (lf 126455515504774)) (node (lf 123159866687688) (lf 74771019038728) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250203) (lf 101164196904968) (lf 16846250203) (lf 16846250203))) (node (node (lf 1206980094371930122) (lf 900819990696345616) (lf 127550597431356) (lf 1206980094371930122)) (node (lf 101717107957927) (lf 9298023803242437673012) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345474265) (lf 1044957719029415956) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050817) (lf 97860561813516) (lf 17249050817) (lf 17249050817))) (node (node (lf 99516339626117) (lf 109963377033240) (lf 99516339626117) (lf 99516339626117)) (node (lf 1663171) (lf 13423345728) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 97863783407666) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522857) (lf 101165002522644) (lf 3522857) (lf 3522857))) (node (node (lf 87971467575444) (lf 8264961085922410414108) (lf 87971467575444) (lf 87971467575444)) (node (lf 100949364644900102929432590) (lf 16107798640) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 122609103142986) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 111063023042602) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764803079) (lf 117653516083240) (lf 12348686404) (lf 4764803079)) (node (lf 16040452263) (lf 13825065000) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 122605478772748) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 909828288926007304) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892706443) (lf 1080973871396290576) (lf 8560262136579375169606) (lf 13892706443)) (node (lf 12886417590) (lf 131953475846196) (lf 12886417590) (lf 12886417590)) (node (lf 1925349) (lf 1004411579695415334) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 4563894284) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 131954818023448) (lf 12282159251) (lf 12282159251)) (node (lf 127008023060679) (lf 117660629778496) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 4563918908) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 891794097328144404) (lf 3359031) (lf 3359031))) (node (node (lf 1564833) (lf 1080973872201596956) (lf 1564833) (lf 1564833)) (node (lf 1513271053890756624) (lf 117661569302606) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 112434676557187077582389300) (lf 134153237332048) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3440993) (lf 127550328700970) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 112159849906192) (lf 972892980581695570) (lf 1122313)) (node (lf 100617462112403) (lf 98967723868206) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709890977997) (lf 6375997452) (lf 123709890977997) (lf 123709890977997)) (node (lf 974959) (lf 1098953083654275080) (lf 974959) (lf 974959))) (node (node (lf 10805715081) (lf 138548129792016) (lf 10805715081) (lf 10805715081)) (node (lf 68723570860085) (lf 123157516910646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908965) (lf 6375899178) (lf 1908965) (lf 1908965)) (node (lf 3522833) (lf 120952453726220) (lf 3522833) (lf 3522833))) (node (node (lf 10330573015638421438472) (lf 16107044888) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 127557845983368) (lf 123158994157664) (lf 127557845983368) (lf 127557845983368)) (node (lf 110620845065368920025317422) (lf 14966161468) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408193) (lf 828760199111524390) (lf 3408193) (lf 3408193))) (node (node (lf 6509830173) (lf 119857237147676) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 123159932829786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1098997064119607384) (lf 8121147447) (lf 8121147447)) (node (lf 3309933) (lf 101167015624754) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 90119) (lf 3539321) (lf 1098976173398458418) (lf 90119)) (node (lf 1368103) (lf 112162400288808) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061472918) (lf 14965792828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 972852292208394248) (lf 2056315) (lf 2056315))) (node (node (lf 2885787659) (lf 927820693310341136) (lf 118753162035260) (lf 2885787659)) (node (lf 12148170901) (lf 11677925422) (lf 12148170901) (lf 12148170901)) (node (lf 778319) (lf 122605479100436) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 91264834125836) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 13690535960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441222253865320508) (lf 8265069188806141919290) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 9076870068535266164902) (lf 122607492366386) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 81371108556820) (lf 3473695) (lf 3473695))) (node (node (lf 18143888187405) (lf 95667980976156) (lf 18143888187405) (lf 18143888187405)) (node (lf 14765629642) (lf 1080987069293920352) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132323209296) (lf 134148203995204) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3260747) (lf 8560262118987189125158) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 85766403588124) (lf 12348588092) (lf 1409359877)) (node (lf 162730472685576) (lf 113263120072744) (lf 162730472685576) (lf 162730472685576)) (node (lf 67626206978131) (lf 74773166587912) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 74772159741960) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 102264245534736) (lf 108858899480644) (lf 1140973579)) (node (lf 100617327796375) (lf 1135017069340753972) (lf 100617327796375) (lf 100617327796375)) (node (lf 9445746397716005191840) (lf 122605479493652) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1157563658807279808) (lf 1044932977064558604) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 98966046916740) (lf 1008908577555300376) (lf 98966046916740) (lf 98966046916740)) (node (lf 1459221259480481796) (lf 109964048662592) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582792) (lf 12348547132) (lf 131957033582792) (lf 131957033582792)) (node (lf 3260715) (lf 101165002752020) (lf 3260715) (lf 3260715))) (node (node (lf 120956816408724) (lf 102265050841116) (lf 120956816408724) (lf 120956816408724)) (node (lf 1071978770998051014) (lf 1008923977966157910) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 1044946171204460618) (lf 16577880275) (lf 16577880275)) (node (lf 3211609) (lf 12348915754) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764917767) (lf 11677319203) (lf 134152767569988) (lf 4764917767)) (node (lf 1974447) (lf 14362001448) (lf 1974447) (lf 1974447)) (node (lf 9224371956933029675210) (lf 14965620748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 101164197445640) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7600842263877932630150) (lf 13691387920) (lf 118754504278096) (lf 7600842263877932630150)) (node (lf 67623924883483) (lf 8855446060660679245876) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892547) (lf 1004423674323501094) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 127550328635404) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 1671192) (lf 14429905047) (lf 14429905047)) (node (lf 8486430125394151096454) (lf 12885884992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 122608834625596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 1098959680724140052) (lf 3522871) (lf 3522871))) (node (node (lf 1564827) (lf 13691486236) (lf 1564827) (lf 1564827)) (node (lf 63227757748243) (lf 13825409102) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250566708) (lf 1004423677276291154) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3539297) (lf 945866977925742634) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 6641530507245635469328) (lf 118759604715608) (lf 22541666230281)) (node (lf 133603213631667) (lf 8264979110216524578862) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733389981) (lf 122610042732556) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105595) (lf 1098953083654373384) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 9298167898639304491024) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311901) (lf 8855446061760190873654) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 111057050353706) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 990910671452045324) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 1080981565829988376) (lf 6107144219) (lf 6107144219)) (node (lf 12175256455500754599946) (lf 13826064462) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 108858027065412) (lf 16175194287) (lf 16175194287)) (node (lf 3522881) (lf 101166210383910) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 138548935098396) (lf 4362346513) (lf 4362346513)) (node (lf 65426781003847) (lf 131956428636256) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 122610311331932) (lf 16577880279) (lf 16577880279)) (node (lf 3375473) (lf 1044936280565940274) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 1044932977064804402) (lf 286739)) (node (lf 56628003266567) (lf 112162668757032) (lf 56628003266567) (lf 56628003266567)) (node (lf 53332287348761) (lf 127558314950719) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255266907) (lf 6567707497755597504520) (lf 8255266907) (lf 8255266907))) (node (node (lf 5033517067) (lf 79172890591248) (lf 134148203872316) (lf 5033517067)) (node (lf 16443187381) (lf 900822192135553076) (lf 16443187381) (lf 16443187381)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 4026875916) (lf 8658034801) (lf 8658034801))) (node (node (lf 29139004497941) (lf 8053391384) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526433) (lf 12483231802) (lf 12953526433) (lf 12953526433)) (node (lf 66527500754985) (lf 1004413779524010034) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 801722102096216084) (lf 3211559) (lf 3211559))) (node (node (lf 33537050976269) (lf 900818891990007836) (lf 33537050976269) (lf 33537050976269)) (node (lf 1802445) (lf 963883583645859918) (lf 1802445) (lf 1802445)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771)) (node (lf 3490127) (lf 909824986230177834) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630683653) (lf 102258474024995) (lf 115461069619260) (lf 4630683653)) (node (lf 10994736881380318601250) (lf 138551887888424) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 67626072694811) (lf 1004418174752014344) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558125) (lf 801715505026449416) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5301723147) (lf 918839886764048400) (lf 115455969345604) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 1080976072835465268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 122606686912550) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 12348588044) (lf 3219847) (lf 3219847))) (node (node (lf 1677910035) (lf 12885426200) (lf 1677910035) (lf 1677910035)) (node (lf 47834057990151) (lf 963882483328925760) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255283307) (lf 122609103994954) (lf 8255283307) (lf 8255283307)) (node (lf 3457327) (lf 81369229656084) (lf 3457327) (lf 3457327))) (node (node (lf 778273) (lf 918839887569354780) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 1008926176989413466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 115455096930384) (lf 16309182643) (lf 16309182643)) (node (lf 3440987) (lf 5369200682) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 1671363) (lf 108864000065606) (lf 11208302727)) (node (lf 131954281660560) (lf 983080) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810525) (lf 14966784012) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 972852292208787464) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18143082815497) (lf 1135019265948090384) (lf 1099005860212703312) (lf 18143082815497)) (node (lf 104466155454618) (lf 112163609296950) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 127550328700940) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 131955086458904) (lf 48929945346057) (lf 48929945346057)) (node (lf 119310502125705) (lf 8265123235300205346880) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441399517284) (lf 122609640030268) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473723) (lf 9002983966861419020308) (lf 3473723) (lf 3473723))) (node (node (lf 1826967) (lf 112160655999004) (lf 1826967) (lf 1826967)) (node (lf 12470512451469747699730) (lf 1008919574282502222) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135041812513980596) (lf 122609640243282) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3309923) (lf 118753162035242) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740061028098951421958) (lf 918820095554453520) (lf 127555697737832) (lf 9740061028098951421958)) (node (lf 1089973376486105234) (lf 112163609231406) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 139103322218653) (lf 12818677772) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 9003056017858387312648) (lf 2105535) (lf 2105535))) (node (node (lf 3422773267) (lf 85764591550488) (lf 3422773267) (lf 3422773267)) (node (lf 11658900734477227950108) (lf 7600923351756606799930) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986798663) (lf 122609640030250) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 1098999263142838284) (lf 3424537) (lf 3424537))) (node (node (lf 10537361555) (lf 1135030259721961496) (lf 10537361555) (lf 10537361555)) (node (lf 129206509478091) (lf 14362935382) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 14965932100) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 1044936279760633894) (lf 3227973) (lf 3227973))) (node (node (lf 12953329821) (lf 1008892086491807772) (lf 12953329821) (lf 12953329821)) (node (lf 103367511432038939215151126) (lf 138554572243056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 127550597431391) (lf 16577650871) (lf 16577650871)) (node (lf 3506545) (lf 97861904072754) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 945853785531105330) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 109964048203816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1549291054346977304) (lf 1004393985495842824) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980599003) (lf 666607518889443336) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944059559947) (lf 900818891184701456) (lf 1044953867785797692) (lf 15944059559947)) (node (lf 1499191) (lf 900825490670485556) (lf 1499191) (lf 1499191)) (node (lf 106389051217826615441096736) (lf 972882532805312532) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969217) (lf 127550328487948) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836929063844724740) (lf 981883680853491736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 581699) (lf 1008908579166224442) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 1044932977064665138) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375401) (lf 801722104780570644) (lf 3375401) (lf 3375401))) (node (node (lf 85837127663781805736280084) (lf 7896017197248293535772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535523106831) (lf 113263388852302) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679219) (lf 122608834936902) (lf 7852679219) (lf 7852679219)) (node (lf 3244369) (lf 1098976173398310954) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 113254932480035) (lf 12348915772) (lf 1105927)) (node (lf 61026049777679) (lf 123158993305640) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510733439179) (lf 1098983321566609416) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 9002812823478508863496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956871) (lf 112163608985616) (lf 120953527566404) (lf 9731956871)) (node (lf 105565532897460) (lf 9298086853637220974644) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 122607895887910) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 120958627840012) (lf 3293443) (lf 3293443))) (node (node (lf 3691175955) (lf 113263120072728) (lf 3691175955) (lf 3691175955)) (node (lf 12027736550504384708614) (lf 1135019269169315904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960491) (lf 122610043519064) (lf 7449960491) (lf 7449960491)) (node (lf 3309875) (lf 1098959680723976212) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614215221262) (lf 9298023790048298139676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 1135030265090900064) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415221) (lf 122610311200848) (lf 68727329415221) (lf 68727329415221)) (node (lf 3277149) (lf 134148203708458) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 118759604551760) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 1008926169741606952) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725987057693) (lf 12818350092) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 1098953083654209544) (lf 1056887) (lf 1056887))) (node (node (lf 10035389081661512728588) (lf 119856431841296) (lf 9003056061838852423768) (lf 10035389081661512728588)) (node (lf 35738222026805) (lf 1080976072969682998) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 14966784042) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 1098987168514752524) (lf 3375377) (lf 3375377))) (node (node (lf 84628054144109948558278664) (lf 1008919572671741976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118760746303624) (lf 113263389507662) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584210991) (lf 127558314950716) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 101166210170918) (lf 3277117) (lf 3277117))) (node (node (lf 1318945) (lf 8265069172313467502620) (lf 1318945) (lf 1318945)) (node (lf 1089990970954113218) (lf 123159664394326) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908639412) (lf 118760074477656) (lf 138554908639412) (lf 138554908639412)) (node (lf 3309929) (lf 134148203872298) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79174032212100) (lf 8855139796094808195088) (lf 5369266236) (lf 79174032212100)) (node (lf 64325524299827) (lf 963882482120966190) (lf 64325524299827) (lf 64325524299827)) (node (lf 1135030266232520860) (lf 134148203995148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 101165002031116) (lf 2056383) (lf 2056383))) (node (node (lf 10403094675) (lf 109961631989784) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 9298023806540972556346) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 127556167467050) (lf 16577798375) (lf 16577798375)) (node (lf 3244315) (lf 6567788569145960087572) (lf 3244315) (lf 3244315))) (node (node (lf 12550627475) (lf 864776894657396764) (lf 12550627475) (lf 12550627475)) (node (lf 129206375243915) (lf 1638520) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129856946281) (lf 122610042732612) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 1044926379994873894) (lf 3162439) (lf 3162439))) (node (node (lf 15101075617) (lf 1135002771930857512) (lf 15101075617) (lf 15101075617)) (node (lf 135804250415303) (lf 981902374564741206) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621122665) (lf 1099005867393450088) (lf 70926621122665) (lf 70926621122665)) (node (lf 3277173) (lf 1044932977064640562) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 990889780730953778) (lf 155653)) (node (lf 1482885) (lf 1008905279020367912) (lf 1482885) (lf 1482885)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 74770817318920) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1138699) (lf 864770297587630096) (lf 134148203774012) (lf 1138699)) (node (lf 12416622771) (lf 119858445107246) (lf 12416622771) (lf 12416622771)) (node (lf 794719) (lf 1004400583371014164) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 1098959680723648524) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 98959536488472) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 112162669264954) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 134155384815658) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 81368424202260) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 1008892084880736284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634004080183119200394) (lf 117661166927958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084153425) (lf 7248535620) (lf 70926084153425) (lf 70926084153425)) (node (lf 3162443) (lf 891803992932794406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 873778601320824964) (lf 3539327) (lf 1044932977333436466) (lf 873778601320824964)) (node (lf 126456052375686) (lf 105561169854504) (lf 126456052375686) (lf 126456052375686)) (node (lf 15034163400) (lf 105012487749640) (lf 15034163400) (lf 15034163400)) (node (lf 16846250171) (lf 74770817564680) (lf 16846250171) (lf 16846250171))) (node (node (lf 1206980094170578948) (lf 100065222246416) (lf 1099005860212703292) (lf 1206980094170578948)) (node (lf 101717107957911) (lf 13423247412) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345474209) (lf 81371108728852) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248952545) (lf 97861098684428) (lf 17248952545) (lf 17248952545))) (node (node (lf 810733704834072708) (lf 12214255640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1728707) (lf 981894682815184960) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 122607492759602) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 972878684514615316) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 7084387479601361141788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100949364644899552838074382) (lf 1671288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147)) (node (lf 3359063) (lf 12348686378) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 123151745089571) (lf 118759604551748) (lf 2617368583)) (node (lf 1071961176664227982) (lf 963883575726948392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 105014500835340) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 101164197216264) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745222791) (lf 109960827437072) (lf 1098987168515063878) (lf 11745222791)) (node (lf 12886417588) (lf 12080578612) (lf 12886417588) (lf 12886417588)) (node (lf 1990885) (lf 1004413778718703654) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 108856349261836) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 13422755864) (lf 14429642899) (lf 14429642899)) (node (lf 118210990497927) (lf 119859653066816) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 12818350140) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 909808495837659156) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 109961632743452) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 119860592590926) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 134148203995216) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3473761) (lf 7248314410) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13745036271623) (lf 9663873040) (lf 1044950574619754578) (lf 13745036271623)) (node (lf 133602945179827) (lf 8264952088618760306734) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103322218715) (lf 115461539381260) (lf 139103322218715) (lf 139103322218715)) (node (lf 974943) (lf 945830694042075144) (lf 974943) (lf 974943))) (node (node (lf 87970662170760) (lf 8855401004873196158992) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007269) (lf 14965833770) (lf 2007269) (lf 2007269)) (node (lf 3178773) (lf 127550328799244) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 983064) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 131955087179888) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 134148203733052) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 801731997163995174) (lf 3440961) (lf 3440961))) (node (node (lf 2214797329) (lf 123155772080156) (lf 2214797329) (lf 2214797329)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 1099000919121363032) (lf 7986896951) (lf 7986896951)) (node (lf 3342701) (lf 101167015690290) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 891810590002561074) (lf 155655)) (node (lf 30239724216359) (lf 963870381587218472) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798001593970114710) (lf 122608834625599) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 1044909887320064008) (lf 8389615723) (lf 8389615723))) (node (node (lf 5033271307) (lf 9664004112) (lf 120952453726268) (lf 5033271307)) (node (lf 16443154611) (lf 138550143057966) (lf 16443154611) (lf 16443154611)) (node (lf 1843423) (lf 105013293121556) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 1098969576328445964) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 113254932480024) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705601568) (lf 8855364999165921312826) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 105015306387506) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1098959680723828756) (lf 3490079) (lf 3490079))) (node (node (lf 33537319477269) (lf 8264925057125391384604) (lf 33537319477269) (lf 33537319477269)) (node (lf 14765629642) (lf 123158725066848) (lf 14765629642) (lf 14765629642)) (node (lf 16175194345) (lf 134155384815684) (lf 16175194345) (lf 16175194345)) (node (lf 3293515) (lf 972868786225610790) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 810733699330375708) (lf 108863999754300) (lf 4630585349)) (node (lf 162734700568614) (lf 1638440) (lf 162734700568614) (lf 162734700568614)) (node (lf 51133398278171) (lf 122604673859592) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 74774038790152) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1140973575) (lf 8264979093723850162192) (lf 118753162035268) (lf 1140973575)) (node (lf 135801968418983) (lf 927853685504589876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 1098959680724262932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 97863783038988) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 1135009369000722456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1459221259480481796) (lf 1135017070146060352) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033566408) (lf 14966784060) (lf 131957033566408) (lf 131957033566408)) (node (lf 3309867) (lf 1098979474081218580) (lf 3309867) (lf 3309867))) (node (node (lf 120957017759892) (lf 837755300651417628) (lf 120957017759892) (lf 120957017759892)) (node (lf 999912930287337614) (lf 1080981572004216918) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 111057922941002) (lf 16577880243) (lf 16577880243)) (node (lf 3277145) (lf 134152767569962) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 108863999836230) (lf 4765048839)) (node (lf 1581201) (lf 14630469672) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675162) (lf 105015306240012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 1098979473275912200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 1008918476381487120) (lf 120953527566416) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 9298239976024551850036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 105014501408806) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 7248248844) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 117661435084824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 122609103093820) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 945837292856688660) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 963882480913006620) (lf 1826971) (lf 1826971)) (node (lf 63228026183699) (lf 138552290541646) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664576181) (lf 1044950569250971730) (lf 139104664576181) (lf 139104664576181)) (node (lf 3162467) (lf 1044946171204288554) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 6862891436130552741904) (lf 1098997068683182168) (lf 9739988966106397196292)) (node (lf 837769598330101906) (lf 9297996778346138517550) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139103053766813) (lf 122610311200780) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 972852293551194120) (lf 2105591) (lf 2105591))) (node (node (lf 3422724115) (lf 1080943083460100112) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 1008906380142968886) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 122609103093802) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 1044953867785797644) (lf 3326229) (lf 3326229))) (node (node (lf 3959644179) (lf 1008926169741606936) (lf 3959644179) (lf 3959644179)) (node (lf 12175328513094792527882) (lf 963883583377424462) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 122608834625604) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 101166210482214) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 963856090218020892) (lf 6509830161) (lf 6509830161)) (node (lf 47834326425623) (lf 15033368672) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 1098999263142862940) (lf 16577880247) (lf 16577880247)) (node (lf 3441009) (lf 101167016017970) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 97863783284786) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 12482723880) (lf 56628540137479) (lf 56628540137479)) (node (lf 66526426882073) (lf 134153237332063) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 666607515668217864) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624270987) (lf 1134986279256391696) (lf 1044950569250865212) (lf 13624270987)) (node (lf 134702591025301) (lf 918836590645035060) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843297) (lf 81370236452884) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 4563746828) (lf 8658034785) (lf 8658034785))) (node (node (lf 83417800140907063963435012) (lf 11677319192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17248559289) (lf 138550948364346) (lf 17248559289) (lf 17248559289)) (node (lf 66527500738601) (lf 97862910869554) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227943) (lf 801722102901522452) (lf 3227943) (lf 3227943))) (node (node (lf 51129237020685) (lf 918833290499489820) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695823) (lf 981897982155374670) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 1004421477447696454) (lf 7986913395) (lf 7986913395)) (node (lf 3539279) (lf 97861903990826) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000343173) (lf 102259078152232) (lf 118759604551740) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 113263388508200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961290) (lf 1044940126038065160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889558109) (lf 7969795155348894924808) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5301723143) (lf 105562780467216) (lf 1044953867785797700) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1135019268364009524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 860285396503117862) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 108863999754252) (lf 3227907) (lf 3227907))) (node (node (lf 1677910023) (lf 1008911876090232856) (lf 1677910023) (lf 1677910023)) (node (lf 12027736550504854511682) (lf 1008918479602712640) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 12819300432) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 972858889278554132) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 7600923335263932383260) (lf 221207) (lf 221207)) (node (lf 62128917192783) (lf 119860458618970) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 122609640030288) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490139) (lf 118753161871402) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 123158994116704) (lf 1098987173078532166) (lf 13355786375)) (node (lf 1466419) (lf 16912449576) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 12818284556) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946140) (lf 990866690986704904) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 44531361882121) (lf 113259361976336) (lf 134148204101712) (lf 44531361882121)) (node (lf 137451705688242) (lf 1008916279908368438) (lf 137451705688242) (lf 137451705688242)) (node (lf 7315726437) (lf 122607492284458) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 7248314380) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 13691191320) (lf 18143619751945) (lf 18143619751945)) (node (lf 128106595147913) (lf 8855446067257749012544) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441600868452) (lf 118760074313788) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506491) (lf 990873289130475540) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 1135019266753396764) (lf 1564815) (lf 1564815)) (node (lf 12470512453668770955282) (lf 9298167932724164952142) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 138554908754100) (lf 1098993765584724050) (lf 138554908754100) (lf 138554908754100)) (node (lf 3342691) (lf 120952453726250) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740061028098951421956) (lf 7600761199080276983824) (lf 1099005864776204392) (lf 9740061028098951421956)) (node (lf 1089973376620322962) (lf 13423198254) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103053652125) (lf 7248535564) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 1098953083654602760) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 810733698323546136) (lf 5570256915) (lf 5570256915)) (node (lf 11658900736126696718364) (lf 105565599039546) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7986798631) (lf 118760074313770) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 127550597431308) (lf 3473689) (lf 3473689))) (node (node (lf 10537361547) (lf 131949449314328) (lf 10537361547) (lf 10537361547)) (node (lf 113813212455051) (lf 14631370842) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 115461539381316) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 101166210711590) (lf 3260741) (lf 3260741))) (node (node (lf 15100813469) (lf 1080949680529866780) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038939215052822) (lf 16912449656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1112522164304265398) (lf 127558314983528) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 3539313) (lf 945853783786094642) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 8560262125584258891826) (lf 1138823)) (node (lf 127005875298439) (lf 112163071459368) (lf 127005875298439) (lf 127005875298439)) (node (lf 123709622509769) (lf 105012487602184) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980598971) (lf 828753600028393480) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887580933094851559428) (lf 918833289694183440) (lf 118754504278076) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 918839889179967540) (lf 30239992635415) (lf 30239992635415)) (node (lf 106390194929471084095537184) (lf 1004421474092253204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 7248101388) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182836931262867980292) (lf 1008905279020367896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 1044940128856637490) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424553) (lf 9002812830075578630164) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 9297969746852769595420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 61028197556295) (lf 14362968150) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 1098987168514957382) (lf 8255332435) (lf 8255332435)) (node (lf 3293521) (lf 12348522538) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1006706695) (lf 327715) (lf 134152767569980) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 131955086458920) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 1098953083654496264) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 101164197052424) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745239183) (lf 927851484065415184) (lf 127550597431364) (lf 11745239183)) (node (lf 105565532897460) (lf 117659824472116) (lf 105565532897460) (lf 105565532897460)) (node (lf 876579) (lf 105014501015590) (lf 876579) (lf 876579)) (node (lf 3318163) (lf 127555697704972) (lf 3318163) (lf 3318163))) (node (node (lf 5838659603) (lf 1638424) (lf 5838659603) (lf 5838659603)) (node (lf 118211393167559) (lf 113262583201856) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 12819300460) (lf 8255266891) (lf 8255266891)) (node (lf 3326259) (lf 81369229721620) (lf 3326259) (lf 3326259))) (node (node (lf 1319067) (lf 112163609083932) (lf 1319067) (lf 1319067)) (node (lf 1513271053890756686) (lf 131955086524528) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727597867109) (lf 127550328922192) (lf 68727597867109) (lf 68727597867109)) (node (lf 3318163) (lf 111055641018410) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 702640708586242064) (lf 127555697705040) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 123153356161064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567320846489067610) (lf 6375899148) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056863) (lf 74772159954952) (lf 1056863) (lf 1056863))) (node (node (lf 10035389081661512728584) (lf 123154966773776) (lf 1098997064119713880) (lf 10035389081661512728584)) (node (lf 35738222026781) (lf 112162400829494) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 12818284586) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 1098989367538040844) (lf 3440913) (lf 3440913))) (node (node (lf 10330573015638421454868) (lf 14362001432) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127556839325832) (lf 1671368) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960527) (lf 7248273468) (lf 7449960527) (lf 7449960527)) (node (lf 3326269) (lf 91263491981350) (lf 3326269) (lf 3326269))) (node (node (lf 2214830105) (lf 8855364982673246896156) (lf 2214830105) (lf 2214830105)) (node (lf 981902380672499858) (lf 131955757547606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 118754504335448) (lf 2023543) (lf 2023543)) (node (lf 3178861) (lf 1044953867785797674) (lf 3178861) (lf 3178861)))) (node (node (node (lf 900799099506311300) (lf 702640714760290320) (lf 118753161936956) (lf 900799099506311300)) (node (lf 64324987412501) (lf 1008918478394753070) (lf 64324987412501) (lf 64324987412501)) (node (lf 9298167940976811278492) (lf 134155384815628) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023663) (lf 81367887151116) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 10469212184) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 112163609329722) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 12818677802) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 747678906030800916) (lf 3375389) (lf 3375389))) (node (node (lf 14698111123) (lf 109961632088092) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 16913072252) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946257) (lf 122610311200836) (lf 62129856946257) (lf 62129856946257)) (node (lf 3211591) (lf 91266713354278) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453062800) (lf 864790088797028392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122649) (lf 134148204101727) (lf 70926621122649) (lf 70926621122649)) (node (lf 3309941) (lf 97863783120946) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 1044932977064706098) (lf 286725)) (node (lf 1876149) (lf 1135006070465789992) (lf 1876149) (lf 1876149)) (node (lf 8191327264458147414166) (lf 1135039055815180400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417176) (lf 74771354189832) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1006739467) (lf 109960826781712) (lf 108857020432444) (lf 1006739467)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 778331) (lf 105015709696020) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 101166210138124) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 105557411561496) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1135019268766662714) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 105015709941810) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 909808493555695636) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 1080949679992406044) (lf 1286173) (lf 1286173)) (node (lf 8634058123378647646346) (lf 1008926176720978010) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 14966161476) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 91266713518118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 109960827002896) (lf 9003056040948131495986) (lf 1089541)) (node (lf 1035927981531652230) (lf 1135012667535654952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794139) (lf 74773166522376) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 74771354435592) (lf 16846119099) (lf 16846119099))) (node (node (lf 1206980094371930116) (lf 7084387473004291375120) (lf 134148204101692) (lf 1206980094371930116)) (node (lf 135802102669491) (lf 981894682009878580) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564942040) (lf 105013293449236) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952513) (lf 97861903990796) (lf 17248952513) (lf 17248952513))) (node (node (lf 85771907383428) (lf 864793387331960856) (lf 85771907383428) (lf 85771907383428)) (node (lf 178127595151426) (lf 1008916280579457088) (lf 178127595151426) (lf 178127595151426)) (node (lf 1080992019110461640) (lf 1098976173398679602) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195179) (lf 990893083024130068) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489084564) (lf 900822190524940316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 16913105020) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 1004421477716131914) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 118759604551722) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 138546786926627) (lf 127555697705028) (lf 4764852231)) (node (lf 1581231) (lf 1008919572671741992) (lf 1581231) (lf 1581231)) (node (lf 120410684874907) (lf 122606686879756) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 972878683709308936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892706439) (lf 1135017066924834832) (lf 1098989367538319434) (lf 13892706439)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 5369200652) (lf 3227913) (lf 3227913))) (node (node (lf 12282159239) (lf 138551887888408) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 123158187999296) (lf 127008023109831) (lf 127008023109831)) (node (lf 137454927306954) (lf 6375899196) (lf 137454927306954) (lf 137454927306954)) (node (lf 3473719) (lf 990873288056635412) (lf 3473719) (lf 3473719))) (node (node (lf 1269911) (lf 1135017067730141212) (lf 1269911) (lf 1269911)) (node (lf 63228026216531) (lf 123159127523406) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316468) (lf 972892981051457618) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3490145) (lf 134148203773994) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666164743) (lf 1008885487810838544) (lf 115461069832274) (lf 22541666164743)) (node (lf 102816485367955) (lf 100067235512366) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709890977949) (lf 122609640030220) (lf 123709890977949) (lf 123709890977949)) (node (lf 909375) (lf 972852292208951304) (lf 909375) (lf 909375))) (node (node (lf 1204243) (lf 8855446040869469945872) (lf 1204243) (lf 1204243)) (node (lf 35738221977629) (lf 138550679928886) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 122608834625578) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 7248412684) (lf 3195157) (lf 3195157))) (node (node (lf 1946378259) (lf 16912449560) (lf 1946378259) (lf 1946378259)) (node (lf 58829979639883) (lf 13691846776) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 134148203995196) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 801732000385220646) (lf 3473729) (lf 3473729))) (node (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 48934106587207) (lf 14630715482) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 1044956066809110620) (lf 7986798647) (lf 7986798647)) (node (lf 3211631) (lf 101167015788594) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 909824988512075826) (lf 155659)) (node (lf 30239321546759) (lf 864793387331960872) (lf 30239321546759) (lf 30239321546759)) (node (lf 1777753) (lf 122609103093823) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 74774038544392) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885804043) (lf 963849490866176016) (lf 127550328799292) (lf 2885804043)) (node (lf 134702322573461) (lf 1008901982096457774) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 122605479165972) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 97859890659340) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 327704) (lf 15944596496403) (lf 15944596496403)) (node (lf 11806492703664705601568) (lf 123157785346106) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 122607492431922) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 828760197903564820) (lf 3522847) (lf 3522847))) (node (node (lf 33537319477261) (lf 6862999529118679597084) (lf 33537319477261) (lf 33537319477261)) (node (lf 1679562) (lf 138551887888504) (lf 1679562) (lf 1679562)) (node (lf 17248952553) (lf 1004413780866187334) (lf 17248952553) (lf 17248952553)) (node (lf 3359055) (lf 97860561813546) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409392645) (lf 100059182333987) (lf 111063023042620) (lf 1409392645)) (node (lf 1333122667058085896) (lf 123158724870184) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 67626206978123) (lf 1004411577682149384) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084797) (lf 1098953083654062088) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3154255887) (lf 9297996761853464100880) (lf 7248412740) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 13691682868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564909216) (lf 1099000914557960212) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 1098976173398310924) (lf 3187075) (lf 3187075))) (node (node (lf 98966516703364) (lf 109964048203800) (lf 98966516703364) (lf 98966516703364)) (node (lf 1459221259480481796) (lf 927853686309896256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 12819300420) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 81368424349716) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 9297996768450533867548) (lf 270359) (lf 270359)) (node (lf 1071978770998050958) (lf 117661435363414) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 122609103372362) (lf 16846315731) (lf 16846315731)) (node (lf 3359067) (lf 4563894314) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 990900782021443654) (lf 9597689991)) (node (lf 1974465) (lf 15033172008) (lf 1974465) (lf 1974465)) (node (lf 9224371956933029609626) (lf 122607492284428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 74771354583048) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9346855575561) (lf 1080976070419546128) (lf 1098999263142838352) (lf 9346855575561)) (node (lf 94905178124558541550600218) (lf 8264979114614571089974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 122606687453222) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 134148203708428) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 119860458373144) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 12818448444) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 8117540251321749930004) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 1008918477186793500) (lf 1237135) (lf 1237135)) (node (lf 12470512453668972421186) (lf 8265105228598277226574) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664461493) (lf 1044957723190165586) (lf 139104664461493) (lf 139104664461493)) (node (lf 3228003) (lf 111057922768938) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740061023700435124228) (lf 7084252365015470014480) (lf 120958627971164) (lf 9740061023700435124228)) (node (lf 1089973376620331187) (lf 105564793733166) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 139103322218701) (lf 127556167467020) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105583) (lf 9002983960264349253640) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 9298239956233342550032) (lf 5570207763) (lf 5570207763)) (node (lf 11658630518499585720348) (lf 900825491073138746) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7047274535) (lf 6375997482) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 118754504278028) (lf 3375385) (lf 3375385))) (node (node (lf 6107389979) (lf 1080987063388209176) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519691862294538) (lf 1008919579651211342) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 122609103093828) (lf 16040943791) (lf 16040943791)) (node (lf 3178821) (lf 972878685722574886) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 981870488727535644) (lf 6510092321) (lf 6510092321)) (node (lf 65426781003799) (lf 138553498501216) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 1099000919389798492) (lf 16577781975) (lf 16577781975)) (node (lf 3457393) (lf 1098979476094484530) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1098976173398556722) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1008908577555300392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526963769369) (lf 122604673400840) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 666607517010395144) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 918829991159250960) (lf 115455969345596) (lf 13624369291)) (node (lf 16443154581) (lf 8855274923874838855732) (lf 16443154581) (lf 16443154581)) (node (lf 53332555735073) (lf 122605479264276) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658034753) (lf 111055640805388) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182728842672787832836) (lf 109963242799128) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231119008) (lf 981886981401952314) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 1004418177570586674) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 7969795161945964691476) (lf 3309863) (lf 3309863))) (node (node (lf 51131384569877) (lf 7600869292068403839004) (lf 51131384569877) (lf 51131384569877)) (node (lf 44535523139655) (lf 1008919579919646798) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255348851) (lf 1004423676470984774) (lf 8255348851) (lf 8255348851)) (node (lf 3178833) (lf 945853783786012714) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122437) (lf 13690535971) (lf 120958627840060) (lf 1122437)) (node (lf 10994736881380117200906) (lf 1671208) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961242) (lf 105012488142856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558077) (lf 8560090965708674318344) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5301985295) (lf 8265006115321614434320) (lf 118754504278084) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 113261777895476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 1004400584578973734) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 12348686348) (lf 3252619) (lf 3252619))) (node (node (lf 3691192343) (lf 1135012667535654936) (lf 3691192343) (lf 3691192343)) (node (lf 12027664488512300269574) (lf 1080976073640771648) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 12348809296) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 1044916484390223892) (lf 3162419) (lf 3162419))) (node (node (lf 188431) (lf 105563585773596) (lf 188431) (lf 188431)) (node (lf 53331750412305) (lf 1080987069562355808) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 122610042732624) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 127550328635434) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 111063023321162) (lf 11208351879)) (node (lf 32439284441139) (lf 981902372551442472) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 6375833612) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000128732) (lf 1044909887320457224) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10035172900632860393480) (lf 9298086833846011674640) (lf 1098993765584830546) (lf 10035172900632860393480)) (node (lf 1126004372998078618) (lf 13691699254) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 12348547114) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 134148203773964) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 13825064984) (lf 48929945329673) (lf 48929945329673)) (node (lf 128107668906121) (lf 1008911877701107776) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 122610042732604) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 1044916484659019796) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 113260167282716) (lf 1826959) (lf 1826959)) (node (lf 133605361377491) (lf 9298239990318203011150) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615604) (lf 1099000918718709842) (lf 134706416615604) (lf 134706416615604)) (node (lf 3178857) (lf 127550328799274) (lf 3178857) (lf 3178857)))) (node (node (node (lf 110510650499207) (lf 85771570872336) (lf 134152767570028) (lf 110510650499207)) (node (lf 1482805) (lf 927853685101936686) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520908) (lf 14966161420) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056431) (lf 81366679191564) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 837755296490422296) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 8265006138411358617658) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 122610042732586) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 1099005860212703244) (lf 3490073) (lf 3490073))) (node (node (lf 12550643867) (lf 810733698323644444) (lf 12550643867) (lf 12550643867)) (node (lf 129207314784459) (lf 15034024032) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 122609640030276) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 1098979475289178150) (lf 3293509) (lf 3293509))) (node (node (lf 12953329809) (lf 112161863352360) (lf 12953329809) (lf 12953329809)) (node (lf 119311441748167) (lf 8265123247394833252438) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 1099005865245966440) (lf 66528440393833) (lf 66528440393833)) (node (lf 3178869) (lf 972875381952970802) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 972875383295377458) (lf 1204359)) (node (lf 100067236438150) (lf 927847081589604392) (lf 100067236438150) (lf 100067236438150)) (node (lf 15034163414) (lf 1004400582565707784) (lf 15034163414) (lf 15034163414)) (node (lf 16846315739) (lf 747672308961034248) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887580933094851559428) (lf 98965710602256) (lf 1098997064119550012) (lf 9887580933094851559428)) (node (lf 11437512784544503578646) (lf 105565196386356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106390194929471084095471648) (lf 1004423673115541524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 134148203560972) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931263069331460) (lf 1080962874132037656) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 680003) (lf 112163609378880) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 1044957721042681906) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457321) (lf 101165002358804) (lf 3457321) (lf 3457321))) (node (node (lf 121506572230805) (lf 900819991501651996) (lf 121506572230805) (lf 121506572230805)) (node (lf 43435743043599) (lf 14631403610) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 1099000917913403462) (lf 8255332403) (lf 8255332403)) (node (lf 3342673) (lf 12348588074) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1543577607) (lf 548904) (lf 108863999754308) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 13691191336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439131) (lf 1099000913752653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 101164197117960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892722831) (lf 13422952464) (lf 1099005860212703300) (lf 13892722831)) (node (lf 105565532897460) (lf 119858847760436) (lf 105565532897460) (lf 105565532897460)) (node (lf 106994141370981130044981282) (lf 122606687060006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 12348915724) (lf 3326211) (lf 3326211))) (node (node (lf 5838659591) (lf 117661166649368) (lf 5838659591) (lf 5838659591)) (node (lf 127007486189767) (lf 8043708263219759530048) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255266859) (lf 14966784108) (lf 8255266859) (lf 8255266859)) (node (lf 3375413) (lf 81371108769812) (lf 3375413) (lf 3375413))) (node (node (lf 1319063) (lf 13423050780) (lf 1319063) (lf 1319063)) (node (lf 1513262256791076880) (lf 1135039061183922288) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727597867061) (lf 127558314950736) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375457) (lf 5369266218) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 79167521751056) (lf 12348915792) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 1135030259721961512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567305453124927516) (lf 14965833740) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007735) (lf 1044909887320522760) (lf 1007735) (lf 1007735))) (node (node (lf 10035389081661512712200) (lf 131951059927056) (lf 1099005860212736104) (lf 10035389081661512712200)) (node (lf 68723839311931) (lf 113261912113206) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 14965768234) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 115454224498700) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 14630469656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1044953874296258696) (lf 117661436018774) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927727) (lf 12818677820) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 909818389160345638) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 927827293198991388) (lf 2214830097) (lf 2214830097)) (node (lf 1089988771729391762) (lf 14362280022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 122610042896472) (lf 8121147507) (lf 8121147507)) (node (lf 3195245) (lf 118754504278058) (lf 3195245) (lf 3195245)))) (node (node (node (lf 109960357789828) (lf 9297861653864642740240) (lf 120952453627964) (lf 109960357789828)) (node (lf 64325524299797) (lf 112161863958574) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135028616763637916) (lf 860278798225293332) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023647) (lf 81369229328396) (lf 2023647) (lf 2023647))) (node (node (lf 14161191059) (lf 1008892084880637976) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 1135017069743407162) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 14966161450) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 747678909252026388) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 112160655343644) (lf 12550627467) (lf 12550627467)) (node (lf 129206509461643) (lf 981902379933450326) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856913489) (lf 127550328922180) (lf 62129856913489) (lf 62129856913489)) (node (lf 3227975) (lf 1098969576328626214) (lf 3227975) (lf 3227975))) (node (node (lf 319523) (lf 109963242799144) (lf 319523) (lf 319523)) (node (lf 135804116164807) (lf 1080981566367072342) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 134155384815724) (lf 66528306077785) (lf 66528306077785)) (node (lf 3252619) (lf 1098976173398392882) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p30221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123425444a7891a129a256c48d0959031619080c4a3a30c948e8519f89ca467a88ec491223944ae181912aa43700d48eb8124a43303b412e91950239485e0ae92158f861bce40286f28e0f1c1c0dd521380660cb2908c11d241f1f3c19645d389c2149426485d28e3b201438e47a98f921ea23a2c8050e8948360bb81a2a417064c7075209843e088400b84c10411481e2e39205865a480e3bb87fca40303b48f451ffa2de1c6a8fec6eb0ff9031602f8509069d030606280c100490cb618c832ca3f7121434e849c87bf0c941ef51f983c20b748fbc169033547d60c080b903b11c0e3b68702a3e7187416a44a1890a12828f8c4ff0a51159e2b3856509a138663e18803900a200a706ce571c1a064c70c497183c2285452782dd12e147be27f8524a3db00d403d51eb8e6e1dba8f4c3190066046c3e7832c87bf16cc1ef51e782ea068a8f2c69f0ca1478e24885ef0686102a1efc10907bd4786529896500d623828efc94500d623124b8c4850d3a12748aa830e91d325c452e806b11d10b5e18082d6a3bb00dc029807aa3b703fc1f051d9a39e474a8ebc01f00f54756248848d083d474e0298224a3a3123c24883daa39f141c281868684bb080c12e4b1393d22c4c16e8b4aa39b0c9407f83dea397187416b4b059672274c16e8b04a39314dc1009138a2971a7c8a543178d460c5a8e3c32507bd1b2e3ed87bd0d951fae27f82208e5f1fac39751c5815e08fa16cc30105b1470e180861d05b147060bb81a8a37f1a2c2df8646a37b022c29b809d236246e28ddc4d90a3915ce2b9856f09a146e6100808b046d12be35284aea36f10542098b8ca36b136419651b38a6e0804045919b046e46c688586cea35f00e409251ad8d1a191a882c31d0a8244148d4432b80620caa8d5c3010b4a16a416a51a98402024c11b432f89ba14dc18c8201011600c411b8725065d1dde3de8776a34f13942e946eb8f7a1baa8d2c58f0b1a1a1a408c319032a44848a487cf8ef21bb63af86ec8c53131c26486288e531424408471585fe1aa40fd83168dbf1aa4256460b8d4619522f2c3bb03da1a64242855b05fa02bc16387bf0f8a20743f887050e5e206c36f87ef234608fc06d80dd0b12162c2778041011600a429b84d5046e1cb439487bd0ffe1aec3e78715002a12fc10c813b0bca06ec33481650c160b628d1c55b05fa02bc11e430d8d220c328d0c4850d320eec24f519f852e46228cec31906571374195519b8116448a8ccc4db0c7a154a8cbc59b01da046c12e91958e6e1b928c9c321092612441a751878d52461a8c8c1571e41463e0ab811aa31b091404a80c907091cde4068736a3170a448c4c0390411461e24681fb095d461605f80e4a307460c85784df21a9460e26d84dd2161460608483e2853f0bec14f517f805a0cac036917d8d8a1dc28bdc4131295454617b9150a2f300b419551778402080c7ca51758486088a8b9c17902ea0e0a1ecc3d9178945c624890f3004a05cc0ec48c987760ed4464515385ee1a648a9915b0ec245be40e872ea2db070c0ea80e4a2d7205437f5169882e04a28a7c5e3229d459e30c861709a145962a18576a2c70bfc18b516189c214928afc61b08da19528aec55b0b15456e2ad820d047d0ebe24980c9075d45662368656a2af12140f79151093e45563b487c78f921f1a8a9c2fb22a307bc188514f85f608342ad823f036e0a828a6c61502de0b32312c3010c4a452e2b28686835b16cc0848270835706ac0de81aca27312fc89c8552a29309f4076811ca25313dc026833a8d8b203c36246b78d6e44a28a3c0d520b545160c384270c5611fa8a1c61d0d0d450634f864ea27f12dc2a7513d8f4a207437751258c76154a891c02901aa02823f0c6af0edd1ade83584d3208a448c3b986b70fc23e9c29b9124a27712fc89cc7dd101a1f3289bc5350a9d44d629b854ea26718f42a851318656154c897c773225b1ffc3f051278c7a1722392d1270e491ae635c87fb0b9144ae2f9814b056544a627190688f0b1e14893c80d0edd44962a7858320b5448e18c832b00623ae2890c4df00660cba88fc0ef023944762f9814b0811446e0f181bb093a1c1440e87be8dd31fa437451198272178488bc1610c0e445637b87c9101104be1ab808082530bec09b85e30542181c3a1881d1001020e097801b0251020604180170101155624684ae8aa315542598550a227196409251118a6a154a887c62505a9443600380052219196607d80f903b10ebe2ba83ae8767124c2ba83b28caf195c3358658a21b166c12e471989260eba360c6c10e311e0e3de87828fd720743f5477b901a1e12357c6af0ef51f5e3bd880d0fad442e40687248f0f1df43c347a38d721e8a3ecc4ed06711ace35987d8a213147425c85c0a20f00a40168ed08efb1acc3be510586da1af439651038aa644063c2880d0fb91e36346858a8e27203c38946bd8d7a1e3287fc6930c051c464068710a1fb1ce487dc7ff0e5143e6277851ca1ef1f1487ac7f10dbd43ce0a28149004943c60a381430049204602f82248bb71d3440e8810861f0bdc18745d58bb613142ea50ef837e071c0d4495592aa2ee42098baea1db05d40bc8386a1d719cc338819f03420762874d0311fce09ec83050e7838207240d450e5a072160c81d50e396c60eec45d432986320ca2870c1ef0619) (ReplayFast.packedGroup 6 0x92969d18f00f54886910849ca5a31bcc3b28310a4ab186c92a52cf86820eb2966c0352597196409552c9898613342eb52c786820ec2962c4e10bad4b0e23784aca58307d4238928ca57f079495ec06b01b94aee187819d25731c043b452358d4248d295bc4e30a514a3e0b4928ea56b05cc0ba8024a51f0b9494752b382f206a2958c4a1242a058a957c66d0cea1952956c55325571b643f252a98356467c32b52a78bd61a1a952c561074116b62d68686a547158411e52a183e6470294fc031014901f602a807ca53b19d4204529b8c36119432a529985d60c322afc2e50abd4a5e33e8244a52b116c347849ea5271f143f790f50f7e45bc057855b22ba1fec11480dca52305a4947c611059d4a3635284aca5170c3c32492898fd21d8a943c7930fa54a1691b8588a507128490a8160a5031acc3ef527f86ca0e8293ec6a108de48ea93dd0f7094149e68b786daa4ef0c3c93ad23302c149ce87882b4a4e302dc1d145e782820fd22afc61102d20be422d868f03c612143df87c10e9a45ac3f482cf059a066c0ce86490c8e441404585370b3603b42a787dd22161cdc387823504ba179c2af87cca4871564921526f861e492406d526d8c9249ae381881882df05bc30a82ce887305bc21c526989fe499e0298222a4cb15ac2c8526389fe088a930c13902c1497e2ac83a0a4bb14241a6525b8392039292cc16b08b2495e3078438a4ab0dc4227525386ea0262928c1f508e212b2927c33d0759493619e83b10cfa102a925c69b061d49263708768a46b11cc91a5247806e0822922c7c70e69490e05883a0a4831384294523f8fde162a3fac76b0fe948f6356876ea47707e42565239806e46d291bd22f094148d60fa84aca4671bdc3b452318ab2162a917c7c70fe548b61268080a457158411f522989fe474a913c4fd0a511b8e06e86e30b1548963d18774a447183c21b52218fd21f0290fd1a1243b43dc06e520783ea15528fac7770e15471601c91b589c608228cbc393071e0dc423d518f809e01440ec518d8d761c2a8bfc1bb0fa51b8e37187f4a2f315a41d8515789be481a25fc7e7097d452e2718362a29315a42c85131867a102a892c0b101b9446e347911988b61272884c1090b6609ca882c64709b619222f2c3010bc94386242911a904b0c64898482389ae4422410c203232d207e18c917e903b0c8c8c6481b882a446240ac02b231d204e26d912490230bdc8ab480f891e47d2406c02d2369201630c914a8fff024c88247fb85fa471236fc48d0dbd0c3617b830c8fe30c648bc47d9806620423e4c31b0fb11ef6019914884b3080c12c431185ee0c4211ec2fd047908ce1008232846f080411b4235840208d224fc485093d0cd618d833486770c6c19d42a185f60a8210cc1ff0431085e0ff8216843707fc10d423f85fa08fa1b6c31d06d9097e101825e84b7080c12d47b585ee4382185c2f706150c2617b83088edb00cc194432786320c9a1e9c31f07a50cde18d833686730c6c19c43cf863e0f3a1e8c31f07a110e624384388743122c1d04435890e10d2382c76d0e091dae3b6876a8eaf1db43ab474b8eda1d2a391c76d0e451be63b686f88dc71db437141bb8f9206ea380c7c90e011e4e3e487928ebf1f243da46e18f921b8237bc7c90ded00563af80148ebb1d7c3ae46d98ebe1b62366c75f0d991cf63af873c8d771ef435d479d8f7a1e7236bc7bd0dad1fbe3f887ee8f231fc43c847338fe21cca38fc7f10e3d1d0640287408f4f20143d347e9902a204a3d8c8150f611d3e40a874e8f9b20743e646bf903a1afa3d7c81d0f5d1e9640e87a48f1f20743c7474d903a1d323a1c81d0e851f9e3f487fa8f771fa43dd47ad8fd21eb23adc7e90eb505c63ff81708f731ffc3dc479b8ffe1e6a3c4c7ff0f111b4e3ff86d28ac7203c2b147ab901e1eaa3ccc80f0f311c3e406870e8d5b203435647a1901a1e82334c8250cd11f5640f86688fa7208c33447d1904219a23e6c81b0cd1158e3f38562897f1f4425f470f8f9a12fa386c7d5097d1c2e3e984be83771c340dd47098e1606ea382c70f03751bee38481ba8d7f1c140dd41718df605c200ac6bf00291aee35d80148d6b1ad400a46b18d620052356c6ad00291bfe0f18485093e1f0440a86ff02d2066c40986110c8e1efc40e874d04fa0b3617c82cc859f0be41674437890e10da1f8c48907e10fce24483f287eb12241fa43a589160e921d1c48b07450dae18e836a86df0c741b74369863a0da21eac31f07a91276242849c8933121424c449b890a126a8fdc1ef23f547ce18091f2895f1234257431785fe0c5a8e5c3012395476e19291daa34307b48d051518d3a45428d4c541235145ce1919172a30316cc8c05121863244828a6c2f9229944a618d9128a21f0c048874245860a0912225c48f08950e26191838887070c8c1c1438186460e021d6c49307590eae24983aa8763124c1d842b186060ac215ac30305690ade18182b687b70c941ed42d586020b52169c30105a50f8e19283e287bb0c941ee434d86420d32206c4910819102e248840a8813124420442af86060aba159c30305650d3e190834e86970c841a5434986420d221c2c32307090e1e191838687c30c941f0440589221012203c491080d12ae24684aa88a3123c228444d891e1132227c48f089d43b619190ec8953)) (q (ReplayFast.packedGroup 6 0x48bc2c5541f8d360c2a91fd23f0ecd0c360f7869d0c1e1154174830d2512191aa0ec491091e164c2cc8c67283703fc1f154198922123c07380ef01da319c62785b307c5505e248848f2821505607e91aea827169c8e8541181fe0f729e3c59b01da0cb43b787790eea1cdc37693c6a81f319c627940d864a4602a05cc61018a311a1a4c055069150264f589e388aa278aa03c62703060b62493c2eb05ca249a886c4df0fee1ff439b8777221a0cb2a02c6910c1e4a2aa01c4dd2745500616d827d2299167e2cf861104bd497602f925ca7ff386430151438d3e450a8cad19504bd4ff696c851aa4b706f492d53fb809a085a9cec08d273943f612f90fd26b94fe627e834aa7ef04749fac6e90da94fce33e8590a7e30f4c006833aa7df44ec9b353ed84fe064c88f444b8c36112a9f5c94b082e2e829f4c08703754f9e06a90d4a7cb019404e53e381aa029a9f0c08d014111de23b817909014f7604693dca7bf13b40218338a7bb14d41b653db84fe449c0c987fd0dd6447a9ecc3d526e21f229ebc2a304494f5630e8650a5fb13bc97e53d3854609c29e8c6ed02354f3e1f28420a79b173c32853cb812e0b62988c5f32621440e046853522060db29e4c17f05a54f1e3f393c584be1ef49e1c2e50b914f0694c86bf0ec14aee0f092baa77f181c4018750a77b03dc2d083d4a7774dbc3e953b9801e097a9dbc5370aa51cf63b5880a8e1b097c39e870c8eb31cdc3ac53b58c06202c9d9c76b06214ec634b8310808b07fc047804500294ebe26184cd0ba11b063608778a75b0b9457a53ab8d5a1b92632d3a70fc6154a620d34b275631cc97a93ad1972316c620827718ca315489393a70ff94ea6180830327514bd6180830305164bd29d6d3ab09be316a9d5c301060631e49d4c5a9051a09ba9d3c77722414e9626484c50a514e8e196912f0a9d4e865258a4f0826243a893c599224d4e7e29b8812a73b10a41b7539b89da160c28d5111814a1164888539980de1b2e365851aa72f14dc67d539589da146a3c3c78706d94e4e2c88252a7234d7c9b6c72d0dae4d82622d36d0d0a19cc2c88c45268e4e3e18282ff22da094a8a9c0b722a54e360c99360a717169c8e353898c7644429c3c2c919c145f6016832d22fa01ba3c1c7830e151e0635c87808e4b1c9419653858e8a1bea9c1c43b07b54e060218070a6ff1b3c04e537d80620cb496e9360a6f7005c9bcc01f02554dde04580a092ab14dc387410792aa2eac083894ca6db4db4622495587ca2554208841512a14dd620b8bf699a3135c13e8cd0a6e70f4c9b8c7a30f014dbe24580b703751ac63be86b099a3166c668536d86060c143f5536b8dae02929b4c4ed06694d9e2c1854ea6c702340524b1585ba0bac58a53518eee0cb2668c5ff0b8d33362d385d0997b0c0c17f82c299730c041818cb5821216cc13a4cb18af2149263fd12d0a991c263998708988b4d8c63f8c4526a219ec18086730386072c6668cbd034632c40c98cb905260a146688651196a18f416489aea6cb0a343285363a6a20a4465c4a9985ba2a629b0c08b01494d7e164935d8a6e46e24c8c991131e0b7c4ce535b89da010c19d434d89fa0d329acc5a101ee0f4a9abc0ff02554d562cd85c6a6a70c0c17f82baa6a30c0c17f82bb19714d3e01b934d89ca08229a5c301060609bc13684c52693006c104534786060c149a2c053043d4d0e2ad8588a6431054990534185f218443e6526f838207240d14b7196e22a6c16f8a9296e30b8c1748aee96df1d0c3b048c38d3607ac93748bd918622f45b783b9118122f61dd83b51179230e4618b71076e2e2a99fc99315560b9454945ad8b6216b299ec6110c914cee05b92a4a67307c40d45337808200b40389335a2fa0ca2999c5e102721a540f4815d0dde1bdc3d2880907ea181c198850d06b94cc60c1862708994cbe05c80bb00494b0e35092c2a65b4924188532b82d2184416646df83f61b7a994c5f1056d4c9e3478455093d4c960fa84aaa64707e42aa5321827217841f9531f88b62952296c16905ca14b2936c2e524d914b629692908e971d2c3e5531da1e2009413182b2a637392c0ab8f2aa63304dc2f182a0a62f10545ed5315928246dc5c05313832e066474052318a2e48c2988c14b08194a0e0f49282970b07a40b0493fa6222e1420b893ea62310442098944a61f1784301530d82e6068a083c41712a9040e083810303b14c2e34a81e9082e4a0a984c1e7061b0ba41865307860205dc0ec52c7818e15a4963530582ee0b62981cbcb076e2382980c57501920ec2978c4df065a480c2e052538186494a974c14125e118563a787628873185421c474983d6468c34d916f0ec20c42296d2e9033914ae29584c10a591b6e0a085e903761d2414f415183da121406e86db21ea1afc3e2815109414bfe37d86f302b14bf60208218a5f7044c0ee819a8de31d3c37852f982860aba3c8c7910f894bde12b914ca5eb03f413652f38296102a978c5e9053d4bae1b892ea8f2b1c143ca52ef828217a48bf52ed82fa0762975c66b0cde113c0e48718962f18443078b16a5d31c043aa526d82d21844936819ca5cf1bcc37d46ff88b61bfa972c1c9089d4b8e375872ca5c300c419692df81424b7636c8778a5b708dc02086bb0e594b663598770a51b07d494652d7a4ea0c4296ac035231e) (ReplayFast.packedGroup 6 0x30242488483091e10a42178c99064a460464282030b3603c42fb85fb0e1e14e41b387d30f520f241f883f300960ce21e4c48d0922124c5e7845713b10e86248849309de13b464080c5192103c62cd85c10c7e322a059ccaf193e167c2468c9d0bfe365c5f6845713d1004e42883330b3e194ca0b80130632136401880b301e236946d88599065a1dbc0c8870f040233b20c8c491092613bc2768cc5018a363a078c0310b3e136418c9417011a0644078880d0ede1de43b9877b0db244b41b78d5b1ba50646018939d027b1e1419640f18b3e1364a0b8c3306920cb46c9876f0ef60db41cb8db4816721441998653002600c42cf84d90632505c207848d0906123c24980b318223694046832d0ede1de43ba86d90fce1eec0788c330692364c09e804700960e346da8397172a2e5c4a48431092e1afc0adc6ef02c104f6a0b83491b261abc6d2808d1bae12f425d84b70d5a0cec3e480e7027a0d9c31a40f1a82e03c406a8db481e300c426c832d0ef21b6404f81991aa502ce25d84b710a20ccc32980130062167c26c84910906124c196876f0ef21e8436c86bd181e36c40ad8c3101664ef41e783d5001e003407880f5079215741f58cc5018a0fb40698191019e02820c8c7950741034e018819101a6027a1f6c1d7038a03541c680e506ba22ea1f5c76f0e2200c411492fd042e328c05b86da8793123c2498d088167303c01884d9065a1dc4359876f0e221abc25b84910906124c309842d01664f7c6c780c5198a010411492fd042e4cdc28e917d0a36178c2ad81370bf6033c069917e8167303c2078483016612341c68ba08167157421686130062136419687750fce1de436c876f0f421abc25d84550b8217dc2fd87cd0fa61efc3c980b3074a0f241f68d12816706c4059878b09410f263c981bb092e0e820adc3330d7a36c460788510ca6004c018859f09b20cb43ba87e70ede1e8435784bd097612dc18c84831766184c21683491b1e056c2ae8d1307920fac1f680b5071a34cc22a85c10bf61f4c0dd84971b4534ce2468ba08df31be43344d13897612dc9f8478b8062115c3c5415b8692363c0318c0f081e12342418493066a0ce41f68047071a368c5cb8949092e4b9c0ad43498922124c1a44bb38062136419687790db21dbc3d0848f09264ef41ea8d13001e039c5d98d09871a2e525d9c035091a123c6998287071a368c0928bb3129f061c3c5c3b7013d18d6046840f091a123c03180350c6a17dc1c68bb3129e4c2c0af83970dde1e941fa46358b82171c31a8277024a061c04f845f0e170edc05881ed24f6037235ec33310a2004c018859f09b20cb43b787a1097610a41ea80e7286607140e686bd035246ba35ec28b05223422009d4170b3e35bc6c68d7709ae16646d380130a6a361a009c429063a4e743c586bd0f461c2c00983d49b4f124424984ef09da33040628d6c994706440698ca3013d194e42883330b3e194c6b78d8d1af617fc6cb8429282e35da6cbc48f17cd194e19988510b3e1364018832d0ee644b46cb86530bfe369c9c48ddea22312442498cc9018a36526cbcdb10ca635048888d97098a462aa1ec0352837014c03f51119bca1234248848f1bae10a45f1841117b136a6248849319a603146cf4d978922123ca0d46538cf219c4246848f17ce2fb422a865317e9332e07e827290a30e442cf86830ce237ac6dd85910b062e8a1e3c491092613bc2768ccb018a365a199cda9287a35f41c680310b3e1364a098dcb011a0c74248848f09262e745cf8b9110a20cb41e383c906ce1dbc356870f00760ccc8884da99b5250f61c6848d038a07342478b9f1742115c0d489caa86b1904645543388524ef2948c6b30a31444627391931b2d37662d480fd051e09ca6adc08d22212e0e9b092dd23391f4640187d092b32e041da8b828b3f167c8cf8958994750940374c7198e21234248929117bd31c624684911825256663891d51bb2356c4ac848d092207140e68ca30346064c4f0841313c94c5e02684f7067136062cc91fd223d167e2cf8d80a523104c5f64dfb819a01ea6fac491091e0f748e8801f0992464a3c4c78927b9167e2cf803118e1373e0f48d1f8d2a127470c86068b3f256424684910b3e47546ec8c13882e4c5a3dbc0fd007204aa2cfcdfb0b3e166426f832d0eea1f9c2e08df50c7a356a3abc1870105167ea1a8dfb09be0cb43ba87e70ede1cdc3bc895918261244241848f1b9e0c948c08d1f286601162cd86ed09be0c6413e87bd01da17242e381dd02d6167c12f825d08b210dc17281370f661edc3a287570e0a4c640229290a6eb1234248848f082a4dd2a1ac491091e12345ec841f286950ee02a91928d731ae43ba54398c5611eca1bc187014950d6246848f17c637642088be6a867505c65153d1a7a21de25f4c48d091e27ac5f4845717dd50c62d48272873f18ac23d439d87da0fac1cf839d22fd50be1da8952a85b25844ab83b512c502d605980b50d5925664ac848d0922107c6ec896508222582322d2890c8950ae248848f281947f68fe85c8a85319e43388654a54716a42ec4dbf838a07340d44969816e4a8a4acc6830ce216444ac8dbe86930d4c1a44959891a1244249895912d20ed44b554278f9e045a3d5c7ab0ee1509636986c6a8471a6c2ac81eb077248fe91f8310a8431a641dd91a1245f))) (q (q (ReplayFast.packedGroup 6 0x369c19687790d9a14f48c9878586be24f229ec3ed005600ec03680cd23c112f62ef84ed09de12f4309853d0df209e465f453d8c7214342498491018a103c03183ed02ae0d7c48444bd89da13bc275863909da13bc37c8157097a36a42ff8912897b18e437c84ef09da055c2d4853d021a07140e684bd0346064c479453d89de13b42ef827709ce1244249853d0e07330c151c2a304e2007c9eb46f98a1a0fb2309c4910926184a31cc4ed09de18e236dc1970c7e360235ec29b05463444076825c8ca700cc196876f0e6e03b412e931923d1177e27684ef0bbe18e68ea91108bbf31c427684ef0bbe36a42ff89648c63330c02993d68bbf13b427786312826177a318cda70a1a18c41f6463598fe1dca318c4b101de31c48f446139a22031465b45df8922124c66380c51b251706272828d248d152e2488493185e031460d453d818a32fa275c491092634c40628cba897b1244249940a892f3264a068c8487db001c62184970b3e0fb463084ed18ee135463b8c7d097a5074a0b8c67063e472462544978792314a1f6cc5318ee167c1f684930922031462384d5282e319c18f941d092e1fdc25e85c10bfe475463544bd8c7a316224bc4ef0862312a23ec6af225110c610084d512a90fb61e48c7c879b03f41458273098a08221e3c15d24660c3a092c0f70b421c32025c1990149001e2cf8125000e012c2cf8125000e320c64f8c8f0a6e135401883c68097320c26a8c8f0062012a1e3d43510490d9e22c845b17c5001e2cf812509aa505c218847d0b3e001c09283c708620f341b384d500620cb43b886b30eea1f9c8cf8d050bfe17041f684b70a9214621f6c4d500620cb43b9912d07d90d9e2cf812509aa00c400383c7065a1dcc89687790db21dbc88583190862114c241848f0402022c29b836726ba028441293610a9e1c3c17c82c7162e05a417281df0af61604275819b0e0619a2218d41709aa12ec2c9849700620cb43b7910b086216642d0919f1a52341407e828b26ba0b1c139443189aa00c41968773225a4d9c6da43cda82e10c424b84bd079a33ca25ec599233e0f346824497a82e19e40e68d770b3216846c68d0f05b23762218d41709aa10c423ecce51b4e35dc1008537063e4fbc6b94431879a475467b43cd80621354025c32d0a6e022c018804a878f167c26a83cd078e33e46728319282e33cc19587750fce11f42cc843088fb467c68244318c7617021e3c59f282e0f1c218919f1b1910c62cf9417078e11f426a84310b26125c6eb85a1065e34a416380fd051609ca24bc4e5052e50a42ec447d8b3e13bc276919f1b5110c618c8537040211f21e3c537040213542188319085e0f1c6e5859908fb47d419544318a6e080426a8d771b4e11f46be43cd8b3e1354a0b8431079a33946bb8da71afa3634100853708fb0c7c31d859922710f3626a836500620cb43bc87730db244b41e68cf91a0a336c148848f0926204c2978389010a008c0528187235d10c614b94290ba90f360188431079a14dc045803109aa1234241848f092620941b3832d0c7218c42ef876f0ef21dcc88586d9225a4d7411a936126ee4d9c2a782f908b2116c057857b17a24a1c95243cd879a37ba218c031282e10bc6e5859906cd10be18c939f225e0caa1e6c2970a6e135441283670c56164c8d343c989ca462a1b3c5370402135418c832d0ede1dcc387912d0a1e153a092c59f1956049426b836686df1dbc1964367a33e37fa092c3c90b3e001c1e68cab0ede505c6e9831f19fe08041b3848f0926467c6ff85990e1e14bc1c4802306de1de436c803902490d9e248849309de13b41b3442d8ef21b649bb4125a6c2061c09243f184ee020a1f6d36719e10fae1cb931686db0b849e14191a5ba0292025c48d091e0fb2009d2910ee1002601a91d70255001e025859f06da1354a0b80071b4a06441f540078026012c1b68535011a505c00480070b3e1354246848f065a0fb63bc87730db244b40528553073f061c1cf40098b3e13546b78da71aee0c748cf8d8d0b3235240048ce4842f13bc0208229042d0fae18f919f1b6235346768599001318f48e44007806235bc018836d0a6a0024003859f09aa505c6d38d77233e36342cc91390c7a35221b6c36d079300c46c3436d879230e41b68daf06de023418e83eb0ede1de436c803907da50dc09643ed81ce03f435682031a490fae1b780390412134c1e6c32d1b0d0f266d7803506de4de42cf8035011a01ec06680a10db21de46c383a189b20cb21b7c2911a7d0db62488493008601041b3cd9b018a333a199c1ef0d3a0c448aa91fa82774b7419640f188221462025c04b191d02ce35683cd0e1d012e649859f09b200c41968cab0a6a02cc315804a81a7475464e40b38ee644b426c85350a96160c64b404b8026324c2cf803109b20cb43b7877b011a0db43bc86d90d0619c4246848f0b22325c1c7858308fa253c5db40138b3e12440e281cd0906124c1998013193e324c60481a5195e0c7404684d7191e00c4196876f0ef21dc4388877b0d9a1b6435980b3081e0e84025836f097a14e429e80f1192203141a48c811832010406982290d5a46ec0388219027617dc2fd86f902b903c66578c9f191e135c018832d0ede1dec04681c5039a0694207804b06d60e5c64b404b8742135c018832d0eea1f9c3b786af063a) (ReplayFast.packedGroup 6 0x1a54a2554738f521da249dc3b51275372e1348dcaa8e30f5c2da546f83da0edc250447388e61952979c4c9099a15da935c1dd061e1d943b486f30e024bca8dfc19b24d646fa3acc75905e551b615982b1028e088aa32c68f0226116ca32546b8d16078ca3144cf899e15da092c203024951a690a849ca8cf098416b546385da518aa32c1dd093a1f0c3e086f322d64bce979815ca8c7116c2df944ba8961272a30c4f90a49517e3428683033e048c99781d8a8bb13e42914bb38ae22ecaa2dc26905ad516634286830cb2049aa2bc2930ca15156204840502920d2aa29c32506421012a28c2650565513e2d384088cb71e9440086068c1343cc20546058c12196c302544d8b7e2952a25c7c30f82200c3f486032893197c8df544788a2071c20654458b7e2462a21c13924ed50fea1f8a8aa88316fc500543f8b7e298a910d221267950de0a5880e94fb077440d4a7794fa0edc53b54358046007c0655433883a12baa0ec14b056d502e0fd92c2a81308340944cc1892a33029ffc9e702262b0a506c137027228329fec1e903ca22429fdc11313d144f689e81608f6b116c17587b4a7e3107464f53ef826e4a0a9f6c26123954f8e09b829e87eb17841fa53db8d3212829e6c13702b94c6698c86eea787119422753bd867a15da973d2e702b94eae08281d8a22f178c09b9116a73f44540b050718c8218f4838539d8c5a1f329cdc18302f60f829c6c4170d2a4e260b091150c054de60a582b4a6df13dc9fd5367837e102a995c1bf0aa94c663a182a08f631ec43b152fd82060f820b1c6770cde4f320afc163035e057a979c1b503351bfe34786fea5b346ec96c832697ff300c4ba841317fd4bb634b9276a563114c1c952a5876a224293bc1e724ed4a66028840c8c9f11a43275217a42e2fc294ac05f04452dbe34b81e716dd4a460f39287861e49ee39e8606a4ab2d243da8beaa42f258c20b8beaa3f716fc9ff84a0a3b316fc5f9417182e21ad2678ccf11279474e34585bf0c0546de00c801d00fd46be2f1813722fd464e0298051056d460634a81e9082e12828b4c6c11ad9456e30787cca28710549304b6fa6322dbc1875127a42e12823dad1fb22aa1ed2140c2550501029e2f186068147029c00180a2a2230a1c0d14defa3ea44826ecc35500aa4fe26e5c17705ad37263e886068fdb200c3f64db5a75604726d8c1f1034536be019859b22ad36a62cd80ed04bd369e9fe832c9b4b047400780a49b4703b412e4125863e04926cbc1e92561209626e88248097022c0254d8f84fe449a6c3c4db27b535de01493e29ae713549b346ff85c61bfa6b7d34723b1208613e8820903b0c1440e445783c6115a6b6c4d92425356e18091429a6700bc9f64d1380620cb2684c4d5273533fe17e936e99e3105c5bd4ced85fa456a673c69522d13396148935299a708a497e4ccf85ca4caa664c1e12531331e0f19294998b11a492a432b86320caa3dac69d0f69330e26c87f0998328d41db8a3a997f022c29b82349977137c1964ca388760e1a64fc5f325e5327627c84fb0d0d325e2d482890bad0a7e2f1829e8747127c3c883a2992707d42544c7f838e06fc0d24c718a860e22625c46b07c1311e02c81d8874b02dc2b083a4983716b41394c11892602fc0ec4c0f83ce057222bc457093930260f081eb03ce2172428c41110a12f464db8a9f022624ca5d9c56d09a112b6231837125d612b40de81c1089e19dc38c48118d3a20425cac0b1077215641d14b1782d20b8434a81e308ae12743e187bf0f82200c3a6916b0c12453413e819a93b3123c976494f83e24612489c1f322c523ce2ac942090a31a5498748138f961dac8a8480d872e2e6212ec59b04b9168628685a107d91e161f393588c73292c2088a4e8b4316848ea836f066214341ac863900a618c601b807e8b4318c48ea836f09b200cc19687790db21bb43b78331091a1244286835f0f0a504c2d091b716e516868ea8dc91a7618e41b7831b09d60a4c00d85a10b524f4a3c2d1d506de0cc428687848c6318c4a098d768c630dbc8ea8d7b07ce12445b9863106dd1e565218a4f076a29423c5d40913c91c0e3e7811c8b431cdc25887031a16358c66f85a108611c0e07780330e06168413c825f023a0b240c98c4a8e0700cc627938d19a91be63d288008db74d7c67944eb89ca13aa35ecbc917d60edc46f46398c7247546644639998214341f6850d0db6136431c836f09220cb43ba87e70d7a331c1f38b728d7b124424786bc8db700cc1f646bd864a4604a098cb719a2334a31cc36f081e18c6198850d06b1184e27282930bad152e328847a897b09fc36d436f8a1a0fb41b791d5097913ae1498208897b152c888815706c624f21b7c36f097a13042758293248d14f608683ec86df36a41b78349222217fc638896486df36a426b84bd098214341f6924704ee13ac14286130b3603b46a58d6d00660dbc39b825f0592339a25ec4bd0c2614f427544bda876330c02981d30cfe095425e82b3044912f6a1d8cc323a61be42ef8da904fa177c6d484d70979177e149934e897b330c2cd86bd0e761ddc9098d6c8963143427384ef09da12c42a5943b097a0fb229ed43b0c6112f627784ed0962152c2ef827709ce491c9a784c51b5209f427587030c2512c625884e70a1a018c31c840f097a144c1f6802b02ae)) (q (ReplayFast.packedGroup 6 0x52ae2c185510fc61e741e18333169152061178b038e3a1d924e8cb3716060b744e8497f92fe284c16e8a1ca8131a4ca04545d8a860e02a2cc3b51796105c4ab457789f215da37ac71f0de94eae8ed846d17fd481628b8beca36700d4a2c518582c248cc1844f6f80a653b25e9c45d0f731ee43b94aed8cee52ac9e593aa94fb145c53e417f82fe0b6204fc00f013d086e026821a959f137c01992050b9502f612880bc8fcb1b643f28550817b02f457680bd246a515c05e8249120e52045e9945d049a2b3c93e8f6f230a4d9492d906923962de457e90e505ba2cc28c2c0bd17a649f44de4f6f97a602f493e8a2897a702f40fc8249120e520420e946101ca02eca4b835c95db19bc991490783f2461205ec9070cee19bc05e81630ca251742128cf128ae2bb2567c6770cde194412494ed0a06016c5674aeda982092456785031edd02f60b186770cde1944a308aed297a17342db8907049a19f4a60925b049202f41b089b90a024a54a6d8acf26ca41a45d991b32396485ca3a94cb0d3643943b2880317a625c4a6185170bc61802a61c9e905ba2c6a5e9c3b512ae105c5894aeda98619dc3378651083e058ca3085cd120e0934124949128ae54042818bb320d22bae5a394e116912a3e57594cb0d361d843b3916f0fde162c28b8a8f15da2f4c05b8cecaa03052c56754c3881e058c33b866f0ca2518432a84530b6e241c12694c124b6092405e89b90666515c5678aeb0a064d948e58e8120d1140e281822095d7300ca618aea9d0343944b894c317d92b3e33e828d05651fd63fa94ca92e3268c16e8ace920f241c33b866f28ae25c43289365052e33c47238eb9206a41ac7f48fa71e4a3a04a7fc1932721241ea2b94f912e252f4a6886770cde19542299365049a496c05e82d923661e548188907142d46ce7238eb9206a41ac7f48fa720b60b248d949718cee19bc126865508a6496c05e82d9081e25c2a7ec26123e528964878a53082e293a483c811120e105c51254db8512536aa7dc5350a6e3e8aa7cc4e328c14d9633b866f26c9515e33b866f28ad53de50e88111475517e8cd91b1197d132e7b48229207102f60f894c124b603948c28db1035202f4265945ea99328ac51783b514611fd63fa94c8a9eb02f407245898b12492a49dc93b12854a169428b648b131fd42c454f38296107a0fbc1f7062d4636026918ca9e32e8c5d083b5172153be07791e8a9db140c11151758a0645d2a75c02d22ad53a6234818492e3260c4b88a20a9cf003403654e5881a107aa71cb4729c30ed459e54df8b321722a6ec5172969536e15b82c2a9b3058c2e68566942f288c4c282dd142d41a682e8f6d045239127b7cf6f20d208a472350b589aa137485a4f85808601047c254d780624ab2a6ac03322ad04262d98108a97700bc956c53701164ab405049b9a97626e2a68c6770cde19440b194d0a9a719dc3378654a9a317345d954cf8d3248baa2fc12128bd2b6e56d8952a91b079ca655475969651d449949b9a91a26e2a5ac697296a0c42a66c10307b94a1e0f385e1250d2dce49e8b7316f511ce33b866f08e54bf60f781e712812b5656a94c317191a0e342868325f92c865938b211651532e34d8310a50b0ed45ad45898d361622590c3b516411fb634c92848b0f1fb42c354c98d36161aa63cbdf08262592a62c3710759530e34b85e3276951eea3d8960a98306fc0e780e4a97f0d74a4a8362a97b0c841af54bba91a079c0f088fe886f183c0b58459086d4eae9d58274a97319dc337865102c617342b953bd8a024ef28fdc69523f522e643688b8853f0a7c0da82cc95e30b8c57853098b7e52d498454b788de0e4aa5ac73d0c094e7e88493108433013410c511982724e7c9874af985d22be2453c6770cde11d432a486f8d16105c88c486d90da21bc17288a68bb7176c94754b3867a10324ddc2e105c626ea8dfc2ed237d21b616f82eb10d9512639e930ea3a751248e954b183ce077443754afa0ba17fc83054ad83de128257cc2e315f152ae9d58024a95319dca4281630acd042608483e0a8f30984a3c82d6a6cf4d9c2aa43a38d1e0e8aa53c5bf11c5529633b866f0ca133c66788b76a9470b8c4d354a18242068aa23c6770cfa511aa4fd0611e4609fc818493b92762502976c2e115dd2b6e59b89d116062b6c16e92eca443116c910549d84c24f22888c17722220b5a976c13725d94eae342868302024eaa9c6c1e92719526e34b830ea9230c84a484bff81fe049a5fec2df134d25ae5ff8bfd12d625ba5fec417082a2ff24b5c41112d552661fb835ca92f14041a75495867a107aa49c6770cde184c32854918646132c05f83ac901b40bc406902c8fff414c81d90571f563fb41cb82c90ffd2d5634a869716a9196e32d9320a50f1a5c943548f81760182740c02900563a02948c69725212ba62f085e315d152360f781e303d223e25b9c41516e552062609480a91709e47f75489a07a3c7c13e8fe2a90f4fec4b25315a88a259a49fc93f262952162e691e48c13514c30449af85b60b9c17489ae9f0713bc7c149b9926a07744dc5483966e2cd41da8b2ea903130c2bb44cfa356469a265c4cb099d51fe2d491a699833304444547d802e0064065547b88222572a3cc1c7056551de0118126a8eb105c5a345db8bb64cf28dfc60f08b205ac8df544b8b7e) (ReplayFast.packedGroup 6 0x32b63b787710d5e1e6420d8c3d1ba236646ee83f707b60e2e2458489182a0e2c63dc371178530f624584850b060ef260ac48917391eae1b48335098a134c24584850f5600c420c8b81065a1dbc3b886af0ef61e6420d836b077a160c6e88d991b5a377421d83f707b51eae60a83688833122424285ff064e1eac20c4c1589a6122c2428c750b062dfc1de445d883a461a1b5c48b090e0daa1b4c33509a6305427183270ede1dd43bd87a10f760da41e7845d1b5637346f3843b0916121c244848516ea2f145ec8be3067a10741ac4c1589c637ca5c0c32d244a0f3e24384890b320f3a5bfd395064d2d86a5e812688bb121c242845c8f5b121c24485990f5a467222ec63b08b91eb691283ce866b0cd46c543698916121c29a83688837122c2449368866b31ec656848b0912121419a8de30eda1dbc3ba87710d5e1eb43cc841b077e055c61e8d030a4f033419bc03700f50cd663d8cad0066541c19a848b091212143b787710d5e1e641de8b611bf20d441ab8336866b31ec6568033091612142938de3066a134c19687710f320ef42bc8b7f0a5637e25bfc485091631ec65680330a4e378c19a84d3065a1dc43cc83bd16c3160c6fe452798f632b42458489090a1db43ba87710f5a1e6420d83bf02ae03340408c3c866b31ec6568033090e121419a8ded06521dd43dd845f032e359a19acc7b195a543c6ea8c150916121c24484852a221dbc3b886af0f320ef42bc8dfd0b0637e45b083351b3a0fdc5c0846316fd0cd62458489066a139c2934b61890e120c2428b6116c610f4251941486d702341b5551198f632b40199506aa1f00cc194922507a1543602a863087a3121c24480ef07a131ee63d8d8aaa17121c2428be2aa131a942534d278d4a452219bcc3d1b3a010c19b4d038916122401d8055066e367263dcc7b2a1230f4018848b090a37f48ce876f0ee2442c3cc83bd0b0637e491c828b1ace340c9af8d26aa1300c4245848501aa0efc3cc87712a0f46746fe416da216024411b816d0d59541623a8656aa0700a4037454d8c7a136c2a645a1816e1682a80d2470982499a45dc8bb16c60edc5ad4723841a1c8c0534c1183ca01ac40d44018802304248bc05f2a01226e48b806b11355406284834aa9c317bc20554db898e130c29454d996fa2a942df8b7aa9af25f403588faa9a316bc2d58686a99f17ac34385af081951be27f8224a89324e445d806b14514f6606a87f107864e563cd87728b4b16942d18686a46707ac915c69728920c4269dc1210246030269cc0b72455167669d8d3903b115fe2b0820d0ff510ae34e81ef06221d9440185e10c0e1da43e384a1027248cc2f0869d03de121417b83b50afe0ccc18887650ec21bcc3d387cd181e0fd4990859d085603bc02193d88faf1d943b487a70f8e0fd4a3793950fae1f22a3fc1eb28fd52ee0f580b10d3615641dc86e2a963178420a8606a9570cf48989491839e0ec2a42c1eb00d651fe99680dca8bb01ac919cb85246645421fac139082a0fd2a2bd233299501ce34c80728f730cf4980472f8a2e1a4c057915d0e5e33b203ac6630b1501ce0f683bb0941000603a800100e5118689087b908c1514626f87bd0b3647f2a26c5050d0d505664e8522a7875134529537989860e22999cb7126654a5e94b82b6a6cb11c4649533b83d60c3a999cb2d05b62bfa2d0c5612676168411f52fda65a036a461c3b9118549ee93d8310a55307040e48db12942048c99752998cee19ac2c852958a3e14848b3472390161c8c116527184ee0b0239ac2c5056516863c98734823f16842cf4119823e001408c4a2789fa0d54293497985be25e2507c97b144e0b945074d8f89b6363a6c3c02f1b0d46ce0f294b0a2cb0a34a3f4b558d262d527f6c28b28293a0630d93c29b97185ca424aed8bda514256dc56124e12b560168cba951f18846e5470d8be64de2341c509252902ce18f80b2873b122c1ce41f784061c320b1c411266502f623a92a88043058c05e86770cde194432a84530b6e2a3ca2b81f70cfa4c8c678803726ca01fc8c980212952534482d8b2125fa0ccc56a44f98cee19bc27c86830ca12a3e05e8163297a19dc337867d0ca219542e6842508ca10841f08631114f015494c47ff871e11e2341c5cf0a5111cea6793da82c7058c190c25129f1058ea2b86770cde194414b93650b9a058c23993230c5603341ac83210a020924a6c94d109a24594297910f071e1a0c74084d52976535c41285830062485c75c46839fda3eac81d82c9160111ce05e807701c645d4070835306ae103ca2b807903ee18ac06686770cde19f412882490ca21954a4885cd08a611cc93e88a7071e11a420f91b30d064de42068aed038e472c3ff8e8109aa52aca6b47ff9f563cac81d8fed1d7e0b240c989aa88e719dc33786510b9a0944124949102c602f403b80e322ea03841a98357081e515c03c81f700c60334342867d26ca0a5c5d982b10ffe11cc8f39171083d1ffe8f9866f0cee195422986510b6e18ac2ab8adb16620ccc547846528ba1ffc740858309aa535a740d04709ba536a3ffc7ff20bd2a3e59889b91d022a3c51d54d79d6e3e94a6b9042a9b73af47d494d7208d52ee7598f9f29763c82a63c6950939530e897832695b72b6c5de442d885a0cb2a5ec01b003e01faa3dcc13298e2fb2609cc1328f5)))) (q (q (q (ReplayFast.packedGroup 6 0xee45cb43d5a6ee33e21d4d12d22690df696f87f086d30f9c9ad429f9a26480ca6f42838b320f5212bc2570c2216fc14f873f05050c960fa84ae853f1d0c3a6829e837301cc8aa94ca834f05e40fa8467034d06ce0d9848b090e2f140d9848b03720e4c5c841b9837206cc63d41b983662e020c0c18117c506ce0d987ab037231742268451090a0c941b88b62864b06cc22687ab03723174242838f16c506e62268489090a2fec22841b3889a11443d5866f0cd606cc1b883ab07520fdc20f41b3864a1eac207844d07b612145dc81b30ba21a8c34f8b35176e2dfc28b8a3a83671eac3378489090a11345d5864507ee11441d5837d064a2ee442a840f07b619940d981b90cba13041b44645889a1eac336866f0c3f109420f833d0c3d113622683250f5611443548857083a103c25685b70cca06cc32e8b67276a2c7a226c451095a1eac35486a10d4a0c942db8661036619742448a57164a2eb45998bb1089a114c23389cd05d630aa226c3250b6e19840d9865d0912324c4e682eb089a1914a4d4b2594ae11442568489175d295e3d58451095a31745ae4623a256042488e44518c460f6c3d583250b6e199424381b303721974244848514ae2fdc5c3833d18ba103c3018451101617443b583110d462d4a52bc62309121eac3528487164a2fe43548b4f089a0c945c484e11be6145c52b4b258f561aa431183250b6e1994243865d176a103c20e860310161dac59281b30cba0c425dac7ab090e31745ba444d864a16dc33281b30cba160c2264b898f561a841ed85d10649188e5e186230f56121c5da8c5d171130560fc84a8976b1eac24384a307262ed21edcc1507b61eea615c6472512526a1edc7ab182a0c942d3866f0cda0f6c30f4c158f560c94335866f0b4e0ea41b88c1487530eac1d48718982b30543d583250b4e19bc335866d0c3e0cf41d4871906e22d7230fc61f07612f6e0898ac08f5712143d58bdb18560dc45d04c2b890a0e3c5d04bdbaa161eae61587ab0aaa06fc0e0924d090e2f6c5ba4c75867a2ea23d5c41d090e2dd425687aa9857121c244885717b1300615c871497f72eac1b8838e979f060c31382d6903320643b5830e9787121c2448bfa8c47121c2428c0088a316dc270835906ba103c031938912d9113618883d78e7a18021b4cb630b6e254426884e106ba018c9c4433589c21742192cc2b064a0cd42268555038607040df8623094e118c5e183690906214c5e784510cfa2ecc1eb840888a3106434387190bd61142615c3250c460cd42268c7b094d11365e183250c460cd41b4848b0cda19aca298c2b18ea328c25481bd037e113c22691e307ae13441bb8b909947188c1928c2b18f7122c2318b9098eb30ac2458b6a98570cd45e18c2b18bb19bc33694aa979f13241a38bce98570c943118bdb895a2d725e1c48b09122f0c311832510af12b460a43259702215c244848518560c945c083350912121462e43259702188c19a8369091212141928bdb1702215c244848518552f6e5ed83d7179d31765d48bda98570cf45ed4be382fa00925e7cbb307560ec41be81cf29c21342228c37d09a10ea60e483a908a12ea62038405039e19f41d84b9f867a2dd25a2d2b9061d0f6e19e83da8c4712242438bd9066a542c1ed8b45067a188a5a2c48b090e2d140df81c1081619f41d88bc4968b1554336866f08165244311c48b090e2f1230fc1cf08190e2e1d583ad0cee4b9219ac36907160cd4311861f10af12145bb461f8916121c2428bc717c6215c19e861f288e0f5c5d94623866a12242428bda866b0cd43dd83350912188c2568b9c8c47122c2448bc28c3f0eac38c83f7068e072420c8450866b1074243833516ea118c5ae44198c3e188c2684335866a103c20e86df17510e2e1c58b4508322e7a5d4cb7b0cca06cc32e927b16452e7e242838b17412d1660a838b891612245a28c7b07152e062458485178d2d161c58b45090a0dc42458bc6968b0e2c1b8848b083a2daa1c5c38b066a542c36f840f0cca121c0d9865d17ce49ec5a24b7f8cca06cc32e86070e7a532a3cfc0bf07610e2e243848907161e7c5ec848b091212142318371179d1e7e1c58c1487b7121c5ba438b8716121c2428be3083a2dd21c5c3db0716106620e8b5c87170e2c1edc48b090a118c1b88bc6879f0064a3b43bd89f617ac268438b890a2e821b5c3f70876328c26683da866b0cd41b5838b18ba10641e7833506d60e2c2c1848b090a0ef43cf86d918561f6e1a9950c8f3709243414419866a0dac1c58d6b06d6160c24584850f350f3e19a836b0b06135c2458485079e17fc1de87990f3a1f7c3ed913f0a310f3e19a836b1af20e2e26b8b7e86d70cd41b584d71b0a10646ee8489090a0c9c3b786af0f42106c1e78d991ba20fdc3dd838b08c62f6a3ddc48709122f6222fc7bb08bd0dae19a84d7090e12246c28c750062106409e8b81065a37746d68dd10ede0dac3578de9083610ec6cc83f717511eae24287aa86d7135c20c848708a60c9c60a8cad07ae2e7a09ec031027a0daa6bfd3950659340e35093228f37106c3bf879b0779338e00f812686d30da46c28335091612142718d7f0b060ef43cc87df2266351a615cc2b2336338a61ec01900f51eae60a8b5d083a2e821b4c335098a134c1b487ab08320c9c3b78cad0f420f3a5bfcb7f1879) (ReplayFast.packedGroup 6 0x48fe28b923ea713118c1c45387839e09122c4c1eb0b114e1622c8646a6db079403581588adf15bc1225369882e512a6eec6750cda377416b532b8d2a029a92ec3f724b91be6a5886f907e94b7e01992dea62b2b041dd889ea5cb00cc07792dfa84e0cb2968c2e913a9114627b8450a57718f495cc537254f00b44124aa385ca2a8a944cec7211a0654799528398ba452293fd27f05d20b9c4f5527f958e0bac4cc527998120c2291fc69b247d492692d81a2a45f079ca2b8c0ea3eb1a748fa521d837e458a90ac2f702d64f02907c68f093937be35186508b7b16f42dc8deea3ef18748f25131891644c28fac8132959449e0f491269ba30ed46e8518d89b235b427691f48f934854a63478189ae1e043e4515b83da48728aac6a7122544fe1058d38a27b0b948fb51318ac24eea2c4c5590b1124961758924978701ac5e14dfd83c205ac0cd46478c1e1a4432346158c2a333a6fcc4070cda4caa6f9c1cd0d0d214e0bb82d286470c8c1c788529533461c24049af953226ba6f6c5e507764a4a5dac26105620abc33a8bb48e4b00c43928cbe9bd713742a7912f0fe1086627b82189bd319d43284de7815e378e0f680da8dc71a4c05883b90ab2145c3714de188264a0a6eec1bd22c5376e0f983169bab1a4c28b8c109ba315643f64dcd8ad20eaa1d9c0c907651d2e0f4886f0e964f8a54cc2eb132126be4c889af1531111634384451935371e17285da9b774e541e04dad812e0e225c2c417026e2e126d5c9e716922fac3da8bf2852b0a541624afb8cd616d22f4c43b08f505160a2849102062bec2aa45e78bd204e489e85e69b3b44b42a84d998b4e0f821bfc0c306fd2bee3368408947f0bb457d490b9476242c20b8a3e9b1717cc1604d898d464f526c2c4bb04bd360e0c980a29aff02fc05c83849afb166c12f4d79806235d626c84ef1b4d35ae350846f094d359e0c9813a9acb08e43414933874624ca6aac2c9277208da1bfc37f0e31351620a8139227a0fd2697c569292d346690781189a1b17cca0e4cf98876042267ad36d26b9339619e879e99c30a4c146912a9973138c8c54cad88860612651c54508820e1a64dd4d107c1324e2d38c8d88760f8263dc0b109161d943b486f30dc206ec0ac8c6d8312035a06cd24901b131a609b938527c526969cf912a932326444d789bb134903de39f8ddb01ee378463493a91a3131a6634803119ea03dc6f08c6d1aaa064c8cf8c9a98db4e446aa40f781ee33d210ac73703fe166c076870f0d5a085412e421389c609dc10440f7842603dc6e34c5b899a0f82109cc691972346419782c91aa903de62d8d190b3603dc109832b18d1084e29b84dd063231140ff876f22161c3c634808b197e084c01886ac98b714dc26e8319188a07fc97a8cb91882326c6e3803101160cac07785990ede1ab4885870f042632fa1c8c7690f260ee42ac80b124fe0e42609c491254d2fee2d682748b130ee42c44bf98482088a201c403069d037e05f94c12499036606c81b101bd01d634987650ece200c3f780750c0d2f8e17d81370e0925464a8942f12912ed60e382d6924b1a440b584592575230e05888c28e6317b415a82b704ca0b121d1c96517f60e8c4b38731048e093443289610776243c28b8693122a2e248ae893d081e304c5da87f30be6052c64f879322620cc45ca89568e6307ec961894a8747243c12688650d160e8c48c8be312c21c5412782470572258c48a89250a2e02bc2f18ced0e62461c401840f0c0d2f8e5fd8be311fa116c345890f049a21940ef83bb17f130ae310945a87471a2c3158be311fa093443281df04ee4c5417685d5207a0b0462d89611856116ca31840f182617cc0a59131193e091c4ab8331122a02c41db85610745316e5f188fd05da18ac13b85d5262a359c6b2890f0d1607ec127824712c624542ad894b127a461c36f840f083a118c62d895d12be20042f0915a98b71814987851712ba50cc4b14c3d8c3a182a615c96512c233c4a354bfb849e258a5fcd1a12526091c48a4be392ca2f8c354925112952f8e5fc8be312c1095e171825697c707b40f9824f12c60eec5f189670d16091c48789150a2e156c9499421264e114c959895e97f309344324be3817a252a5e1c20d015e156c3fd927901b91d1e38f8746976b105c4328925121e24541dd872e97630ae43864bab8b360b2412d4b898ab61a6403983bb245d281ea208a06970f04249884b818a2e08ba5bfc15f16a7079c9684b4f8be61082592d2dd0145295e26e84d909be437a09dc13b014527360188d7f0785263e4a58b9d082a2e9242bc4c70986149242ac0311705148e26384c30a45214664f86830e191f5e95a81a28e7f34bc39f8d0d19ca3234076885104ee0a4c6c4859b0e7e34343eb8d8319c243f462d485199ca323439f8d0d0602070c0e587d71a8a068c62d82790326263a3ebd3871a891cfe6208d830e7e35123d5c02f0326029239fc301060632d49d492f51aea36246c38c8c8ccb079c0f588668cc3105c3b288030f4e1bcc0f781b90d2a0fd409c94b110a251745c284d700861f5a32ec9cb174e116c5d043dba5564d821eacdeb18da35f4018919d0ef21b641ea8d7d006246743b9912d09ba0f6c67c46458402022c356445183fe46321d4c3a90ee5113600e8c3c87b703346dd848d092637ac1c991351192)) (q (ReplayFast.packedGroup 6 0x19c60198b830a6a19c40778d6d0ef21bb408e8193185119c618c8c33183e504ca158df5040630fc8e8918d185d02cea8980b306df19c4247849309d6184c00c84cd071102ce15e83ed0b3e544c5c181c5039a0dbc05982932826047c63381a31aa60a7e114819312ed02ce15e859f07da1244247829f01ce50641ee80b2853f330c3bc86ed00662e0c1b383d5091a123c14f439d80d6227a1b7c03317060d9c1ea848d091e03bc66187790dda0a7e08e81870ffd02ce0198b830cf22ff4661876f0ef21bb436c80b30326047400787aa81671e843bd84d9006612c45c18c0b1ac635346b48d5327ba023429a859901de0a7c88f8283292202cca6a811b0d1618b40ee818903fe0e741b74679985230fc6198d330f9e35b22a5c1c52a26152a338c1c50a9707340d1854a857b0af40e29513039a068c149854b86ce0f5433c8671091a123c2a542bd89c6544c33c81cd0412005c00d82d9057a3226931867f849647ba15ec1c5039a068c1b383d50cf219c4246848f0a96074c33f9431056e0af2642c4c90bad3166a158cd4983f12442478c1f281a30ca60cd16904312e0e6448c591706504ca158d28970731646a08c89170634a468b8d0b0bbe139460f8c19023e19fc0e9820b056e49c46a04c199a82544c6448c85005603bc18f82770412343c00b9517189e34440c98043191e33525c1cc591a82544c13b8679039a322c16c8b832472138c1048c19002e006ca8b94311b3e32bc6eb8c7d1a0a30fc6c6831b008603bc0c98c8f8c8a1b3c9e04b838cf2073416c8c8b18b2337c1f6802f03262e0c2cf8c8f1bae341461f8d8d063e03bc100808b17fa48f46614b839a82177c6828d8d170637fa66fc679039a0b6462c8c7d191f09dc272944a991731646b484e504ee19e40e682d9289531666a095130922123c647940d19160fb413f8c59091e12446a09513191e503464583ed04fe354c2cc831f0b3e135c2588cdf0402352c387876f1a920cac6b14d4b8a6e358a647cc891a1609fc6424c8b84ee138c6a08209002e545c91c95131832322c13f8d531852352462c8d4b063e03bc26f8043065a1dbc3228cde991709dc6a092392a2630646458c8f09be0cb43b9912d1956137c31e93b7190535060eb81d3091a12440e281cd23aa51ec2ce4c8984ee355c13d82791a8254648cf8c889a8332bc6a0853caa330fb4270825503a619fc16082c5056e093c8f742bd8bae132415e824f22c1350665c8d409aaf47546df8d56a40309f49004c19aa3200cc0168c18aa33323c0158c2caa2f12442499516a7a300cc9e8876caa2f13f41a7537187ce543c9b89358aa2b075c0e981c5039a1672a89ccb90a7934660198d18aa2300cc08e87cf0651543e1f39128aa1703541be55078b3651da692c491091e3494a068dd2a973172425d9198a8a309f4a284927924e271aa55d12100664f429d0c24b044148761ad91f09b7f1234248947a97d352ac5e349e3891a12449d04367a43a36fc5f48dbf091a123c1b389e313c90d9e246848f06cd52b61db8b3ca3a3164c2cc859b23a2345a1e3c1e7078d51e668b83e71a2136fe2298dbea8531f1487a8de2a2f745ec5ce521d88a650a25fec04100860dba232c4652475249e5fe89b091ef249c47b82df11f1377615c8ddd28f20acc335921ca9570edc1dc8beaa953079c34b9116a943245420b8a8aa9371a0c64f47f78b36136c31e85370b921fdca4bd10b0e6e3552a48c0ef07a551de26f863b0d724672951c4e12545440688293dd220244da327c61b0c9d516e3af9258a8871b3c9b043c782720f1a97dc16b25f54cc620a9442a43f02bc90f4c4788b2516a313c05d188d060e0c1862726620f7c16b546b818e0092a32c1b702c1518e2d3939b2395516e0b592230f62332290fc3bb03da487a952c3b925491e0e3c18338a8af13fc27e80610049514e30d8650a89b183c22a80db8f9a1efc907407181ba036c0218029011a01c4a1280a4a8974d24a1845018a025132191c323297110661918418877b0c8c1de4181864606023ebc3230fad4ad619192b4a5530c8c9544d3b864634ea939c32324e54a561919294a88f0c8ca544bb386462eca997c323265d4c76191931c8ae70c8c2b952d586464b522b3c3230acd45c61919170a2cf0c8c8b350f1864643c2879c32321e50096191802489a30c8c26852f785c64bda6f0c1390d3a3782940d2810a314a4628b9290a8830c646898031247901d628b8074a843116ca1053f9a7f21ceaa13c4dd103d4fe63ce83c083ef03b42cd81f6a30b079c8c2440188024fe29c2d427071d37ce0e58df2a443078c9104bab85d64e124d7c307135d07be13d8baa837307bc0dc44038a0a100a64ac4df1a2519960f7866486ff15b41bf41b3836632526b8c1b31ae136f60d98dbc9b7306cc6dc4d37836634da631c1b318c537060d98dc09b4306cc6d04db3836636ca6e2c1b31b8936460d98d9081830c8c0604045890e01128d7c2fb235d48863479220a8670bb4a32486f83ba21ba4ddc2db137505ce0b994a0a85f1a5c0535427872611ac1c4541d80d6035a94dc6a1253533be0d98cee9a2b06cc68a52fb88b24bea6a8c1b31aa150560bc846b26714f561a88528a78300c49b04ce7841a145c67352b383e64aca9ddc5170b154ee634f8590a76b07aca65539f9a1a10829cac47121cd) (ReplayFast.packedGroup 6 0xc42cd831b01da448408f827d0b561dbc3ba81dd22ae062439b87e71b46097c2e481370c221a2c32485db0fd2191402387068cff1664a484659805a542a313c4d721f1189638683de8b5b09f46d145ab8f7a1f3c65d45a5804604aa2cfc4170d2a029c88a8b848b3b145c302458583e64832003c0070c4d14f600392d28a03001c2804445800e1112296c0071935149e00392ca8a37001c5fd44b7800e4b32249c0072999124600394ce891f001c60d448d800e53421eac0070b490e860039112873f001c64e436d800e46921b3c0071ab50d2600385ac857b001c9834103800e040a14fc00725a90a76003918e8433001c4024211800e473a0ecc0071add075e003862483a7001c32c41cd800e1a1a0e2c00703b1034e0f082dd168a47e2059c0070c4e0d2a002c00f000a0282022c4c90b56499c15b4007892602cc0228211000e37640698c91197234c2069c2190422011400381d703a607140e680d323aa32e42ce40d3808a034a10cc21906921e241088031053a46743b786af0166011400392390926376414f950f22520af4a0b828b28f108661a48789042200c414e919d0ede1e84885878504320d9ca0b86db1aa50d9e1018789042200c414e919d0ede13740228319190232bc27b859b12aa320a1a4c0b3008a0844003805324d2092419b429f816601141088007247232041458cb6853b01141088007053a32e469f429d808a32aa10cc0452826467c64c4211808a310c29e8cb918a5011602291d50f12084401983290ede1e840778b832a22124c05983491bb248e414682190326313c635878518c1086605980450bbe34b2022c7890066084407783290ef21b643b78045063202cc6828c7d0c8a022c050803b0a4d08463c48033042246743bc86d9008a08646828c7d01161eac6b442198f1200cc108919d0ef21b64a098cf318ce022c3d58d52842301146ff94131ba50116022878909be00cc5fe832c808b0844692878909be00cc19687750fce1de4376876f0e6e0d2428680b300c62e0c2468491091e166c08f80ed04ba1ef412f94d50b920bec1b681dd0d16011440d937524422fda108c491091e0a7414f8367040214dca07878909be00cc19687750fce1dbc39b87790692143410c83191706166c08f80ed04ba53542e4870f05f61a2c108804526ea04a21b3c29d0f12137c019832d0eea1f9c3bc86ed0ede1cdc5c18367073e166c08f80ed0f7a097c2e481dd0a590e7e1ea829f8f12137c019832d0eea1f9c3bc86ed0ede1e841a4850d0166018c5c18599223e537ca77949129aa0774319881a853b0e841cf829d0a3618cc25b829e8a371e2426f8033065a1dd43f38b830b92120e25d8824853b07fc3c484df00660cb43ba87e70ef21bb43b7873704322e0c241859b023e03b412e87bd053a097c2e481dd05f6083c0c4928f28824fa43aa44b78f12137c019832d0ef21bb43b787a10692143405980631706166488f94ef292253540c5881a873f0e841cf44b18976172214fc63d053d0e7e3c484df00660cb43ba87e70ef21bb43b7873701660d245c1839f196648a414d8da307ab316467943a18f12137c019832d0ef21b641b383d5091a123c29b808b287220921a4c2190f1200cc2cf84d907421de43ba87730dda1f9c89684b123aa0e7c1a444b18f12136460580b3096210d46ff85df1a7d12c60598d050bbe336a21ac58322690d261a485170bfe377c89a8cf68693302c3c480330b3e0e843b886b309b212c45c1851929aa160c2cd8d24843308643b68788843302cc0eb81d3038a073410c83491462278c6f285df0b390d261a487710d661e242cf84b109b2146c2cf8493091a302c2c285830f12136401980b300c6124421a8a4714b20ee4952824d144a24445118c770272359c93b44358926302c24883bb076a29144458411049a24342158a1e8693302c246849314ba29241db83b5112609445304219982e28c410c848d144a377a10ccc1709c61e2426f8773225a086425b84e71962153a10cc78909be1de437687750fce0e7c3b9912d043212ec2cd9199053d08663c484df0ef21bb43ba87e7182e0e7c27187710d660d24606876f0e221abc5c18367091a120c24794d50b921a2c316883b0a6a14c429b867f19664dbc10c912905fa05042f187d30ebe1ea421a83f30822296a33fc0b30cfe49a241dc773225a1dbc605878906321234249854f0e1e20ec1da8844982f1dc43598349181a1e24605848d0922167c25891bb1a1217fc20f8dde86931e2426f8c0b01660d24a1d80552a2e139c2cf851b0a3a160c2ff8dde981b1e2426f87710d66302c6068a310b3e12c428d85831b3528c6059835714613036606878909be1dd43f387790dda1dbc39b8033170636541cf8d93285634442cd811f008a4dd4a6a4a31981612342498a2f14560ed41db8a3104a2221a605cdbf23aa36da5fec7790eea1bb43f3839f8f1200cc5c1836707aa1234247911f073e537a2d0c20d0b411ffe27b870e8f1347546df8d7a8cf30fac1cb87890efd19c6499896705be24a22a5c0d5103d125e1ad83ed89fa14921b7c4c50a490af6248848f092d0a7e6a9942b1a15047e26f9200816736fc05991d52a2902ce2a580b3057a0fb42cf9513170607140e68293023e068c62f8d49053e30b2059c2bd07da167ca8980b31872305c338836f1861))) (q (q (ReplayFast.packedGroup 6 0x48360f8920c9567057c0f4946895631bcc9b6489d956622741dd8ab09e9f079c40d4f4783a2304a645c30319153b8e8468ee303263d1a775ceeb03263d3a8f5d1eb0b594c1e23681aaa5df46dca0d9272a5af0dbc19a45f18be217cc6278373069d2ede4668b9707722eda96ac5e3026e4e32375c1930dd54b4e42b9269189e358a942c5e907252d8e9428b62a39f473c1c9436f89920dba50aca1514420b7c52a52cd94422954175898295df0bac5774de19742232c1dd8ba293d753c46f049ab935627ac16f89b6a59722d419988dc9617070c0d149dd87760ee4585487b93ba21ec1db89f0a54b2ecc1d842ef8eba0bba51eca3d11120eec51d52a394522d9c28b8b64885b00c4216528b83ce537293bc463094618a41085275974a28dc28b8ba2a443258c5f892211691490e34b9330a47b4474918c1091bbd489620a8a4aa4434cc45ee51d78036475a6f0cb3117422e746f0894aa42b06fc0d1443589aa10d26f5c27b0fed2c0e0f08dea8b5700cc2d543cd80720f32310c621160532ce3498cb2a237078c88d44658d421192900c289254547f61dc92428807017420142118416084263dc1e518f547ee24492ee86fb00b41be513185fa44c26f5c487242931a629b8dea97370bec634416d840205b24a4c693246104ee26c813a8857105421548d1875e1a0a431c863076e2e6c20b894890c7218c20b88d09983330451d51f98586113401b91dd1a9a358a8eacf9d207614dc2a751d1a0d641b481a8fe90fee3e9a801cba117220edc4654fc1a0fa3f0485c90b70fee400a8e7d389071d35266a4838e993b077464e51c7a326368a66accd50a5146fe5d0894b139650cc5d351bb87020e0c263801d044516ce2d9939b2211469608281c4960709a416a4a0fa7c24aac89b49898116136c2cd845092f72c0c104497992f2283c17582dd143125e64c4897912f5463e13382d2a31b079c17486912515034e34b80d295472fbc58782df168d2a4632b945308f128fe5518a90937726ec51f5177a1e610228b9c2dd15fd337e2b38cdea2d3264c54d82eb15554456081852c9827304c0e651138d3e1952281c56b0a0543e629084d0a1e318f473550ed87aa4b12843c61b03990116084804507c1415e09c92d69efb07c40724f5da532194209dc03102750c2e34b830a985b30b4843454f89ba530c2a74b61806a2d826ffc20b0442084662282109beb343434193109bcb16448a48c709bbf526c6864ddd9ba642026ebc4d714c1374e72782291ef1373e7b582291c7d36fe111801d14b136ee0fc80e49b6f4c7c4c14dafa582107a6d3c1c7013243c26d2c9a5083d368e18190f1004a071408282b69b3f0ccc8c289609b37074c0934bfb853a2fea6cac20d1a71364e1ea85d09a6328a46988a728027136400983268bdf17bc2854c7d8bde31f26c6c13923091ed65d38b3113961ed45d04d7b88f60e4a6b7c301038935b684090a51ff636bc79b4d699cb6393c70a8daf1c611b2e26a822909de1b2a6b3c66d27e5358e15a82b7050a0b126add3eb1749355e1148f5c985b0c6c83d8fb3211e3ccc8499177185a3fca6a9c2770ba9353687882c294c308a45304c2d8a6e30b26a5c4c1099217426a4c38908860e4a6a0c09703020e2269fcdbb233934ce20b8dce8a833dd482990570127150404983970f0e0faa698c20d15a5011e3ec80469a5b2ac41998a9c88a30c6c2284d29943647d45174d258be6052c15a82851a19345e85390831e72047c7fe4d119efa396411490a29a1f343448b8c9e9a1713ec2fa490391ee240a365c6cb000134265d088111661341662782b299ef105c5604cf3989e0ada66fc54709a1336e1cf916099ab47c49944cb78d26181a659c6950d163012641c4fd29c1075e18081cd03ae320a0e8c68103a2102a657c675195d32c6791905920c2410c33fd121244a19fa657c547189d32ae1c7839306ee11ea64ec113237d326e24691c699330dd438c4c9183d24da2647d3ff12c5016e02d821e9917313c0e64c838c421342609cc130bde1342640c5e323f531f61a1850a98ef236c22a88e298d707a44304c6791aa0ed446e4c61883251c262fc103238d316675c85ff1d7917a624085e9071d314e20b88dc989f17c42f684d098870fec0624c3f8a8a073261cd4a7113d30ce8fe811c986340f481c85ff2069303670f8f791eca3bf46068f7e985f0d741fe8362985b166c8c64c299cfa3b0c7678ea31b46307e8f58cba98371a7c60bd2950ca1303601685aa98174c545614bfd9b76330a5fdc14d03892fde9fc825c97070f542684b4589b2369a581c01b12a9298602084ef2731089e108822694bb219444f811310ed296e0e481cf0215296620c890c9493025c0e246eb805e1bac36b8da48c83190431f90d48eff44b43bf4a4784ee09c2522d0f3080d28c61bd802494474ddc32286ce943f03bc0c989e3805e4fdc0514955869209c2486c545071111262248df29127520418846db841a1b6a227c419089d222e1f380ef0b324dcca874845a65e00941f1883b83020de404c481382f60092402c14302151f3e99780e48f53204c8c04789a80e04223c2ce5b01aa424a383c06b03ca49d49da46db845e2c0c8a84687877a1822130c2611bb919262b985db8182091202dc05b00ae07122b6c1c922e643b42b683b084bf0934161404789be) (ReplayFast.packedGroup 6 0x3af470182291d0d234624b852a8dc71a0c1ad45cb80d6079437145c58b9612d42e248c1a32238fa40dc8d10189203e62c8ec08e8f16ec387422d845a1d1c150480590a2087c3418221029253823f6c94100d62302398c55b0fd9111e080827286eb2ecc1d541819ffa3ce485390831aba35ec766404596d200dc0318caf04a203840718249008a0b0c16282850522081c6ef83750a560dbc1aa8077254a203c3eb818113d6340c4d5898f2521060601b82c3195e038412482c5040e09441ba92d31b4e0d9407182910a5601dc3eb8285101e04c429284e706aa0dbc952850d008a377c13b85df00c60e4c0c084530e624c8c68186891356488422393f3283e1d943b4871d0ebe08c4a07895f1e9e292a223cfc11e6a3ed484e909f088e2f1418c82010a6e16f2398d47b0e62422c6cf92548e6326e42f88b1306662d545a1881b12650dd61618caf0492011416282851bbe081c0708251006e018c1ba91b70c62506c6a6805523261cc433692a5264620144f54375995e01144a693230d12340c1ba803701c60b1414880770fae0b0c142880f0492377c128895292eb064c5b8495380c626ac910898f213525361ba8caf058a0a441618285008a00dc07180770fae09246ef806306b20cc44dc938c86eb00dc65782c5052201dc1618285101e011410382770bbe0dd20c0c18110764fda2f8c9e5168e0b7458743a5a9960c445aa8c0286eb00dc07180770fae09246ef80e104a2018c1ac838f07260cc434185f106ca114c8e3837906ea25349918d030d1226ac910909b27e6507c3b4875f0f26257c584940f26620e94541494d937251ec9cd8fc12136295c1938b130ede4f848858eed203a3f749af90d8900b0e4c2298b22861741ec7d9909110aa3b1a0d7caf11675050e16d82e9160d011602282c5050a0b0c3188b4f23250116162820705220a1413b82c30fb6103c657824901c6038412885df006e018c03b83570fae011420e880f02861a8493e80210ca20ec433a91670a16082c0d7895306162ce45998a1d0bc22e02185c06304a2254c4a6941f147206dc3b287610cc61c748b7822b047e27da0d7c97f13a22c141158b810e3617848b78a7b1a722e4a0a1c03705860b141428caf00ee203c022841d01c60a443eb8357040e09dc3ed840f049203842ef806312ea008c0818143100a27640b289ab25220e4c0d792771b461cc42ee92a51696111c5a1893315ea2cf453789b70d1604e430881dd226106be207825100c60e3c1c9836508a60c2c0d783090ed21d7c223895f24ae36345ec4975806e0b0c1628285195e01dc4078045083a038c14887d706ae09dc3ed840f01c209442ef802514fa20ec4d58063252125361288063230a345c6168975129a254a53ec40f00c626ac9488063071e0e4c1b2809708a60714098830b1696111c5a18a2112662d244db868d14f90c2e8c28d17185a25d418587690ebe257a4bacd6d0b0625d2407d49d10260b4a022ccaf01c60b0c070804502062eb420f404580ee038c01b8025008a53cc40740458492107c0a5804517592dae5b58b2d05da26c26bdc047211132be2ef803723ba01ec02a8051009e0b0c16291f91a4a09dc1428291040e19b433a867d189e32bc328929705aa094c9998d7aa03303b407790189af7094c04083590a1a35ec912cba51662232c51b894b173a1a5c6084d7b8af20d94297806307260ddc2298d7b258226ac9d693f324f21d943b4871d0ebe08c44af9225281d4eb67e0854f213935ee6bd947b030e3f042a7901f21ba16ac7a85333825e359a5b8c02f27212da618182c2888f259c5a68d8d17c10e360a59311038a0f8421f8447071924361c9838f088224324decb69163e0bac4de4b159656145c59449ab962a26ac9d68b4c96d70ba417389c696472ddc5bc8b2327f22daa5accaf705c62d62555cb7126662aaaa0bcb2316fa0bac4df54139ad60cd2942d3852509201e4038230a137427484d858321152c5658a89aa92bf24a421c895ea81f2fd44f4925917cd2f5645983b9165d29dea238590912f29dc44b48ef916a52b45a348d791de235c47583b917a9235e1da83bb11ad503601a81a1033e14f29fcc3b510214a465ce894b1b1a2cc25e2cbdf12ca36345a545a1949e2b8c54385a1178d2c265848439178925360318a39230a17844a64a3980c6252c6c68baf252228e29fbcd4d03892e065c08517100f1c7c4038cb6a7e72d0c5a5841512654956a719254a7d71a5c5bf49b396622e9c1748aae91bb26cc54e899505d62ad2209c8d911ba219420992caa5a353c468449b3a5a22cec17689b2a5a30b9c96853e98d321a345f753e18a2e243c6a28a4aa7372f744b18d4517e12546a418b7f12a137966f2838ea7330cfc1b984d0a42b071c90a538d973a252c6a28ba4a7134c8ca3d4c05970e107a5ebc27325e6123a477c8ef180a0edc5eb5211806648428d2d0f308120d4c2064101820246925d6d11d06a64c424a9cbbd166e254c9218bac98fb31f48b353758cfa18229b9c4ed0b3610c288acc3f070116ce2d993109adf112488a4105820a04046b7826ea6df2b144ff851715514da661f8386a10f1a8c8434c3f8a8630fa62dc9e710ee0eec4f24bb798b60e22464c8c9176d4c7e5278a51077622321eec43b07b949de237927724cd4c5623183dc9193232446783b71731)) (q (ReplayFast.packedGroup 6 0x2ed493f8a9f169a16fc5a54bb582fe4b043528205176a26aa569d287149524e649c9449163e2d9ca548ad2888b0fe42224bc582f218a25b5c01f019604023c0c5990f012d1683890770c7e41ba59ccdc30c7a353a59acc25187618f461b4b0183da483a4a6cb6b22d105fe0bf842501a5240e29b9402912309442bc8887129a240a0bfc24f02fe2c044484b33a26a2c4e897832c912315e4460889125622c4a1d4c4dd0752344a589c2510af2240c4a68888912309442bc8903129a2214199889094ef1a7c53b4b05839e369a4a6cb05129a035471f8d791c3925367018eb3005a25347434b059c92035475e494d89de3af45a28eb2920741a482e90431eda35e475b4403851a100a2a2c6950e15142e386841e88270e3c9e58d4905b108b613d827f1e1d075e33a850a82ff034c20f870d0a1a05fc125822c82ff05fc580851f0a420e4c23a8453071e093c2c7858d0af22e4c0eb8655142a034c2c7858d120619d42a284d1091a187c209490381a6107c2c7858d18260dcc20948efa0ee3eb44a6904a8cab38f4815903b18d23e72209c2510af2300c9658671154601ac19988ef1c8905fe580824f02fe104c2c7858d0af22e4c8768c170f69104e12780d3083e05fc4dc83510a42147c2c7858d0a1a2c042bc820517262ed43da862b252a104c32a836d182616dc22985dd0a5e2ccc5828b13296a2cd20bfc0d3083e05fc2c7858d0af20e4c4818b9321da479459c417f849e034c20f83510a42163c2c6850d160215e410283931726114c481836d18262ce40bf85dd0a5e18ac59985f116270ccc5898d3312652cce71e8eb100522cca0ebc1d70cea4c125dac1d70cea05fa433c1df10cd21760f681e310b92ce62908903090232ac6094b33a056209481d463589ba18d48ce4b01881e034a408cb39166a105c498417f82fe0b5413382d9004a071c0e4806081a715e440880d3049620144de8b7294d7092c34140d381a615e41b188c1145926f60698362929b31a472648c193d625344a283270ee644b489a8e4b1eea08a48394413a2ce47921ffc24b0445024e7ce902f1ed240c4049902c81a7104c352920701a615540de824f0af20ffc041828b18060b4c35bc9cb16620b74580422d946e29e456b894b174a04dc2f1820d04590ffe1ff88c10a422dcc35b48c184962304341921c91830ffc20986a50b1a15540e18d6b16de034c903808304ee06f4127828b1666474428f8b7287ff138c20986a50aaa06fc6418d6b01a6481c1e78083038206f412785790a524934145890d1789076e525890f082a294a069c24b01a613fc402868306b62dcc5da40d38826093c286825107fe35ac06981db2449034e20983ff1ad61a9425384530aaa070c903858d049e43b48fb8aaf1396252c5d28b311602044c06941db88261a942aa81bf19060ffc0ed8c1b256d076e1ff8dcb08261a942aa81bf190635ac0ed824f0a1a15e42db84e109a214bc4a58ba516622304a5a43ff849e14341288a6b244a104c3528555037e320c38684a7240e29ac23f81c3037a093c1258579137a14841ad841906da0ffc6154a6b8af2104c3528c2d14d6481c1278811180649fc9f94c2d88261a942aa8a6b094e118c2c681c3185a12341f0801b236930b620986a50aaa06fc3868a6b0b1a070c0de9207049e15e4204867509c625ec5e2c2d7178929ae20986a50b1a15540de9207049e15e46168a6b0a42147c5994a6b96e629aa599c57916662f12616c4130d4a16342aa81c316de129c1c7829919f206fc0de9207049e15e4615c4090cea0b645e2c9ab18052dbe1ea8334937b24e46988ad316ce2c7c4de8b6e976b1adc2944b339856075c5da85f48827104c2bc8cf1102129c627e92b694d741148358f2509ba484c3b9912d226a3e9a49bd19f183524b64c68a6b05ba29c2481c51f0a424a5420c847a882715e44088d5b08260e4a408d0451c8e41ac6348fa68827114c28f85210b1a163c127857908264a5423a8b93071e47941ea919f0bae1344146852f06e647cc40890450a9e41aa408d47504a215e460188c10be221944ab83b71021104e229824b049e094448188510825240e2bc858f0a42092c1ad838f08a6147c1278251178a2e4c4968039231224dc3108b330342067c0908007004a02149298903208a391c8358eb920b6137432c490384a215e4a3a8c03154619c44818810966707f423d8127079e0dc400f80cb03a524de1c78b3309a20cf41a28cab06f6032c0d09170925b093c2c7858d06b615e45c984530a3e1484128892d09a20d2414c91b51806006449b9385067a104ea3d84131c8e451c75c493788f62f3c4d5492d871e147c29082510af213346558c3f0a8a0dcc599930507fe0f9465888ef18062a8c33883331207105c98148f791ee240c49b82dd1259300e8ea902a978b14842c6858f0af2364c5c9c73f19b234f46348c20918323042a7931a970339140ab8f2296e310144c74b6983f253d25a7c6a524c92cee3539148966713446858c3e96470d14030455f8abe446a584cd6f03892bd61d880c724c52bc61cf84d094fb313c15a44038562100c1574a398aea28e253dc0d5110d28e6064824493d7373c82349d9839a14042fa49d1802e338a4bfcc4f0561257e00693d092a700b4036494589b2137483949439286145c4a2494d9f52388c1148f5a9283) (q (ReplayFast.packedGroup 6 0x526421251c783263b527c5c08d01163f3a694c4ed09ee3e2a0ebd4a503ad2e361b792c495274cbc67149b1971a34a2173c94d23960b6e54989b105ce0b6a8dfc97d138a145c4e151b18a6e31926e1cdc314592e1e5c3912a80bf017c0125193a80e362423d51918cae47cca74518584a214aa85fca5709aa136c85f4c85898232122d9c5b3225545ce503840ca2e34fd408b516984fa42928aeca57228f451c85f84db2179451e26a84d7218144c68988f3e93634bb44d85119a21e4462898c27f2181319626d8c6492a700b499a8952a237434c7eb90d1202637ac8474c5989ba31626abcd571c491ae626f86b89d373a6c77b8deb1d552e365c691f51629446631084d0971b2e3428b8b8aa1c719ec3284c6b8af64e72332c66518d540be332902f03ca22da86cc1cf0216030a433c1dd10cd421ea06921a8dc749a437141afa52a4a620a1c143035d41c62c78c3ea05f199463589349a3f04dc37a485d90ba347a810c1e50deb01ac11886f502c1075e32881d70ca91df63be86e69f1b3b9c7a48193212139b67368f8d0452436280ecfc501163b52700c0311c01404684690cf219a40446f58fd49f1349bc8bc465f867a0dd2321c65f0c8537ce0f381eb10c931ae0f68c6a92ab37cc4aa4f539dfa09f47b24efb84f609fc77d4e899c0a08a47444f479ca2064c7044e4d803e0d0247ccc0911f12c665038e4d1e8d27764ee8b188c871a2c321421d843a4c727a7c1eb265a035a409c2d32792204a52dc8f700d621b20c8c1911a25176e1228a5b0bb537b61258c9899670cfc9524c9986ba1a0c0694c7d979623841dc8bf08ae30a1c3db40c7818e4b3a1a3c571068d319e24a8cb2989f0bfc8434be98d3237b210ac27d04291e0e243944c88030c6c3c1434d88020d322dec3190b7925ee9a5897a9567105488c41f784fa07da35ec2fb23f515d635e8be918cd15ce2ba82b586823262132c265189e0ad42b9938686830d04723487b8d2a2aca43cc1c7039e31f2134c87b10f20eec13448759e9606640cb8e7a84d321ec43a887884cf09a4133423581164d848d8823497d30eec5f44ee3a56a06a26cfcd9f1dc53d2e78f9037032a3ac26d2c50b0d063692791d12b083d2c1623881aa85672c14159485d83d22172583cb07123117b626485ed28d92a7600e8224952b2ad454e82df1529281e3368a06832300c40c84bd5a95e416a24bc49706c52e6e0578b9a917340d4836827b1fd122bea448ac4874300e41d0487fa0da40d413f8f2490db22e443688af05ba21fa59bcbd5166d2ac634d8311290a1d940db8ab0976705d404c47858f0a3b3a596c3af0d062cb238ccbb30e3137e66fc84049b3f367c9444f1780363c569e984c927ad3c3e0c98ee4933710544cd4eed89b24b62726c5af0809391e06183b09c3b46fc5574df3860209b26efc3cf17fe45da64cc025018632626e1cb790a2e2dea6dbc4b70345369e0e0855484af22044418257112903ee07d81aa9b473cbc0ab8e4e8b0f17842c3405980b2032a6cfc197033239fa6c9cd3b24dd1c8e28b8722961b0eec1db8b0c9af735ec84f8f5304f240826c6cf8921a608a47354cf783e61f5a57fcaff1e66424c13e8ff2960f33dc56249a9960e26a224cd429093135ee6bd827f04fa3fda6bdcf1704f63cd26bcc0190411180e34a86029adf07d423891c08e0f04e438340fb825603ec0d44d4d8d56364a5c7cce313a12a6e67982c295272a4c54d82dd13252cb61d683ab018e53b257fcaff1e2a09fc80b4aff84f209ec7a546c18d82334a577d40727920e1a51fc2a5054e0b446f981c493ab1a2c60849bba67e26eca5189c693770bb41708afe924f249c5968aef058e0b9449349af971e0bb44e2499193aa26444d789ba93ab26bc51f89909353275417189a882ff0b4c0e3817e8fa7156c3e94b0785da0b845834cb399661a3c34c8c068187030ca3549a7a3523a7a16dc2db134d34be8718b6490eb0ed443a4d0b849a0b122f7d32905850d1e1a385ee978707945e14ce38342067c0e245a580321692658c06b11c532be20f8cab9a1a2c2498845878d26161c65b4c83916a238c175887698fb02648794c5981160df261dc0d502752c6e58d8b5705ba27ca616d39f058530ae48c8a9f0f522b02612c5b126090b460e282d1088d19de33b8c7c947328e41294c178bb6094a5acc48d2399248ea3983f49147248c03588a2965b45cc5964b1d96b20ba416d8b1c982736dc5274c03927a28b403588be8c93145c8ae426784ce19225dac06b16fd2e4e52791f514412c2658481088e5f316c3974b09a80e44221cec39d14012b4606a907a94db48b402249db94da28641068ad090f321ec43c83b913b5281e33a867d0d02304a082c10504e124e615c8044876728e439483b28f131e2465a472f93d2279c4d0898b10ee1cbc4c148ef829617cc584931091834f0c5038ac4912300cc0168e148cab459c328417fa7920b4c0e4945681a705fc0698579118228da0bfc0d30af205fc460889082ff034c0bf86a50b2215948a4836306ba1074697801d239d034e127850d02fe0944069840f09c62e4c21085290e1a24e424a94b71a9615e432a88ef176a18f45be4bb59c96412482f8ebf09be4f625c9c251049e14340bf80d3083a48942bc8655172605fc06983510a3e138c2c6824f0d4a4b04a5b8b6f11de) (ReplayFast.packedGroup 6 0x52946ad8d2d1172109420f81d909824e4c125829f07662324874429f903a2a741c341d98ca2195433b834323ba0d72061d245234502560ec80c3012a0a7c23a9235030e356c7f4906b1e4a40d482280331d724e447d341d98186025414f82990c9619340e19235084a107c895837f06461ca40ec835c86ff025445d4323a46a030c20f8095053e0a64325864d040a0dfc19181cd07f2176a1bfc1c31bb648d420f8425012a08141bf878914ee094a1bfc0d304a607c48f391cd0fad0a7e061846d02120a34061847508a602540e18ddb246a5294112837f27720a7a1bfc225012a09dc91a862b030e10cc19fd21508110a7e212841f242a52cc96840c38356025604a82970cad02560918095099a4eac0d0819f08ea04840e18ddb246a061c53b80c3084a107c14f87cf185e0a5c1298d3b0bdd0a7e2078063067e0a7c34091a4867f130c263810d010a0dfc14b86550d1225448218eb701ef460c0c840c384ee0a5c1458d5b23a102560d0819f08ea048409181c3246a061c53b8949012a030c67880f7236e0a7a061c09508da11d40e1835901860e0419e833f040e0a5c145941109a2256432a40c3830e48d40e18123024211d40d08a77129202541ac805510f2067c0614879a5520cda061cd5b0246048449b4095830e48d40e18123024211d40d08a77129210941a980c308da11d41c38381012a0ec414b94a48187070c23a9235083e10940c381230242068453b89490186287c9548878943f232450f40c38186493a50fcd35281925263e78949084a107c1ae8345067a0094464808520863adc4a2819092930d8c6788d2f20b521e6091829710f217ba49bc0f7000e2ecc012478983e201e403b87d68bdf195c67190eb21c50fb670b8e091cd6361c73442258cda37a20e1c4e3044a48d43c48d29035649bc22981c3144e0534286836f254a232c5c88ba311e62e820e1c2250bde0fb40e145ef8f1208948da801b07da17ba45dc1cb161517be90a9307044a48d4295852506de13ec1f0840d083e125a0e1c789242a4c1c11292350c56061c13b820503860a3408482850a4a13ec206841f086751ec836904520c610cc79241c3844a47bc0d5921524de08940308cf70fae070c42282990bde1492422c64d0c960e7c29247c9859246f23c4d19f044a471465c94a51bb6048401c91ef182e05348cf91c50cae068409080390f9d19fe326864b07aa2bc2112c7c9017a19fc94a91e50a42147c127878909a2372c2d491b5248e005c90a82c51a0a089406947898f121a7c05e867f252a148428f915f04a213344228cdf089a0e0a422c0bd0cfe4a548f2869f25920a4c26687890a42147c8af80d3049646ec66f47898f9202f433f929523ca093c963824b24c621143c480d2908b0d547c446018d2e180241dc1eb01ad1f2605e89370cfd1e2614982c48cff1e2412880810cfd1e2634f84ff2482138c32a467f81a64e9433f8293258919fe33f8251246a22ec127865708a6342233fc67f24de138c2b49227076119fe2718cb90cfd1d2612782c48cff09448f8808101a5198664284e5170515de1d18ba317222e9446585cb146d122624493c08a474d84244d2ab276d111e71c8e310c7a38ea082ca3f02090a8e26284c1054510ce01984df1b010f9e2c193a286430c841f34413857a111a165c251010105c62cd80ed186503d60f384152455024634985e1082a156c05781e505fa04e4244948d0e921d943b487610de61e9c0dd87cd02c24c84048843301ea0b2c032806902e10f9e20e833d18ba369c1d843bd8d320ed491b894886430cf4337867d083a4d9a0e9c7890f7d0746330915082e72e2c1998b2882bb105c0f487c902b905360a68355230905365fd80cd049a01140a6906b1d72411426e80311a261de436c93771f4d05360a68d5b04a2138c292836f01c2038c295807910ae2fec0a684fb254a12a40b9898f10f2478a0b9c38108762dc20a6c25110760e3c19085770a460ef4128836f00f201dc42b8389004621140e880e301c236b40e2814d0726074c0b9927d28f60f9c270864b0c9a518464543e79f06033481a90631e4a21fc50f8eb882e70c842bb8523077a09441b7807900ee215c1c48023108a0e4c0b981d308f60cd48c39323008a19ac20989ab206640d481e8f1f205a40ac1f3867e8a47094429143bd864215dc128836f10ae0e2401183e10779353629b8236877b094442b840509c60ef22bbc24d03a2038c1c9832103a6118c234838f08860a741bb8379008a038c0708251049248e401b84e3004a040414c85771a9905ce91c81d30642038c0b991e7006e0e3c861938483a319cc0e841d383a619cc5fd81d181ee07449c44bfb84a220ea0e9c24d04a2074c41dc3570a55148e8db85230711074e071824924d2011407081d3213200d4190825109c60a2c1c790c312fe436400e809710762fec1de840506de476a86ccd49053d430e128852306f601dc0125099806a46d2190c0e106420ec27c1c24d0089185630a8cc88f131ebc21c46258c4a1e226d4c27d1b5134a623a81aa96db34a47c190c295f7072486c49598cda2bea154c95916d9089e0e682a9044d3cd60f881a90242048c5494eeb9e6a4c4c7754f359e6a3b240ca9098a39b0d148e651d583e249221a5c34b083a0d3a530c58314c14736879948e888f111c15b51cb883e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec7fc4519a06a3f8c7b4903326e240b21d0cb45207a40dc31d903a82ef0c040de81c902ee0e8225bc28b0f6d11f614c88ae88cf137c2e4446581de1ac2159c03305663a7c77b84671dd10ace019863d19763a6c3ba87730fce44b42e484bb0b3615342c18ea68277471c79f41059d8a3b3c7658ea326e63a4a009cf830025040617f80e301c212da078c34902090286045802f01da064c322937e80ef13bc3ee87e30fbe1abc3ce86b3225203c41e14013829a01dc75e8eb71d7e3acc26c85830026467c73d8e9100662cca009c14d056601dc0098ea11d6e3acc75e8ebf0b063a1c18c84ef04061364760859b1d2201e629b913b226901de00982b301c6038403b8079029a033405083df208641247f28f9f208e10d43ee910b26be40aa050cd3704a203340018085011a0224043808b19b23e947d48f5b19ae097c7cf8fab09b213bc196813b0b060f9c3b889cd1a7e14bc29985310d66078c1ca8d41004a14640e292f90d2a04c48798ae922fd004e15980e301c201dc03c814d019a02841a98013010a00940808c5101163362009c01307960f7c75e8eb70b063afa1e5d0432092160c82340138b820f2c2328f6d20ba410c5ea801288cb0f7c8248f9f208e3dac8229147209610d427785ff25010f7e4a292e087973af47438eb3101e004e2778012825711f47d040a18566038c070814d019a0f2c0508fa91ee64144839903904020c6c27b85370b8241d4232863d09b61f7489c86af0b3244a483283e507bd0286066814d01c2038c15983cb00ee01e40508c511d223afc08084d50b06009489a80850fba1f8c88587771a9a0b1c1e68e7b24263aca050c0e101c601e40508cd902021a840958f008d433e74066819302763e7a050c0cd029a038407182b3079601e404586a120a634f47ba831b009a040435b80a114461b3c357912907ca04ac79580ef07be419a095c28b02551ade01890488d43022c26a84350fba1f8c88586d70eee4d740508d13058e00bc1e68f208797417c7b6904d1a6a3adc82e8fa509aa07fc277831b009a022c29b86a10142288c36786af0e1e44a42c983cb07ca317c82c46a18062410a233c53707cd0ace12482b32a0111968cc8d7320e90ace0718249268a01e4933850700ee4c74a4e917501c21a0c1d8824d268e053412882b30fae2ecc1c786b72062439440642b3829a038c124868306b24d1403c92670a0e01dc98e93470f1245d407083b10566119c14c841f1a961a84232927d2229119e071824924ce0534341835900ee45d403c93450a0e0acc98e93470f1203841d8841f1b363b8c233847123751f5e08082ab149200923e7c983022628023c4d437170d1d6e11c822280c349bc67b921500c11cae33682a712a91b0e34b927a86d3461c161425f84be38a47c18fa284bf03341b48f5f0082097c7de802d0e563f34114806f0d861c44669829b05823e8a395c25f1f7a3ec406691c51d2e3c1c0c98fcf09ba2c94909425f84be0a447d1425f9e0e3e8c14982851fa23e4c395829b04bd1cae2d6873b0eee44847de43699f623e8c74b8fbd019a33ac6748fcf09ba1cac1248fcd0d06330c7e4837d0ede1de402184ed010e022435786d9103e0cec0518139031e064c9738f0706d200e414893571f951cae12886d589c647ba368c52b23e2034a03ec14d06aa01f2344c14d06aa0202340c58d1c8d19561968623814a1dca30bc0e702590dfe1bf8fee8bb703548cd94252a0512268be800b06f904be0a6812e88db0354530443392be254a1d9c02b01aa35dc36a86d10dd21b14a738114870f055c68c438189c613f49ea437fa0520dfc81384d520163e6c757853700620f9c80b437f9ffe32e47578f1d005e064c7cd93610db21de41bf84dd20150dfe689900a8647087c49c9500814b022c87d86d3225a4d7405282e5276d0bce29b85351fa109be9af82c90e561d6c17941d9865a1fc470041ad806600c47424095812a412475f8031030e06b43bc86d927823eaa0d6c1c3012a41244a2832c812b07640e1904709aa06b404a862b030e3acc7cf934f0a4600a471f41d9838625140d680950c564d3c0ec8e0325723a420ecc62b006220940c3852f29f60644042919f260e34a41c340d981b24ed20d6d2352a0a356c0e181ad20d642fc8228eb90c56061c2448fa6835b06b491a841f294a1094672950503b21a7c32b84531bb64b420d6c26f246a070c112841f084a076434f8673294a541404a8ddb0c560c8c0d6422d845a522c79641ad86ba0dfc20681ad07022b1444e8c2a870343a401b88c91c9a01ea1bfc1c7037e073c6db4323867a0d4c1fb88c920b2410c72290610b3200b49788c2b293e1edc874426fa46a109420f81d90d3e4564a8280951bb618ac895870d170e042419e83530f36232482c90431c8a41842cc802d25e230ac3db949e83b3195c22991592a0a02546ed92350ca2187430b81d906fe09bc1248d2d1b4a0e02137d23522b207641bf86510c2e1874a82809504de0c8c1c08425083e44ac4d28ccb067a2324a4f43819172332c43f437f881e188ca3d432383863d72137d235012a2c1c6ed865708a6541469641d98ca2076491a8ddb0cae114ca828251012a52946ad861d0c2e09bc69688b9084a107c67292d0853f16948f341d9a2b2541404a8ddb038648d4328861d0c2e09bc30c865708a6) (ReplayFast.packedGroup 6 0x80c076854b0aa63f8477c82c9005e064c08e86e522161cdc6c291b88aa703b42a98fc71d3e00cc19581930e05154e076855318f23b5c019855d023a061c0cb8a6d008a3bcc0098313089a475c656853c8abb1ba43ba919c8aa703b4017819326be4b8c08e454b9d9e42148538fbb005e0cac04583190ede1de435686d9007637ec9bb42f381da152c1798fc712ea3b5a179c2f3006613748ce876f0ef21dcc88586ed225a04742a9819305ca269c76e454b9fc23be486382c90dd61cb48d4453f8b361146019825a87d7403c756808d07d3064c0c843c1866e477483c84511ef10e667db803b0c890c8e26f80ed0b364f12063cf83008a00dc1278081018e01ea0ebc207006e0a14149812f0fb6011417f824714da093c1268313062a0c8c03d844d23ae14f40eb8369018f031c2bb43698ada16c40c284430dbe378432e9010866f00dc02a950d002601ea193cec31d963b3c7518ec92426480c66842f19c4e38bc2d58e2082ff396c72785ab1c6105ee0bd817e84b71ae465d4221a9ae21c20ecc4d703b103ce11c822081b7254c1488e83052203cc06d89531e7e386c14981ad1eae135c78581ef811619647a441d98c7e254203fc07f02c7004c19b40f381b6254c1498291035a0a1413b81630fb601141838f1b1e723d5c79f915d1e923d0c276824d066e3a0c785803b05920c642cd82031a26022c3b787792882064497086af0e6e1c3c3ae80f3031e034419d825b0a7e14ec17886370d79058e06d895305260a440d6828504ee3d4478d8f571e7e166c2ff915700623a0a06dc29112a607647a184e302c647c477f804d0a52139c06d8f511e7e0a4c0d684df1d06344c3b786af06760f945b941d994e2058e1498291035a254c1428f1b0b363ce406d827702c607647a186891e7e386c26f94eb15aa1dbc39b8327053607bc78543279e921a2470d8f3f04a23d4439483691dfe0104741854b01aa314a0ecc3310526254c1488ca9194a0a1478d80db1ea214340d68f3f09be0764031893924520da477f8f49064e137c2cd820304ee1dbc3ba86af0ffe1f9c98b912926aa119c1cc83e507d217f430687cd0c721c6c11841d981b60d6a0b1c29112a60a1406d8f5109c60a4c0d6827706de47bc2928eff09ce13f47a18f3f1e92137c1938f1b26e23d3402681ad0b363ce43b787750d5e1f9c1f5833b0b923d141f2863f27063d5206dc29112a63cfc1488953052606b426f838109c60a144af8e8304ee04bc0d684df03b21dc43cc87750fce1dbc35781b3081e143470d8f1b1e7232946538f431e920354101859b0086152c06d91ef10ae149477f84fb0ffe0fac98b91290aba3d141ca816329820adc1618313062a03941cf80b9121a35fa0b1cf491c36035426f81d90ee21e6401881630b0e455a0b1c3c302c623b206dc40f0a1a15e412883c10786232c1cc849503d20e4c20f845307ca0cec2798d330b8618dc31780da92bf0e0409784e323e207643b786af1e863bfc9e7912892a709dc1498291035a254c31e89a512be288c513c4db0b92480c1954a23852209dc14981ad12a60a1473c87f71ced257e1498291035a254c142827712bd287e06a80290d9a1b64036800b224526961498291035a254c31e84db050a12ec2cd85531cf23c4c3f1803126a1257e78987f71e09256688587370b3635524a9c293052206b426d8f2f1cfa00c4196876f12a624e41428f110b36080c79989591e6e48a43448efd1e621ffc29b8f0292b30a4c14881ad09b63cbc73e8031065a25563b9912d086a3c0a4a9c29112a63cba3ffc31b0ffd254e1488e7d1e06385414981ad0116136c32c8f3292a317249018cc29293386c71c8e750b56398249dd14b092d1c2617d8ced026e1c2249bc29d0c6122e6341926306b922be8b78743229d22762ad823e845f0834117487f8d264eea0d7c3030be60862067c1af23c900fe04584dd0cb20c6429b818b031200a441294030fe20df4346876f019e442c65f855b0b161fcc0dd80e9007e191243cc285221121d60f3831085a319ec168486780260d8a06fc01301bd1cae33e872a80af015c5fc432380a60c8a0bdc17b231d199681784950cc9078e0f1886690c3004c7be481f829a02021c6c303071906066b08180903b473c942478383da2fa21d2d151074911162228c9a8d1f1a3c3c1434d800e0d321a0c017068116c68878aee85a316c416846b189921ac20a1c143152911f623592b287bf13441bb8cde879707740ef81e110c10aa6618847c845721d47a58ebb03263c9a0b9c01300fd04ae009842480ef21e40098251049a24ec40f8a6d05520f940a680cd00c62c8440e87650e3a2d8c118822b0726114c0958ebf1d6a3a4426a858300ed04ae09590491f3e0f2c81f84d500ef10d403b8172825725141ef8d13011604ac3b748798026543240fc01304a25322154c01304a2093459080631276079c154893f24c21bcc3b2881da91a45445c5480f964e0eec594480da30e094a3efc02f065a1de43768191001e045a0d6cf59035a3d02244c4d909111f5e2bc94028f6f41c442b479d84ee0b120d6c4dd1d0a06b479d86551e191e26794802f1d791ade06a8dd68d6317ac63041a5839207040d24541a1e645ca158c0c505610abe82f85411f55051e0a382ae80071f743f1910b0eee3534001832c82ef05dc16946a19ffa)) (q (ReplayFast.packedGroup 6 0xa141c084070782089c60d82510af213f4271849b05860a6c13b80971852446418584910a9e368c0ab832923d638c22a7cfb51ca641f4634909c8923025c4b389331252208430a430b861605fc24880d510c9126e1278226892305fc0ab8fb51d9241f442a909c880f089c12780610526089c27e838109c601ec06d828504ee446404b8c1b04a226ac0c392c105860a6c5518a150ce2101c248849b203e38d431e8cb08937105c0ab844717e912462cd9218812f00bc04b440786fe03b4a8881a32161091606a8b24834742e476b81a31cc5089e03084fd03c7138c29241b1961a27720d1c1570765060612694c11535025e01580331c0d018604b81a305260a14271806104a214340d894b707260e3c2318365030228b445f8b7d16ea49643d9871d046201ac49e418186ca103c128850d083a093c0c383cb044e06044878a2114a64b34569418183c609144b2818117bd091636181d70bc21da45ec945b17c1089e4708c8311b222d4943886483c72d2c5a1893313aa2d320d8c18707260e3c2128c1b0a3e11ec0d8841e83971fdc74a40978346103c03082510a1a025c96089bf083a093c4db89e913c230242f086c2812f068c1488293050a138c04b8061084a306c28f841f07260e3c0d8847b117602a416193110be6072c2d7836c8397138c3db84d083630ddc35884d083470a4414280db00f6138c04b806104a214341ad81a3057202a48c381b1133e271447d89c10442167a0d8c0a904a228b46788eeb0362114c45191df0bc621743f641b19ca6064c70541a386b6094428682c3193e3354098921516e626fc51688bf127a0f2c37a40c7848a094a054c1f30345018603d852b1276103c1c783650726114c06384910572101c27191ef0a4a0dbc28680db052208141268061048e078c05481b119660e8c0e585750aae089c2d0449997c6202c05341e38e5e0e8c0f1849305f2155c0b484990326354424d869921c2153c1dd8b89044e2a2a24ccc630931155e5728a511a3e237a24cc49b0d32438424c854f826e229224dcae3149e1c24543449987761a6424c449391562c3c5888b8914d1124629584e323de01ec1618d25083e24ea203c097050a0b4a1e0c37f1cb6421484f80ed071b055c9e84047a10642247668d5d1ffa3584023436989b6137c84140c7812e138c142836905fe07ec354852525860e7c1c98463018d0da604b84e300f60a1442b852529f214ac1ad8393296e128c23182c31916031e1698628812f031c04b838e844f07a423986631a65072e5f68bf1179623cc470418182721bd2063c1c909c6031c26484cd1a920ec42b48524818f01ec27181cb07260e3c22181c9254a31c44868d49098e14a41ad8857052615e48f28285221e14bc0de80db0522031c161836901ce007c986847b0946092c11389ab0302153c72790851f5e3fc483c8f791d8600ac4c44369839206f40c2838d1b5d031e6a4824f10ad01ee01b8207018e011417f824f049a0c4c19b807b089a14f4027836906de215c9528d4886d30114126803700f6013c17f83130a7a475c2268337018e124c266862106d20614a628d4886d30a441498285018e0114126844d23ae00dc17f831300f6013c19b831501b609dc0c3847d035649441b483c1080d0da614880c70356114c02283a3062a0934928847d09260a4c142844d23ae00dc17f83130a7a0da40b2807b00a20cdc12782471272018c207841f071e12441b2855709364c7c2b681e50b7a2fc45728beb17ca2fcc2f182fb0d1d16f60f293e907762b8c5f68517222d15b646f889911c2229434987228937446c24d88df11c2145c446449b83ca126c5718a4f17d62f0c543449b8936319c3df93ef0f5e2b9c92b8ae089270a441498285018e0114103824d089a475c01b82ff062614f41b4807b009e0cdc18a824f048e24e403180db04ee124c0c381ab24a2312c1d18453080e103c1c792a506ca15d42d081e90936319c3df93ef0f1e229457291fd15bd101e01b807b00a2101ca3d90192a223f022a5c045049a020429fc33706b1124e1038045049a00dc03d804f05fe0c4c29e91d7089a0cdc063828507260e3c95284431a92443c0c243c18926312c2f5860886d334a48c843279da2064c83d41d783c24ec20b1c63d09b652e2063c1d7040e036c142829304ee152c2b680c71d863b347518e930066137c29f82030b3614dca0194d50af20c9c2de84e70a49031e7c1856d0a96075c01b80db050a17f407680c71f72420c26f8319005e0cb43b78645007601ea063c0db05260a140eb80c70a9615b42fe8f83006e09dc0b18faf19ba14fc3158045066e01ec22691d7049e0c4c1b4829c82c7166c06d80ed09b63e0c0b1808b0a6e036c01783c082c7036c017831906561dbc3228a6d0076058a2fec02f1fe23ff47c7832b10aa10bc29b91b128061dbc3bc81871ff218ac2bc910b0db2120465f937704720334406456d8a96036c14282770ada136c31e85fd1bd618e401781930a4518e68d88ea48bfb18f42fe8e950a7e3a3a2fec63d09b600bc0c981711f22161e51384bb18c915b62a580db050a15b47cc8fc51d3a064c2d5456d8a96036c14282770ada3b5475680ed059235f49d3873a8adb064c04585532012157626f81908aa7064c01780ed0b360b248ca811c8a97031c14285b1006e036c149827706fe) (ReplayFast.packedGroup 6 0x1a2c39b85ad0bc6047c09b85ab03ba36a40b48323063200f472b8cd10476058416786ef078210c201ec5ab023e077439b8da902d216b42cd80ed040600cc18c881504760b3c29b870f007a126427491ae807b00f404786ac8477178c17d813701da080c01983190ea21d543a78745100606ec3ea8653014e02d4274857b0a6208ec2b1422784ee0a4c14280db00f6025c00a83f71ffa16ac18c803300c2295c909876f1ac2357472c80ed0e6e36a41488d1703ba053c3ba87e70b36119c9aa868b044e109e0b4933d24da371c40b8645007a06ea1fbc0610526025c52b80db24261dd43f387790dda1dbc39b801500f60a1413b8323204a38e420392130eea1f9c3bc86ed0ede1cdc19186af006654441c3911f01ce407c80d80eb20460ecc98a841e87670f941fb935b201903aea8880e70c7e076423084270b260f8204bc06101d6025c84080db00c2064c769409781d60ecc04b454f85361ca21d9c0db03260a14752854f002a135c13b8ed10b06126a04bc0eb0a9e0054023806100f6036c04b8e4f07663b0a2a7d08302770a4409d44338eb236a2075c0eb01b63b0c0309081210601ec7278097002a011c1d9c35d20f6160c06a8dd71ef20e6e341823928be3eba075c0db00f6025c149806122ba0054142827701d63a9476a863d02e103ae06d807b050a0a4c148827701d6252480480ed215e03544f142f18e6e36a2075c0db00f6025c149806122ba005414282770c7a03ac0b8900681d70a4c030915d01b601ec04b80150c7a148c1788e26802b036c142829306fe03ac0158015210a4304082ced70326041200ac29301b60184075915d24261de436c80151d9e085e2199092802b09dc14980db00c20a141bf820301da03ac8ae92130ef2085c36c831900560c2c0c9801501163f846bb8118861700ac1bf80ed1df23ba41859510842f1b648528ef7032635dc86941199dd24e447ed40eb852601ec73a8e5b00df0a141bf80db1c2200bc0c98118808f01ec149804701d601bc708829300f639d472d80db050a0dfc0178119a72238ba037c0eb00de0a4c860908501b600ac142837f008e3b5c082d3911f8d03ae13b829101b601ec023806f01d604141428ff1042e046483d858307364754076802b1d8635dc1d980d514f63ebc3678067104e19121cdc06f20f6011c4e18ec304a203544384105823218f410b80eb008e018403d8293052204144e391d5118e28cc035894685e300ac26b863d0a463efc2c187e51aed085e08c80eb00de011c03d80db050a0a4c7278e5d1c6618f42c185510fba1cdc6d482c905e10466037807b1cc242bc0238291137e475445f80d51da90416a529505277246fa075c06f00c242f4037806100f6397c06d802b09b601bc0238061050a09dc80381710c7a4202037c04700c201ec06d8285052609dc0198a57042e44843bc87750dda1f9c3de8d1500de3fec71b90251a36404c1c3863d0b9217140ce85970b2a1a4c303857d0fa101be14280db042e011c89087790dda1ef468a82770066047407580e90232447c3ba87e70ede1abc030829314ae01ec08290151c72348480d838702aa407c0378f6724ba40349ad93df07361bec3d3932107e616542e34105820a036c10b8491a2421dcc89687750fce09dc0b1410581b6085c02391210ef21bb43de82770066447c3b780610526295c18c807b050a0a447f98e311ffa3fd42c1838709623fdc606849124ba041210bc0610526295c06d8047050a09dc1bf81cb81da4842037ccc30ef21b343b7871109de08a4020821719a63bb499b8b9b00dd011e0e5827705220a4c14280db00f6018402344b1845235d2185ccc30ee644b43b787370ad9011e019915d044e153c18592130ede1de43ba87730e6e1bb43f3912d0aae011c0c984b106fe3be4076856d8b0615441728d8507cd12c60198323080e160c31e819d896218d2023d15d24261dd43f3876f0e6e0c640238ecd1d9e3a8c08f8da90b364d540ee84670bee17ec0ce84311d25011e90987790db2011c219d19b1f75011e06a92130ede1e8421981570ada101c023909d08420f941fb9359212d15b606a843302ae053c087818924261dd43f387790db21dbc01983190b06466c5fe89cd1f1e1cdc10185ad26aa02d417d85fb21c1155e2ab8d691c0a396c72c8e310bfe062c21a859b023e16b46d48467026e0584378928e8aaf064c70781631c210c2e7a380330632330c3bc86d90aae3b1c7f99093040603b408f830b26ee3eca2abc7750fce1de4376876f0e6e064c77483231d4d153e706854f1e1e423a2a7d15d0fe21dbc3bc87750e6e1bb436c87e70a9e064c75583231ded153e8528ffb21463b2c6b6859b01da16b46d4919b0bc6119c40a928f0c664efa24dc63d0b3617246ce87f883970a4c24d8ed709360a14752849b1d860a4409d849b1d8609dc0e545298b06080c294449b852601848ae807b01b60a1413b802f03260c9c7278ff12106421484080d5040603b42cd85830d6e3de424d90790a5313b47d7831b00f1126e394891705360e545fb40158dda1b6408a93e50029124606d91210ef21bb413b8033023a003c36c929e880f3ff40c98eac833b05a40ce8c571d961bf41e0c4e926810c2e04d80650029089e0ca8197012e3b0c7678ecd2a0e3a8a030c06109c613f429480db00f6018413b82910526))) (q (q (ReplayFast.packedGroup 6 0x1ee31e80ea8077011c00a800101b601bc149827722ba00ec03d80970aa63f1204bc07b0326072a03dc59b005603b477a8ed503b248441968451031a1dbc31b926d05e100ee00080150c7a011c06d8277007601ec0c9826f28a23f0a03dc63d0b361144769403b8002005431e829322ba011c2cd80db04ee00ec2288e95059214dc4ac84330fba15342c18326807718f404b40158002036c0378293002a00ec86f8ef90326430461d90d48077036c0008293002a3be401d806f008e0e0486090c50632010c7f093e70141005600080db00de00ac0238293020a0a4c00080db00de00ac023801503260464122919c802b046c14280150526036c02380ed00de00ec03d82770056000426e85b11d3e467416482b30ede1de44548a130702442c39b86cd00d602d208dc2930002036c023827705e501ee149807b019a000406d806f008e0a1413b811b023a064c77b915d0615047614980db008e01bc00080cd00f60a1408d827722ba04741858ef6823b033405186d90ef21fc208dc02b1dae064c3e48fc680f7094403d828509c6215c8f78180816b3a7c76d82c90a6e4e0411982590472083414d87eb1d1900ee01d8293000201ec06d827721623b5c0c981a2807b064c6bb403b81b601bc02380ed052609dc01d838d21b900ee26e806f01b6011c07682770076055c8f4403b8526036c023800109ba03b413b921103263bc2000c2930002429c84284dd00de3b3c3f887790db2085a000c27701b6011c037811f02aa00f42cd802b01da00ec05a908102360e0483e9219023a055c37386c515a2000208dc27701b6011c037811f02aa00f483c803b005603b4021831b1f5e19143678d7720f502d613b80db008e01bc08f836902aa00f42cd802b20f6160c35b8f790a520e6c83c403b81b6047c1b4827700de00ac01d804702aa00f483d80d5255a3eba01dc27701b6011c0378155007a00ec19340018536000201dc27701b6011c037811f02aa00f40b89081016a00ac07680d502362084373829b0d8a0006000806d041e00eca378f7882e302d4315827701b60054023806f023e0da40aa803d032a41fc0c3859b0902125483d80d50b061b2c1e18f790f2e14a439b90790a9e16b205ac15504ee036c023806f023e00f405a86cf064e466c7d740b5802a02d45d241298452189a05ac0db008e1cdc2d6829b04ee01ec037811f06d2055401e862d0c6606240c58d470b3600ac07682030252420405a90790e52374c7bc804120f6176c7d740b58d5e0c6c9ef84ed016a1c3c29891ae8253036c02387370b5a178c13b806f06d2055401e815720fa18b43198d431a8e166c101850d070204a46e490790a621ffa0aac11f00de011c06d827721061f640aa416382ae345a0aad083063235746b083690b3600ac0769121295648443b78155029e535412d87370d16109c6d4411f9d9a011c06d806f04ee3b0c01ecd5109b6166c015825b22425354319862d0ede1de43b886ed0079023e20894c680df011c03d80db052601bc73a8e591c5a0b246d4873b0eee4484730406f852601ec0378e5b09b6011c2cd8c27002a036c142829104ee393c0bf8d690066448408f947708a2061c3b787790eea1dc40ee8e550c5618cc39b86ed0fce16b4047829b0a1a0b0c88b840f153101be023807b01b609dc037859b0c7a1144703819304de389a075c2c9086501be03d829300dd025e017819302e1011e03d80db050a0a4c13b8047012e111c1bf8e330066120c12d409781d6036c0158047050a0a4c1bf8ff1012e064c75240eb850a0a4c1bf80db0056011c13b80eb09b6058c19640eb850a0a4c1bf80db0056011c26d832d0ef21b647518ff323363e3a023c0470a1a0a14149837f00f6036c13b8ffd1c723484691802b01d6407c1c09009201a137c19680430ede1abc0ce833b07ca065a0cec4b909e613c4a6a825b0d1618bc6e44197850a09dc06d829306fe011c2868ffd00f638e401580eb203e40241c0900d0086065c81184070056137c19687790dda3ff488f92112036039c1ee83ea832f137c19687790eba1dbc357863f032e12f4567825b1a320bd425c85950d2e196c19d40eb850a4024142829306fe137c06d807b050a38e413b8407070d025e31e84db1d4a148c7c84047850a0a4c1bf801500f6036c13b80470cae03ac04b837f200a3fc431f8ba6812f136c04b823b1ff5025e01984db065a1dd43f3819d1fe61a8404b419d89b608ea075d0251ffa38e481184d70056065c25e901b01d64022023c285008e4024023828505260dfc03d90071c6640042c18ff11f2214dc2a687e30dae466c7524061a94a4ee2023c047002a2d72023c28505260dfc06d8a570066005413b91210ede1de43ba87a10dda1f9c0308046812f160c0ce406181de537c1419145223d011e06d828505260dfc890876f0d5e01ec1ae8363002a011c8128e3920360ecc030881b1ece08a451b406187ba008c1b5404781b60a14149837f00f60d74019801509223fec7188ff30b0612c45d18a6b1ec9005613b80db00c2005404b829314ae089c023823ba426058e3ba87e70ee644b40b14047850a09dc06d807b00c2011c00a80970526295c113823b1c623fec019835d1fe6160c2588f650d0608e47c7945f1d4508ee90987750fce1de4376876f0e6e1dc41918d51011f166c233862d26aa) (ReplayFast.packedGroup 6 0x1da43af87010ec21a440f082f7090e50143078dfd24b210dc5d59105005e0c7404691370b3203bc50787dd0ef61e849ee83d301622c0c1f7813f0f9a1ab42b0884a81cb093c53740a784a2279c4f489830a2e23f434989b710ea1d9440194b113c204144f280e5014e268408a81f9095244744e5824908c648c2072c1f911fa260c12889e70a2e1a4c43a8765100652c44f08761081e4c8c25489bf0cda004c4e58463049203ac072898b23c610244578057021234344d04115883a26fa082c9e911fa260c12889e70a2e1a4c4db88750eca200ca5889e1082e0ed4082932b137e275c4e582c513420cf405f94c5170d041647e841703d2125412889e7077a0ccc4eb89bf19ca02fc92789cb00420dc43c540eb80265302073c2fd0fa5036e5a98c0e813f0f2c8d988f8813b178c301406f89b2344a01dc06f0e7e0c6462281ff013a036c01d8d591be230d426e802d00824ea46378cfb1a3a022c9c880a5030e064c35a8ca101ce00e414b812c8077036c037873f013e00ec9a9409f98a2311461080eb019a027a06dc09d00de1cfc8cf93a90bbe036c67d8c6f1ab237c46508d1d006253fa06dc4d918a200c466c80db1abe14dc1f38d4e81b7341c69e94ff190d027604e8c410ce619ec3288c4506020c0c1828c55189a31cc63c8c490c7a0b244ed409d80de1cfc52b80db020a027469e4105820a33ec9cb8df71ab2466431e87dd2362442c650935f25ea3472082c031060a0bfc0828cdd1a0218f408a82530af22c4c2a841159f063362082c0310a6e0f9c08280cd16724ab2082c53700620c1417f87d704a5036e39f803100de45b406d8105183a2cd429b8824820b00c407593971bee356431e882481d700c4622820b0d0a075417f84b10af2031a06dca570ce619ec3288c4506020bfc6f88c371abe33f4114808b12f202d60c38190813f08a4244406f997a1cfc04f8031060a0bfc03782530af234f44818cd8813f0c0c17f8c5100020aea04ec2ff008901be0a6916c8097192c3268210808f159c2b585ed0a050056029943d002647b2008c00109d6006ca18400d8002003400a8cb9008e06ac00890bb2106430432b91310c7e2672008c001001a3f1465c80470356420c76a873f247239840758015236a009c00b84e31912342c0088f8120120104076827912ee20b4435864500d61b9408a4047801a000439f806f001a000465c90832262430476a80eb002a46d4013801b002e48e47e2901d008e154c80440479f8a080484191311cc23c547c08041161242cc18f80ef1b69003600a8001247200347078e2d0116011c2ae8e74808f00340009239236a006c01380151c1e38b472c80471ce230dc03740478116012c0c886cf0966137c88582371cea0b1c16494311c7100360068381000246d400b801b008e3c547c2934b063203ac00a802709c6004468580a1060e093c1238315062614941b794f912f6123c65584e701e20b1ca0383e328fa0e5404e809f1df243147f090d7067208040458464813f448413f82ef0ef102768538ecd06d24df47dc4047800202d404b836f0c26138c00680970a4a000491c938f236a005c64482c5062a0e7c123836f1a160e040758015003232e4023809d0cae070c04f92a506ea073c651932908de1cba04fc90d132a21cc06a8afe813b138c292800124724e3c8da80171912215c1628315073e0dbc6858015003232e404e82c12652071c0e782d3196624341c28f8b132a064443989a909be1e1204ec0a90b0a2f12023cead0b563be2006c00126a600340238b8c801b003404f80eb1972036c04e8157203e35ec86e85531fbd036e0b1909c813b000400680eb002a46d4013810506fe02747f0400d813e036c000935301d600548da8027020a004486e93e70019041607584df013e0054082937d1fbd041626f81570fbd027e06d800126a603ac00a91b5004e3bbc0ab8ecd1d3a027475680111df2137c13f8386802300048da801b0e56138c00894312402342ca698c3d23860d9c0e480c6813b03b413c811725be1b9425984b5292d00360ab809f00da002c00691710139027e36486c70dd21b4c04f811681d7000465c8e83002a46d4013801b247204140d68f0b01163ce407584b3023246e49b5872c82330b1c16494311e350416000923919723cfc26f8f0b01d73a0c70d81ef1e7d00560008cb92472005470d8e8301d603547a440eb997200547858cb9002a00047418f3f236a009c9bb86d90ef20ca206dc001236a005c2718c88816b1d242954015800200540508d0b030e29741d1806b0f9d028600082c4812f00043a44015800248e400a406f89c601bc42285d280df00049a980478b1a163c8764015a4163962008c72b0b524804326864b039a159c66d40018002005404b80110275005604b80110076005406d806f0056011c0768277014242ac1c090b702ae205441086e705361b143948ed51f02010485780d500d9028603780430636025c00880db0056011c07682031daa407435686cf215e035404e40978002005413b80db008e01bc015803d89be4f1a008c01501b602843fe87772242011c00080db002a02843fe86d70076138c04b8579002201bc74a803d1f7d028613b80470002005426d863d0b361722008c4db059214dc6d4873921f63534008852509ce07da04bc277008e005426d849b0001)) (q (ReplayFast.packedGroup 6 0xfe4224436b8212518a0a8c3bb03da1a54035841708e64c2c6cb8667036e06d40a8428387f60a0a09ed0f700e500fe09e803e86cf04f4635434d827a2f8a1a4c13d235d0ca609e92fe864704f49a041bb827a06ea18ec13d0d7d0c2e09e8704860304f433442ff827a1f3217ad235084908d65558853129906ce270821109a1065629b8234827b04f40d9919f05fd04f66318d710062121c2428dc1027a36e40ca919c827b35c46e084dd05fe0c046d985a718c6122c243830b1b7a0bd46c8813d1b42324c9c1843b173e0f6217acc631ae200c417a430b85fe0c046d98c631ae2370426e803109c233343158d510326148c677430198c635c41e887a30eea0cac6e042ff98c637146e083011b7218ec17f8d70860337146e083011b66136c2458d510c7a440c6d08cf91a2a09ec3fb8cee86030c046b8430586422e72180c0310f590bd617a919c8547085c15191db07f210f40e641958eea065422f42ff890e12145e98c9485eb1f8420d425fa9b64e9419a84e1258a13e4178408d8116023412f4259a53245020e8c1eb25f9069638a8252820b13248ed404d86a201341ab80d281cb096407282590af229d454580a7113207ac34b81a5150e1a9448a89f9062201ac3b287690de61b848a18a83064210745409509240e02c4229898b01ae29e46b58463151a2a141758104834b528448a8a8b0d2e029c44c81eb04b229d44fc91510f520744199945d00d62ed43b483b71506114c0db810d0dc22a0406b833d032a45e40d2898a84b32a2448a8259150e029c44c94a100e61f143f787c310060eec54589f90a2e21fc3318cb684b32a2c53a80a7113209645408321150637544fc4259814e226454585cb13f1029e1248a750492029c533825904a209241808915151252343b288031516145ca1794a105ea2a1a053c0a7049209641838a8b058a09241828683014e298c12c825106022454544948d0eca200c34d81e70a2e52c454193f1193e2e1c2d98a87081e0ef43d4930915020bfc6628a8c860b029c12c830704a209241808915151252343b288030d362a2c162851729621c3454140a784b209441248301122a2a24a46876510061a6c0538a8705ea2a2c28b94b1285e2a0c5338a75083a000442842f584922a2c17a840f04b2092448a841514ea2a0c0098d0326462a343368a7926ca118ca60898b150a10241e28c4685eb103c60a40a7849209641838251122a2a24a4687690f8e29d40f382f5151a004c92d8a8b294221bc3d494c7014e114c99c42f5849209641288301122a2a2453a81e700422a2ca5083bd08560bd4540430392c22f6c4f24301849227e217fc25114f21ee4a7842f599ca2a0a177cac323b22fc212cc24d049229ba0f7cac5120a27f407a8a02820313fc6798d0d037e108425540f182260012073c001008a09340808045062a103c040844d06a603c407386df03560e4c70e92af29a60eac627825881cf011418980e7038f00dc12140e7808a0c4c040835301e2071c0e483b10cfa0764073806f098a0bbc16040e781e202041a981c9075a011418a83b10cfa1134221825906ca0c4c09791492602040403182c103de1074a0585d5081e0e8c3dd82f501ce0bfc2f089e117c232745ec42ff97ea27a49fd82ed0009039e17f8bf517e22f9c545940f0d1a183c3af80e685ff0bfc28b880685ff4ffc8ec81ac85eb2b1455e8ac31baa227a01dc03b126d0bce01d866085e300ec33f42ef8076104a167c03b10890aee01d8f34856f00ec54942b38076421a151c03b16b10a7601d8b8e852700ec671429180761112142c03b16dd0a0e01d89d884d700ec64d425b8076503212cc03b26d1091601d8c3e80b700ec02d40b3807602ca003c03b000d090e01d853c847700ec280423780760d320a2c03b028908ce01d852c844f00ec293421d8076146a10cc03b091d085e01d848c842300ec1ea420f80760e7a101c03b06d907e601d8348820700ec08141f780760a720eac03b0431073601d81cc838b00ec0e240f18076011418980f1006e14f2078c12f008a0c4c18a8101089a07548eb81f701e207e40ec80450626071c08081f7058219f418a844d03aa475c07882b7040609cc262806e84071614a03826b292611fa0fcc5910aed03c601d81c908c649446a4890d071e06142a180f105a907de22681f71a92130c03741f7808a0c4c18a808103aa0b040fb841f08f210fc5d641f7839205e40f7c03b06a6107c60288ef1a1a07661218f6e83ab103c03186df03560e4c0ea8d9f10e6274c4e48545139d04060228001020200220eac24f1191072e5f28bf3169224944f341c3a74a0cd20d1c2550b6e06760868114832f00ec979848c831b00ec5eb802316d50606283821c82ff09e413d81ac82e32c5450d416383ba4f320aac1e1126104fe2e685cf09a104ee4a58113155d04b69cc8718823f09fc31e8586823b169c309411b80020a8c104411580020a62037c001248d01362b4930115e900167978f39000a3cdc799806f1cf9001679c811b1c2a001493482391e0639f426e8724800b046c70a8f3909ba0c6477e811d0d1239f479880311e06013429b832d28061dbc3bc86af0c8a1b6498b81150009047679b8f331cfa3ce4037c95500dd046e79c84dd1cfa1fc43bc86d91e66466c781411980020b0208ac3b91e65041666487630fd2) (ReplayFast.packedGroup 6 0x253c162813a85af2e8c5d091510ed21e4c5c894f122a62b6c8fa8ad70662103c64f917a8487055405988cb0486114c13b82c507a604ea0aaca37016609dc4a581551662079c16b88cb060a2e8c5d282c5276204ec3b28763246a4a3419288030fd22e9c4d98453081e474a182c06b03ce52343b486e1066a2e441908b9d1baa2e9216bc155166228dc0598277129609440538ba3174a49d416282390d36523409d87650ec248d440188af174e52c456b9309173a103c428415582aa09344654155849e0c12059c94b146e02cc126824f11962e8c1828151174102ce4a58a371662079c1d48ba122a21da43708155119601ac16b824308a602cc32e83d3946e252c5988ba10d3a356c5da810d035502ce32b80b31bc21a7c246424396622e846ad833282ab0ea455782511746029c2ad8b3117421a744a58a3703ce2e946ad80b324ea537419981550fea18ec12143a9929628dc59883a91196094412480a717462e9493a869b291a1d943b08803115e52c456b8b9d27e2052c2f986831ac50ea64a58b3103ce2e941d4876927610ea65988a37129601ac1d486f707a62e4407281e7155e2e949d891430ec22e748b78d390afe082c6928ad687a7252c0f38321174a450c5ce43a9946e252c03581e704962e8ca4687690dc20cd45c8832126022e7419882a917490cd61dc912482a305445d24305819a2e8c4a58a37174a15dc6ea830485af232c5c890032249090e0108ba682ab3784a78879f16ba252c198833d0df22e720a2c57d0c5a0c0203ec0370766053440f835700fa461c1aa82532602018c286814504621c8438f86e10ece090c59b8b2f11660eb40aa912484870b5c467824317310b5ea46894a848752ec0f593b1177905165288a35111252ec50e407d829a378401b812f10ae05140a6844d00fa041c2718686828b04bc0a290ac839307240e08242828b422c7708fd3028a432a167c40f240d0afe22a8b00822304448828a0e8553079c49193b0844f459c6f741fb89c20b3c96b411988c6129a05ac037049a0cdc0408119016a0ecc1ac40b5816a412c760903d1f5a051619584dd07a5046605a812f028a046483a904b1d823eb4830858307510516126803700fe013c123814503f6069436f84a31802089c07381ad092208de9288a36828b051419b8053000232ba0a2c0530a1503ae90987790db2064c3d5800f242102d605a8a6d20ed02d6860801301d63be411b8fe10116051452b80b5243508de0009076828b00dc1d9907681d706b48608ef91fc2429c045876d25ba1eaa059cb31174a1ea45d0405d81d6103c6788b73182a11c4231805d081e33c4991866b0cda305425286a916e6006c01181451bbe18248bb81c9017e042411b82d71a1e04544d582bf05510176991866d182a1294231847100ba04241f084c9098a02cc5b08115248d0176202840900ba18c4a6040eb881e09446a580eb182a4c8c23184a50cda45844338b73016652f46cc950d080903ae207947b19e203ac19a85a3289d0cd619a886681674c8c336925b120e5304059840a845b166c13d863d08cd046e000811b002e3c5a096c12d2549065e11694888207040c0cb44918f9e0e8a1ebc517247e0c4433183d6891f33243d89258847b1fec96d823c891b45242b485210a3e0a148b3911289170b0c1ea4489a8f60f5223fcaf908fd0ede1db90928823147c20c83de811f10449878e19011d121e24281ad000a09ec78c4485890a3fec13f837e890b09e48b444838d46457a23fcaa105be2a5a1e8cf69207238f481d83d1206111e617692fa82a3145c0a8446d8776379a232c6930c9105260a48b22868300b425842718d3609c20aac1dd02a9007e00f834088c3091c341443993ea21f44f991a10f7e1ebc4d6843913dd117e6058c2a80f3080403c43678b020d9a228c1e715610e9618383a485e3138417842bb857636c2227c9b120b911261b88b2c888f1c5420f4295812a09340d590e721de0a542f74445913627fa21fc1f700fd04ee4e58083027510f66ad83d4886741442ff9054827704ec15044318bca4682187c30f249609c20f0c1e103d621aa215c51f21f106ce2c681b2873f14d41cf44278f3e01da20dd26329da1642203c1eb080d083e271820f0a49104e49f842307a9065e0cb83e0820750d408144078d22206432343f7899213141118cf287df0454162429d853a01fa1f5c9af15890f9e01c800126ad05ce3608cc280a700dc8ee805302e50f8e5c0905a87bb1c5421243db884a33c41ea43d981062f4415043d5a08a41ac26e8eb9206a3e9c68983d38062188a1e8c02909aa11b21e5c86512c624cca11895687874ffc041800484e31a5c3488c0684db09b4612827087832efc1dd8bba877b00bc0158e04876f424431d908c876700048da422f8afe47fc11743ad9d6e3e9482f885520850eae1ed9134873f1e1c9ef42a19e4239ec0188f2b1e3e39ec78084dd0ca909665e082591779056e18e815a841b08343fd8663054109f62cd827d29a90d3e11589ca856344ac1a7850505610e6e866863d219d0e3627f92b6870f192c32681cc86eb01ac0ee87650ed21bcc37081bb18da4db21b6c5e3170a04dc106931883a302c40e8431b930e2604434898503da374210dc4f704350a76027805105390a4618c831b215109ae2668b1884670a441358233089e)))) (q (q (q (ReplayFast.packedGroup 6 0x1384920852b0da2070c12f824f01ad04960fd839282234abc0ea41038002025c5c64101812e013206ec6930b15029671e8e0306561dcc01884dd014a388a06bc4e129b61a7c16282c30512040421240ad895a2ada033c0ad0336019c52880dd014e237c5f889630206323c035861b0c164a6c2298beb242e21ea056c067158629440cd80ad0d4603744f38be502d6029c46f81df12c6323c03c806b05820f0c1708b110c3a362412392c906d6039417e80af065204e45ee8d8b262207349de8b78815b03744f3806715862fcc17683c312c5019e08880d717ba05045f88a510bc60bec0338bf30d1609dc05388df01ba279c0ef885912c601ac20a85e7182202b48a184ed0a2a2c4437787430f4a1ebc97483f304aa04945e7860d17ca0bfc29c925881af258c0b180a714a2035c5a48161230d058e0538a5101ae2d2446f806b0222019c5f98bf101ba279c5f581630b6e4b520b0ca51014e237c0358bf10222019c5f9868b01ba279c0ef840f083a370c88b411180ce2fcc5f88a5101ba279c05388df10b22b944b180d716920ae41308b1105ca05a430880ad17ba44ac12a82cd0eaa1f1c437871517d502b60b482f900d61a2c0ef85e1027210548a18c111a8a2acc0ad86ef0a2614542dc80ad01621d3419184010a764a3a033cbf114a2029c46f896301ae01ac5a4806715ca04445f5836d02bf091c0724111814e294406b8b49281602ca033c2b900cd040e06e82ef0baa020c64781ac81bb2de44b180a7022206d45f580a711be07940ce8a51048e01ac07280af01ba1b74379815f02c2040c09b8c0115c9057e0da8beb0d520b3a081c0a711be07940da8beb0d522944035819d048e039405780dd0dba1bcc38a81f502be49840868bdd034e10741908d8b02060cfa088c1111691066e0cd8b48836b02cc05388df03ca06740cd8b49017a2fcc23e8be5264e1f1487a824701ca294405792bc833b029c0ce81b7169106765bc8247033a2fcc05388df01ca06d45f5918708ba258c2078bdd17e2079409c8a510d161c54035926115661bbc177916f0e860ae41068ae4836b06745f980a7092a15d40598a5108fa2f944b19217014e237c035845503da0afc3e187bf0de61ebc5f88b8502c249845728131036a2f742f994b3078a488a0cec0bd0165058e13b896317e2216442d8beb242e157c4378b110f8609843798ae50e96058c12a819c8337029c0db411181ae2942053c05d016501e60418c8f0541017612689631692079c0ee8be500ba2fcc93e8beb0d3a01e405389e708ae4ecc3e540a788ea0a5203cc05d17e649f490b405d8396103c5a4869103ba2f944b181e7019a0c443b487630e021d7c3f4811113ce4d945a4862b039603344b181dd17ca1a440f383110ed21c043af87630fd204444f3805d15860ba43b0916f0ed6103c30780a705fa216c5f5896b08aa0c348c691050b762de406f8bc90ac201e4180405da552218402e41118c1e1a440f3816b05d611642478925048604440cd41cb83ba2f943078b490d2218ac4b181e7019a0c443b487630ebe1fa4140830513ce072c1758459091e090c088926a860b4aa44308b7885032d24348896303ce0c443b187e90ec21d343b4870103ba2f9456182e908f2279c140810d241a2c4497b914d28022b9412a8647061a114c5f5923b18fe19b439a428192c6079c188876122de1d943a080a716fe036c1e38063026e2f744a78ae5179234e410582811a1901e64b48d3909ea01e20eec24d072611ac2348463242e36aa0ebc33d06e20e2a0dbca5112c6035e05988df00d607ac18380d717d62de48a887690dc20c241e9945d11be035c5bc81eb00d62fac8a887690dc20c24183840881af035c4f381dd03ad035e46f806b03d648d45f9869106221d943b486f30dc24d942078161036e035c46f81dd13ce07ac91a8bf30d220c443b286f300d62de40598bf126ca450c20e8bdc83bb237c0f5830701660dd434882eb19921da43b1875f0fd207745e484ad17ca123c22c860f2202090a0eeccc900d60bdc63d8131026e04e45728bdd0be60c120ebc1dd21ea1d9c0eb8bf083bb2de446f81eb03ba0394035883b01622f24980833107520c845ee82a917e10ea60358beb16f21a747a781b7015e02c4a2e80e507522f221bac8df00d62d240598bf303d60bdca5b8beb16f245443b486e106120fd40688375081304e45ee87b904a50fd68fa83d384a60ea63dc896a8613237c5e4857522490c165bc841d08120f146238be508c60e4a0eec0af2839019e1d4806707a62d22033c30712c60254a7e89e716220b7418487650ed21d843d3880322de2d2416e80e503ba0c1413b862b04a600845f88a510d2e019c2958dc32071019e0098e3d00ce10a45ee8139082a52c41fa9321261e33fc3c0442999ca1c3489f8bc887a7258c1268715062e237c5f581bd037e29440358bf1242e1a541ea870b16f2111c5e480b30be644aca598cc502110ea61d4824716910ea6a7e8b110472029c46f809513ce258c16e8a5117e201ac9218e3d17ba014c386430992c6079c184430582ca05a49f68b1085af094c93194ed2771090e2478437085250120d9c8c1092206b20a8c58f036503c617680f081672d7451b894b02aa2e8405982431196093c0a88ba284870934059c155146e02cc13b8b3104860944053801305ae) (ReplayFast.packedGroup 6 0x41d43c490e5007a3faa099c027089d047e12586e323e101ee0ef83b6804f15e4001802700f600bc01894030a6e3e9203dd05f004f093c022800300f6009c7ec808b21224a6408f91e5049e4344017826f000215e473481910682061c7c3899102360b5208fc07b005e09bc001919f1f1a4df47ec407b804e00bc0018031049609442bc807b09d6177c1278017120600bc0008fd71c563ecc1a08f61023622e416b823480f7000c017826f006200042bc807b023e3f6c7d9832d225e44ca08fc0310eae0eaa03dc003005e00c42bc811e804f138c099807b0da205042bc8003001a00bc1d980271972047e4818f091fb6047c7d9407b89c605042bc851f02e6003465c83b3005e009ca01852f0b1a163c127807a82e708440ee91c48267138c037923902820754271806f042104a6005808081fb4b2417940039d6e3a647638133280e04cc1638ee70a6e3b440948ee509b203f47748003233103f67688ee702523b9426c80fd0bbe467c2758e091cfe006c9538d991dbe53bc17692e482673b440948ee509b203f40998ee9233e004473f8ea701da09e48f441339dce14dc10080011da204a477284d9063237ac753811b22120f347458edf1cfe13bc2cc84bf1b1d04a675b81031dd232e473f81cb1d6e000448c80fd9d6e03f477284e302523b8465c806f1cfe055c70440fd81fa04a477085ff031d04a675b800102520f2476882c105363ba477385711d4e3b1c13d910d045904a673f8ed10252382475b8001058a0b0414d81331dd20664753811b054a3a2c0b98ee5236a0e040058ed922421dbc3578711262e086c1ca823928fa0c4c18a824f05a2083a0ccced11dd23adc00082c1053600cc60f85ac826704a47048eb70002139464b800b1d8e3a9c13c839c82533b440978053066e3b947458ed91d6e000407382c10536306201ac035053903f607e81331dc23adc0738a5281fb3b44704802d03323ba475b8ee704ba3b940948e7f07ce3b7c2cc80fd25e104a6768912104fa1dc475386b30252046c745425d9d6e00040cc8ee9197239fc56281cb84fe3b1a0ccceb702663b8406b8ee51c12000427582c514a6005c126824700d608a446288b91d1504ce099818f9dd23adc2ef8e0902ae0f2473f41339d6e103c099818f1c1201ac0ab8e7f19720d8c00588c4831f29b40a1c001026b48e429f4133881e00040998e092472152a099cee71da2055c56a8e7f0eea1dc465c87e70d663b9441180fd8c7a3b1a044c0891c81028e20f848881130e5c72140878286214c46e400f826604d435d400b819a00bc137800b1d8e10b47d9400b810e09340058063005e09bc88394c124b60cb43bc87730db244b4139800f1d3214dc9db91990c563ba48cf91d5129a000475b400f819a10b40518fa5030e064c0cc80011e123f5400782e6810f00bc043800b14da03341378eb7085a3e92043c0871cd6137c0668e090062072c71592ad1cd1021e8cf8e171c1239447158e6903262152005c02f04c2002a007c0391fda03f415b400b802609bc066825f233e002c2168ec71dce382495d8ee88017004c13780cd1f663f6474c8e2b1fb60cac018837d0c7a1dbc3bc87750ee6002c00780870112209439b86d90fce44b4a1384bb0a6214cc0519133030e063c7f68f9504f609742e1869306910986137824d01420982139c0cd1dce4ddc7ec426fa306137426c814121a1098601780cd24261de436c82611f66360c74c4261805e484c3bc86d9006603349bb8eb684bf004c0668f491cfe3c2462c8e16842305ac150420d9d7a411c724894506fa022c7d441fb81060c0c15041f986561fc470141f58cc621fa0f2c12717fe03e4a7241df8c820e6a0eac28b03a90776145814103ab417c7d2903120c237ac7f341cb9cd243c4728407b89a207e41f7402f9da242bc83d8fbf03963cf4017832700f642c48c1863d0a4501ee03d9001051a16a427281cb1e7a0c9c768802f1f7e42bc67a82c7269209ca03dc1cb1e7a0c9c7688fbf20f642bc13c82c900f603b413790b121fa18ac27285930bb2000482141cba33e42c401c90af1f7e14dc83d8ed1208600040e59001079a0b1c9ae910b0fba46620e5c63d04f60b242cd826f21fa061c30b41c786ba221a0e1c06b148106d68fe8791234106ce01a89d100fd06be1f68e6482c3020c0d94141835e05040b084e100fa518442b82f1072506be0b080d709c223420c2c01d003201fa0b0c58f0b1a084427085d10b1e16341288211035e10ac0b080d7020626f4a09838f06ee11342e0910f049e475c05e81fd030a071a0b0c1af01ae040c4de835504a2475c270816107aa10f44c784af1bf206f46668e811b31058606b81af0206092c371824f0b1e09442c68211085609142ee89bd06aa475c03185b70a1a0f540da809f02c2542464981b79bf2263a0b0c1071022242c386816117722b7436d8a7e836b040c06b83d5064a356a0d7c58f0206035c27091f104be093c25381af0e1a104a0d7ccf10915069e4b9806b11d506762c6946082d70eb475b81932061058e12586e282c3180439e93b082a313341b9865e828313846a593af02a2149206ec55901b9049657d92a481af02cc06b8124822326344f889a311fe50244f940d781ae025c2c6858f050a147c0a88619016605040d7841f08de04420a0c12f01a6092c6ff40d7825e)) (q (ReplayFast.packedGroup 6 0x2544dc800b081e107c6728023003a1a641da803b0cae0e3c229846906ca0ccc24e803d03a62cfa01dc5b7052e0e1c11589b513be53744c040238042004c3368675044a0fe41fd85f3140e37fc14b828d0216523c5188546803b01dc20f840f0026496c8e18021049202540058251003a035c14b8ce1070e43941158b1b142e145c088401d804201dc20f8ce50026496c8e182070492530404a800b04a2195c234838f0076007401183cf06f622e414c8a7d04ea0dbc2f890e4807701dc005801304a203341c4885706ba43943cd803b142d02061ed8077810201dc38a800b002609446dd925b017214ac03390e5011249f4486939505b2249a044c01304a20334951820c8103004c4834077892a002c0098251120e36ec5b480bb017224ec45c807706a2035c42b91cf070a0abc049808101c213740fc4081a9f6002c00980cd0ef21dc43b986d90f3244b41df919901123b04046912280ef004c6dd80bb16d222e4128893b0172241c066835d0696131c8e78385041a28dc6e78941128a0234970401580260052036c683170d018e009808080ab40ec42a8eb08093396403180490282396c26d8e25226a1f8c3bb8055238a00148908e4e80c739640158e4f00c63942024ce5100da01dc00280491c62029c70f81411cb638141de8e4f1cb20da47128319224214dc04582150edd029e2bc86d480ef01dc65c8e3c80ef3944036c02b0b063962024c049051600e472891b51cb2393c01580639c0a00c403140499ca201240158e591c9e2244031d19d0ee644b421a8e2480ab000471e40498282393c448800504aa381472c8e511c9e396c89087790db21dbc88583191846389442a8903065e46c465f93770316062466780d10eaa1d4c0dd873301d222740248644807b2bdc1da8af2807745744a089eb085a3ea42c18faa802b0f447584013802648b41248f8300aa05340318251007629444848a1b0d36079c18887650de600549a28a09026e0564086803d020d005600a803b002628a201dc013245a018c12880770076082c9518b6712962c7c34b81e7112500ee053807700263e0c916824901c6018c386803b00da02fc5af894b163e29cc0b28b5b081e04e40f382f7016e056a053c077029a004c7c1824904a24d14083407780263e0c0a6922d00ee002c128927d072611c40b9819a802b004c7c1805504a200f400a870d084202fa03bc00b002606147c1812b08260cdc213803726e901560098055297a061403b8109071e029c1b98425084249f42ea8207006e0cdc2a04109802648b402a840f0b6e09440894077830a004c9168055081e16dc005825100ee0424089ca2912962d945b3928b163d04268e7927d275d01567c1800b00260534128805500ee340c60a9323049219b4a5e80bf10a2201408384631a963664a2a41079a624a8c7b940bf87aa004c5b940559f0601542d380bf066e139495240a7871e324c1c94055806e004c071807f00aa2ea43cf866f0aaa104a036c013006e0cdc977867d0f3d00fe01b807e8067250c484402d8116137401f8190805740e4765908f0056428c00081072316420426984e51f6e4294045842f0cb242841598e568057428c847802b214a177c72b802d210100ae8408005063200cc26f91210ede01b481c8ecb1f6e01bc26090a300564254885808b26ba32fc29b82c7047221e49338ffb042a3dea036d1210ef2423c72b80a700da40e2053c6d91d96287c0898d7680db395c84781071d96000406a889e80573b2c0158e57210244843b7803301de0c7c01b839900fd00ae840802b01de0c7c890876f00da3b2c05380650c8a3eda053d0392146000408380a710aa3eda053c18714b901b60779081207244843b787790d9a1bb4015831f0b6e52ac08b848502363dec0ff80410d5a01b404d8eca805b00b48ce87790db2029a083d081211e042472b802d020e428a084cf832071041e8ce87790db23b2c053d19b1f6d021e08382cb04a20d4c8eb80870ad200dc723408784a20b2c22691d706ae092c04a824f1ace0d4c05380372a02491c939826d09864e141c280870125029e053825123b9029e1658107014e013420f4107820e14fc1654107806e0b2c026825100c614341ab83550496009c8eb844d0d020f54084810710c6330444b885115b22e5c11788cc82130e4c1c7947b08d62edc52240a78e1a4554207857900c60d5c1a992991ace29dc0848453260a029c086919f07420e4c4a58b3127d60962084c70d07ca0b2c1ab83532532359c53b8109260a029a084c2510af2096c8cf8f7120de413c1d085510efe44a2053d215081a32d41038ccd02290136165804d04a211340538dd9025e54241ea810902320e0c21d81b68233029c290851f04a21134026810914b2080c09784af037a0f5435292071bb214348eb824f00c635ac08c8389176e13346fc85f503b64fcc91c9467046226ac38f876724f104261c780b281c33dac759903f0cf24102053c6a50b221594128844d009a473c059404d8d4a45240268355095e07048bc403d80a60204094852b007a093407080e3030a52f408484210e1a00dc318862521e6229c336867d044a087415e80a702e7505c87241098a5600f41ed8c1508c604246e182a107aa41d47b99065066e2dec4458432807b0a6401e819726de411a01ec1290532065c9b78aa90542) (ReplayFast.packedGroup 6 0x1c0c641ff800e08420ecc0071275031e00380c683ab001c10541cb800e07fa0b8c00702e1071600381d48333001c24b4191800e072a0c7c007285905d600383a482e7001c0cc4165800e06420b1c007031d04a6003836e822f001c0b94113800e0592076c0070f290386003885681a7001ca7c40cf800e2d52065c007169103160038128812f001c2954087800e25ba03bc00700ed0176003805c80c3001c48f404d800e2b2a023c0071599007e003811680271394009828d23e5004e8d585d6800f001c02380b30d3e4ee4a23839308d2379400c934d00c1001e12781d9008e001c5a780a1009a3262003c087022602cc0ec8393071e11ec2218047002601141ae800706c60de400f841f185e032c0e24013810e076405180ed0025011e12780a103b2011c0ba8141019d011e05981d9071e148400f824b009a034c45c8017008e0822043c24f014202cc0ec80bd003e021c069809706ba0384062409783b202cc04380d302c602f404b8dae81ab0354492420380c608ac03241d9849e018c10a818b814201920b1c16306c5047e089843e808f050412580d309fe1fac6df8203023e0ab4023829882eb0f6c04b80a282db0a3c791414b85621ca20a2ca070c1102962fc814480cb38fc0528e4a806714ac03183e30066432202fc46106b9015e15c912b04c62ec40a585f303e6048c02b81c502ea05e402f8c050c11003e2ad80af05fa07b49ed81d90e622e2409e87bf0f960194034916f23461fec29b808b001e059e0b681672885003e1a6831d19a6003c38b4167815e05a40b3823c81bf2bac0c5833305ba037a002c083000908be3c1849e811f1a540474027804e045a0e6c2830399088e132897e842f13341fb41b1878200720bbc4b702ed032e12580ca827b0eec09e8de281bf06c406f400582b200120ecc3bb22b601ca0aac08107762d1a0a8c80f019904de1dd80d0813b46043e188030e8a105c34a813727c602740d1912682030bf4057830a8027025c6b380d30366061401b91a50bd2004a076c0e1012e007c535835d06b207640c2840f0b221a9c1259267268a131c988881d0f69038604b80871bd9025e28f809706ae034c9d083510a42147c5c385f301d9025e125880501a6148428f801f004e01341aa80870b1e16341358097080a07c433a839307be11ea04bc04d0312163c1aa85210b1a09ac290801f004e0f8420881f0803f040400f8d272506122400f8b3b014100f601e80e10552041a00fc0970202007ca8485210ad20554a3d8c7518ba085c21581511ab5055608083d4803f15a400f81010a4205541aa8dcd0b1e01340c48489175209ac64641559912034a080c1011a4e359c2b4801f0c3e00fc8e5412fa8f6122a076c4190405011e65c858f01da147c290812f01a6011c111815506a208cc1174047808e159a119c0ff054608ca117d3112741055620f92c102a9088e076812f01a6147c4e883fe81db093c07682c5050e0b0c2108425185a052c27f805704460a4c946422381da0b141438c2d0b1e2744125841a808f140c2b5804705562bb49bd822281db04bc1c680d2802b484468c80ed002908b65fa80b71baa2f82005c00b1471071e00581c6834f002c0d3405980160162115c00b0889072600581c88443002c21c41e1801607820d2c00b0349087600583ca8437002c18d42158016300a0c6c00b0319027e005809e8423002c24940c78016031a106c00b0441082e0058c1683ff002c22f41fd801637ca0fcc00b0cc907c6005900283bb002c52d41d5801631f20e9c00b04ad072e0058d2e8377002ca2441b78016477a0cdc00b10d9066600588d68323002c62d418f80164c7a0c5c00b04d1062600591d682e7002c2ba4165801628f20adc00b187105660058a5c829b002c63b413b8016529a095c00b27f9002600580088253002c45e411b8016478208cc00b11d1032e00580ca822f002c1294113801607f2088c00b10c9043e005889e8213002c45041078016223a077c00b111103a6005888081c7002c43440e18016221206fc00b1159035e005888281a3002c45f40cd801622c205fc00b11a902ee00588768173002c44640b78016238a053c00b1149023600588e08113002c46d4081801622d203cc00b11b101de00588e480bb002c473403d8016217a01dc00b112900b600588f08047002c45b401d8016234a00ac0ef021e406c7cb88551d51002e005824d0141004e1c9834e8017093400a8013003a01dc00582510276253ca78401d871e008c00a801d002607c48ea9415053e4de48c4401d81020e4c22980230026005400e807701060a840168363081e0f6419981fa805b004c92d850d236a00b400c8991121a0b62011c01d004601dc8cb40158166007404080770026530492d839300760d743cd82bb002a11eca0389aa8077007401d402da05640ec7ce8d2b009200b4758403b8026530492d82bb071e0e4c03b825108f61104355820e8047004c4a7402190ae1b5453e401d812a0204059801d07b201dc051809504a201e403b81fb0046103c06f80208047025403b81fb25620cca00ec0810166094402e801324b6470c1038249298201dc04a89b90016094400e83d528ea2894a3d83a501be21448f187610a4a45bc8728021178e24b46ca897080435164005401d8026496c8e18205040e008412494c100ee))) (q (q (ReplayFast.packedGroup 6 0x2d40f58baf129601ac82b40b588e20e4a058ca53009e091c011841d081e019c05880b505d62fd205ac023009e02cc0f582350ed21d7c0e283af06ca12b4a0740b192021c1c4f640ab86a24c04286841d009e091c011823300ce07f4a65821b01fa1d943b488030ebe02cc1c7839308c611c41b2807b281e123ca588bd88103008c0cd88f7176a25e2031c0290329009e00080428047018c05a893500c602d45ab80231442032c05580811baa02c40138b50816b032c055806314421a6449981e928ea4f6c3e187c510061fbc5a5851703ea181a058c023126a172c5a040ab80ce018c0aa408180c605440338b2b00c62c9c03180cf03f233c40b884a108e61f0c3318803196d018e031808114420334035892e80c70204031818a814b15643c6408180ce02045a58933144202ac19080a4815728840408b3d1696172c49940a59baa2d0a013c33d004d01f6061807280f7260c4f488fd0176019c6ea89e080e304440e8895a80d3065c034406f884624fc7334069822a010a030ccc70f821fa48b587bf0e9a116c30882e50dfe333c89e91ad0346010a026c46925d60132022c04f0baa0582021c919154a043c0228043153e2b1422e8abd014a019a021c045009e1754033806f0166010c563899900f6118c55f807d091d011e2fb82fe808702ac08781eb060e0114027804706422b14119807100860184a22806f07ae07ba021c0450156011c0278233158a0c841ca8187021e087455e81eb06221d9440187a70de6105409c914329620aa4990922f008601a428783390efa447a038c045009e2b1a023c045021e013c05a8071008e2aec34d933b156a11c41c84071956e2b1434880b5030e043c0f582f70162019c03785590b12230c99d923f0ed21d843b386e10f261fbc19a925f172a0374014804300e24d8c27686cf0d5e0cec2f0836701e902d6022804f01aa2aec05a8aac81ab0114087804f01aa011c4908ab508e20e44a4640d5816602d61838045009e11c42ea81df00de35bc11e40ab84060c1c1624045821e02ac0728a01008a07b4033869900de4a4c5838072815b0bf40398b890f861efc1b3880321fd02ae12381cb1589022e0f981ab007203ea026c371198a193c234844b02fa075c9c540418ff60104045802902cd01165028109009a01bc022802f04de02b454f891d0d3601ac228948501b2012405583e8815b0134084806f123a091c0564045809a01bc0848a05123a0114056ca65015e4afc37087f308ca2b12022c247008a02b40328109123a01ac50240ad80120f6a048c00900c901fe028806480df2b14037810e80fb0d941c7406f87762b0405980ad00de07ac04884ad00fe013c3498ac700fa246455e8999157e035482b40ad80fe24cc55e80a59baa2802048c3b9156d01fe1dc8ab706422a9203ec3b9081e4d940f080ad00fe01f44c9899711ea0c844cd407f954e2ae448d8321082a2b2203eccc90ed60bac34d82f708b25014052840680df0ee455280b3030e4d94207841d12322b140278abd24660aa4563884f109a2adc1988091260250fa029c22b05da0832028c00900c5013ea5b80b2806f156ca104009801200fc0a0853e801300dc03f80510312061419b8053001200fc03781c9016a081c14c835900fa0674010812901c2013c1c9812d270a031c13a81a5232502d601f813480df00fc0a14009896e00dc01f8053066e06140c480350366002403f90ef21ce0004103814700de461c489866d0816028a037c01f03aa15bc3378145264a04ba01fc353016600fc1c78393006a00dc029804f003e01bc059803f06a600dc029804f034a0e4c01a82a1022e05aa027c07f009e061498082470ade4e146a491cf023d01be38a806f076207049378317232d01be38a866f1226465c00394a4807f02cc0738045030a0624189806f0bbe000401f803707260e3c26184c5016a07dc2218389056a524c46041258d46376c38a8a90804f4c04013405d80d6017207ec0b700ce2d34a118bcc818b08e400f404b83ce0c443b286f328ca51fa00ec94b03860072019c249130a0eec071401380ce04dc5bb40078026018c07e8297051a0004326864b006602cc0a085cd0b9e0d942298205000e04fc025823b018a0d1c9c18124818b019c0629069038e28bc0da8a2a800f0a5c0008373018a04cc67880068267103c1ee81328027193432580b301fa05042e685cf00260d741b1823b273204fc2a18245039a310c0008402802702cc07e820900260a5c09f83730a5e00cc0a0847508d20d943158453066e0d642078067022e000c0178031104a3e3486882210a2e0842104c64d0c9600cc059814108d2131c025823b06b2107c1a38185071103f60a0820901664b24234864d09ca03f41d38d790711092e902806684134d3c059835d00ce11d4019864d09ca03f42128cf12136004c16d8209002e092c12394ec84970a445b684e50bae164c3158013049a39b485a91c904963f72126ca1112fa0b844ff403388de02ca003c0070065092e0038dc282a3001c0a840df800e037a0f1c00703c5008600380208017001c0054067800e019a03ec00700f909260038a508443001c110423d800e11fa05ac007016908d6003830e841f001c1074233800e09c20d2c007034906c600381b0843b001c561421b800e0872108c0070435082e00386d4831b) (ReplayFast.packedGroup 6 0x531c70c859c805f00bc00f403388a612540b98037036100be019802f007300041dd8111092a00e415c83db014602cc04681168073039467383bb014d00be02180330776044420b8001076a03942ad85170d2a1254017862b0b7e16740ff80b301a202fc400832305c61784648807908a600de0eb814c805f0eec0888417076a145c02180e5092a07fc01780b301a202fc05e804d02ca2c5c0444033806a03942ad80010a2e003e239923f082e24ca000c90f007a000409580b5008e00cc5298417006e011403b847d001e0ae401f80a2801f11f412480e514a6105c02185bf0116114ca638c91011e1f0c3e082e310061fa430280390b06003c01d923d020e21044218430801f092406b88351066003a01bc047121e00f4000803714a6105c04940338066011c05a890f000204ac01e80950492294c20b806100860b040e9824700fe015c1dd807301ca053c3988c810f7e0bf42ad80af00fa0c742a48831105e45bc020813c80c3011c4878a53000200f40af8163082e092404e809f01d100ce0238037121e000401e824701ca294c20b803300ee07cc23e91c10076161422983d5021a0b040ae8a8f222204c450691db2539011e0008a4e807f0ae4036403b83e647040018584806f000404a81871826000404a803714be00ec12491a10f96011c50c81690776211c424890f025600f401f800f0202054c90f4047812a00dc000803b0492297c1dd8699108e21240c3890f025600f4123808101c900de05c8001049200dc1dd8a4e806f243c000812b007a00dc5274045848e00f201bc24900c2057c66387c50fde43d43df916f08b61a342ad8037243e11b405791a3268608fc26a84ef26ba1c9c38986b319a614742f184170159000601e8715000200f43548237008900f605c8047016228b40599365007a007a023c0b31306294c4878023049252343b4875f0eca200c05881e70d3602d41758a2d008e290c2568321149a292c0ed8925091e090c15490572962026c1cf40478ece1fbc124869b077215640528391008e118c52640b5812a2952023c7630fd21d8417b860f008e2eaa058c2490162293c1dd80b8816328945c94077822628ec41c8076812b02544878a53082e02c44878a53082e092401181b9017102c60278249107a20fc05c8163001e057a04fc831105e003a04ac04f149d01b60368bb08127057c019c24901c620ac4148033001d0236386833d08922e1a040cc13045d016e1ea81570121015e1ea8055054100e62df864321fd00d60f681e9022100c600f91c51b26031a017c06717de2e2405b4003811a000c0178095015601540188a530226028c01a894b1416027451d4035811a02ac042803500aa05b409284812396015a018c11308a653da017c05500020154145808d0156000c042803500aa00bc00f919f0062529401c8241019207c48344039806a031c1ae8f230e5100c62408d3b052630bc051402f811a02ac0018085006a467c092848108ee0684051912b012601c2001c4b7233e00e4001809500b600bc4e88813011a02ac042803508a6103c086841f225600c4123821f00e301942658071045241d48398feb1bd63ea2038cf751ec63d6c6f58f768063008c11983330102092c015402f811a00e402d812701f212dc4e8881317fe0154103919f000602540558085006a114c2078225083e0794a5983430296089c4a0906901be0f42001c08d012a02ac02d808500aa01c401c919f096e081c1e78bff013e0cf41a183fb071e243407685b5000600bc26880310a5e0ddc23d862b104a417a04fc03506b901c6046809500c702ac20f405b80aa000402a81210246016c00f80c1052604c40468573047211c40fc840f004611ac23a819f030e00d4229810d096e0b4c08b809f00ca0ccc0d386910622036c3b08111010e063c495895b12da1d3403882df0b12018c0b7405b88e2068402a81230242023404a91630cde0ad408b841f096e44ac0d0819f081e091c02d80b1049203944878a4f107a02e441f800e8163021401a90688127091c02d40578e1a4c442848056810b0154000820b011a02ac09484b700aa081c01c808d06a2050407080d3083e281c0f281211c8e024c2a08085022e061c01780f70005024e6468c4b03e23f9c049905f1f4a37ac830409580020152046c055000200d4041c21500c9016628b81b680ab015404a808308e202ca02ac095011a020c02a829307fa107a02ac425012a020c2d28453011a010c207949500b2091c0118177058a0ccc02a40ab807a069204fc24923ea48bc488408d80860144046809501060bd40bb8b7d084a11c457e81bb05c6012204ac3930165007603283a10039023602891c506b901de124883701de003c4fb4055830e025458e902b00aa3e72025c297008500fe12389fa807b107401f840f0156091c1ae8331013e00f4046824706ba0cc401e8a53009e008c119807700d6012a03bc24706ba0cc44b2803d809e008c119803d00ee07ac188806700ea243a03bc04b055201ac525403d8046044401e81e705520c4403a8076813f00fc055835d0662091c011841d0162027c08882a900f1027e027841d081e00fc05a835d0662019c04f8023046602ec48782a9149502ee188876510061c7428b86070bc225740358230816b02d405940b1811a294c0278247004608cc20e840f0162)) (q (ReplayFast.packedGroup 5 0x524206810501e500560118011000e00040af803900960184038400f800e06cc00383f1000e012c00880070002003c01c8070801f00440038043006a27441e7875b00ae00aa003c0510022008c0078ddb000e354c00380110046003c38a815f00d200946b2803d01520d7c0bc8c04801f0054008802302be0164150805b001e521a012c0010022250404882a113d6132c0c9827f20ee21547d640158012001e00880230e2a017c01b803500ba00ec0cc841f002a0c5c33b81bd037e07043058149000e026401291cb02150056000803b199a250404882a113d6132c0c9894500290176000805f002225048ae805c80bf017c01140619aca0d8202ec091054227ac07584ca8087057c011401f808608e400f405584ee0152007c239001d001613b800480b709dc0fd40598472069202bc1810085014e0bd8042809b09dc65540498086099c072404781ca088c021404584ee4712020c27702b100fe13b8218807b08e413b920880770a3402140398516010a01bc207008500d610280428067048c021402b8472087a011c051002e0d8c05581f9081e008c0328175005652fc08b402b800247d408c807500ba021a014c05b0541005e0088a6d0142004401382770052005c1608483009e091c05e8425247a06440dd806e802f0284123802704ee00440148315058200ac00b84250065005e9a6919f234e459400b9215042d00ce13b800100ce53646788e6f00b2436a015c277240e015401b40298142091c0148011009e2dec0078b76805300445be8067004e0004014802b00b20122014c00100ce09dc4dd83eb00a616fc28b84cf1ce50046028802704ee00a4050836300aa161490a8033006a1394964801119e60b0201ac0330052009c13b836300aa0284189930d242a161418a8001006a44243958247031a52cc20f8037960a02ca014c363004e09dc050802909ca175408e82470582325c0278df5083d00a60138033014209dc1b18055000200d418a831305820a941538037083e091c58494b3074600a408b818d035e36346c4811b00d6056a01bc027006602841b18001009e10741d1806700f600a4176822c80534574013804900563a246888d571bba08a40148cc318d2080429b8319104a3dfc3b785110e8d00d6243803502fe0dfc13f8efb0452384a01ac04904523d4c7bf4033804e017c3ce402f83ba019200fc01f03e61c54001841f035205e401f401380a20762007c0670002145c072855b006a003c24a80130776044420b8001005e1a5401a801f0072010c01b813b0b3a20243e3849d08a6053401d8033030500ee20b849528664a840b24037882e30f46c484530b6e) (q (ReplayFast.packedGroup 3 0x31c52381cf004100060018005000e002c01b80350072038406981e30002014c01880c703aa13f40e780ff22e6028c02780ab005e1462005c20b0005001e0018141000a14340348037006a082c07080d303c603140058047018e13f40248cb5039e45cc031802904350016050800302060c540948cb9004e138c109800d01a6078c107820b0032006c27e8013081e49c402680b3121a04b40e7926f265200fc6c483a3000e010400281ad0c7a04ec016400780021434810813900f603c45f0400380a2001c001805506c5000e011800f03e6001c01980110e2a057c489866d002a000c00f841f21de3b8c95990e7068a) (ReplayFast.packedGroup 2 0x1800100a2020a001c001012e005a000c00900060504001800503c613f4000835b010a195c1c9801c8003001415080010006078c27e84fb0416034c034871506b605ac312861f022d000600480010006011400181410002001403484e3041604a410980d30036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30221 : (runProg 6 (evenMask 217) (s30221,get4 s30221 0) p30221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h42 h76 h82 h84 h86 h88 h94 h98 h104 h106 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R (R Z7590 u98 98) u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2230,(R Z5864 u124 124),Z2230,Z2230⟩,⟨(R Z3093 u28 28),(R Z6713 u70 70),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4771 u84 84),(R (R Z7694 u94 94) u98 98),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5481 u42 42) u106 106),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R Z2400 u106 106),Z6108,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3259 127),(R Z6896 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4919 u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5673 u38 38) u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6346 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R (R Z7070 u28 28) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),(R Z5065 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1918,(R Z5775 u36 36),Z1918,Z1918⟩,⟨Z2870,(R Z6560 u98 98),Z2870,Z2870⟩,⟨Z3647,(R (R Z7360 u98 98) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,Z7626,(R u65 Z27 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R Z5261 u42 42) u84 84) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5982 u28 28),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3163 127),(R Z6780 u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4822,(R Z7727 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1366 u28 28),Z5539,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2479,Z6158,Z2479,Z2479⟩,⟨(R u127 Z3293 127),(R (R Z6959 u28 28) u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z491,(R Z4978 u76 76),Z491,Z491⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5709 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2685,(R Z6441 u118 118),Z2685,Z2685⟩,⟨Z3514,(R (R Z7108 u28 28) u98 98),Z3514,Z3514⟩⟩,⟨⟨Z710,(R (R Z5120 u42 42) u106 106),Z710,Z710⟩,⟨Z2001,(R (R (R Z5798 u38 38) u42 42) u106 106),Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z6603 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3697,(R (R Z7425 u28 28) u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4229 u84 84),(R (R Z7644 u28 28) u98 98),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R (R Z5284 u38 38) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,(R Z6030 u70 70),Z2329,Z2329⟩,⟨Z3197,(R Z6820 u28 28),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z340 79),(R Z4864 u36 36),(R (R Z7768 u98 98) u118 118),(R u79 Z340 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5568 u42 42) u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2525 113),(R Z6256 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z6981 u28 28) u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5017 u36 36) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1798,Z5728,Z1798,Z1798⟩,⟨(R u49 Z2719 49),(R Z6492 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R Z7136 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z744 79),(R Z5153 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5816 u38 38) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2986 u42 42),(R (R Z6647 u104 104) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3759,(R (R Z7448 u85 85) u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z139,(R Z4740 u76 76),(R (R Z7672 u28 28) u104 104),Z139⟩,⟨Z1262,(R (R Z5310 u84 84) u124 124),Z1262,Z1262⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6068 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3239 63),(R (R Z6846 u98 98) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4887 u42 42) u106 106) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1506,(R (R Z5633 u42 42) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2569 113),(R (R Z6310 u85 85) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,(R (R Z7017 u70 70) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z590 u28 28),(R (R (R Z5038 u42 42) u76 76) u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1869 u104 104),(R (R Z5756 u36 36) u38 38),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6527 u94 94) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R (R Z7300 u85 85) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5172 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2134 u106 106),(R (R Z5842 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z6686,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3813,(R (R Z7488 u85 85) u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R (R Z7595 u98 98) u118 118),(R u1 Z7 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5237 u36 36) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2238,Z5882,Z2238,Z2238⟩,⟨(R Z3097 u28 28),(R (R Z6724 u70 70) u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4775 u38 38) u84 84),(R (R Z7703 u94 94) u118 118),(R u1 Z199 1)⟩,⟨Z1318,(R (R Z5491 u42 42) u106 106),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6124 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R (R Z6921 u70 70) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5680 u42 42) u106 106),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2636 113),(R Z6404 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R Z7075 u85 85) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z676,(R Z5072 u84 84),Z676,Z676⟩,⟨Z1923,(R (R Z5781 u36 36) u124 124),Z1923,Z1923⟩,⟨(R Z2883 u24 24),(R Z6566 u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3665,(R Z7382 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4121 u84 84),(R Z7632 u118 118),(R u1 Z36 1)⟩,⟨Z980,(R (R (R Z5268 u36 36) u38 38) u84 84),Z980,Z980⟩,⟨Z2300,(R Z5988 u94 94),Z2300,Z2300⟩,⟨Z3175,(R Z6785 u85 85),Z3175,Z3175⟩⟩,⟨⟨Z300,(R Z4840 u38 38),(R Z7736 u98 98),Z300⟩,⟨Z1376,(R Z5548 u36 36),Z1376,Z1376⟩,⟨(R Z2502 u104 104),(R Z6163 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3300 127),(R Z6965 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4995 u42 42) u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5714 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6448,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3521,(R Z7115 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5129 u38 38),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2016,(R Z5802 u38 38),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6616,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,(R (R Z7431 u28 28) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4251 u84 84),(R (R (R Z7650 u28 28) u98 98) u118 118),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5290 u84 84) u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2340,(R (R Z6042 u70 70) u85 85),Z2340,Z2340⟩,⟨Z3201,(R Z6826 u28 28),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z346 79),(R Z4868 u38 38),(R Z7824 u104 104),(R u79 Z346 79)⟩,⟨Z1452,Z5572,Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6276,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R (R Z6987 u70 70) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5021 u38 38) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1813,(R (R Z5735 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2755,(R (R Z6496 u94 94) u98 98),Z2755,Z2755⟩,⟨Z3578,(R (R Z7156 u104 104) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z748 79),(R Z5157 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2096,(R (R Z5820 u42 42) u106 106),Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z6656,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3763,(R Z7453 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,(R Z4751 u84 84),(R Z7679 u28 28),Z152⟩,⟨Z1268,(R (R Z5447 u42 42) u106 106),Z1268,Z1268⟩,⟨Z2382,(R Z6082 u70 70),Z2382,Z2382⟩,⟨(R u63 Z3247 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4899 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1513,Z5640,Z1513,Z1513⟩,⟨(R u49 Z2595 49),(R Z6317 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R (R Z7021 u70 70) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),(R Z5043 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1892 u38 38),(R (R Z5760 u36 36) u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6532 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3618,(R (R Z7332 u28 28) u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5176 u42 42) u106 106) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2197,(R (R Z5846 u42 42) u106 106),Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z6695 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3823,(R Z7573 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7614 u104 104),(R u1 Z14 1)⟩,⟨Z926,(R (R Z5248 u36 36) u84 84),Z926,Z926⟩,⟨Z2248,Z5930,Z2248,Z2248⟩,⟨(R u63 Z3128 63),(R Z6730 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4780 u84 84),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u1 Z211 1)⟩,⟨(R u82 Z1328 82),Z5521,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z470,(R (R Z4933 u76 76) u84 84),Z470,Z470⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5690 u42 42) u106 106),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2654,Z6416,Z2654,Z2654⟩,⟨Z3498,(R Z7096 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z686,Z5104,Z686,Z686⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z5789 u38 38) u42 42) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6575 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3684,(R (R Z7413 u85 85) u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4203 u84 84),(R (R (R Z7636 u28 28) u94 94) u104 104),(R u1 Z42 1)⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R Z5274 u36 36) u84 84),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2304,Z6000,Z2304,Z2304⟩,⟨Z3185,(R Z6807 u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z309 15),(R Z4849 u36 36),(R (R Z7753 u98 98) u104 104),(R u15 Z309 15)⟩,⟨Z1389,(R Z5555 u38 38),Z1389,Z1389⟩,⟨(R u49 Z2509 49),(R Z6234 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R (R (R Z6971 u28 28) u70 70) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z512,(R (R Z5003 u38 38) u76 76),Z512,Z512⟩,⟨Z1765,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6460 u28 28),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3539,(R Z7119 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z728 15),(R Z5138 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2028 u104 104),(R Z5806 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3735,(R (R Z7436 u85 85) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4593 u38 38) u42 42) u106 106),(R Z7657 u28 28),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2347,(R (R Z6054 u28 28) u70 70),Z2347,Z2347⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6832 u94 94) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z357,(R (R Z4874 u38 38) u124 124),(R (R Z7830 u104 104) u118 118),Z357⟩,⟨Z1492,Z5597,Z1492,Z1492⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6290,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3373,(R (R (R Z6994 u70 70) u98 98) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z569,(R (R Z5025 u38 38) u76 76),Z569,Z569⟩,⟨Z1852,Z5739,Z1852,Z1852⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6507 u94 94) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3593,(R Z7165 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z752 79),(R Z5162 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2105 u42 42),Z5828,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6667 u118 118),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3771,(R Z7467 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4758 u36 36),(R Z7684 u28 28),(R Z165 u36 36)⟩,⟨(R Z1285 u81 81),Z5460,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2389,(R Z6092 u70 70),Z2389,Z2389⟩,⟨(R u127 Z3251 127),(R Z6879 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4903 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1522 u22 22),(R Z5654 u38 38),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2606 49),(R (R Z6324 u85 85) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3433,(R Z7030 u70 70),Z3433,Z3433⟩⟩,⟨⟨Z643,(R (R Z5052 u76 76) u124 124),Z643,Z643⟩,⟨Z1899,(R Z5765 u36 36),Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R (R Z6543 u98 98) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3633,(R Z7339 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z786 79),Z5187,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2210,(R (R (R Z5850 u42 42) u106 106) u124 124),Z2210,Z2210⟩,⟨(R u127 Z3062 127),(R Z6702 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3830,(R (R Z7578 u94 94) u98 98),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,Z7618,(R u65 Z20 65)⟩,⟨Z941,(R Z5257 u84 84),Z941,Z941⟩,⟨(R (R Z2263 u36 36) u42 42),Z5960,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),Z6745,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4806 u42 42) u106 106),(R Z7723 u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1337 u94 94),Z5531,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2475,Z6148,Z2475,Z2475⟩,⟨(R u63 Z3272 63),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4972 u42 42) u76 76) u106 106),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5702,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6430,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,Z7104,Z3506,Z3506⟩⟩,⟨⟨Z691,(R (R Z5108 u42 42) u106 106),Z691,Z691⟩,⟨Z1983,(R Z5793 u38 38),Z1983,Z1983⟩,⟨(R u49 Z2920 49),(R Z6595 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3690,(R (R Z7421 u85 85) u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4219 u38 38) u84 84),(R (R Z7640 u28 28) u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R (R Z5279 u38 38) u84 84),Z1129,Z1129⟩,⟨Z2319,(R Z6024 u118 118),Z2319,Z2319⟩,⟨Z3191,(R Z6816 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z328 79),Z4858,(R Z7762 u98 98),(R u79 Z328 79)⟩,⟨Z1421,Z5561,Z1421,Z1421⟩,⟨(R u49 Z2515 49),(R Z6246 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z6977 u28 28) u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1788 u36 36),(R (R Z5723 u38 38) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2712 49),(R Z6474 u28 28),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,(R (R Z7126 u94 94) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z737 15),Z5144,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2040,(R (R Z5812 u38 38) u124 124),Z2040,Z2040⟩,⟨Z2966,(R Z6639 u104 104),Z2966,Z2966⟩,⟨Z3745,(R (R (R Z7442 u85 85) u94 94) u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4661 u42 42) u106 106),(R (R Z7667 u28 28) u104 104),(R u65 Z127 65)⟩,⟨Z1256,(R Z5299 u84 84),Z1256,Z1256⟩,⟨Z2358,(R (R Z6060 u70 70) u94 94),Z2358,Z2358⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6837 u94 94) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4883 u42 42) u106 106),(R Z7846 u118 118),(R Z376 u24 24)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5621 u38 38),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6302 u28 28) u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z7002 u70 70) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z586 u28 28),(R Z5030 u76 76),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5749,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u63 Z2814 63),(R Z6522 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3598,(R Z7172 u118 118),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z757 79),Z5166,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2122,(R (R Z5838 u42 42) u106 106),Z2122,Z2122⟩,⟨(R Z3016 u106 106),Z6680,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3794,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z180,Z4764,(R (R Z7688 u94 94) u98 98),Z180⟩,⟨Z1294,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1294,Z1294⟩,⟨(R Z2396 u106 106),(R Z6098 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3255 127),(R Z6888 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4910 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5660,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6336 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3439,(R (R Z7036 u70 70) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z648 79),(R Z5061 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1906,(R (R (R Z5771 u36 36) u42 42) u106 106),Z1906,Z1906⟩,⟨Z2859,(R Z6551 u98 98),Z2859,Z2859⟩,⟨Z3641,(R (R Z7343 u94 94) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2218,Z5854,Z2218,Z2218⟩,⟨Z3074,Z6707,Z3074,Z3074⟩,⟨Z3845,(R Z7584 u94 94),Z3845,Z3845⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7592 u98 98),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5229 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2235,(R Z5869 u124 124),Z2235,Z2235⟩,⟨(R Z3094 u28 28),(R (R Z6719 u28 28) u70 70),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4772 u84 84),(R (R (R Z7695 u94 94) u98 98) u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z5488 u42 42) u106 106),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2401,(R Z6112 u85 85),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4920 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5677 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6347 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R (R Z7071 u85 85) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1919,(R Z5776 u36 36),Z1919,Z1919⟩,⟨Z2871,(R (R Z6562 u98 98) u118 118),Z2871,Z2871⟩,⟨Z3649,Z7365,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7628 u118 118),(R u65 Z28 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5264 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5985 u94 94),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3164 127),(R (R Z6781 u28 28) u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4828 u36 36),(R (R Z7730 u94 94) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1369,Z5541,Z1369,Z1369⟩,⟨Z2492,Z6160,Z2492,Z2492⟩,⟨(R u127 Z3294 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z502,(R (R Z4981 u36 36) u76 76),Z502,Z502⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u124 124),(R Z6443 u118 118),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3515,(R (R Z7111 u28 28) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5123,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2002,(R (R (R Z5799 u38 38) u42 42) u106 106),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6604 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,(R (R Z7426 u28 28) u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4231 u84 84),(R (R (R Z7645 u28 28) u98 98) u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2330,(R Z6032 u70 70),Z2330,Z2330⟩,⟨Z3198,(R Z6821 u28 28),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z341 79),(R Z4865 u36 36),Z7788,(R u79 Z341 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5569 u42 42) u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2526 113),Z6260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R (R Z6982 u70 70) u94 94) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5018 u36 36) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1799,(R (R Z5732 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R (R Z6493 u94 94) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7143 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),(R Z5154 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5817 u42 42) u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2987,(R Z6650 u104 104),Z2987,Z2987⟩,⟨Z3760,(R (R Z7450 u85 85) u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4742 u38 38) u76 76),(R Z7673 u28 28),Z141⟩,⟨Z1264,(R (R Z5424 u42 42) u106 106),Z1264,Z1264⟩,⟨Z2376,(R (R Z6075 u70 70) u104 104),Z2376,Z2376⟩,⟨(R u63 Z3241 63),(R Z6847 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4888 u42 42) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1507,(R (R Z5634 u42 42) u106 106),Z1507,Z1507⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6311 u85 85) u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3399,(R (R Z7018 u70 70) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z591 u28 28),(R (R (R Z5039 u42 42) u76 76) u106 106),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5757 u36 36) u38 38),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2829,(R (R Z6528 u94 94) u118 118),Z2829,Z2829⟩,⟨Z3615,(R Z7320 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5173 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R (R Z5843 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6687,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3816,(R (R Z7567 u28 28) u94 94),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R Z7596 u98 98),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5238 u38 38) u84 84),Z917,Z917⟩,⟨Z2240,(R Z5910 u94 94),Z2240,Z2240⟩,⟨Z3124,(R Z6726 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z200 1),(R Z4776 u84 84),(R (R Z7713 u94 94) u104 104),(R u1 Z200 1)⟩,⟨(R u82 Z1322 82),(R (R (R Z5492 u42 42) u106 106) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6925 u70 70) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,(R (R (R Z4928 u38 38) u76 76) u84 84),Z455,Z455⟩,⟨(R (R Z1628 u24 24) u28 28),Z5683,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2645,(R Z6408 u94 94),Z2645,Z2645⟩,⟨Z3464,(R (R Z7080 u85 85) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z682,(R (R Z5095 u42 42) u106 106),Z682,Z682⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5783 u36 36),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R Z2884 u24 24),(R Z6567 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3666,Z7389,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4123 u84 84),(R (R (R Z7633 u28 28) u94 94) u98 98),(R u1 Z37 1)⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R Z5269 u36 36) u84 84),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨Z2301,(R Z5991 u98 98),Z2301,Z2301⟩,⟨Z3177,(R (R Z6786 u85 85) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4842 u42 42) u106 106),(R (R Z7739 u98 98) u118 118),(R u15 Z302 15)⟩,⟨Z1381,(R Z5550 u36 36),Z1381,Z1381⟩,⟨Z2503,(R Z6164 u118 118),Z2503,Z2503⟩,⟨(R Z3316 u124 124),(R Z6968 u70 70),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4998 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5715 u36 36) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6449 u28 28) u94 94),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3522,(R (R Z7116 u28 28) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5131 u42 42) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z2024 u104 104),(R Z5803 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6619,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3726,(R (R (R Z7432 u28 28) u85 85) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4341 u42 42) u106 106),(R (R Z7651 u28 28) u98 98),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2342,(R (R Z6044 u70 70) u85 85),Z2342,Z2342⟩,⟨Z3209,(R (R Z6827 u28 28) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z349,(R (R (R Z4869 u38 38) u42 42) u106 106),(R (R Z7825 u104 104) u118 118),Z349⟩,⟨Z1467,Z5581,Z1467,Z1467⟩,⟨(R u113 Z2532 113),Z6280,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R (R Z6989 u70 70) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1814,(R (R (R Z5736 u42 42) u106 106) u124 124),Z1814,Z1814⟩,⟨(R Z2774 u38 38),(R Z6500 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R Z7157 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2099,(R (R (R Z5821 u42 42) u106 106) u124 124),Z2099,Z2099⟩,⟨(R Z2991 u42 42),Z6660,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3764,(R Z7462 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,Z4754,(R (R Z7680 u28 28) u118 118),Z158⟩,⟨Z1274,Z5450,Z1274,Z1274⟩,⟨Z2383,(R Z6084 u70 70),Z2383,Z2383⟩,⟨(R u127 Z3248 127),(R Z6868 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4900,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1516,Z5647,Z1516,Z1516⟩,⟨(R u49 Z2596 49),(R Z6319 u85 85),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R Z7027 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),(R Z5044 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5761 u36 36) u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6535 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3619,(R (R Z7333 u28 28) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5177 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2203,(R (R Z5847 u42 42) u106 106),Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R Z6696 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3826,(R Z7575 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7615 u104 104),(R u1 Z15 1)⟩,⟨Z936,(R (R Z5249 u38 38) u84 84),Z936,Z936⟩,⟨Z2249,Z5942,Z2249,Z2249⟩,⟨(R u63 Z3138 63),Z6735,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4782 u84 84) u124 124),(R (R Z7717 u94 94) u104 104),(R u1 Z213 1)⟩,⟨(R u82 Z1329 82),(R Z5522 u36 36),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z471,(R (R (R Z4935 u76 76) u84 84) u124 124),Z471,Z471⟩,⟨(R u88 Z1649 88),(R (R (R Z5691 u42 42) u106 106) u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2656,Z6420,Z2656,Z2656⟩,⟨Z3500,(R Z7097 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z688,(R Z5105 u36 36),Z688,Z688⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z5790 u38 38),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩,⟨Z3686,(R Z7415 u85 85),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4205 u84 84),(R (R Z7637 u28 28) u94 94),(R u1 Z44 1)⟩,⟨(R Z1045 u22 22),(R (R Z5276 u36 36) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2314,Z6008,Z2314,Z2314⟩,⟨Z3188,(R Z6808 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z315 15),(R Z4850 u38 38),(R (R Z7757 u98 98) u118 118),(R u15 Z315 15)⟩,⟨Z1390,(R Z5556 u38 38),Z1390,Z1390⟩,⟨(R u49 Z2510 49),(R Z6236 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R (R Z6972 u28 28) u70 70) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1783,(R Z5719 u38 38),Z1783,Z1783⟩,⟨(R u49 Z2705 49),(R Z6464 u28 28),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3540,(R (R Z7121 u94 94) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z730 15),(R Z5139 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,(R Z5807 u38 38),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6631 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3737,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4596 u38 38) u42 42) u106 106),(R (R Z7658 u28 28) u118 118),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2348,(R (R Z6056 u28 28) u70 70),Z2348,Z2348⟩,⟨(R Z3226 u94 94),(R Z6834 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z364,(R Z4875 u38 38),(R Z7831 u104 104),Z364⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5608 u36 36) u38 38),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2541,Z6292,Z2541,Z2541⟩,⟨Z3375,(R (R Z6998 u70 70) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z574,(R (R Z5026 u38 38) u76 76),Z574,Z574⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6512 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3594,Z7166,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5163 u38 38) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2107 u42 42),(R Z5833 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3013 u124 124),(R Z6668 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3773,(R (R Z7469 u85 85) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4759 u38 38),(R (R Z7685 u28 28) u118 118),(R Z166 u36 36)⟩,⟨(R Z1286 u81 81),(R (R Z5464 u36 36) u38 38),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2390,(R (R Z6094 u70 70) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z6882,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4904 u76 76) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1525 u22 22),Z5655,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2608 49),(R Z6328 u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,(R Z7033 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z645 79),(R Z5053 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1900,(R (R (R Z5768 u36 36) u42 42) u106 106),Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R (R Z6544 u98 98) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3635,(R Z7340 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z787 79),(R Z5188 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2212,(R (R Z5851 u42 42) u106 106),Z2212,Z2212⟩,⟨(R u127 Z3063 127),(R Z6703 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3831,(R (R Z7581 u94 94) u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7621 u118 118),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5258 u36 36) u84 84),Z943,Z943⟩,⟨(R (R Z2264 u36 36) u42 42),Z5968,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3153 127),(R Z6746 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z249,(R Z4816 u36 36),(R Z7724 u94 94),Z249⟩,⟨Z1341,(R Z5532 u36 36),Z1341,Z1341⟩,⟨Z2476,Z6150,Z2476,Z2476⟩,⟨(R u63 Z3273 63),(R (R Z6943 u70 70) u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4974 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5703 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),Z6437,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3508,(R Z7105 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z694,Z5109,Z694,Z694⟩,⟨Z1984,(R (R Z5794 u38 38) u124 124),Z1984,Z1984⟩,⟨(R u49 Z2921 49),(R Z6596 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3691,(R Z7422 u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R Z4221 u84 84),(R (R (R Z7641 u28 28) u94 94) u118 118),Z88⟩,⟨Z1148,(R (R Z5281 u38 38) u84 84),Z1148,Z1148⟩,⟨Z2326,Z6026,Z2326,Z2326⟩,⟨Z3194,Z6817,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4859 u36 36) u38 38),(R (R Z7764 u98 98) u118 118),(R u79 Z331 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5565,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R Z6248 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z6978 u28 28) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5013 u36 36) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1789 u36 36),(R Z5724 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2713 49),(R Z6476 u28 28),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3560,(R Z7127 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z741 15),Z5147,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R Z5813 u38 38),Z2050,Z2050⟩,⟨Z2972,(R Z6640 u104 104),Z2972,Z2972⟩,⟨Z3746,(R (R Z7443 u85 85) u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4663 u42 42) u106 106),(R (R Z7668 u28 28) u104 104),(R u65 Z128 65)⟩,⟨Z1257,(R Z5303 u84 84),Z1257,Z1257⟩,⟨Z2364,(R (R Z6062 u70 70) u98 98),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z6838 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4884 u42 42) u106 106),Z7847,(R Z377 u24 24)⟩,⟨Z1501,(R Z5622 u38 38),Z1501,Z1501⟩,⟨(R u49 Z2546 49),(R (R Z6304 u28 28) u85 85),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7008 u70 70),Z3392,Z3392⟩⟩,⟨⟨Z587,(R Z5032 u76 76),Z587,Z587⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5753 u36 36) u38 38),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u63 Z2815 63),(R Z6524 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,(R (R Z7295 u28 28) u85 85),Z3602,Z3602⟩⟩,⟨⟨Z758,Z5168,Z758,Z758⟩,⟨(R Z2130 u106 106),(R (R Z5839 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6682 u118 118),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z3799,(R (R Z7473 u85 85) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4765,(R (R (R Z7690 u94 94) u98 98) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1295,(R Z5475 u38 38),Z1295,Z1295⟩,⟨(R Z2397 u106 106),(R Z6099 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),(R (R Z6889 u28 28) u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4911 u36 36) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5662,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6338 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z656 79),(R Z5062 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1907,(R (R (R (R Z5772 u36 36) u42 42) u106 106) u124 124),Z1907,Z1907⟩,⟨Z2860,(R Z6552 u98 98),Z2860,Z2860⟩,⟨Z3642,(R Z7350 u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z794 79),(R Z5221 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2223,(R Z5855 u124 124),Z2223,Z2223⟩,⟨Z3082,Z6708,Z3082,Z3082⟩,⟨Z3847,(R Z7585 u94 94),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7593 u98 98),(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z907 82) 86),(R Z5231 u84 84),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2236,Z5870,Z2236,Z2236⟩,⟨(R Z3095 u28 28),(R (R Z6720 u70 70) u94 94),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z194,(R Z4773 u84 84),(R (R Z7696 u94 94) u98 98),Z194⟩,⟨(R u82 Z1316 82),(R (R Z5489 u42 42) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6120,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6900 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4923 u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5678 u38 38) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6348 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R (R Z7072 u85 85) u98 98),Z3460,Z3460⟩⟩,⟨⟨Z669,(R Z5069 u84 84),Z669,Z669⟩,⟨Z1920,(R (R Z5777 u36 36) u124 124),Z1920,Z1920⟩,⟨Z2876,(R (R Z6563 u98 98) u118 118),Z2876,Z2876⟩,⟨Z3661,(R Z7368 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3886,(R Z7630 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5266 u84 84) u124 124),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5986 u94 94),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3165 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4831 u42 42) u106 106),(R Z7731 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1370,(R (R (R Z5544 u36 36) u42 42) u106 106),Z1370,Z1370⟩,⟨Z2496,(R Z6161 u118 118),Z2496,Z2496⟩,⟨(R u127 Z3298 127),(R (R Z6961 u70 70) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4984 u42 42) u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5712 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6444 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3517,(R Z7113 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z719 u70 70),Z5127,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2003,(R (R (R (R Z5800 u38 38) u42 42) u106 106) u124 124),Z2003,Z2003⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3716,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4237 u84 84),(R (R Z7647 u28 28) u98 98),(R u1 Z100 1)⟩,⟨(R Z1181 u85 85),(R Z5286 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2338,(R Z6038 u70 70),Z2338,Z2338⟩,⟨Z3199,(R (R Z6822 u28 28) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4866 u36 36) u124 124),(R Z7796 u118 118),(R u79 Z343 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z5570 u42 42) u106 106) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2527 113),Z6264,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R Z6983 u70 70) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5019 u36 36) u76 76) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1800,(R (R Z5733 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R Z7150 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5155 u36 36) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R (R Z5818 u42 42) u106 106),Z2083,Z2083⟩,⟨(R Z2988 u42 42),(R Z6651 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3761,(R (R (R Z7451 u85 85) u98 98) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4744 u42 42) u76 76) u106 106),(R Z7675 u28 28),Z146⟩,⟨Z1265,Z5427,Z1265,Z1265⟩,⟨Z2377,(R Z6078 u70 70),Z2377,Z2377⟩,⟨(R u63 Z3242 63),(R Z6863 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4891,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1510,(R (R Z5635 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6312 u85 85) u98 98),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3412,(R (R Z7019 u70 70) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124),Z618,Z618⟩,⟨Z1871,(R (R Z5758 u36 36) u38 38),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6529 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,(R Z7321 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5174 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2189,(R (R Z5844 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3031 63),Z6688,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3817,(R (R Z7568 u28 28) u98 98),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R Z7603 u118 118),(R u1 Z9 1)⟩,⟨Z922,(R Z5241 u84 84),Z922,Z922⟩,⟨Z2241,Z5918,Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z6728 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4777 u42 42) u84 84) u106 106),(R (R Z7714 u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R u82 Z1323 82),(R (R Z5493 u42 42) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6130 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6931 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R (R Z4929 u76 76) u84 84),Z459,Z459⟩,⟨(R Z1629 u28 28),Z5684,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2647,(R Z6410 u98 98),Z2647,Z2647⟩,⟨Z3465,(R Z7081 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z683,Z5098,Z683,Z683⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z5784 u36 36) u124 124),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u88 Z2892 88),(R Z6568 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3668,(R Z7390 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4135,(R (R Z7634 u28 28) u94 94),(R u1 Z39 1)⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R (R Z5270 u36 36) u42 42) u84 84) u106 106),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨Z2302,(R Z5992 u98 98),Z2302,Z2302⟩,⟨Z3182,(R (R Z6791 u85 85) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z305 15),Z4845,(R (R Z7749 u98 98) u104 104),(R u15 Z305 15)⟩,⟨Z1382,(R Z5551 u38 38),Z1382,Z1382⟩,⟨(R Z2504 u104 104),Z6167,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z6969 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z510 u106 106),(R Z5001 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5716 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6452 u28 28) u94 94),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3524,(R Z7117 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5136 u124 124),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z2025 u104 104),(R Z5804 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6623 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3729,(R (R Z7433 u28 28) u85 85),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4393 u42 42) u106 106),(R (R Z7653 u28 28) u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2344,(R Z6050 u70 70),Z2344,Z2344⟩,⟨Z3215,(R Z6828 u28 28),Z3215,Z3215⟩⟩,⟨⟨Z353,(R Z4872 u38 38),(R (R Z7828 u104 104) u118 118),Z353⟩,⟨Z1470,Z5585,Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6286 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5023 u38 38) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1815,(R (R Z5737 u42 42) u106 106),Z1815,Z1815⟩,⟨(R Z2775 u22 22),(R Z6504 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R Z7161 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),(R Z5159 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2102,(R (R Z5822 u42 42) u106 106),Z2102,Z2102⟩,⟨Z2998,Z6663,Z2998,Z2998⟩,⟨Z3765,(R Z7465 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4756,(R Z7681 u28 28),(R Z163 u36 36)⟩,⟨(R Z1282 u81 81),Z5453,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2384,(R Z6088 u70 70),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R Z6876 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4901 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,(R Z5648 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2597 49),(R Z6320 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z7028 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z630 15),(R Z5047 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1894 u38 38),(R Z5762 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6536 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,(R (R Z7336 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),(R Z5181 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2204,(R (R (R Z5848 u42 42) u106 106) u124 124),Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6699,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3828,(R (R Z7576 u28 28) u118 118),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R (R Z7616 u104 104) u118 118),(R u1 Z18 1)⟩,⟨Z937,(R (R (R Z5251 u42 42) u84 84) u106 106),Z937,Z937⟩,⟨Z2252,Z5951,Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R Z6737 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4783 u84 84),(R Z7720 u94 94),(R u65 Z233 65)⟩,⟨Z1330,(R Z5523 u38 38),Z1330,Z1330⟩,⟨Z2454,(R Z6143 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R (R (R Z6936 u70 70) u85 85) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z480,(R (R (R Z4959 u42 42) u76 76) u106 106),Z480,Z480⟩,⟨(R u88 Z1650 88),(R (R Z5692 u42 42) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2662,(R Z6423 u104 104),Z2662,Z2662⟩,⟨Z3501,(R Z7100 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z689,(R Z5106 u38 38),Z689,Z689⟩,⟨Z1977,(R Z5791 u38 38),Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z6584,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3688,(R (R Z7416 u85 85) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4207 u84 84),(R (R Z7638 u28 28) u94 94),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),(R (R Z5277 u38 38) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2316,Z6018,Z2316,Z2316⟩,⟨Z3189,Z6813,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4852 u42 42) u106 106),(R Z7760 u98 98),(R u15 Z318 15)⟩,⟨Z1392,(R Z5558 u38 38),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6242,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R (R Z6973 u28 28) u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z517 15),(R Z5008 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1786 u36 36),(R Z5721 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6466 u28 28) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7123 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),Z5140,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2038,(R (R Z5809 u38 38) u124 124),Z2038,Z2038⟩,⟨Z2961,(R Z6632 u104 104),Z2961,Z2961⟩,⟨Z3739,(R (R Z7439 u85 85) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4608 u38 38),(R Z7659 u28 28),(R u65 Z118 65)⟩,⟨Z1235,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2351,(R (R Z6058 u70 70) u94 94),Z2351,Z2351⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6835 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z366,(R (R Z4876 u42 42) u106 106),(R (R Z7832 u104 104) u118 118),Z366⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5613 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2542 49),(R Z6300 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3376,Z3376⟩⟩,⟨⟨Z576,(R (R (R Z5027 u38 38) u76 76) u124 124),Z576,Z576⟩,⟨Z1854,Z5747,Z1854,Z1854⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6514 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3595,(R Z7168 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R Z5164 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2108 u42 42),Z5834,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6671,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z3774,(R (R Z7470 u85 85) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4760,(R Z7686 u28 28),(R Z167 u36 36)⟩,⟨(R Z1287 u81 81),(R (R (R Z5466 u36 36) u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2394,(R (R Z6095 u70 70) u118 118),Z2394,Z2394⟩,⟨(R u127 Z3253 127),(R Z6883 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4907 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1526 u22 22),(R (R Z5656 u42 42) u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2609 49),(R Z6330 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3436,(R (R Z7034 u70 70) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5054 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1901,(R (R (R Z5769 u36 36) u42 42) u106 106),Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6546 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,(R (R Z7341 u28 28) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z788 79),(R Z5190 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2214,(R (R (R Z5852 u42 42) u106 106) u124 124),Z2214,Z2214⟩,⟨(R Z3068 u124 124),(R Z6704 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨Z3832,(R Z7582 u94 94),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7624,(R u65 Z24 65)⟩,⟨Z963,(R (R Z5259 u38 38) u84 84),Z963,Z963⟩,⟨Z2273,(R Z5970 u85 85),Z2273,Z2273⟩,⟨(R u127 Z3154 127),(R Z6767 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4817 u38 38),(R (R Z7725 u94 94) u118 118),(R Z268 u22 22)⟩,⟨Z1355,(R Z5533 u38 38),Z1355,Z1355⟩,⟨Z2477,Z6152,Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4975 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),Z6438,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3510,Z7106,Z3510,Z3510⟩⟩,⟨⟨Z695,Z5114,Z695,Z695⟩,⟨Z1989,(R (R (R Z5796 u38 38) u42 42) u106 106),Z1989,Z1989⟩,⟨(R u49 Z2929 49),Z6599,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3694,(R (R (R Z7423 u28 28) u85 85) u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4225 u42 42) u84 84) u106 106),(R (R Z7642 u28 28) u94 94),(R u1 Z89 1)⟩,⟨(R Z1153 u24 24),(R (R Z5282 u38 38) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,Z6027,Z2327,Z2327⟩,⟨Z3195,(R (R Z6818 u28 28) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z334 79),(R Z4860 u36 36),(R (R Z7766 u98 98) u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5566 u42 42) u106 106),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2520 49),(R Z6250 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3326,(R (R Z6979 u28 28) u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R (R Z5014 u36 36) u42 42) u76 76) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1796,(R (R Z5725 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2717 49),(R (R Z6486 u28 28) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3561,(R (R Z7130 u98 98) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5148 u36 36) u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5814 u38 38) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2976,(R Z6643 u104 104),Z2976,Z2976⟩,⟨Z3756,(R (R Z7445 u85 85) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4733 u76 76),(R (R Z7670 u28 28) u104 104),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z5308 u84 84) u124 124),Z1259,Z1259⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6063 u70 70) u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z6841 u98 98) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4885 u42 42) u106 106),(R Z7848 u118 118),(R Z378 u24 24)⟩,⟨Z1503,(R (R Z5623 u38 38) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R Z7015 u70 70),Z3394,Z3394⟩⟩,⟨⟨(R Z588 u28 28),(R (R (R Z5036 u42 42) u76 76) u106 106),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R (R (R Z5754 u36 36) u38 38) u42 42) u106 106),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z6525 u94 94) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3604,(R (R Z7296 u85 85) u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u15 Z759 15),Z5169,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2131 u106 106),(R (R Z5840 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6683 u118 118),Z3018,Z3018⟩,⟨Z3810,(R Z7480 u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4766 u124 124),(R (R Z7692 u94 94) u98 98),(R Z189 u76 76)⟩,⟨Z1298,(R Z5477 u38 38),Z1298,Z1298⟩,⟨Z2398,(R Z6100 u70 70),Z2398,Z2398⟩,⟨(R u127 Z3257 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5663 u36 36) u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R Z7057 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5063 u36 36) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1911,(R (R (R Z5773 u36 36) u42 42) u106 106),Z1911,Z1911⟩,⟨Z2862,(R Z6556 u98 98),Z2862,Z2862⟩,⟨Z3644,(R (R Z7351 u94 94) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R Z810 u76 76),(R Z5224 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2224,Z5857,Z2224,Z2224⟩,⟨Z3083,(R Z6711 u118 118),Z3083,Z3083⟩,⟨Z3848,(R (R Z7586 u94 94) u118 118),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R Z7594 u98 98),(R u1 Z6 1)⟩,⟨(R u86 (R u82 Z908 82) 86),(R Z5234 u84 84),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2237,(R Z5872 u124 124),Z2237,Z2237⟩,⟨(R Z3096 u28 28),(R (R Z6721 u70 70) u98 98),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4774 u36 36) u84 84),(R (R Z7698 u94 94) u104 104),(R u1 Z195 1)⟩,⟨Z1317,(R (R Z5490 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6122 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6920 u28 28) u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4926 u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,(R Z5679 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6402 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R Z7074 u85 85),Z3462,Z3462⟩⟩,⟨⟨Z671,(R Z5070 u84 84),Z671,Z671⟩,⟨Z1922,(R Z5779 u36 36),Z1922,Z1922⟩,⟨(R Z2881 u24 24),(R (R Z6564 u98 98) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3663,(R (R Z7381 u104 104) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4011 u36 36),Z7631,Z35⟩,⟨(R Z969 u81 81),(R Z5267 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2295,(R Z5987 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z6783 u85 85) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4838,(R (R Z7732 u94 94) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1371,(R Z5546 u36 36),Z1371,Z1371⟩,⟨(R Z2501 u104 104),(R Z6162 u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3299 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4991 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5713 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2696 u84 84),Z6447,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3519,(R Z7114 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z720 u94 94),(R Z5128 u36 36),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2015,(R (R (R Z5801 u38 38) u42 42) u106 106),Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6612,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,(R (R Z7429 u28 28) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4249 u84 84),(R (R Z7649 u28 28) u98 98),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5288 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2339,(R Z6040 u70 70),Z2339,Z2339⟩,⟨Z3200,(R Z6824 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z344 79),(R Z4867 u36 36),(R Z7817 u118 118),(R u79 Z344 79)⟩,⟨Z1447,(R (R Z5571 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5020 u36 36) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,(R (R Z5734 u42 42) u106 106),Z1808,Z1808⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6495 u94 94) u98 98),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3577,(R Z7154 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z747 79),(R Z5156 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2095,(R (R Z5819 u42 42) u106 106),Z2095,Z2095⟩,⟨(R Z2989 u42 42),Z6654,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3762,(R (R Z7452 u85 85) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z149,(R Z4747 u76 76),(R (R Z7676 u28 28) u118 118),Z149⟩,⟨Z1267,(R (R Z5436 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2378,(R Z6080 u70 70),Z2378,Z2378⟩,⟨(R u63 Z3245 63),(R Z6864 u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z406,Z4898,Z406,Z406⟩,⟨Z1512,(R (R Z5637 u42 42) u106 106),Z1512,Z1512⟩,⟨Z2594,(R Z6316 u85 85),Z2594,Z2594⟩,⟨Z3413,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1885,(R (R (R Z5759 u36 36) u38 38) u124 124),Z1885,Z1885⟩,⟨(R u127 Z2837 127),(R Z6531 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,(R Z7330 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5175 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2191,(R (R (R Z5845 u42 42) u106 106) u124 124),Z2191,Z2191⟩,⟨(R u63 Z3036 63),Z6691,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3820,(R (R Z7571 u28 28) u104 104),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7610 u118 118),(R u1 Z12 1)⟩,⟨Z925,(R Z5247 u84 84),Z925,Z925⟩,⟨Z2242,Z5922,Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4778 u84 84),(R (R Z7715 u94 94) u104 104),(R u1 Z206 1)⟩,⟨Z1324,(R Z5504 u124 124),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z6933 u70 70) u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),Z460,Z460⟩,⟨(R Z1630 u24 24),(R (R Z5689 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,(R Z6412 u98 98),Z2652,Z2652⟩,⟨Z3467,(R Z7095 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z685,Z5103,Z685,Z685⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R Z5788 u36 36) u124 124),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u88 Z2903 88),Z6572,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3680,(R (R Z7412 u85 85) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4201 u84 84),(R (R Z7635 u28 28) u94 94),(R u1 Z40 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5273 u36 36) u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2303,Z5996,Z2303,Z2303⟩,⟨Z3184,(R Z6792 u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z308 15),Z4848,(R (R (R Z7752 u98 98) u104 104) u118 118),(R u15 Z308 15)⟩,⟨Z1388,(R (R (R Z5552 u38 38) u42 42) u106 106),Z1388,Z1388⟩,⟨(R Z2505 u104 104),Z6168,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R Z6970 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5002 u36 36) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5717 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,(R (R Z6454 u28 28) u98 98),Z2700,Z2700⟩,⟨Z3536,(R (R Z7118 u94 94) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),Z5137,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2027 u104 104),(R (R Z5805 u38 38) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6624 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3733,(R (R (R Z7434 u85 85) u94 94) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4395 u42 42) u106 106),(R Z7656 u28 28),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2345,(R Z6052 u70 70),Z2345,Z2345⟩,⟨(R Z3224 u118 118),(R (R Z6829 u94 94) u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z354,(R Z4873 u38 38),(R Z7829 u104 104),Z354⟩,⟨Z1471,Z5594,Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z6288 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z6991 u70 70) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z567,(R (R Z5024 u38 38) u76 76),Z567,Z567⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6506 u94 94) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,Z7163,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z751 79),(R Z5161 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2104 u42 42),Z5824,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3009,Z6664,Z3009,Z3009⟩,⟨Z3769,(R (R Z7466 u85 85) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4757,(R (R Z7683 u28 28) u118 118),(R Z164 u36 36)⟩,⟨(R Z1283 u81 81),(R (R Z5457 u42 42) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2388,(R Z6090 u70 70),Z2388,Z2388⟩,⟨(R u127 Z3250 127),Z6877,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4902,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1521 u22 22),(R Z5653 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2598 49),(R (R Z6323 u85 85) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R (R Z7029 u70 70) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z634 15),(R Z5051 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1896 u38 38),(R Z5764 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6540 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3632,(R Z7338 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),(R Z5185 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2205,(R (R Z5849 u42 42) u106 106),Z2205,Z2205⟩,⟨(R u127 Z3061 127),Z6700,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3829,(R Z7577 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7617 u104 104),(R u65 Z19 65)⟩,⟨Z940,(R Z5254 u84 84),Z940,Z940⟩,⟨Z2261,(R Z5956 u70 70),Z2261,Z2261⟩,⟨(R u127 Z3151 127),(R Z6741 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4804 u38 38),(R (R Z7721 u94 94) u118 118),(R u65 Z238 65)⟩,⟨(R u82 Z1334 82),Z5529,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2469,(R Z6144 u104 104),Z2469,Z2469⟩,⟨(R u63 Z3271 63),(R (R Z6938 u70 70) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4969 u36 36) u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1655 u94 94),(R Z5700 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨Z3505,Z7102,Z3505,Z3505⟩⟩,⟨⟨Z690,Z5107,Z690,Z690⟩,⟨Z1978,(R Z5792 u38 38),Z1978,Z1978⟩,⟨(R u49 Z2917 49),Z6588,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3689,(R Z7417 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4217 u38 38) u84 84),(R (R Z7639 u28 28) u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2318,(R Z6022 u118 118),Z2318,Z2318⟩,⟨Z3190,Z6815,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z320 15),Z4855,(R (R Z7761 u98 98) u118 118),(R u15 Z320 15)⟩,⟨Z1393,(R (R Z5559 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z6244,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z518 15),(R Z5011 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1787 u36 36),(R Z5722 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6467 u28 28) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7125 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5141 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2039,(R Z5811 u38 38),Z2039,Z2039⟩,⟨Z2965,(R Z6636 u104 104),Z2965,Z2965⟩,⟨Z3741,(R (R Z7441 u85 85) u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4660 u42 42) u106 106),(R (R Z7665 u28 28) u118 118),(R u65 Z126 65)⟩,⟨Z1236,(R Z5298 u84 84),Z1236,Z1236⟩,⟨Z2352,(R (R Z6059 u70 70) u94 94),Z2352,Z2352⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6836 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z374 u24 24),Z4882,(R Z7842 u118 118),(R Z374 u24 24)⟩,⟨(R Z1496 u94 94),(R (R (R Z5618 u38 38) u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z6301 u28 28) u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R Z7000 u70 70) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z580,(R (R (R Z5029 u42 42) u76 76) u106 106),Z580,Z580⟩,⟨Z1864,(R Z5748 u124 124),Z1864,Z1864⟩,⟨Z2806,(R Z6516 u94 94),Z2806,Z2806⟩,⟨Z3596,(R Z7170 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5165 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2121,Z5836,Z2121,Z2121⟩,⟨(R (R Z3015 u106 106) u124 124),Z6672,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z3793,(R (R Z7471 u85 85) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4761 u42 42) u106 106),(R (R Z7687 u28 28) u118 118),Z174⟩,⟨Z1288,(R Z5473 u38 38),Z1288,Z1288⟩,⟨(R Z2395 u106 106),(R (R Z6096 u70 70) u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3254 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4909 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5659,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6332 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z7035 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z647 79),(R Z5059 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1905,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1905,Z1905⟩,⟨Z2855,(R Z6548 u98 98),Z2855,Z2855⟩,⟨Z3639,(R Z7342 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5213 u38 38) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2217,Z5853,Z2217,Z2217⟩,⟨Z3073,Z6706,Z3073,Z3073⟩,⟨Z3842,(R Z7583 u94 94),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7625 u118 118),(R u65 Z25 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5260 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5980,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3162 127),(R Z6768 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4819 u42 42) u106 106),(R Z7726 u94 94),(R Z269 u38 38)⟩,⟨(R Z1364 u28 28),(R (R Z5535 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2478,Z6156,Z2478,Z2478⟩,⟨(R u127 Z3292 127),(R (R Z6945 u70 70) u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4976 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5708 u36 36) u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2679,Z6440,Z2679,Z2679⟩,⟨Z3512,(R (R Z7107 u28 28) u94 94),Z3512,Z3512⟩⟩,⟨⟨Z704,(R Z5117 u36 36),Z704,Z704⟩,⟨Z1990,(R (R (R Z5797 u38 38) u42 42) u106 106),Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z6600,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3696,(R (R (R Z7424 u28 28) u85 85) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4227 u42 42) u84 84) u106 106),(R (R Z7643 u28 28) u98 98),(R u1 Z90 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5283 u38 38) u84 84) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2328,Z6028,Z2328,Z2328⟩,⟨Z3196,(R (R Z6819 u28 28) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4861 u36 36) u42 42) u106 106),(R Z7767 u98 98),(R u79 Z335 79)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5567 u42 42) u106 106),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2524 49),(R Z6252 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5015 u36 36) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1797,Z5727,Z1797,Z1797⟩,⟨(R u49 Z2718 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3563,(R (R Z7135 u98 98) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5150 u36 36) u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5815 u38 38),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2978,(R Z6644 u104 104),Z2978,Z2978⟩,⟨Z3758,(R (R (R Z7446 u85 85) u98 98) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4734 u76 76) u84 84),(R (R (R Z7671 u28 28) u104 104) u118 118),(R u65 Z130 65)⟩,⟨Z1260,(R Z5309 u84 84),Z1260,Z1260⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6064 u70 70) u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R Z6845 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4886 u42 42) u106 106),(R Z7852 u118 118),(R Z379 u24 24)⟩,⟨Z1504,(R (R Z5625 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7016 u70 70) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5037 u42 42) u76 76) u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1868 u98 98),(R (R Z5755 u36 36) u38 38),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u63 Z2824 63),(R (R Z6526 u94 94) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,(R Z7299 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R Z5170 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2133 u106 106),(R (R (R Z5841 u42 42) u106 106) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6684 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3811,(R (R Z7481 u85 85) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4767,(R (R Z7693 u94 94) u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,(R (R Z5479 u38 38) u124 124),Z1307,Z1307⟩,⟨(R Z2399 u106 106),Z6106,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3258 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4917 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5671 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z7066 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5064 u38 38) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1913,(R Z5774 u36 36),Z1913,Z1913⟩,⟨Z2865,(R Z6559 u98 98),Z2865,Z2865⟩,⟨Z3645,(R Z7352 u94 94),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5225 u36 36) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2229,(R Z5860 u124 124),Z2229,Z2229⟩,⟨Z3085,(R Z6712 u118 118),Z3085,Z3085⟩,⟨Z3854,(R Z7587 u94 94),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30221 ok30221)
