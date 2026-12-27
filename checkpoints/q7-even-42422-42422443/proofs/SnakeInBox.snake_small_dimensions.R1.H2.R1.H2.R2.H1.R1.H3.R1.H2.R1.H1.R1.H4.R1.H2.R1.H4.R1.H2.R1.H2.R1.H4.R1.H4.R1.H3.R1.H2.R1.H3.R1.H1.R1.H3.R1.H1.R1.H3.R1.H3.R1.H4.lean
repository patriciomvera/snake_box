import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 9002839851673342902292) (lf 57349)) (node (lf 1351843) (lf 9298140877041540218896) (lf 9002983993249698086980) (lf 1351843)) (node (lf 8486466157489772093634) (lf 981894675970031688) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 1099008064269221996) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3195253) (lf 828752498369429540) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 6715425576528734748700) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990904631520952460) (lf 120952655151112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255332403) (lf 93465468026888) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 900827139535339566) (lf 7748542329347709157414) (lf 1543675923)) (node (lf 134702591025331) (lf 8855337970971087274030) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 891817740586237988) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067573) (lf 129749620686856) (lf 8658067573) (lf 8658067573))) (node (node (lf 10537361555) (lf 1135039058432458864) (lf 1062947375842721842) (lf 10537361555)) (node (lf 4362559517) (lf 8855337975369133785142) (lf 4362559517) (lf 4362559517)) (node (lf 1802456) (lf 107758515519556) (lf 1802456) (lf 1802456)) (node (lf 3473689) (lf 891789699013197836) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1204359) (lf 3227987) (lf 972858889278717972) (lf 1204359)) (node (lf 127005875364007) (lf 900818886352863256) (lf 990900776652734534) (lf 127005875364007)) (node (lf 57729796874309) (lf 131955086458964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639371844329750628) (lf 1098955282677071880) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206973497100812292) (lf 107212047581200) (lf 909817290051633188) (lf 1206973497100812292)) (node (lf 1974465) (lf 7084387479601361141788) (lf 1974465) (lf 1974465)) (node (lf 130855776862350) (lf 882810539720867852) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724936101522781667380) (lf 909828284765110280) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1220629) (lf 1135007172595253302) (lf 7453313361573549899818) (lf 1220629)) (node (lf 30239992635415) (lf 9297978767246163886132) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 1062939679261450276) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056887) (lf 6789140486433576091660) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 8043483056850111528976) (lf 9002893914660080746552) (lf 85837127537679366701088780)) (node (lf 516151) (lf 7896107285733515526202) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 108864469794886) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 8707836057283482812428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 1062930883168501780) (lf 4630618117)) (node (lf 7046897673) (lf 900825483422728216) (lf 115455700910160) (lf 7046897673)) (node (lf 118760746303684) (lf 1080983764853276756) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980484301) (lf 747687700647411720) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 98966985670680) (lf 9002983975657512042532) (lf 1171471)) (node (lf 102816485367955) (lf 8043681221830785957916) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438002440724053245970) (lf 1098955282677751820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023655) (lf 1098986069003108360) (lf 2023655) (lf 2023655))) (node (node (lf 98966516703378) (lf 1080971125838446656) (lf 945849385739747370) (lf 98966516703378)) (node (lf 9076653869361651826838) (lf 7600959377255090946100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 93464864358442) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 9002758782482003574796) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 8855256889685120040976) (lf 8707836081472738623544) (lf 778273)) (node (lf 680003) (lf 8043681241621995257920) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1098989367538212938) (lf 7047258149) (lf 7047258149)) (node (lf 3326259) (lf 8117306064141126238228) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 765702101975515172) (lf 13355835527)) (node (lf 1400997) (lf 117661435084824) (lf 9003074072938827055186) (lf 1400997)) (node (lf 8634058124478226456770) (lf 105014500835336) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 828753594659684360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 7231925408891845099558) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 9298239962830412316700) (lf 7852171315) (lf 7852171315)) (node (lf 51132995624981) (lf 972882532805312532) (lf 51132995624981) (lf 51132995624981)) (node (lf 16376332472) (lf 120952453726216) (lf 16376332472) (lf 16376332472))) (node (node (lf 18143619751945) (lf 113263389204558) (lf 7453367409167124955186) (lf 18143619751945)) (node (lf 12953526453) (lf 9298122882434240004148) (lf 12953526453) (lf 12953526453)) (node (lf 1567320846287716380) (lf 97863514972210) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3260685) (lf 801717706465624076) (lf 3260685) (lf 3260685))) (node (node (lf 855771900466610318) (lf 8855337954478412857360) (lf 8707773037675025088580) (lf 855771900466610318)) (node (lf 918844288368394372) (lf 8043744292016778559552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 1098993770618060882) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 9002776801278559600660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548869) (lf 3359055) (lf 7969876226739257507860) (lf 548869)) (node (lf 1351717) (lf 837755296490422296) (lf 1062957271447568452) (lf 1351717)) (node (lf 8486466157489704943750) (lf 8855401035659521736776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 747674506507681800) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3342709) (lf 7453367401470543560740) (lf 11476770955)) (node (lf 11745419407) (lf 918833290499489820) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097415308) (lf 129749620613128) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662547) (lf 882803388063301640) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 819754099167117364) (lf 1062940778772955174) (lf 3422740499)) (node (lf 101716973625493) (lf 927837186387722286) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 90165322702884) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389501021) (lf 6124985642184786214924) (lf 8389501021) (lf 8389501021))) (node (node (lf 12550627475) (lf 112159849906192) (lf 8707836078174203740210) (lf 12550627475)) (node (lf 8389091357) (lf 8855364996966898057270) (lf 8389091357) (lf 8389091357)) (node (lf 1769632) (lf 990899676537126980) (lf 1769632) (lf 1769632)) (node (lf 3490077) (lf 909804097522712588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1098959680724140052) (lf 1335435)) (node (lf 1035923583015338118) (lf 1135006070465789976) (lf 9003074066341757288518) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1080983771027472474) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 801722100888010760) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940491) (lf 810737552788455440) (lf 945846087204864036) (lf 9731940491)) (node (lf 32439284441139) (lf 8855274910680699322396) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434513) (lf 909804096918732812) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 990893079265738760) (lf 16980549875) (lf 16980549875))) (node (node (lf 46732801155093) (lf 102265520816186) (lf 7305793452179133595690) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 837768492375031860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777879) (lf 860285396503117862) (lf 1777879) (lf 1777879)) (node (lf 1007727) (lf 8117306059743079727116) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 918829991159250960) (lf 7969903268128231079992) (lf 88521223348365)) (node (lf 1564855) (lf 963882482926272570) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1098987173548294214) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 1062926485121990668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3195229) (lf 6567788577942053109796) (lf 10000375941)) (node (lf 1400875) (lf 981890277923356696) (lf 120953259130960) (lf 1400875)) (node (lf 50033081278475) (lf 9298239994716249522262) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 882795691481792520) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 13691543576) (lf 1098968476817358884) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 112160655704092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410953375891) (lf 860280997248581652) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 990900775847247880) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 112163609141320) (lf 1098971775352045610) (lf 1237015)) (node (lf 3825655861) (lf 9298059832039456702516) (lf 3825655861) (lf 3825655861)) (node (lf 1126020867820241098) (lf 1062954526829281322) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3187075) (lf 765688907835981836) (lf 3187075) (lf 3187075))) (node (node (lf 778255) (lf 9297996761853464100880) (lf 1098979471933636664) (lf 778255)) (node (lf 1728707) (lf 112163071623232) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 120952655151184) (lf 7852564549) (lf 7852564549)) (node (lf 3178813) (lf 6567788569145960087572) (lf 3178813) (lf 3178813)))) (node (node (node (lf 891803995751956615) (lf 3195245) (lf 6789203550022498926628) (lf 891803995751956615)) (node (lf 15906201765) (lf 981897974504865816) (lf 1062968266563846232) (lf 15906201765)) (node (lf 8634058124478159274122) (lf 107764957872136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 972868784883023880) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361898505) (lf 112161126055964) (lf 9002812839971183280166) (lf 44531361898505)) (node (lf 3825639461) (lf 9297969756748374245422) (lf 3825639461) (lf 3825639461)) (node (lf 51133264076869) (lf 105013293416468) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255135803) (lf 972892974139195400) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 13691805780) (lf 8117450195821876772914) (lf 48932092846089)) (node (lf 3959840795) (lf 7379535399074901999670) (lf 3959840795) (lf 3959840795)) (node (lf 16980353243) (lf 891817741928415288) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7969822179145682452492) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 981896878617214992) (lf 990899676335702084) (lf 2214797329)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 118754235899992) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 801722102901522452) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 9002893894868871446548) (lf 548875)) (node (lf 15369412773) (lf 85767544340504) (lf 8707773038774536716358) (lf 15369412773)) (node (lf 57729259987013) (lf 9298239987019668127816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 891789696731021320) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3219847) (lf 8117450188125295378468) (lf 11476885643)) (node (lf 131403384971431) (lf 8043591149838238384156) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 945853783786012680) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 900827139937992756) (lf 990883184466690086) (lf 10403094675)) (node (lf 828761849185206420) (lf 1135002771931168814) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972895731106496662) (lf 945846088077295652) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105067180253) (lf 7231790286609372577804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 1134986279256260624) (lf 1098976173398753330) (lf 14698373275)) (node (lf 8389042205) (lf 7379562422871689527354) (lf 8389042205) (lf 8389042205)) (node (lf 876647) (lf 1062957277017636932) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 972854491232206860) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 9002956945263654748180) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 112162400288792) (lf 1062960569982255178) (lf 2617548809)) (node (lf 57730333745161) (lf 981897974504915022) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091621) (lf 909808493555515400) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537279629) (lf 900809545336029200) (lf 1062939679261327396) (lf 10537279629)) (node (lf 63225878437907) (lf 7600923335263932383260) (lf 63225878437907) (lf 63225878437907)) (node (lf 1513271052884049936) (lf 972882532268441612) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16980549813) (lf 891820483057057800) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371656237074) (lf 112163273834560) (lf 7969876238833885413418) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 918839889179967540) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 105014501376038) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 6272640659568023879692) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720662262378037388) (lf 918833289694183440) (lf 101162049732664) (lf 720662262378037388)) (node (lf 8657575993) (lf 8855364999165921312826) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 972888583004946506) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 6567779561946705330196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 747687703466000420) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 927851479636181016) (lf 134148204068944) (lf 10994736881380117200906)) (node (lf 12175328513094792527882) (lf 118760074371160) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 945846087204503560) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 117660831105048) (lf 7231889380094826070054) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 1135019266753396764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 882786897200971796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896665) (lf 111056043720712) (lf 16577896665) (lf 16577896665))) (node (node (lf 12282159251) (lf 109964249694280) (lf 8707854088174666743850) (lf 12282159251)) (node (lf 3825655833) (lf 1080976072835465268) (lf 3825655833) (lf 3825655833)) (node (lf 1126020317460381850) (lf 860288695843356722) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260675) (lf 8707628891700623392780) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 864770298930003984) (lf 8117459212916736180292) (lf 1319055)) (node (lf 11953940559313576148996) (lf 1135019269169315904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 129749620613200) (lf 15906676933) (lf 15906676933)) (node (lf 3326269) (lf 747678908983590932) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1677795335) (lf 3342701) (lf 7748434241857140441124) (lf 1677795335)) (node (lf 1941645) (lf 1080983764853276696) (lf 1098999263142936668) (lf 1941645)) (node (lf 130306960629963) (lf 111063492804616) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132188991568) (lf 1098969576328445960) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389073414974177288) (lf 981874339434151964) (lf 8117396146029278461990) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 837765193840148526) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 1098983322371915796) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980598971) (lf 1098993765584617480) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 138552156643452) (lf 891810589734125618) (lf 84628054252196339615170568)) (node (lf 138001260109979) (lf 918839889314185270) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832738461) (lf 972882535221231672) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 882782498147827724) (lf 3178773) (lf 3178773))) (node (node (lf 12953329821) (lf 7896134284241535614992) (lf 7969939303522319876164) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 963882483865796680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 120953259155548) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227975) (lf 801722104512135188) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 909808493958610964) (lf 1204357)) (node (lf 56628540203047) (lf 95663149137944) (lf 1062958370958999622) (lf 56628540203047)) (node (lf 44535120453641) (lf 1080977173957705806) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 972854491231649800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3408255) (lf 891802891542118436) (lf 1155085)) (node (lf 1974447) (lf 7084369465202851627036) (lf 1974447) (lf 1974447)) (node (lf 131405532684431) (lf 860280996711710732) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1062947375842476040) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 1098969576328986662) (lf 14161207443)) (node (lf 1098977826827436180) (lf 918834391621746740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 990882084351082532) (lf 1777753) (lf 1777753)) (node (lf 139105000128732) (lf 8707529812508821061644) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1946329101) (lf 7379400270195359711248) (lf 7748515317645549535288) (lf 1946329101)) (node (lf 1423205656265392156) (lf 8855301948771138011194) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1892581) (lf 909835982755938374) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1098955282677628940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 9002983966861419020308) (lf 2483101701)) (node (lf 7046750217) (lf 900822184887795736) (lf 1062960569982451786) (lf 7046750217)) (node (lf 119310502125765) (lf 9298122896727891165262) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177933) (lf 990873288056143880) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479093893) (lf 1134996725959720976) (lf 945846088681275428) (lf 112710479093893)) (node (lf 92487031319405306755432466) (lf 918844285615931420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618214931) (lf 76972794044428) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 972885277557686280) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 963877535526600768) (lf 9002893906963499352106) (lf 99516339626131)) (node (lf 135801968418983) (lf 8043645206227906461748) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 7453232280287582666764) (lf 2023663) (lf 2023663))) (node (node (lf 990878240020267148) (lf 9297969740255699828752) (lf 8117513249515194957880) (lf 990878240020267148)) (node (lf 1597507) (lf 918844288031850560) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 111057654505546) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 7453223277486374420500) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 8707610890496253411364) (lf 2617319431)) (node (lf 12550758539) (lf 1080973869248479256) (lf 990907373722501202) (lf 12550758539)) (node (lf 129206509478091) (lf 105013292728328) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 1062939679260966920) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 810737553593761820) (lf 8117333095634495160358) (lf 13892706443)) (node (lf 31339638579221) (lf 9298086840443081441308) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 81370236452884) (lf 64327403610195) (lf 64327403610195)) (node (lf 16510779608) (lf 1062960569982205960) (lf 16510779608) (lf 16510779608))) (node (node (lf 14429905047) (lf 1080973872671359048) (lf 828760193340211250) (lf 14429905047)) (node (lf 4362543129) (lf 9298086853637220974644) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 97862910869554) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 7453286323483111211020) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 9298023783451228373008) (lf 909834882237677636) (lf 1564827)) (node (lf 112713432342661) (lf 8855365002464456196160) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 990907373118521426) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 7453250299084138692628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899151881) (lf 3457393) (lf 7231952429390097743908) (lf 4899151881)) (node (lf 25841409253391) (lf 7379481341585722294300) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 115461539381256) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 891806189405683720) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956877) (lf 819750800632234030) (lf 7969876236634862157862) (lf 9731956877)) (node (lf 7852171285) (lf 864786791604420654) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 860285396368900132) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 1098997064119549960) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 117660831105108) (lf 909824988243640370) (lf 6107144219)) (node (lf 1126004372998078618) (lf 9298023804341949300790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778331) (lf 891820491177246788) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 882782499758440460) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 1080943082922999824) (lf 9002956971651933814852) (lf 303139)) (node (lf 127008023060679) (lf 927851480038883400) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 129755190755432) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 7748461254658811691028) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 7453367392674450538516) (lf 90117)) (node (lf 1368227) (lf 9298239956233342550032) (lf 990899677141106756) (lf 1368227)) (node (lf 7896134315035445444742) (lf 1080973869248577608) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 1099008059235991647) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033271307) (lf 3228021) (lf 8707691955289546227748) (lf 5033271307)) (node (lf 11745452199) (lf 6862999529118679597084) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 12818645000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7718199347) (lf 1062942977795899400) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 112161864310830) (lf 909818391173873702) (lf 1812111379)) (node (lf 99517816152213) (lf 9298059828740921819182) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 891802892548751396) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 134148204068872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 1098976173398556722) (lf 10537361547)) (node (lf 8389140539) (lf 9298059833138968330294) (lf 8389140539) (lf 8389140539)) (node (lf 14765719712) (lf 945863686705791044) (lf 14765719712) (lf 14765719712)) (node (lf 3490073) (lf 8707754992490189996044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3277139) (lf 990873288056635412) (lf 1335431)) (node (lf 127005338427527) (lf 112162266054680) (lf 8707854103567829532742) (lf 127005338427527)) (node (lf 44535120437257) (lf 138552156323924) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441600868458) (lf 738671705165299720) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1206980094371930122) (lf 734172510832263184) (lf 7748542328248197529636) (lf 1206980094371930122)) (node (lf 1974417) (lf 7379535384781250838556) (lf 1974417) (lf 1974417)) (node (lf 1071970524325265550) (lf 882782499154460684) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724904574675183108148) (lf 101160438923272) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465171) (lf 864793393975787578) (lf 828755795293700138) (lf 29139004465171)) (node (lf 65424633258023) (lf 7084387492795500675124) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854937160) (lf 1098983323445657636) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1056879) (lf 7231862344203410636812) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 8855139796094808195088) (lf 891813886658396216) (lf 86322065875085)) (node (lf 516143) (lf 8855337977568157040698) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 108858631249990) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 990868890815528972) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 1098959680724336660) (lf 2483200005)) (node (lf 1333096278577676296) (lf 112163071459352) (lf 1098993765584617552) (lf 1333096278577676296)) (node (lf 14497161414) (lf 1135039055815114836) (lf 14497161414) (lf 14497161414)) (node (lf 9298240007368016167116) (lf 765702099425329160) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1140973579) (lf 105564055535640) (lf 990882084955062308) (lf 1140973579)) (node (lf 133603213615283) (lf 8855337961075482624028) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020455122562727954) (lf 860277698713649172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023639) (lf 108857020432392) (lf 2023639) (lf 2023639))) (node (node (lf 98966046916740) (lf 1135012670153392192) (lf 990885382684540970) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 900818887158333492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 972882534281707562) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067521) (lf 7231889365801174908940) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 7084387473004291375120) (lf 990893080071340088) (lf 221199)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 115455096930384) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 738671709728833556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 7748398213060121411620) (lf 11208417415)) (node (lf 1400973) (lf 119860458373144) (lf 990910672257384536) (lf 1400973)) (node (lf 8043708269824413548682) (lf 105014769303560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 882796790993436680) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 878307490923020316) (lf 7453286337776762372134) (lf 1187857)) (node (lf 29140480991253) (lf 6862999539014284247086) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 972858889748545556) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 6979977224) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 13690896419) (lf 882803388868755506) (lf 31337759285257)) (node (lf 105565532897460) (lf 9298140896832749518900) (lf 105565532897460) (lf 105565532897460)) (node (lf 12839492372788973043740) (lf 1062947375842582578) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293453) (lf 8707664920497642422284) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 9298059812248247402512) (lf 9002920942854914785348) (lf 2214830105)) (node (lf 8412634141899923931268) (lf 8855401031261475225664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 990910678095855704) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 7231925398996240449556) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 8117450179329202356244) (lf 90119)) (node (lf 3557072901) (lf 864776894657298456) (lf 1098986069003403332) (lf 3557072901)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 801717702841434120) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3252619) (lf 882795692287361060) (lf 13624254603)) (node (lf 16040452263) (lf 7600869292068403839004) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 134153237331976) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 891810587452260360) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 837768497676632116) (lf 945847188192903206) (lf 3422773267)) (node (lf 134702591025317) (lf 963865983540953134) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 105014366961700) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 6272559594774731063308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 927820693310210064) (lf 990889781536456754) (lf 14698111123)) (node (lf 4362510365) (lf 1080963973643927606) (lf 4362510365) (lf 4362510365)) (node (lf 843877) (lf 107764958167108) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 8707773006888699510796) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3359063) (lf 7969939277134040809492) (lf 1597579)) (node (lf 1035927981061849222) (lf 837769590141796376) (lf 945866977925791818) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 1135026966556016730) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177963) (lf 828743699054886920) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 837759150552727568) (lf 972867685371740196) (lf 10537246859)) (node (lf 63225610018867) (lf 9297996768450533867548) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843385361) (lf 76972189941772) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662517) (lf 101162049536008) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 1135009371618508858) (lf 7453367404769078444074) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 8855274923874838855732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 860288695038050342) (lf 14564384969) (lf 14564384969)) (node (lf 974959) (lf 738667311682322444) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 783705505637187600) (lf 945857082321141816) (lf 121506840682645)) (node (lf 1564847) (lf 981896881435787322) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1098987168514957382) (lf 1990891) (lf 1990891)) (node (lf 3260715) (lf 1098955282677825548) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3244381) (lf 6789149506826970382372) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 1080969471201902616) (lf 1062970465587003472) (lf 10994520702000933650442)) (node (lf 58829174300683) (lf 12818571272) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960495) (lf 891802890870751240) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239499) (lf 113262784528408) (lf 9003074047650059616292) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 963882480913006620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605092909203) (lf 860285395295158292) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 108858631045128) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 112163609403464) (lf 945849387216158762) (lf 3691192343)) (node (lf 31339772813337) (lf 927853685504589876) (lf 31339772813337) (lf 31339772813337)) (node (lf 990912328639266970) (lf 1062942977796333610) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 7969759128750899150860) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614215221262) (lf 7379562399781945344016) (lf 891820483728162884) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 963882483328925760) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 12818645072) (lf 7852564517) (lf 7852564517)) (node (lf 3244349) (lf 7231871355800711905300) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 7231925407792333471780) (lf 13745036271623)) (node (lf 15906201741) (lf 131948912214040) (lf 1098997064119681112) (lf 15906201741)) (node (lf 121509793849541) (lf 107758515421192) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 990883183660941320) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143082815497) (lf 927831143905607708) (lf 7231952430489609371686) (lf 18143082815497)) (node (lf 3825639445) (lf 6863008546213539004462) (lf 3825639445) (lf 3825639445)) (node (lf 64327672078421) (lf 81370840555540) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599027) (lf 990907372917112840) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 117661435715670) (lf 882803390479368242) (lf 84626873552489231146975240)) (node (lf 8254873651) (lf 918836590779252790) (lf 8254873651) (lf 8254873651)) (node (lf 14832853149) (lf 909832140437930040) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 8117396131735627300876) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 1080976070419546128) (lf 107759119499332) (lf 4362346521)) (node (lf 47834058006599) (lf 9298239982621621616704) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1062968272133914712) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 7748434233061047418900) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 891794097059708948) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1080949679992307736) (lf 945864778902536262) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 113263388557390) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 909804095508938760) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3391869) (lf 882795693897973796) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 8855247889082935050268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 860277698176778252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 972875381952888840) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 1080962877555081268) (lf 8707854085975643488294) (lf 12013707411)) (node (lf 1098979476296319140) (lf 6863008549512073887796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270019068054) (lf 972882533879054372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664527069) (lf 666609716033650700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 6641530507245635469328) (lf 9003074055346641010738) (lf 8043618171440365453450)) (node (lf 1423172670513905692) (lf 918839889582620730) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 942183) (lf 1062957271447494724) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 990868890010124300) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3178841) (lf 8117540251321749930004) (lf 1089541)) (node (lf 7046750245) (lf 100061195714584) (lf 945866979402203210) (lf 7046750245)) (node (lf 99135754527523827993837576) (lf 1080977167783460942) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175177957) (lf 81369229328392) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 1098968476817162276) (lf 112710479126669)) (node (lf 92484965266054652776169490) (lf 864776895999770652) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 972854491702034444) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 909834881834975240) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 927848738507571264) (lf 8117450191423830261802) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 7600923348458071916596) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 91266445205542) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 6567788564747913576460) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 7600869285471334072336) (lf 1062950674377605176) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 1080966172667183162) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 972888576562495562) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 6789140490831622602772) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 12550791339) (lf 109956800512024) (lf 1099008059235991632) (lf 12550791339)) (node (lf 12175328519691862294538) (lf 12818645087) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 972867685371379720) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 131954482479128) (lf 7453250308979743342630) (lf 11745239183)) (node (lf 1482805) (lf 7896134290838605381660) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 891794096455729172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896633) (lf 945866977925742600) (lf 16577896633) (lf 16577896633))) (node (node (lf 14429642899) (lf 963880284506996808) (lf 9003001993354556440618) (lf 14429642899)) (node (lf 4362543157) (lf 1135019268364009524) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 882810542271004722) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 9002776796880513089548) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 7896071233846752313360) (lf 891820485338775620) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 927847081992372288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 134148203995216) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 8707610881700160389140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 7969795170742057713700) (lf 1677860873)) (node (lf 15906152589) (lf 1135039055815114776) (lf 9003074078436385194076) (lf 15906152589)) (node (lf 121509793849485) (lf 111057050353672) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194349) (lf 801734195516096520) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035389081661512728588) (lf 1080953531236483100) (lf 828753597881057318) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 9297996778346138517550) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1098959680724262932) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315739) (lf 990910671452045320) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 963883580894396494) (lf 8707755013380910923826) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 7600923349557583544374) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353181) (lf 990896933730746424) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 7748515293456293724172) (lf 3195157) (lf 3195157))) (node (node (lf 1319069) (lf 8043708236831480463376) (lf 8117513256112264724548) (lf 1319069)) (node (lf 98531217821732469624815622) (lf 981896882375311432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 1062970465587028060) (lf 7584161895) (lf 7584161895)) (node (lf 3260743) (lf 8707664924895688933396) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 909808495569223700) (lf 1335429)) (node (lf 56628003266567) (lf 819754091852234776) (lf 1098987168514834502) (lf 56628003266567)) (node (lf 48933166964745) (lf 1135020369486250062) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 990868890009567240) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 3506559) (lf 7748524313849688014884) (lf 15944059559941)) (node (lf 16174817455) (lf 918834390011133980) (lf 16174817455) (lf 16174817455)) (node (lf 130855776895174) (lf 765688908842614796) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727329169461) (lf 1098976173398310920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 9003074048749571244070) (lf 12013756563)) (node (lf 1098979476296204436) (lf 819754093865517108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603593) (lf 105014367158308) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105000063196) (lf 9002677717688710758412) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 51129237020685) (lf 918820095554453520) (lf 7969876246530466807864) (lf 51129237020685)) (node (lf 1564735) (lf 9298023806540972556346) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 108858027147334) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 945832894541742092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 990873288862040084) (lf 4630585349)) (node (lf 3825508361) (lf 112162668757016) (lf 1098989367538286666) (lf 3825508361)) (node (lf 118760746303684) (lf 9298140911126400680014) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104127590605) (lf 81370839941128) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472325) (lf 89620666875928) (lf 8707809048879858073636) (lf 13758472325)) (node (lf 102816619602099) (lf 7600959364060951412764) (lf 102816619602099) (lf 102816619602099)) (node (lf 63227757748243) (lf 1062954524816015372) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986798647) (lf 990899676335603720) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 981890282822516800) (lf 891806191687614506) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 8855301945472603127860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 860288695306485802) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 747674509326467084) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489035404) (lf 7084369458605781860368) (lf 9002956965054864048184) (lf 990879889489035404)) (node (lf 565315) (lf 7600959383852160712768) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1062960575552520266) (lf 7315726437) (lf 7315726437)) (node (lf 3227955) (lf 738671708118220820) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 9002758795676143108132) (lf 4764803079)) (node (lf 15772115115) (lf 1135017065582231576) (lf 9003002015344788996178) (lf 15772115115)) (node (lf 129207314784459) (lf 81370235961352) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 1098968476816801800) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 810733699330375708) (lf 765703203097755686) (lf 11745222791)) (node (lf 64325255864371) (lf 1080949679992766492) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369429) (lf 945860935041040404) (lf 48933972369429) (lf 48933972369429)) (node (lf 16510779576) (lf 1098989367538040840) (lf 16510779576) (lf 16510779576))) (node (node (lf 963870385950048390) (lf 1080973874818842696) (lf 828760194950823986) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1080962874132299828) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718556701) (lf 945860937054306354) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 801717704855011340) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 918844284810625040) (lf 7748542345840383574084) (lf 1237135)) (node (lf 125907571875973) (lf 9298086860234290741312) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 115461539561554) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506497) (lf 765693305882492948) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 828752496758816804) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 918829991964557340) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 115455096930312) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 93463857414152) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 882796793409601574) (lf 10805715085)) (node (lf 64324987297813) (lf 918844286823890990) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 860288694903832612) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 120953259130888) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107127827) (lf 1080981571400237142) (lf 8707773027779420438578) (lf 6107127827)) (node (lf 1126004372998013082) (lf 918844287360761910) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 8707745985290935238668) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 1134986279256752144) (lf 8117540277710028996676) (lf 319523)) (node (lf 118210990497927) (lf 7896134315027861192776) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 129749620686943) (lf 7449976939) (lf 7449976939)) (node (lf 3457353) (lf 8117396136133673811988) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 882786896194338836) (lf 155653)) (node (lf 1400995) (lf 810733698323546136) (lf 8707854102468317904964) (lf 1400995)) (node (lf 8486430125394151096454) (lf 1135017065582329928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 666609712007053320) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3277173) (lf 9002839860469435924516) (lf 5033517067)) (node (lf 11745452175) (lf 7084360458003596869660) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464460) (lf 6980100104) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577896691) (lf 1098971775351734280) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 95663149137955) (lf 8707773021182350671910) (lf 3422724115)) (node (lf 134702322573477) (lf 112161863663662) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 909832139095752740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566573) (lf 1099008059235991560) (lf 8389566573) (lf 8389566573))) (node (node (lf 12550643867) (lf 810727101253746704) (lf 7969939293626715226162) (lf 12550643867)) (node (lf 3959857181) (lf 112162400534582) (lf 3959857181) (lf 3959857181)) (node (lf 14765719712) (lf 945863680263340100) (lf 14765719712) (lf 14765719712)) (node (lf 3522841) (lf 9002902897670079692812) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597575) (lf 3293523) (lf 81370840432660) (lf 1597575)) (node (lf 819750800901554310) (lf 98961684070424) (lf 1062958370959196230) (lf 819750800901554310)) (node (lf 57730333745221) (lf 981902380201885782) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639378441399517284) (lf 747678904554258440) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094170578948) (lf 878287698908119056) (lf 909817291662245924) (lf 1206980094170578948)) (node (lf 131954281660560) (lf 918836589034422300) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843434569) (lf 891789698409218060) (lf 62127843434569) (lf 62127843434569)) (node (lf 112434676543674628493180980) (lf 945857082320945160) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004497941) (lf 900827140340645946) (lf 7969822195638356869162) (lf 29139004497941)) (node (lf 65424633258007) (lf 7379535397975390371892) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549287205720621080) (lf 1098968476817285156) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1056863) (lf 738667310071709708) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 9297861653864642740240) (lf 7969885253729721565240) (lf 121506572230805)) (node (lf 1581247) (lf 9298059835337991585850) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1062958376529264710) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 8707854071681992327180) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9003074038853966594068) (lf 4630683653)) (node (lf 1333122668064718856) (lf 927847081589604376) (lf 118754235842640) (lf 1333122668064718856)) (node (lf 14497161412) (lf 8855419057754612645974) (lf 14497161412) (lf 14497161412)) (node (lf 7584211047) (lf 801730896981164040) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973575) (lf 107215269134360) (lf 9003001990056021557284) (lf 1140973575)) (node (lf 102816619585683) (lf 9298059818845317169180) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222074355730) (lf 738671709124853780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023607) (lf 945864778902454280) (lf 2023607) (lf 2023607))) (node (node (lf 810733704834072708) (lf 1135014321366990912) (lf 93465468338218) (lf 810733704834072708)) (node (lf 1515577) (lf 7896107282434980642868) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 105014769811498) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 7305676342096147333132) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 7379535378184181071888) (lf 9003002001051137835064) (lf 188431)) (node (lf 1630403) (lf 9298059838636526469184) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 118760074313808) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 8707601874500905631764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 765702103586127908) (lf 13355901063)) (node (lf 1941675) (lf 131955086458904) (lf 8707854113463434182744) (lf 1941675)) (node (lf 8634004080183119200394) (lf 105015306240008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084186217) (lf 91264834125832) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 8117369124431514189862) (lf 9346855575561)) (node (lf 64324987412517) (lf 7084360467899201519662) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 990896931314827284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 129749620490248) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 13691543636) (lf 7748515314347014651954) (lf 48929945329673)) (node (lf 1531963) (lf 9298239976024551850036) (lf 1531963) (lf 1531963)) (node (lf 1567320846287667228) (lf 1098983324385181746) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3326221) (lf 9002812825677532119052) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 927853683088670736) (lf 945863679390908484) (lf 2214830097)) (node (lf 1026930679425286276) (lf 9298122889031309770816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 990910671653404760) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 7305712375291212873748) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 882786897804951572) (lf 155655)) (node (lf 10773348927598900822020) (lf 900805692213133336) (lf 9003074065242245660740) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 8855419050058031251528) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 828739301008310280) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3449251) (lf 7748515306650433257508) (lf 11476787339)) (node (lf 16040452239) (lf 810733700471226396) (lf 16040452239) (lf 16040452239)) (node (lf 44535523139655) (lf 134148203995144) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 909824986230177800) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 864790095440904244) (lf 9002956955159259398182) (lf 5570453523)) (node (lf 134702591025301) (lf 981880382318870574) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 90166329475108) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245805) (lf 6567707499954620760076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 79170474541072) (lf 8707854092572713254962) (lf 12550627467)) (node (lf 8389140533) (lf 1135007169977679926) (lf 8389140533) (lf 8389140533)) (node (lf 876645) (lf 107759119622212) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 9002920912068589207564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3408215) (lf 8117513229723985657876) (lf 1335443)) (node (lf 8486322024707295297670) (lf 864791188308672536) (lf 990902974870585418) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1135039061183922288) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484331) (lf 882786895388639240) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758472331) (lf 864780748316999696) (lf 990882084149657636) (lf 13758472331)) (node (lf 63225878454323) (lf 7379562406379015110684) (lf 63225878454323) (lf 63225878454323)) (node (lf 1513271052884099144) (lf 945860934504169484) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139104664576181) (lf 1062950674377408520) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83417800140907063963435012) (lf 900827140743299136) (lf 882798990822244394) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 9297996781644673400884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777865) (lf 91265841102886) (lf 1777865) (lf 1777865)) (node (lf 974943) (lf 8707601870102859120652) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 7084360451406527102992) (lf 972878680488017976) (lf 121506840682637)) (node (lf 1581121) (lf 1080976073238118458) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 111057050402890) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 9003074034455920082956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 7231871364596804927524) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 1135012667535654936) (lf 1098999263142838352) (lf 10994736881380318601250)) (node (lf 12175328519692063694914) (lf 107764958093380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 909817289648668680) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 13086916632) (lf 6567806593440074252326) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 981896879422521372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 860288693830090772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 1062958370958917640) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 927851485340483656) (lf 972870984980430890) (lf 5838675991)) (node (lf 4362543159) (lf 112162266316852) (lf 4362543159) (lf 4362543159)) (node (lf 1126020867820241050) (lf 1098983323848310826) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3219847) (lf 8117333081340843999244) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 918839886764048400) (lf 7748524331441874059332) (lf 1319067)) (node (lf 11953940565910847266882) (lf 981896881838440512) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6778560549) (lf 6980100176) (lf 6778560549) (lf 6778560549)) (node (lf 3277117) (lf 7748380189865518874644) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1140924423) (lf 3260781) (lf 7305712384087305895972) (lf 1140924423)) (node (lf 1351821) (lf 138546787287064) (lf 9003074076237361938520) (lf 1351821)) (node (lf 130305886871749) (lf 108864469516296) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242064) (lf 91266444738568) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 89620667334684) (lf 828753596270444582) (lf 44531361882121)) (node (lf 7852204085) (lf 819750795330633774) (lf 7852204085) (lf 7852204085)) (node (lf 51133264076821) (lf 1062954525352886292) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599019) (lf 115455700910088) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054144109948558278664) (lf 119860458971226) (lf 8707746006181656166450) (lf 84628054144109948558278664)) (node (lf 94905178124557991190806554) (lf 9297996782744185028662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733389981) (lf 101161445752888) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490065) (lf 828739304229896204) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 1135019265948090384) (lf 1062957271447371844) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 927853686846767176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 1062968266563772504) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 7969795161945964691476) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 8707754996888236507156) (lf 1106053)) (node (lf 1368103) (lf 1134992876326060056) (lf 972886377069412422) (lf 1368103)) (node (lf 48933703852103) (lf 963883583645859918) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250155) (lf 76971182751752) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3416479) (lf 8707745998485074772004) (lf 13624500363)) (node (lf 1581231) (lf 9297969746852769595420) (lf 1581231) (lf 1581231)) (node (lf 131405532717255) (lf 738667311078342668) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 990889780730806280) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 1135006073083625524) (lf 9003001991155533185062) (lf 14161191059)) (node (lf 1098979476296319124) (lf 7084369478396991160372) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108004270018969750) (lf 972867685841567780) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1139548161054703836) (lf 7969660049559096819724) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 7305793459875714990136) (lf 1286173)) (node (lf 1423205656265441332) (lf 864793388674187322) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 942187) (lf 1098986074036666436) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 76972793921548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3211609) (lf 972858890352525332) (lf 872488965)) (node (lf 3825524745) (lf 1135007169977434136) (lf 972888577166475338) (lf 3825524745)) (node (lf 99135754527527676485877768) (lf 8043744299713359953998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091597) (lf 945837291111350280) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758505101) (lf 112161125957648) (lf 7969939285930133831716) (lf 13758505101)) (node (lf 92487031319406406334308386) (lf 8855301932278463594524) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618231379) (lf 990868890211549196) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461493) (lf 107757508788232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840616371454885892) (lf 107215269298240) (lf 882798992432857130) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 864790090139303988) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1062954526560845862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 6789149493632830849036) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 810727103401459728) (lf 1098979471933440056) (lf 990879889489084564)) (node (lf 12953526433) (lf 1135009369000935482) (lf 12953526433) (lf 12953526433)) (node (lf 1597603) (lf 990902975072010314) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 7231862348601457147924) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 8117315080136474017828) (lf 882795696851353733)) (node (lf 11745452171) (lf 963880277192015896) (lf 8117540285406610391122) (lf 11745452171)) (node (lf 99740291233317385788735498) (lf 105012755791880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 990882084149297160) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 783715955829489692) (lf 765703201487142950) (lf 13892722831)) (node (lf 3825639475) (lf 8043708243428550230044) (lf 3825639475) (lf 3825639475)) (node (lf 51133264076883) (lf 909832138022010900) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577667257) (lf 972888576092618760) (lf 16577667257) (lf 16577667257))) (node (node (lf 12282159239) (lf 981894680869027912) (lf 1098971775352242218) (lf 12282159239)) (node (lf 35737953542169) (lf 7896134304032744914996) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 891817741525762098) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 8043645186436697161744) (lf 8707755023276515573828) (lf 1269911)) (node (lf 11953940565910645915652) (lf 7896134310629814681664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 972892981051457618) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 9002758786880050085908) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 801730900605157412) (lf 40133852274697)) (node (lf 129753781928076) (lf 6641611578635998052380) (lf 1099008059235991656) (lf 129753781928076)) (node (lf 130305886871693) (lf 12818448392) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175186156) (lf 828755793682972680) (lf 16175186156) (lf 16175186156))) (node (node (lf 10035389081661512728584) (lf 1134996726765027356) (lf 8707691956389057855526) (lf 10035389081661512728584)) (node (lf 3557072917) (lf 7379562416274619760686) (lf 3557072917) (lf 3557072917)) (node (lf 64327672045637) (lf 860278799299035172) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 118754235842568) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 963883583041880142) (lf 9002902918560800620594) (lf 84628054252200188107194376)) (node (lf 855786745484361882) (lf 864791189650931766) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053652125) (lf 105015709335608) (lf 139103053652125) (lf 139103053652125)) (node (lf 3227925) (lf 7969876222341210996748) (lf 3227925) (lf 3227925))) (node (node (lf 1319057) (lf 9298086833846011674640) (lf 945863680867319876) (lf 1319057)) (node (lf 98531217821735768159698950) (lf 1080976074177642568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161865) (lf 1098999268176199772) (lf 7584161865) (lf 7584161865)) (node (lf 3293511) (lf 9002812830075578630164) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 8707773011286746021908) (lf 1597573)) (node (lf 56628540137479) (lf 837768490630152216) (lf 945864780378947654) (lf 56628540137479)) (node (lf 57729259986953) (lf 117661435084884) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 76972793364488) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 891802893152731172) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 819740899725983772) (lf 16174669969) (lf 16174669969)) (node (lf 113813011087502) (lf 860285394758287372) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936101522781798484) (lf 882806686598234120) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161240211) (lf 900827140072210486) (lf 7231925411090868355114) (lf 14161240211)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 90166933577764) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104597410012) (lf 6125057699778824273932) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 6241361941) (lf 7600761199080276983824) (lf 8117450199120411656248) (lf 6241361941)) (node (lf 532543) (lf 918844287629197370) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 945864779774967878) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 8117540246923703418892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8707854076080038838292) (lf 1409392645)) (node (lf 7046897701) (lf 102260219002904) (lf 9003074068540780544074) (lf 7046897701)) (node (lf 118760746303684) (lf 9298239990318203011150) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980484325) (lf 1062930883167813640) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758603405) (lf 107212852920344) (lf 9002956954059747770404) (lf 13758603405)) (node (lf 100617462112403) (lf 900805693018800156) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222141603906) (lf 1062926485121916940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 107759119400968) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 981891934036115520) (lf 8707773023381373927466) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 9298023803242437673012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 882810541734133802) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 8117315066942334484492) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 918834389205827600) (lf 8117540271112959230008) (lf 270359)) (node (lf 581699) (lf 900825484228100160) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1062960569982378058) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 7748371182666264117268) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 7231889378995314442276) (lf 4765048839)) (node (lf 102816082649227) (lf 113263388508184) (lf 1062964968028962898) (lf 102816082649227)) (node (lf 120410282221707) (lf 105014366601224) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 765703198936973320) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 8707628905994274553894) (lf 13892706439)) (node (lf 3557187621) (lf 1134992876326518812) (lf 3557187621) (lf 3557187621)) (node (lf 51132995625029) (lf 945837291984273428) (lf 51132995625029) (lf 51132995625029)) (node (lf 135256306548920) (lf 115454224498696) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 13745439023113) (lf 1135017068199903304) (lf 9002839868166017318962) (lf 13745439023113)) (node (lf 12416639157) (lf 1135006070466052148) (lf 12416639157) (lf 12416639157)) (node (lf 1567320846287716436) (lf 972882534818578482) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3178765) (lf 7969795157547918180364) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 900799095949033488) (lf 7969903274725300846660) (lf 1564823)) (node (lf 125907840311429) (lf 1080969471202066496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 115455701016658) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 765693307493105684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3539313) (lf 7969822192339821985828) (lf 1138699)) (node (lf 11142112669538808283150) (lf 783712102706954268) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629901) (lf 118760074313736) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 945849385739436040) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 864786796906020910) (lf 8707745999584586399782) (lf 87970662170764)) (node (lf 101716973740197) (lf 7600959373956556062766) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 882810541331480612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298289549712696230074) (lf 1062970465587003400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127819) (lf 1135024764781297750) (lf 990889780731052082) (lf 6107127819)) (node (lf 9224227823600260169882) (lf 900819986669961270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 909834889686761540) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 9002893890470824935436) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 8043744265628499492880) (lf 972885278631592004) (lf 352291)) (node (lf 127008023109831) (lf 9298086864632337252424) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 134153237332072) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 828743702276407316) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 7748515297854340235284) (lf 286725)) (node (lf 1466531) (lf 819740897712504856) (lf 9003002007648207601732) (lf 1466531)) (node (lf 8486466154191170060422) (lf 8043744296414825070664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 738667307118723080) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3309941) (lf 7305793448880598712356) (lf 10403029131)) (node (lf 16040452267) (lf 7379508363183486566428) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 129755190755336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846332147) (lf 828760191729549320) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 1135002774548742190) (lf 91266445082662) (lf 5570207763)) (node (lf 134702322573461) (lf 1080976072432812078) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 909817291058266148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566557) (lf 6051198665889813790732) (lf 8389566557) (lf 8389566557))) (node (node (lf 14698127515) (lf 864770297587499024) (lf 8707809056576439468082) (lf 14698127515)) (node (lf 8389091381) (lf 1080976072969682998) (lf 8389091381) (lf 8389091381)) (node (lf 1802400) (lf 972885278027612228) (lf 1802400) (lf 1802400)) (node (lf 3375389) (lf 909804095912099852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3342675) (lf 1062930883168305172) (lf 1204363)) (node (lf 1035927981531652258) (lf 1080962874132037656) (lf 1098987168515031110) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 1135024767532761174) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639378441600868452) (lf 765693303332175880) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206980094371930116) (lf 783715955024183312) (lf 9002920925262728740900) (lf 1206980094371930116)) (node (lf 1466419) (lf 837755298235498524) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 909832137485139980) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101521842143284) (lf 972878680487821320) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46731190542357) (lf 112162669617210) (lf 828755796904312874) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 918836590645035060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 860280998456541222) (lf 14564384969) (lf 14564384969)) (node (lf 1007735) (lf 7748371178268217606156) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 7084333429808762830864) (lf 891813888269008952) (lf 121506572230797)) (node (lf 1564859) (lf 112162668970042) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1062958370959122502) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 9003001976861882023948) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 6272640672762163413028) (lf 4630814725)) (node (lf 1333122668064702472) (lf 105558753935384) (lf 1062968266563715152) (lf 1333122668064702472)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 828752495148040200) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 109964249595928) (lf 1062939679261524004) (lf 3154255887)) (node (lf 133603213631667) (lf 927853683893977116) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 860278798225293332) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 972886377069330440) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703364) (lf 112163608395811) (lf 1062942977796210730) (lf 98966516703364)) (node (lf 35737953558581) (lf 8855337974269622157364) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855771) (lf 93465468461098) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 778263) (lf 918836588229115920) (lf 1062950674377801784) (lf 778263)) (node (lf 1663171) (lf 927853686309896256) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 118753631862864) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 9002749779680795328532) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 9002776810074652622884) (lf 13356032135)) (node (lf 11476967565) (lf 138552156323864) (lf 9003002018643323879512) (lf 11476967565)) (node (lf 8634058123378647646346) (lf 105015708942344) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722695761) (lf 945847186716147720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898509) (lf 900827138327379996) (lf 8707664934791293583398) (lf 44531361898509)) (node (lf 64324987412501) (lf 810743596075876398) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 990873288258060308) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332443) (lf 134148203872264) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092846101) (lf 13690896451) (lf 7969876243231931924530) (lf 48932092846101)) (node (lf 3959840811) (lf 7084387493895012302902) (lf 3959840811) (lf 3959840811)) (node (lf 14832853197) (lf 882810542673657912) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 828739302619283468) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 112159850397712) (lf 972885277557784644) (lf 4362346525)) (node (lf 1026932878448541828) (lf 8855419045659984740416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 118760074444888) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 7453286327881157722132) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 8707745989688981749780) (lf 155659)) (node (lf 12148056197) (lf 112160655245336) (lf 7748542346939895201862) (lf 12148056197)) (node (lf 48933166964805) (lf 9298140907827865796680) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 882782497342062600) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3187075) (lf 7969876235535350530084) (lf 13624270987)) (node (lf 96218744414351) (lf 7896017197248293535772) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 860268902083624972) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 97861903990792) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 900818892459933748) (lf 972868785957175334) (lf 10134659219)) (node (lf 134702322458773) (lf 1080959575597416494) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 945860936114782244) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 1080943082922508304) (lf 1062947375842918450) (lf 14698111115)) (node (lf 8389140509) (lf 9298239977124063477814) (lf 8389140509) (lf 8389140509)) (node (lf 942181) (lf 1062957271447273535) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 945832893065330700) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3424599) (lf 945837292588253204) (lf 1597587)) (node (lf 3825524773) (lf 900819985864507416) (lf 111057654382666) (lf 3825524773)) (node (lf 57729796874249) (lf 963883575726997582) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 891794094777597960) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940485) (lf 878307490117713936) (lf 90166933454884) (lf 9731940485)) (node (lf 63225610002451) (lf 918839887569354780) (lf 63225610002451) (lf 63225610002451)) (node (lf 1513254010252492816) (lf 945832893937762316) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16980549861) (lf 1098979471933243400) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980732527781374738436) (lf 112163072270400) (lf 7748515309948968140842) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 7379562419573154644020) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 945860936248999974) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 9002749775282748817420) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 7379508356586416799760) (lf 990893079265935416) (lf 121506572181645)) (node (lf 4362543137) (lf 1135019268766662714) (lf 4362543137) (lf 4362543137)) (node (lf 1925283) (lf 945866978798223434) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 6125057704176870785044) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3293533) (lf 7453232293481722200100) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 112163608395800) (lf 129749620686928) (lf 10994736874783047434250)) (node (lf 12175256455500754599946) (lf 115461539487826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 90165322481672) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 117658683621400) (lf 6789167522324991524902) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 1080976071224852508) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 882810540257738772) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 1098987168514752520) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 927851487487967304) (lf 990885383489945642) (lf 5838921751)) (node (lf 35737953558553) (lf 963882482523619380) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820175514) (lf 1098971775352168490) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227907) (lf 765688909446594572) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 7600923328666862616592) (lf 7969885260326791331908) (lf 1319063)) (node (lf 11953868501719538221060) (lf 1080976073640771648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443613413) (lf 129755190755408) (lf 16443613413) (lf 16443613413)) (node (lf 3309885) (lf 8117315071340380995604) (lf 3309885) (lf 3309885)))) (node (node (node (lf 40133315338247) (lf 3309933) (lf 801730898994544676) (lf 40133315338247)) (node (lf 1941669) (lf 981902372551442456) (lf 1062970465587101788) (lf 1941669)) (node (lf 112713566560397) (lf 108858027065352) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323209296) (lf 1062940778772611080) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035172900632860393480) (lf 107212853379100) (lf 7969822193439333613606) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 7084387489496965791790) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1062930883168428052) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599003) (lf 1062964968028782600) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 131955086876784) (lf 9002893911361545863218) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 7379562420672666271798) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353229) (lf 945860937456959544) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 7305793435686459179020) (lf 3522833) (lf 3522833))) (node (node (lf 10805813393) (lf 927820693713305616) (lf 1098986069003206724) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 112163608494152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1098997069152944216) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 8117369114535909539860) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 9002902902068126203924) (lf 1138821)) (node (lf 3691372583) (lf 112161863352344) (lf 108858631127110) (lf 3691372583)) (node (lf 57729796874311) (lf 981897982155374670) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 945832893064773640) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9002893903664964468772) (lf 7453250302387237781643)) (node (lf 1433745) (lf 6863008536317934354460) (lf 1433745) (lf 1433745)) (node (lf 113813078204559) (lf 860278797688422412) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 97863514603528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 1062940778773151782) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7379517383576880857140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 990896932388569124) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105000128748) (lf 666609717644263436) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15944730714125) (lf 7084252365015470014480) (lf 882806687403638840) (lf 15944730714125)) (node (lf 1423205655862738972) (lf 7896071256936496496698) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 106994141370981130044981282) (lf 1098986069003329604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 1062926485121794060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 8707836061681529323540) (lf 1409359877)) (node (lf 7046897703) (lf 864793387331960856) (lf 8707836091368343273546) (lf 7046897703)) (node (lf 99135754527527676485861384) (lf 8855401038958056620110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980517101) (lf 972858889278226440) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246853) (lf 1080971122617221136) (lf 8117513238520078680100) (lf 10537246853)) (node (lf 92487031301390908245950482) (lf 9298023790048298139676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033483997203) (lf 105012756545548) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135041812513980596) (lf 945863679390810120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 83418980840616371656237060) (lf 963875884313002048) (lf 8707746001783609655338) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 7896071253637961613364) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1098983323579875366) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056383) (lf 7231871351402665394188) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 8855247882485865283600) (lf 7969939296925250109496) (lf 990879889489084556)) (node (lf 106115624272032) (lf 9298239979323086733370) (lf 106115624272032) (lf 106115624272032)) (node (lf 8929278100447367282850) (lf 111063493050442) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 7305649324896429572116) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3162467) (lf 747687705076613156) (lf 1105927)) (node (lf 15772016811) (lf 981894675969933336) (lf 9002984000946279481426) (lf 15772016811)) (node (lf 120410416455883) (lf 76972189384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 90166933094408) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 810733698323603484) (lf 7748398214159633039398) (lf 11745222795)) (node (lf 31339638579237) (lf 8855364982673246896156) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 909808494965243924) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443449529) (lf 111057654333448) (lf 16443449529) (lf 16443449529))) (node (node (lf 14429642887) (lf 981894683016511560) (lf 9003074050948594499626) (lf 14429642887)) (node (lf 3825639449) (lf 8855364995867386429492) (lf 3825639449) (lf 3825639449)) (node (lf 51133398294557) (lf 909832140035276850) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 7305712370893166362636) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 8855301925681393827856) (lf 9002902928456405270596) (lf 1269903)) (node (lf 125907840344261) (lf 8043708263219759530048) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 972892974609006674) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 6789167512429386874900) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899086345) (lf 3408241) (lf 9002812838871671652388) (lf 4899086345)) (node (lf 1433647) (lf 6862972507520915324956) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 6375997448) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 882798990016725000) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512712200) (lf 810743601377476654) (lf 7748515307749944885286) (lf 10035389081661512712200)) (node (lf 7852171301) (lf 918839888777314350) (lf 7852171301) (lf 7852171301)) (node (lf 51132995510293) (lf 860280998322323492) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 1062968266563715080) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 1080977173353726030) (lf 909824986633027634) (lf 1269787)) (node (lf 1126004372998078634) (lf 8855301946572114755638) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135028616763637916) (lf 1098983324787834936) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3277077) (lf 8117450174931155845132) (lf 3277077) (lf 3277077))) (node (node (lf 1581217) (lf 981863889644453904) (lf 8707809066472044118084) (lf 1581217)) (node (lf 118211393167559) (lf 1135019269706186824) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 1098999263142862940) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 828743700665794580) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 945837291111841812) (lf 1138823)) (node (lf 100617059360903) (lf 864790088797028376) (lf 972886378143219782) (lf 100617059360903)) (node (lf 48933703852101) (lf 119860458373204) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429788193594314408036) (lf 1062926485121237000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 109964249595939) (lf 9002902910864219226148) (lf 9887580933094851559428)) (node (lf 1581201) (lf 9297978754052024352796) (lf 1581201) (lf 1581201)) (node (lf 130855776895118) (lf 860288693293219852) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724936101522781798452) (lf 891813885987192840) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 9002812842170206535722) (lf 14161436819)) (node (lf 31339772796967) (lf 8043600170231632674868) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 1062954526426628132) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056891) (lf 6567779557548658819084) (lf 1056891) (lf 1056891))) (node (node (lf 6241361933) (lf 702640712344371216) (lf 882806689014251576) (lf 6241361933)) (node (lf 516155) (lf 900822185693216826) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 990900776048754758) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 972854492306014220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 9003001981259928535060) (lf 2483134469)) (node (lf 7046733833) (lf 1135009369000722456) (lf 990907372917112912) (lf 7046733833)) (node (lf 13490503876) (lf 981902372551442516) (lf 13490503876) (lf 13490503876)) (node (lf 15906676941) (lf 1098959680723648520) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 95668450738200) (lf 972867686445547556) (lf 7526974222789667537028)) (node (lf 133602945179827) (lf 7896107269240841109532) (lf 133602945179827) (lf 133602945179827)) (node (lf 102157552558725185994768402) (lf 1098983321835044876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023667) (lf 1062957271447273480) (lf 2023667) (lf 2023667))) (node (node (lf 85771907383428) (lf 1080969474624847936) (lf 9002920928561263624234) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 918844287226544180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 891817740988891178) (lf 138003542139083) (lf 138003542139083)) (node (lf 137455464202430) (lf 747674510937079820) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 270351) (lf 7600878292670588829712) (lf 972878681561825336) (lf 270351)) (node (lf 614467) (lf 7896107289032050409536) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1098989372571549770) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 7969732111551181389844) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 7453250307880231714852) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 13690896408) (lf 1098993765584797778) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 90166329114632) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 801731996492808200) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 9002776811174164250662) (lf 13892968591)) (node (lf 3557187605) (lf 8043744272225569259548) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045651) (lf 972858889278578708) (lf 64327672045651) (lf 64327672045651)) (node (lf 16510550200) (lf 118753162035208) (lf 16510550200) (lf 16510550200))) (node (node (lf 48929945346057) (lf 1135017070347386952) (lf 7305793456577180106802) (lf 48929945346057)) (node (lf 12953526455) (lf 8043744285419708792884) (lf 12953526455) (lf 12953526455)) (node (lf 1567303803656110108) (lf 105015306682418) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3244301) (lf 8117369110137863028748) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 8043681215233716191248) (lf 909834883848290372) (lf 1564815)) (node (lf 1026932878649893058) (lf 1135012667535818816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 8707628896098669903892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 8117396144929766834212) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 9297942725255005323292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097464516) (lf 118753631862792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986896947) (lf 972870983906312200) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 878307492130979886) (lf 9002893904764476096550) (lf 1204243)) (node (lf 101716973740181) (lf 900815588623450158) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 882795693293994020) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1098999263142838280) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 97863514849330) (lf 6107389979)) (node (lf 4362559541) (lf 7896107283534492270646) (lf 4362559541) (lf 4362559541)) (node (lf 14832836769) (lf 909834883244310596) (lf 14832836769) (lf 14832836769)) (node (lf 3424537) (lf 8117459182130410602508) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 8855419019271705673744) (lf 8707836088069808390212) (lf 417827)) (node (lf 118211393151111) (lf 963880277192114248) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 134148204068959) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 8707691946493453205524) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p36216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f129edc25306e94f660c281b0a7af089411380150b32084a9eac6a307a643de3f488869fab43dc7ea47a38f621e8a9e9c779110d4f462f686da90c7174443153cf8c5218c42db53cd80ce11029e5c0670bde102206bc0db01ae00c21e9c3bb07a54f262d3802526654f1e31b93c3a77219d2815d02b09b213cc2779006a05740ac27384e3201140ae81584fb23e14e569e1835927294f161ac834d140d4f0e520835116dd13461e484d0a1ef4f0c7e684fb21ed4f0e27384e31f954f0627391f2a77f13ec27391f48f171f7c3c553bd82fe1ba425a8532a7771bc41bb53b98ca2193c2db53b5a76a2f729dbce1d033238ea9dacbe3096a2f9a9d9d3b3033a067c70253b39c72066470d53b1a022480426d91f8a75f40fc90384e524b54eb61dd804502664dbc1e944d18d2a1342886c183015606c287fc6370e2d3f567ea910d09ca43fa268c11f09a14eae2d3802504554b8e02692e286f30e9c1bc53a98bfe02042cb824f10c21ebe3e987ae87cf11ac1f353a780a60f9a9d2c11509a54e8e2f685e90e7d4e861298376856f07fc15b539f89b6139475c539d87920454268539b8de20de29ccc5ff03fa4c129cbc3c909a14e56517834d14814e4e063828086f70e9c1bd5391874e1bc41bd538f830a06da9c6d381270d4e2e0fe808104954e2632e86590b6d0f3e1dd83cea70f07f40408250a39f4e1c8fe841d239d4e1e2148413243d4e1621485bf07a54e0e2ff81fd01024d6c1289381a5861d7209ec04f02794dfe39986dea5570efc30292ab26f14df60209376a6f70e9c343868b06ed4de60fe808504a14dde2e283d4a6eb17142ff83bb03fa020402082510f4e0f523f4c8530fd14dce2ec805304254dc6083804305f6139c96e92d7a5ae04ca3bcc8530ef14dbe3f5877b8fa61dea9b6ceeb1dfe138c75d536ba6d613e42708ef0a6d73bac2738efea6d3168c2d286fca52717bc94953678e6e1cd439982210686076c14953658e6e1cd41118292a6c7035424f43b7874a07dc1db48938c920e8c063827e90ef224c44a8876834702f405880ab0346017c018534784020c3c9a35361877617141e8535f85063a129aec5c300724bf29adc08126154d662e187050c494d5e2e385ff03fa0204106824f26ab4b0c3cc53538cfa13cc0828133056e4d463dc8770a69f4cd439f534d82ca13cc099534b810a093a3dcc88f0f714d261008309268f013c109534583ee16229a1c0d501f94d069a091ed0b92494a9a0c5c30b8a47ba99fc5b70d52190a194c3a106514cf601d83d08453080c033828b04514cee1969292a673022c23144c9899230c23d8c8970f614cde0e981df01f94cd637686eb0b6d4cce1018228a663022c232529384064a4a997c3a5076d4cb60bc8534a657192433753298c92085c14052b381be4aca993c08b08cd4c961d386f92647193c39f5321874e1bec39f531f80a20f8a0ddc695023e0b320dcc1b9039a06ea982c597260a189298ec2e709f6041409a531b86b20d445b8475b91221d6a98cc1950a5e1bfc2bb5317891a46b298ac6f10e7d4c4e435879aa62320ac44b877ca61f08fc83e530d8e061892985c03501da0282984c7490fc14c1e2cb930590ce223c42b53038e0613e4352420d83f200fc10653018cce4bfe2fe8620a5fb07e497dc2f704194be62ff8620a5ef1c1431152f587a21894979c7e510d7222c43552f185ee4ba638286a48f4f4ba43d347538ea6221435252ef8d9e056419f52ed8bea1882975c1f904191ff63fe92e9911e1f821f2c02b002e0f92973c1af027d4b962e4804509f60f52971c47907cd4b8634986fb059d4b7e273810702694b762e582fb04194b6e36781590a254b6609a92d78f3a1dde4398776a5ab1ff4447875ca5a701341f152cd8336029a0a3c6ef0a9905060a380190281189e1e392cc8c47189c2c68622a5a3043c09e52cf8bfa1892966c617012a1192951c26d25454b2e37c8376821f044408781e0a5931ee4447887ea567197c24f527f8cbe128a1f0c3c307c1068e0d181a9015607840878203017e00c40d181a924fd4a36103830725190026004800325651fd642987f4a54b4a943d352c7911e1ff23f6c3c307cd1d263a487eca56f044c0a14007800e001417092b6a58b0f0c2ec83e6a5430f0c950505f8bfe17f482f52c3911e1e9a960c2d302894afe3f787fea55b17fc95652bd800e000c2ff824e90471d4c41152bb8012000495cc5e107e1218e23b83e68e9b1d3443152b786ce19f415c47bd8ea61ef295ac03500763dc23f7c74d0fdd4ace2fe8450a56309847a452af87860f92956c8670c494aae22887578eae1eb2954c625254f1ff4952c88f10cd4a8e1378f7aa54317541f34805822605123abc75710094a6e94d8f2aa53f1eec3d4c88b0f514a7608a8144a53717647bc476b90f61daa94cc15302ae00c294bc15502a200c294ac0c701e94a4e033822aa5230234142825ea51f0bfc08982cca51b044c34582cca517073c0ea81b6a513060c0c38466a50f07440eb81b6a37713d426e91baa50b104421484251d8d4a0e10185a5058e08b2940d28105da0b541749076a5034a0417082f720d14a0684282dd22b949fe03181e0a4ef013493b527d8092051293dc4d709d240b293cd27924f600d401c8f06a4f749e4711803f1c0949e601b803d0086381a93bc46f07cd) (ReplayFast.packedGroup 6 0x52161d3818503c1520e0c2837aa90301d4a25547f8cbe037c250547d8b920f4487b869ca8db053ca3646e980a2050a0bfc6e902fd51ee0c2939aa8f3094c1bd54778f1a1dfc0b5547580ea05ca970c2cf25c21a542a6547382260b22a38c1590a2951be1e483c70a9551b635e8328a8d71e4440753b1a76203d2a34c0a128cf1d943f55465817a4e3aa31c77f0fae0ecaa30c6370ce9517e9498442a8bb043c0a1545b830e15ac0db545983220de2162c2590589515e7718e4f04663992a2ac56f0b0d514e09381a0a8a307a403980f4a89f198c152544da8520f4a162c2c50061060e0c081830061512e0a58172a8931a249ce53858bea01dc9c254478c4a51163b28870a88702f432081b9271e06dc38d871d03061bb49a3825f04e95106378871a8d1f1a3c39f543f8c9a09faa1ec1f1271d50ee3d88892a873185412f54378df20deaa1ac6ef0ad21c6aa19c79925d550c62ea92aea85f01d407a542d809a0f82a15c56f27dd50a63d087eaa84f1ec43b354258f0605caa11d2970681508637d8550a83f18cc2db541d815e02a4018541b8d7a053c28353f58c8e4fd2a0cc0c9092610743375417809202fa0bfc17f0a69505632a8674a82717441ef5411829a05caa07c5ef080d50360eb80fca81705e42ac94098dca14d2a03c23f1dc950162e39403a79650069898624a7ff07cc2b88586a7fb0fdc25087390a2919c60b68785108d19ae33887230cd54fee2b58586a7f31db43ed53f78ae64fb29fac0c909214fce439866ea7e3191c1f5849290fb1f7443e53ef83ea161a9f6c1f30b0d1e0e3c187daa7b705e437293bd896a14ca9d8c8090ecd4ea63268280a70b03d49c2866ea743208c3f3539383e6162242ec7af0f2d072e0e5885ca70b1dbc43e53778ca612829b8c5c927a9165e4308596a6a7194c33a534d87ee145243dc6e510f54d2e06480f4a67f388c2738e5aa67b047c34a82cea65b00540108144a6471dfc0b941a38092068a98ec1fd27514c362e7933ea5eb0eec97a530383fe4d4a97ed02b27614bc601b934ca59b00f496652dd8b864c0a95cc5cb25e14aae2e1930ca52b0e9c9ed489d8af24ef244dc03b270922663769322912f021495543e7878e0f9a44ac3a3272522461d593a0911f07e49b8488d87764dda445c3bb26792216302934a90f715e49964879877a4ae242ac04325b9214e2e592fc908b011498e42b383fe0aca1d9c39d076509fe1d1827e849b07f4126425183fa0942127c1fd049d11561df84548fbf07b494a43ed877a0fb21f9c3bd07e50cae1d0832a85030e8c140427d874609f2228c3bf08a10c9e1d08326849707f412542b983fe0ae215ac1ff05690f461dd83d0879b0eec1e643d587760f52260c3c109810fbe1de83ee87e30ef41f843f5877a0fd225ec3c1097913161e084c4897f0f0425f45358af214d2248c57d09211e463ef87908fbb1f7c3ee47b78fbe1eda3c2c7df0f091dbe3ef876e839721540e5478990aa1e22406c85510191f4e42a88448edb21543b6478390aa1e0a009c7d300251f463e987d08f431f4c3d047658fa61d923e0c7d30f811d564298754909f214c427483b90a620ea40cc85310311d8e4298762904b214c412487390f621e2405c87b10151fee43d87fa8f6b21ec3da482f911a20ba41fc895107d20a644a88288eb3225c3ac483d912e20f2415c8971055202644b88088f8f225c3e347c3912e1f0a430c87311092136439884c907321cc41c47cd90e61f32425c88b1095205644588149003222c40047cb91161f2a3afc88b0ebd20d64488834902722444094857911e215a3a3c88f0e8d2076447881c8e632274398485f91321cc242ec89b0e61165e42e859690b7216c2cb485990b2165a42bc8570b2d1e5e43085968f2b217c2cb41cb8f2a072a3c9c79303951e463cb81ca8f1b1e440e547598f1a072a009c75900251d563aa80128ea31d44009474f8e9e004a3a5c74b00251d1e3a38012a5f707e42e192faa7d701443f6436d873e0db229bc5790a6d14ce2bc85328a0b15ec28245078af6141a249c57d0925113e1df844e88a70efc229444d877e1132261c3c1098549ee278927a90c70f0c43153bb874e4eea971c3c325c54e9e1e193a6a7370e9c9cd53a587924e9299dc5ef26754de63029378a6cb036c9b25339878e4ce2993c3c7264d4b961dd92e4a797171c10652e1840e4b82998c3c726614c7e1e1931ea5a70f0c96952cb874e4b2a149c3ab0525084e1008212a4ef0f1c93b43e387860f8a1efc3c307bd11a61e3846888c70f1c2314461878e1182947c207251d0cf61d4833c86830ea41a0434387520d0a266c3c909990df61d3837c86ef0e9c1bb4375874e0dd2115c2030455089e1018226845b080c1165291840a4a42164c20705910b3610382cc899f0f24267422584060892203c3c5080d0cee1d4833a867f0ea419f42d1840e0b42165c20705950b3e10382ce84bf081412f4409878a1022202c3c5080910061e2840088070f142014465878e1192233c3c708cd134e1e484d2a5130f1c94453ab878a4f2a2dac5b527554d1e2eb9346a6e708049b941bb840e06ea977c3a925dd4fa602892a0a7cf041415b935102691dfe446877ea7cb4a4c22042298bde08a29f1c5ef26651e3e3c781caa7c301141e953df826a4f769b783d28f4b22343d247c5911a)) (q (ReplayFast.packedGroup 6 0x28761d383a9074a0d9c5918b13069e2872aa0d50b190631b4a9f82ad2a160e9c1d483ab082208f4112822718ce007c2d186d704be11046318367164954fe69f8d8aaa4f0b4ca9c952719fa0b746a9552785a652dca9382d32a7233e416a8cfb26620b7c661553d8eba0272998c5cf2a16340462e805b0076346c20885e103ba1cec36b85151a264cc43898d1709d20f4c3f0874907e61404a248d0eaa7701041e8946729bd549e16982dd05594cc61d483ab2a821ada976c0150042050a156d5392a76357a155c2ab055a0b4c34c94b6855b0ab46c58cfd1a7f08fc63442ad8556542ca9e867d2662549c680823f2a16369415692ed18e217fca928d3eaa4f4cc4a938d1f047e321aa93d3310822178433e81ff07760e9c1d483ab2a4e317402d803b044a089c00f85a304be33dc2ff82af0f2a3414a97c7f52a5e1192a93c67d074e0ea41d5823f044a089c976801f0b4617fc12f8c62a663542c6d08d1b1bf2320c2099331196e549c9e5553daa7a54c46af553daa7a54c61d383a90756550c11242abaa160e9c1d483ab055654c4a9e953f2a87008416895418b4a089aa9fc3a907560892a9eccf92a7708fc6325539874e0ea41d5953785960b242d29535804208b2a72c3a707523654a728d52aa6710442148c6caa630e9c1d48d8b1b42346c6fe8d5f008e53b434582cb060e376c1698ce909ca4bac3cf87e907a60ac62068dca8557542c1d383a9075607fc1588d8b1b42346c6fc83bb1906104c9988cb711161f843f587a127960aac1128227003e168c2ee825f10ae17fc6a25331aa163684209805b008e0ea41d593311b6e089c1d383ab0b4617741578d450113022412f5331aa161cf40ef83a90756089c2d184a1266154be24583f0aa53020405042b1856254a46348c87055a011ca85885b18da1d24208952d8fc20f42976c2ad077654ac0ff88590fde216ea8583a9075608941138057003e168c6368c7108ca10442458878855b011c1dd952b03fe17f415682ab0f2a216c3f4886b25da0f42a95d50b0bc231b2156c0472a164bac3cf87e907a2104463642ab874e0ea415682ab16d554a662e82b1aa160e9c1d483ab047e08941138cfd1a02347c02b801f0b46177401d842904be33dc1578d0508ca122c43c87490fc2222a157c5ff077607fc1d383a9010a0f443f088570e8e0ac41578b6aaa4f1e7c3f4888aaa4b0e9c1d595238c2e025412f550d83760ea41d5950d0b32089aa90c5ff10ad547e00a83e2aa3b1de409a551b8c0a1142a8cc0190fd95436a8681baaa2f53cc978d3d325e153ce2de82e729e5545641187f2aa271fbc3a554f38cfa53caa88c8250f3d543e34188569ab74e5c6ad550d87520eac3f680150449542e1d483ab2a1317bc033822caa0f182c99355058b8e4bac98992ceaa07007c05f54bd87aa52f43f555018f321e7c3cd92c70ec621ac22880a109521882a7fc383147153f63cf8763014934c62f083ec99eb199c3104c618a724c9a0ddcd31037633d411f8c60a9f702143028452a9f3020c98554f781060292a7ac381071e2ed2a79c4f30d4553c62ea92e2a9df11ec3f654ed874e0ea4a75c11f0d2a0b42a74c60b0c85539e02687ec9a6f1e7469ac8610d3d34ae435861e9a5311ec1f14d2780060014128929f0571331e3cf87630141325e9e5879b10d6171c31047938f6a1e4a0ddc26d29ce331c64b81bb0e6e0e9c0e981d904de098469a81b11a4e0664a7594e91a560c2c17e8d370e2e34a43828367155553ae69a81bb0e6e0e9c1d28aa106ce34a41828d370e2e1c1455b54e9869a06ec39b83a707522a5c1b383831a522a7c1828716a9cf06ec39b83a707520e941878309060634dc6958d2904de098469a87171a4e1c141b38b6d069a2e6aa72c68b0595538e1c08b2ca9c3511405254df81020292a6ec6ff0d6d536e1b394d98bfe4e1aa6bc367057153563af879aa9a706bc93e54d1950a2a0c1c18a94a96b174423b83dea96710742f094b180b60fcaa57c509273934be08a8142962f0ea41d282d9962e28841a78b2e83770e9c1d483a529660b6467a94b51a520b2c0dd9473295e1a2c6978cc7162a34dc44783592961533e35188610f3952d616c8cf507520e94a5a94b307520e9458a83a716261cdc1b383830702349c5908a8104ca1c6c2ba8b1885b352cc1d383a9299234a4a5b82d9162609841b38d26a99b0adc3dc94cb90fe1a8aa64c3a707520b2c164859d298f006410954b387520e941b194b2a98b19f435154c38d46530644494bd8f424baaa59d4b3074a52f469554bf8d124e92a5ec34d06a2287aa5dc3a929730e941b154b787521cec1d283630db552cea578d2907520e94a598cf5296b0b5ca5854b3a95e34a41d483a505b234dc16d94b085b352bc69483a9074a4d1c66382d929630d8c69554af874e0ea416582c928e616743458019198e084c69b82fb19e952b6a568b2f07062c92a56c387071a2e42a55c7c30fa952a65438b4907122c92a53c4cb0a2d1a3e349868ea94b175496954a38c9212ac33754a183aa1542a4fc1910df61532a4ec0cf01a200c2a4dd3f90765525e2b79496a93307dc2c354978c821c6aa4ac1f30b09524e0fa8588a9231af40a7832aa91f1e843cb548da52e00c415e833ea9170b041bc4f15833a067c78a548982b2145aa43c1810361046608e811903c1) (q (ReplayFast.packedGroup 6 0x9ce9eb803b04e6321a9ebc2731b214f5667e847b1a3d329e64c9525194d21e643c886e9beb511496748798ec654a242dc85b055606eca8583a707520eac112822700ae007c2d1825f1ad6346c6808c5d19ee33f420e8df5192602049ea846d1a163414246860510f14f561d383ab03760ea411385a3044a007c12f885b1ad633dc15580571a36542c6808cfd18ba10746d48df588de11ec6858d051a3e17f4246808510f321e46f0d2bf08a136fe1378da98e7a35a26bccc69083a35e26bbd4db1ae71eb43b194de9ad71cf4136826f1ad319d469cc3ab074a35aa42dc1bb2a160f2c69c8da11a36320c209885b11160984a98826f04da1f846a28d5f1bf232dc96194da9a7334e46b483ab04da0e943318d6ba66e0a926b4c3ab03760ea411385dd2a1654cc6adc5bf07a21f8c3a685f69aaf0664a6f4d39874e0eac0dd83a9044e168c112801f04be17742df82ab2a1654cc1e887e30e9a1fac3b28cf71a72198c2fb4d3987560e9415280e3016a54a46494ce58376542c21484131b41336e344939699ab1c24a824ccd875235dc9468d50993f0d9c69e4b17808e00ec62e4a1d8d1216da3d7c107074e0ea4a7682d10d163782157c081010634f4a928d7c855754340dd82ab143a0abc42d950b04060ea41d58225044e4f5ca988057003e00842cc85a30b4a17743d78c6918ce3194a999349162e3164645804519a91ebe1d383ab0752089c2d18225003e097c10193d705a617742cc80572a622874157885b2a161ebc6bc8d671aa634f41de841d26922c5c0ff8ccf1b2a041433e83671aaa0ae46be952f0f7d1ebe1d383ab0752089c2d18225003e097c2ee85a50042015c10193d7143a0abc42d950b2a6600ec69c8d5b19aa336c2ca86831ae635a469d8ccd1ade0d9c67287f70e921ebc3f0938726f20f4c64f8d6b09ee355c9934d73874e0eac1d482270b46089400f825f0bba169401080572a162c5c6788da91a9a37841b38ce50fee1d243d787e1270e4de41e98cbf1b7e13dc99385391be933961f984ff272d336e0ff83bb074e0eac1d482270b46089400f825f04064f5c16985dd00ae542c66d83d30fc21d243dc885719ca2c5c6788d4d020a535a672c3a70756097c6b48d3b07e2181424584651ad5336e0ff83bb074e0eac1d482270b46089400f825f0bba169401080572a16336c6b48d3b199a13dc2728d731ade4e5c269853909fe35ac1f986050f2b1fd43ca4cdb83fe0eec1d383ab0752089c2d18225003e097c2ee85a500422c5c6788d4d09ee13941b38df51bc2355426985391b7d33566ad81ff07760e9c1d5825f05a619f49ea84fb09ea138c6728cdb09a614e466a8cc906ce35526adc1ff07760e9c1d5825f05a60c249a38d691a7635dc33e83671aaa35ac2328467091621e43fb87490f821f8415c83d3021a13d46b78d578a7235ca6aac60510ba4de269cc03b2a160abca9983bb074e0eac1d482270b46089400f825f0bba16942cc802100ae54c450e885b1aaa354469c9349162e07f46658d6509f60f4c3f0874907e20fcc24584ff08ca355c302808510ae1d1c25d8d5a943b0abc42d950b07520eac50e8225044e54c400f85a32a5a0904632552d874e0eac12f95330482318c1368c55008209bc64394db1a7f1e9c1e84a1d855e090463442af855e09bc6fc42af90b6362c1308d452a163684641841300b600ec1d483ab044a089ca98801f0b4617746af82af1b6e119424583f10e9254b242dca1d1b1617242e28dfd1bf22c5c42d82691a892c5e10183a907560c2c9eb485b943a362c2e48dfd1aea2c5ca9c885b1abd2c5e6ba8c83074e0ea41d28305061e357c674836702c628ae51b834d1455287610183a703a607641d483ab0b7616fc2de8d911b2a31a4112822727ae4d1ca988273003e168c1858ccf1aa632840d8825f1ace058c0cc8d3d06ce282242dc2d514390aaea8682ab055b0ab42e085bf19f90ab66c585cd1a350aaea8681bb0556549c58b82ad2a1636846c58c830826016c02383a9075608941139531003e168c2ee8d5f074e0eac12f8d4525d61e641b392c30e924de41f88db709161192156c1bb2a1a2c5c15682ab2a4e216c69f552b8b46190a69fc23d047e319a42dc1bb2a1a216ca8583a707520eac11282272a62007c2d1825f1a7e08fc6458c6d18ca318c36b830d082231f42208c5909e20d9c5cf4d3faa1a34fa42dc85b1a7d543e214888aa8931774113485b808e0eec0fc83a707520eac11f8225044e54c4a95801f0b46319412f867d18c64bac3cc874910ae181442d5331874e0ea408982d0962f2c5c67e4b458e0e1a9258bd50b1a02346c1d483ab18ba08941139531003e00842d185a519f20e9c1d5825f19ee07fc02d84110bc20eec44587e10e920fc41f9848b09fe11949cb8d051a1e1814a8742b18a721332156c2ab055a549c67e94b72a16340468d841105624cc436b8c5d1986344c220816514410ac615582ad2a4e542c6808cfd1a36104467d843f162d0ab6a5b953f168a0aaca93950b055a368411f950b18d90ab6156841105610ab61569449190608f4a5d8c66a893041411f823b1aea55049d684f1289155060b294498dae379a5a2c2ab2a4e542ca9f82ad2a82550c209823f19d22d1436b8d75143a09946a24b4583ba1cec28a84411bce2d1428094491bb5550ea85823f1b41) (ReplayFast.packedGroup 6 0xbd45948b3507022a3405e8b4c95c72b8c66584fb09e235946ae8d8b0dae3542589c5ff0c492b8e00483a905ba2b8c04484fb09e22c4c18f8c8f017a2c62589c2631a9a34ec139c6d71a8502262e68047199209cc0448ced0bf2166c2d592eb0f3621ac9ac862529ba33c2571c2dd00120e9c1d483ab15c51eee5968cf919fa324c95d8cfb0f762dd46618b1309f613c49ea8d2296270b7c67e8009074e0ea41d58bb519ee2b8e1b38ae3042e2c4a5dac2df020a51225bacb2d19fa324c95d87bb19f633e41d483a51b760b8469186d71a26343c5da82a906fe2dd25daccfd05c2348c36b8d131a1e1cdc1d383a5172a0e2c1c68aa7176a06bc138871a9a1f012426b84e91a1e345c08a81af028936ee1d38b2d19f233f464992bb0f76098c67b836707522c4c00483ab042e2b8a590c00903f61cdc1d483ab0d321c1438b8ae9260a086459047bb99f633e41698dcf19860c3469185c90cfa4b9c3dd8cf704e6022468f85f91b75535e430886c8f7733ec1868d2325ce172402482d30e6e0e9c1b387bb01fe535c09f81af0e322ed2a6bc3a7074a1c1c68b81af154e0e3c5ca47bb86ce19f415c87bf0f761ee441287a910fe535a973c04909c613d46878d17022a4b9aa6bc6a50e0a1c1c68f8d1726f234142c5852f0a72130c6874dcf99f204846e7831898c311cc63054c985721f043cb53d78f721f223e7c7f50f9d373e67d8dcf09e24f5636b8d129b9f041416993d70b2a163c9ea8dcea7af0b4c082944919ee0d9c02282b90f824f5aa24c2730112347c2fc85c527a94f5e3f5888d1b9d4aee64992bb19f2002418f8345074e0ea49eb831104c633dc1b38b6d152e06bc68b82710e12347a95dccf9068a4aec9ebc2d500120c7c1d383a916260d9c1318cf6a5771ac41894a97874e0ea41d28b6716da0e3c54b4c8f874e0ea41d28b13162a0e045404b6b95362dc41c08b6a98cb1ddc3f383d498ab14242034b2da9da31546328c8f19fa324c6878b2d05a64aec691830719861ebc27282711986098c67b8d1f0bfe4f5602283a7074a0f543f587e50ef621ac09a8625071e4afe1c48b94a57731546478c931b9e3154a768c8f1a1e31946498b2d05a633f495f93312576330a974c7470ee14afe6e785ab011233dc2ff94ed1a1e138c33d82d31b771c14352888310d64d62596d4ed074e0ea41649473059603fc3458b2c9b5336a44378624965b348c6878cfd198636ec5968dcf84e2347a6ddc7371a9309c438b4cad90fe1a7a647cc8f29912cb627d8045074e0e9417c870518ea2cb459e888707025472647cdbb1b9e36fc63294ed1a9232b41368c8e995b0b4c65692bb98ea37866d48886995b09b46564dbb9b76376e1d383a90d160c141654dcf84de09b465d4dcb85fa53226dfc3a707520c0ca394c6598aa31942e48cfd1a9309b46504c6598aa31946a48d231b7709b465f4d498b7e0e9c1d4868b05960c1468d4c65854e33f4a7283051b29315610482ad18ca3154a76800903f633a46ed8d49001237f46938d75845e35d26d4c7e925c9369600c8027017d36861ea92f30c41362e11780088f5f03fc3d74d6f8cf61a8a6a4c2fb19cb339442a4d27874e0ea4685c68b06020b2a672c67b09ce533a666c2631a7931d6273867b25d1319600483a7075251cc17f8c6518db08bc6b34c6587520e9ca3982d3008e53046324089874e0eac0444c65801208bc1d483a728e60bfc16993310cee0a9c66686a307520e9ca3982ff29da0a9c66684e31add315611980088b1711d4a834273874e0eac306808883770eac1d282a4801300242c58273037608fca988c64962f4c4c31042ab80b63392004c2ab00122c5c23d873d0cea0eac1d28d48962f36a4155933707560e9431c82a480130024634858b047e09ca004c00904e6162c2e08b1705ba4baa58bc2730b1617040dd950b0f3e1fa4a9983d0801309cc023803f0072315463482ab08f609cc01c803f008e162c15581bb2a1631a462a8c6d190e2c5c2378c75001231c2680c443255d339624683f08b1706ec13982090556320c01c858b1a0233946fc847b1a4d3396641858b1a02342c6c58ce50fca21ac42d82ab07560e9431086631a9302d41524d0b90b6162c0dd950b1b42320c02d82ab08de372c6db8419091a35246a280851a1611426a4c2630b15342e0dd83a907561ffc3f7944907e13406139820905560ab42e3847b1bf1162e6418cb71a0237e4685858d0b15342e6808df904e6320c01c8209055606ec68582651a8a18146db846d1a4f549c6c592eb285233922c5c1bb2a16368402d827304120aac2c582ad08da372c6db8419091a020c6f083f09a1734046fc8cb704e6320c01c81bb1a164baca9882dd1abd342e0dd950b1b420aac3cc879f258e1fa46728d8b08da372c6db848d01061142672c273007233941e84d018c3636a242dc5ff0bfa3514a928db684e709cc42d8d4904e636fa5d8c3671a4d09ce1368272962f107420b8c748013123400492bf257509ce139861b10b60aac0dd950b074e1cf40ef83a51a36340458b8cfd08de128468586751a0a199c24680bd17622f641c08ad684e7216c15582731b4a2c5c9ea4da590b609cc6a4cc93006a3172139c27304de32ec01a8c8684e7000c15581bb2a1609cc237847b1b9e36ec6fc8da5082e123495d87f11002114430282671a91)))) (q (q (ReplayFast.packedGroup 6 0x355e2e582f729fa4baa1f9c0530066005c1f98d571e5e4f8c726808303324d7c3ba875f014951262968588a7c7139c33d81070c16119c29784c3104e1dec9afc2f903324b7a99fc70715b93cbe01981f905f63cbc99f804d00a24eca99fc1f9006621542e582fb09ce19ec083933e9aaf0fcc02980330032005472d8f0325761e7c3b18d5704ca3a1295dc5c125d60b8c17782331d363abc738832d25764c2e2d2822aa5b30bd40cc92d925d52096361850e87e7014c01983f3104a395c72c85bd291120962e582fb09ce19ec083882526163bf498e933f8f321e7c3ce881d0ef2218426192df26321a9298ec1f910a94c2e17d81f903363cbe96f87770f3a21524a3c61708cd20962e582fb09ce19eca6793ca87e70f6c1ef8053002e00542598f051e06396c1f98ef908723b3c2f0882526d608cc73889470b760f0411e822b26663abc196827726be3a6c341931c928f3b9c2dd8c8b0b460bd49e5879b10d64c0476d84670a7e4e8a412cf031e0a3b9c3338c21053208cc7388501a66617a433a43f39e063c1477386670a32136c2218c21053208cc9f18e7087b7013402980510066005c00a83cb0b3216e42cd85d50ba20f741ed850107e6139c41289471e0a4cfc71082f527961e6c4358f2f0b2a33d47734f2fa7961e6c4358799103a041c77393011db6119c232852f098a13fc203947f04664ccc7384947802a005c01983f309ce20944a384e71e5d251e00a801700660fcc27084e7104a512486590c51a46166c2dc85992616429c233853f048208e4842894720b54c2e985876510e24c04859530b81064c2c8595449802a005c01983f309ce08fc412526380d602727e2c0ed014d3ee6005809c9e0f122c96b48258b3249d48648fab1e060bd44124cc381060282412c01504624464999827705064d5c8aa43f38b320fcc82090431f8638ec78b82f704623f44999827705064d5c7ee43f38b320fcc71e8e231c7e381417b82331c4a4ccc13b828326ae389a1f9c5b90b3220941f98cc31b9f08fc7e34cc38b36166426f823f1f723f04233853f1986090411c8fb31f5e251e1159333096f0a2c19a873e87e70fcc11f8fc487e708fc1f992c710ce4c047dd43f38bfa020c1e092d708a6122c25a84b7080a3edc2f0841d00b60fcc4a39512904b08fc78345018a0220949318dcf047e3eea96bc0832995498e71e8e231c7e381433d82f727961e7443092b8a1070654a7b48258b7200cc00a9263104a4b5c72c94891c0d3c7e0ca8576904b16e42cc8f1f210608fc33d81070b7216646e794dd05ce52f441293d5289153766e7906ea99b178420e805b07e1532e2fe8450a97b221c6b742ab8bc2107415550838b3208fc1208239297a420c9739058a97b16e4a44c2f918ea0664443877925bd512626084ff080e42629eac41d17dd3c7e78f823f048208e47908f1d25cf0cb4115529b8de21c5a78fd29b05ce0bec78f529b8cf6041c11c823f1e3a3c7c115831d2999498e9318e211e5f08fc7975263a4c6432c11f8f04a4c700cc94d8e5b05ea041c9318e5aa5770b4c17782cd065a3aba94dcdcf047e42ca6e7c42f17dd223e19682cc8a0316742cc80330032005444785011b9e49d48648fab05ea041c0199263a7961e7c3bc81990269373e08385b9006619ec6e79269217e07e417d93d510aa130c3cf879d0a5e1de443092df0d4a4b740ca86ff0aee498a6e7c59b0b72166400a929b218e3c047d481f91b9e19ec0838033002e005426084c309fe14bc2038467244a48e402d808325cd4a6e33d81070b72166495d929b1c3a4f5426084ff080e3e045f784191f294f560fc8dcea5cf0bec0fc867b020e0f043a394caa5770be496b8e570cf6041c97384c1103a21fc96e90c30afe42bc07692bb13ce42749a18404a5cf4b5c27f8407213a4aec85752d78cf607e417d94cf10a9223e82090431f8638ec78b82f7111e13fc2039013204a4aee20c8bee911f19ec9e587990f3e20743b184c1001e4c2c81245018a3212cc280840709fe4b6c96b92bb1e02223c93a52d79f563874447c165111d4aee08392d702ca4aea96bc107111e432497392d727954b9e16982e3059a4642447c1070cf61304413877b02660b4c17382fb059a41d2280c501213a489c7658165111d1406083850117de106c95dcf031cae19ec0fc84c11b9f544442a4dbb8e66362e35a87169acb1b3ca444d51810617f495484509a9b4bac1cb87cb0f3534ee01f80391c1d345e12c818d06e9324e08682dd0572324c9754d0f80860d9c08282510f564b0c3de87990572163c9754cf98d1233de29c93a499e3011c2e683d4999b0ae44228ccb87121a92664c5cd008e4baa649c7b90f31323e38982738b9e1ada044c7bb001202241198cb681131eec5968089199e010c6a982dd04e236442e392eb0f324b0c3dc8ccd020a00241b385ff191e0aca044c0470b9a0224169831106324bac3cf87e904e6332c1ea84f10dae3572139c0470b9a0b4c97587990f724b0c5da82731926098c6644c9386ce324c126824b0b2a33b600782b899270d9c1388ced0bfe324c128800f0565324e10b800884e7011c2e682d325d61e643dc92c300120414139836705660ae42ca8c8f842e0932139c26309e209ca5dac2d316eb1734571c047297902261d38ae316ea332c16e8b2906ce02225bac3a7074a) (ReplayFast.packedGroup 6 0x552608282b6a8e316742cc832d25ce008416841a38406068a406c4ab10194bd6273954899271a0c6494d0f85be343a6aac3bf1aa9474e2e292f48d8f1b1ca385175a2ea474a980c5c7260155d62709574aabf0204aaf469d8b861a7263ac2f918e94b6601f92d89f8b00d47e2548183d25202981c2e7260556ce27795b2ab3b45d4ace5315874e4c52ae0c30d29754d7e01e935eab7f01041ea55bd8b8a4b3aa99c5bb260135e6a998d78a7e312949f853db8aae4f6a994c3a3265156e62e695b8a96f0c24a5b4d3b808e34eaa53c6c7294d525e3789496a7f707cc9fd545b83e6516a9bec3bb26f9226e1dd889a910b07f444255bb81aa4ddaadcc04707a124aeadc95bb12560e0447a55bb87060e3c46f55b99246250c1c488e0aa1f16fca874ae38b9a13dc57155b7810256d62ff824eab67172421383d2ab6314e423354718b6616c494c803107f6145290ec6cf28e10bce129940e85df0bbc1798e5a9d8b487421784171d89487690e84191dd956be0328402ab5b183c23455ab8bce1012ad4c06103c1569ead38fed05ba3efaad3c2f505be41caad2c4f509f640eaad1d5a32b4a45d420e91d2ab4b568cace8eb5082e3af2ad1d5a522ea568c8e955a5ab3a3ac2ad1d175085e472aad0c35d044d485e85784192139474e8e991eaa2eb108c90b5017a2ea0b941719016a2eb3f9417d9174ab3f567c8c882fb1fe1567e17282e32085485e2148413242d474e217841923a55676ace8ee308223b0aacec421081a3b2a6bac009046635d2a5bd347296d566e34782ceab3303540f0559783d605ba468c203078a17bc99a48cf919e23442db559583ce07b40f58982ab27212c4105591ab22564c59a8125148d564e0958127143d56465058a8502522acaa0cce5305ba3a4a406c64701921f6c3ec876d101a21cca0c80f4ab1f195c2db558d8ace115c2c381cd03a2153c39a849eab1703242548647092556260fb8584ab0f024c2a08466ab0b07c49975519899e1674a8c53a78bb24e9a15bc67d056d56062ea94e6a6ab175cac0485583f221549aa8884a617008498547f58fea1e7aabac2f92ae9560e1c081349a0317640298d00ab030c2c109557f8bb2014cab5557d88164abaabdc32d059a0084973557980e21d1aabbc35d045555d60ce87072a9155ce18593729a5734ac3f25571865a0b2a694c5d1009a34a2ab7c04d255d55b62f09304aad710e4957552183fa16eca90556982260c0c167859d04251a76381869caacf175c9a45565865a0892ab1c7eb0eca54a2ab0c2d30281557e0cf80a499970e14665555d87aa556ea3380a4aab3123443392c725ad555e20586670bed55563d0955385ee5542647c68b060e323aa35d46707a11246a358490aaa31704106554f86ce4de2aa6c68b02260c1c167554b865a4a322f2c05d0bca0fc2aa4c67b2a1a4b7aa77c04d0ba253baaa3c74f10024b5aaa2c113009e050aaa1c19502815506417878caa7f1d4c3f3553988ee54be2e893eaaa5b00642675527812a185c234551d8d160b3aa88c1332a1b4f4c352550b8d161adaa1fc0cd287d541e31c8674825f4dbc0975501906a1f8aa72c7450c8e07b425493f3a7e60ecaa6ec75f0e9d4fce9f987d8a99f0cb41b1413d822604f2a65c115099d530e3058460a91315cca4a540f8df606441bd540d871e0e2451b4da18b8a36829a8c067281d4aee9a882b8a5070734a064f2f865a4a0c1664d5785724a7ca6c43f387e60b941738e2287e738a417d8e4487b3014c0198019002a12cc1f983d91aae396c797936b08ee11ac7738f051db6171c9e392bb1e054f1e04185fd2a013cbe0298d571cb60f6408380331e5e3b6c04182f503320294983c1350eee1d82797c0531aae396c1ec810707e600cc2368f050b8e4b626abc3d907e6014c33d84e71aae11b423b8ce5020e393472a819b0a62130c410884b0abd355e1ec80531aae3964672c1f905f6172c6724f0790da188a6abc03307b233d62e1948887b3014471d80511c7e014c71183f3009a00cc1ec8e3d08da11dc71880832766355a1ecc0511c7e19ec0298e230b960fcc1ec83c10c3633d471785e11e0e38e426f87031c66105c38e8c049e0f014c0288e2303f211ac7198e310bfa4c1a67ac05300a2388c33d85cb03f20f6400a83c119ea137c71c846b1c6638c42fe9301260e219c2ee92c71e0e101267ac05300a2388c33d85cb03f20f640198015078238cc3338cf5260e17f4718846b1c721c0c31188710f424bea67ac67b0b9616442ee85e319ea101c712886710e213fc40e87a109824f2c08682f11c524cec71543f387b601441ef83f31c7e3cbc71e8e3b278e38bc21c8e331c6e199c26c8c21297b1b649f1c7390ce94f1e1ed805300a2388c797801b002e00541e18e331c76178471e867b0b9607e41e08667047a08cc7158e25278e137c71c93070bf217fc2fe8e271c620a0c12f84670a7e1504112832d06f14c1e9838cf4a78f308414c93330b4a4f1c3828c229e5f01441ed83df1e5e4f8c1328e26a7c7014426c8e37087238bc71d85e10cf6014c71185cb03f200cc1e093e310ae1e6442953e380a200cc20580531c46136471b8e3b087238bc2f084df1c72316400b80150bf21814718846508ce14fc245947f10a61e643a483f100ba38949d193329e5f19ec02980511c46172c01982f72985)) (q (ReplayFast.packedGroup 6 0x21f643e969cadf7034c07e56f980f205cab7bce1108223872b62c4290826489a336c87d0cd9546e042951aa0cf006cb62506386ce324a82ed06720ba138c83156f589ea13747784e6b9cd639541198efaade73cac1188f3eade338241198e1caddf3cac11c8f1caddb430c11c9054add742dc7e084e721895b267ea82312d91513666485cd008e5132b74c5c921915b9e8528239209d5b9682c8239218d35263588d48adc7041c27293aca8533324a1495b89a931cd46a456e186360cb418c56df8e2e53c438d56d78b8249d282bd0572102395c72082371c8d4206840823d045e39b2840d6d71d55415e8408241046a08ec82b5081a1e6412c11c9080a1e708fc11890f2adbb17142df90c6adb717042e385cd24115b662f49332adaf08cc7304e918cf619f474856d5adaa38b471a84e31c7d5b56b6a84fb09ca3bc2b6acec109ce3adab69c4e521795b460249666ad9f424c82682391c915b3674082331cb95b2e33d86a4ad933f5411c90c9277e3f0ab63d08d1f6a139c84b56c5805a081c09f83188d6b3a9c83e823121dd1ab635a86ad2771441e76f823f215543b68768241046a441a876d1b1047243b2b61cbb906b2293ab60d1b121da08e475156bf8cae4c9c5cc5457ad3e515ab5ed1971d4610a48d856bb8d621b62b0bcb7b17de585c57d50dba01a108c71d5065a0ca08e411f9046a0cb419411890daad3f5a7c11c823f20a15a7e8578231220d5836b068e771d02108473d560dac1a10bcb4f56b98b7617148fe56b79f7e058c83e56b589ae13bc77856b38bfa500a9b8c04509f64dc2b3fc6952cfd5ac60218e2ca88f17fc040944701415abe2718b74ad5b1cd438d56ab959e1294563562b827258aa8cad6130842105c8ca56a98e7a046608c84cead4f07ac0f38a0ca05b40b4271900aac831cd439c9640ad4b1d141d9466d8e8a19b2b51c113027d5a862098f80ad3f108c89a545383c6514ab4ec7450cd15a6e35886daad33073c0ed80fc887b0f141e1843cad2f02d4241569584a6520ab49c6e502f21564299569185a20c62b47c9c313b159be39e861104be59bc04681e0ad1b0e1c5c9568b93b20e444d656898aee161a4e1c995132e0e244e15687870a0e1c55b499587060e3c4ca568585ea40a2b41c1eb03c6265ab40c6070c85595e31e85b682eb1cd4b2b863702ea4ee2b3fc11f09a559f6b3e838d071e264ab3ec9a5071626e2b3dc1cd0b0d0ffe1ff8068acf31cd438b5677803600a405f5503802a540ab3ac387154559ce09c81b0ace30e145c8566f8122597ab36c5a90b5e1982b35c383154959a68c182dd2165599e08a813eaccb052c193566387062a8a90fc5e708112e6606a849c96572cac59d8b99070a2ad290ad215243e10bc20b8ec6a43f3bd420c921ea42b3b7c90a841d248959865f583911569597e308825ea3cf3b7c8f38429248959762f38400acb707d42c256558b325952b2ccbeb156a0e245cc4b7f829a052c5bf56578d5a43fab0cd6232c312aae1bf838b071a2aaab2ac59b0cc1594e5b29651871e2a4a574ca75071e2ba2595d65115260e04595565187160dfc55456318b4e58c2b27c38b071a2b82b26c60f08c9592e49688e707162442b24c061080951b6154946cac8f10a470c5645804e04fab1cd6390ef91c5631a8714ac872ef40938aac969712945a556418d5a1a5ab1fc023080958f610b8e6cac77044ca69563982f21d62b1bc5a50b561982b1ac1cf0a254f5e9eb8396a8b30b0ca2c5633867e0cf40aa9332ac6316b4330562f8a5a524ab16c203040e0cf242fc57b27b61b9441f885eac571cf40d2813b293a07829f8c0cd27e1563e32d958eac530b0c1bc56278ae24fbab12c049027d588e1e483c50a1d588610383c90d2a16dab0fc2bf067d587684e84132125586e0b28faeac334a6428a5617842e3f52afdc5152bf6143ab0ad3970aa1584e8d891a30822465ab08d4dd0149583e013802101c14bbe15d92eeac1b4514214912cac1705641a1545583ee51527dbd0171f6e10740de5609829e1412b02d6092c0a2a4ab04c125024e2d6ab02c12915b5577e39c95feab3f0d7c36d5017ab3e405cb0290c8837b06f4aef56079c2a3e542148f70ac0b0b9c17d9074ac0707342a65601896a1412affc52d0db157f6293921cabf7054c26955f983aa0d0a80bd59f1f853ede80b8fb6abef15a42a755f58f8a0caa942c43f0a564eaa8e7d1cf2509421e214841d210d57ce727908b085242baaf8c11b03c1021e06a808701165664aed849cabdf06440c484d2abdb05641a055eb8a521b7aaf4c4231e012d5e772924f083a48624dbc9b7094e2d5a8a0c4e32281579e7809209082648926c5c11909a50fce092816a837b08241f98e3f05c63a6a0bac7351b1505c60ba81bd02e157965e18b81069e296284fc063045541b623c83e09f6f427c7db82e720d9578eaf195e5085a107c72455e5a116109c72755e39ca642ac211908eabc3019c99955d780c6575aaefc3f31cb54a1677a92851d7157767678f0308223b02aedc0650a16101a38ac7350e29576680695a520851c562b78714abaf0ccc11555d5806e3922ae9c4012b45574635e95cf87d6141aae6c1130599572e9618884814f107421491d48147029c00180a2ab930a4433052e9a5d204d2ae3c1ef0361571633e81050571570e09a800f0149) (q (ReplayFast.packedGroup 6 0x4e862dc804707a21fac3d092cd85ee33226d5c57d0af236aa6cbcd970a99337666b8c6119b9375e6578c91194a52bc6594d4b84c6352a6cbcd4f0b7232146eb8df109ea222c6cb87e701da213465c8cd304e237ea6ebc5b91a9e00ec6fb8ddd0b3a375c9d28ceb1c0713ec21d4dd78afa15e429c8db911161f84963844d089e37ec0418085197209ac6a3443b8afa15e42bd8c01186230fc1fb8527087533de27784f51bca375c67b8db299a715e46694dff87de368a6fbc4e307a64e8425e4dc19be632f46de8c611bbd12f62bc857b0cf612f26cbc57d095e5d7c1e64d4f9a9e108c2108c849a9f3634692c42f18d533ce2bc857b0cf6137c6799593097933ce2bc870309be1572646c5790af6138c33d8c8d1119334e381855c998313d427d8d9f2da2334a646d3a10979206e3a483ee8a9b353c6cb854d19e615f42bc8c8d1bfe380c408881b258e1d94abe8cc101da34946fb8dab1b8137de23592cd1bed34969d3823f1a4955f611f826d1a4911362be85790bfa1132701cdff191a353c6cb972d0afa12b4257866701da55f2698c57d0af634c241cc7e71072148a5ffc50917fd36ae041844e93bf15e42bd8107097d15366ff8d4f1b2e15346e09783102215f4bc38e030cce277c6d584acaf0f353c6cb854d1b825e0c408857d0ba253bc6d58cc1095e03b464657838afa15e4963844d089e17f4041957d9c0653bc6604dab9a9e365c028957c93bf15346e08d4f1b2e15f42bc85d11c0617f422692c710ce54ca2a6cd4f1b2e153423593a72f0d15366a78d970afa5e24701854d2e2a102c6ff8667095a20443a485810af610e464694b31b551536bc489df08ae1532b96d783191915367018df71a9e365c0288dff0cce15f49ff9667027e04442a681470e6a19d456b8c330ab630f24efc5811a9e365c23780510afa15e42bd89df186a149c9ff96452e59277ebc48e031a9e365c6ff866708de15e42bd89df26a631124efccc10a4e32342bc978301da4fbc4ef57899a9e365c02885d108da1fb26a7cd4f2f0f3494646823f1bfd5d962be9764af0b1a0c2624d4faf0a3234020857d2f0603b4257881b10261d943f193611c0609a4a948d4eaf0b09b46605783885e37fabc0c4dd16e95dfe2fe84528c3f1c142e1861e90bb07f442e577d8d521abcac7577b87521b1439f541f8c56507abbcc7452e69251e04a8946aeeb019cbba57738ca6161c0e884a0aedf5dbc17d82e51fc558768949135083a39da843d773210e5872bbbca2100e626babbac5ef08095dce72b8e490822392abb8c07900ee2612bb7cfb505ce41aabb6c07314191a36348868d0e7d5dae26f908caed313d4bb3c4e3216d5d96adc975f09595d8e0f181e513115d86527807313b55d7e40a87e4aebb1a1c342873eaeb7175c35b5759827204ec06b53a9819a4ea26b8cd7103c15d5e3269755842e2252988d3110a095d4e36086bf0b6d5d460f6834f28c65202b2bc62d2cad5d3e1b09584a79f4f3c35f86a90db5526e0f6949aae9b1b1429481592bda144c1a1835d26794b5666192d525ad5d2e0f680732937526c07a57498a4e0fdc221547583d251d23c1c7832d495d1e39083b2ae8b1bbc37587330a561b6435795fb07f24cd2ba1c623288a028aba0c02908cd5cfe35486d8ae7b002468982331bcd5cee36185148ac713e497297050ac55ce62e488450cfa5432b9bc52d0b015cd632480c7270902e609d80b903715cce200965d2e6317ac39f572dae5a11a42cd860b255e1222b97c59904255c76a56971c95fb191c3248afcae5b1214240972b8ba24abab94c5d9255d5c9e26e84f524bd26de1018292936726dcb9389af094a26cab93c4ab09522d024dbc9b7168d5c962b89494ae471664957572180c2100ab8fd4d529bd5c765e2837f174903cea4d80f2ae37480c27091f4ae035c04905563f8b5258fab8cc6410e395c5e0e881d70162571cb39813b29395c5602883e0ae27184c23057118e6a19d209bc6b10e3904c609b800502615c361e2970cae1f0e0c57056138bea19aa8cad613232a467c20691a698eb170c63a4cf5807a33d2b7fc2592dfd572630895c8adbb1734b6e56d1835e5b42b41c1e92d0504f6181813cabef1bbcafb561f8d92587aa2cc6fb28b156ce01d95b2abdb1b3caf655e18bde5782a53c153294d2c862e18b20892315f424854c983fe53229c2c4ab2709510e2ba9442ae1b179c2db5563aac60f42b85c2450f4a1f5a5d6cbcf175a0e045675709a5fa40ac27884d720615c1e2ae970590961f92b55d6ab15713f2eb2a81991f955c0e5788af9070229f2b80d25f09ca410ab7fc18d06f55b4eb7f96d31f8d5bfe27184fb1f793f2e7da8fcb04664032b2acf371e4608cc7bc55ab87c20f7c00c859d07b64e5c909cec52482484c20e8edc81a70a8c0694d498eca21c431140d3a92635240fa82972dda5954a15829f0e6a4a0c06980fd01a214b41ef95ab2b4658c4132837b15722e741c08bb8addb07d49a14e6b9cd65bb411f823122215bf62f4822690fb21f4b52485d8c0a2174442569d833235da336c66d2d4959b615d93baac631ac438b55c98bd25722890c5fd0bfe4482b15ce1d046e382288bcef51cd208cc7294e6f9cde445c86382311e0139beb158e59046639bab15c23f2dc9034e0f79699250603f49a195c7036e034cb18966d2c55) (ReplayFast.packedGroup 6 0x309a673cce709e63792671c54d0afa15eca098cdd183a5d246094cdd89d613e467147f7a74e53bc3fb8c95af26315a3fbd41308724e9c2be87f718be340c0768d31095e20543f847f780ae15343fb8d31047e32523fbd5550fed32561ef843918dd315607684ae983f131c9d3975e898f11d42a685bd0af215ec62a8c95183e010467b979d1bee0f446f68dbd1bbe1f8426387491be634c429c8da70a12309260fc47518aa32542a685bd197a307c6fb804704da348260fccbd0b7a377c67b8ded098e37cc66e84fb2f1d131e2de8cf70af2154c27a83cd2f224e842638c1e9b83111c6ef8df31b8214e42d593a51c0633ba64ad553008e010413782711929554e2a685bd19ee5e7cbc1860b00ae15f46fb83d10fc21fac3f187490f42204c69884ad0cc6190c138826f2aa632cc65797a11949554eaa997872f125e8628497a0aaa7554c68157a18af215ec61286ef0a721c62bcfc2710b7a5e74bcf888b18ad5e7e3f092c7193711541328c9aaf3b01046d587fd07a15e0e138978319515e6e17b8b74af0716f402083d10fd609bc3d095531a0d4c06339873e99ff32a46da8daf2da2335a65cc03f10a511562be8579010a181422a4c559b2609bc67f823f18d511d602b840b084210bc1ef8c6a80af153423a85d100ae31546fd842f1911315662a8cb91bd210b46424cb998aa102c2ce8cb9260237741ed83e0a603102c1f08019190a4e5c20c85091b4532e62ec8c551a3a16742dc857d0af60f74980846f08d632e46f8803f19e61c0c6ee97830f321e7c3cd87490ec6213c4358cd30c4a188c27c8591095633ac05094af00160fd46d15783a63a4f2c67582d31a5d4c066dc85fd1a66113262ac42f18aa176462f8c73089a4b1c4339300a54f17f422692a70c393156215842f082e102c2cc979b2f060f8400a8c6f18fe315463d57838b321674637979d08ae5e0abcec40118fe142463d578398fe5e0c63d579b885e0f6c679979b08d63202bcdc40b07c1346611f8d18af3315f422684ad10261ffabcbc6670afa1c0c256881310d2188abb4c6c30db1015e02b976908e95e56010813eaf1715e4bc5578fada233babc6c57b0a455e2e275855eaed317442ec85b91ac25d7e690823f191150062578dff81da32226cfc4972c9135862be866710cb12b4409881910d221943108d478b2217da02bc4750a9a015c65c85d10bb234746a38dfb1b3e4f2c98e82d305ca33ac6b080511009367e2be879f103212bc0768c849a8f37ec0ca8d9f0f3e1d8c6a34d9f807e4bea6a3cfc51909015e23a85d11bf616e42a6805708f211bc6f88db90e06367a615c867259d015e23a85d11bf616e42a68057032a30ac6a38df0985715e49fb87050ad630aa6a3c5790e061584426886d04c618942ff8d4680af11d402685d91a3a17446fd85990a9a15f42bc805700fa022c6dc85fd08aa34ce963883990ce4d6202bcdfb0afa15ec05f8297190a4d7411887991a661d2499995e100ae37fa2e9c2ff028111d623a854d280220e42e98cff1b1a353c2be95530f3e2064257959381da31aaabec6671b19500623a8d930a9a353c2be8d8d0cce12b4409886925ed4aa66a8869b2795367e22685fd2551365e2ff940099bb5e442938bee907309c465144758a9a353c2ce85b91b2e337423a8839008a367c27a8cf7079a1f849d0881d0979367e2ce85b91be6339c6888cf71022204c6f287490fc634c41e68d9f09c652bc6ec483988ea353c2ce85b91bee20e41e893a18fc21f8c3a488131a6234446f98ddf1b4e13d46f68509099a4b362be857b2f2211fc6ebc457185d34462be8667095920e62bd84ef10720f4a23ac5d31a9e16e468887e10fd61d2496387a11a6211d46d592cd04e2375a688d5b9079a13d468c44758ba6353c2bc84751a065e346cf44758b72353c67b85d32f165e3c9d084751a22011c6fb8271195d3446bb4975f1a214e861388cb288eb174c2ce957d2f2611d49d09592af2708fc64a57918af63072bc7c5791a0e36d4bc6d5b909ea1f9c426855d8e0e1572bc5c5b91a9e33dc2e9857d0af602640208df707a21fac3f187a1102612bc07697872f1255f42848db5090213d460e5789aaa63442bc3d5531a2955f6284859d0b3215ec26693970042102422b8c1d09ea320266ecd970a9a353c2ce85b90afa55f466e804119ee37dc1e887e10fc61d2496388131a6236ac25686672f12174c6888d031a0e5e1c68a57899bbe369c6de8ded2f0f14e4bc1c509099933762a68d4f0b723374271975f897a208c3f383cc99bb15346a78d972afa375c2ce859b0b7215f42bc8cdd0ba611f46888c611a0e33dc68a95931a0634c4b96c7f10e9220043f0844f00060f42ac9c57b295e142466284fb183933762a68d4f1b2e55f46eb85530b3a16e42be857b2b2634c467b8cdd09f64b943f18813095a199c6ef8ded1b4e14242668567183933de2bd84ef10720f3266ec59d0b7215f466e83cd0fc6204c67b55938b3616e42be85790fe21d2440a88010fc212b41e886670006113c6e04cdd8b3a15f466e8cf7895a199c6ef8cef1bda52bc6d34cdd8b3a166c2dc857d0af2204440992c70fc6543c1e88003089e337467b95931b5e52bc6cc55938b36318463d4dd78b3a16e42be8c950ba632f433384ad1022204c3a487e31a624b941e684ef09c6375aabec54d1a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x115e22f843b1be215ec2be883708ae14a422f852d27de30bc9fd8bfb13e22b4c255855b186e30e438a87f690930354250483788be14a421948219be213d427c8d8d19d6205e02892ae8fef18d433a44338a3210ec2a6857d0af207040e3857b186a1fdc62293ef27da5dcc32989fd15be0fa42c381d314de14b46038c3f00ea049c0b687810ff610cc27184f51bb2205634684cc8fef15e42bd852d27de301c25589fc88bf15f42bc857b0a52117c23984710ace30d42968c070fee311425596ed13f91fde2bc857b0afa4d4c61a44af876e2f8222fc45f0a9a015c21d87f70a72377440a8da3081615f42bd843f190a12bc02d84bd2a2a0fba40ac40b087232146c68ddd007617246fb47f78a5215062bc857b1849117e29485790af6309429f85390a8214a402b854d0ad215ac1e3857d0af630544b58c1d184e2b2c22f869b169e5d4c3fb958f0942077c39f47f78af61a5c16183891751150629485790af630942a0853f0a7214a421d80570a9a15fc1ef8815092e125440b95db03c231343fb803b1895205e2f58c530e7d2056629973290231f9c97247f78b92313c62584231bed157600d802d027d131e00b9644895f4fac6ee84e719d511d628485392b6216ac266443b8a9a10ec2de84751ac111ee14195e088eb11ec2a6843b08ea3492256c2972bc111ee25684c708f610ec2a685bd00ae10e497183df255e11ac019805100a63254257842f18e6316c62f93c7263912b62ae84ad098e11ec21c8057255e32040298d18895b131c23d84390876199c2a680570afa1fdc217823f095a205c4268cd309f24abc028805319891fde263847b0872015c2a687f709f24abc0288c5a8fef153421d86670e06334c4268f068abb153421d84751b1234942a697970875131e2638417085e31ba263c54d087612be2de8d6088f7153421d86670b7a15f423d842b10c911ee23d854d087611d46c38057098e32cc25792e31bc912be2a6843b08ea361c02686670b7a015c2be8703095e4a9c4248db3102611bc256840b07c5131e23d8c7f0a9a10ec23a8d870cce015c217823f183e5e6468a88171b66014c42684af07ce3792257ccdd19a511ee2a6843b08ea361c33380570afa01443f692af08165e642568db3102611ac4348de50e06188a23ac6670b7a1084688979919ee204440987490fc612bc97283cd26c2222c27a84e30082315c67f8c7f079a138c445847518f60f3427a888b0a1232042bc857b08e614e4612447589c633046ce443b8a9a16f423a847b0876364c2108cf71bda157427a84fb09c637cc6778ddf0fee14246d38d310e92131c3f08dbd07a201046e047f7822a133c29c96d1090515762de8d93084233dc6f683cd0fc21d2440e84af097a369c6ef85090aba159c966455d8af215ec61f443b84e210ea263c57d0af25cb221dc47b087620542a684212f3e15342109782895f105c698443b898e11ec23a854d095e10ec2a684210b7a0f343f1881308e22ffc210854d0b7a0f343f3884d0af2157221dc54d08ea11ec26384af08e215f42bd8ca31b121fdc6bd8c6b085e307c408881d097a36142848dd708751fde2bc84171a621fcc426819f0abd12be23887f71a4a11c43fb8d8909be361427c8cd1022a328c2be857b2b2612bc40887491a6235ec28494af099e169422b89f103ea03f403084088fef16f421084f5196a01041e887e310262ffa263c47b08ea153413884c708e21fdc4108d8709ea3792410c5bd085633dc2758d88898f16f4263842b19ee20566518d7f1b561ffc4098c1f18d51fde23d854d0b7a1fdc6c38cb308420f343f587a104de5e1a3fbc47508e211ec2a685bd085633dcbc68ca31b1220dc425819f2f15131e6c38cb31b661084bce447b88ea1fdc40a847b08ee11b42638cb31b6636ac3ff8813183e31fa263c0570a9a208426388110e924b1c6448dab196a13e462a4c898af636d463984f92966335c6cc80512ad5131e02b88210a9a2ffc27c84c70ffe1fbc62a8c1f18b60144957840b087234c46374c558af6315c64894b300a255ac6524bff996a307c64048218a9a2ffc25e881f1042204c40084c7898e307c6d58c7297ff15ec62a8caf18ae10bc5ff8ca51a621fc440084c698ab15ec62a8dab1b5e31cc2178c1f10221d24a598bff1b31315640187ff109a204c60f8c7b190215e42af81950336316c0289666983f15f460f4833909a157a40ac833197a20543fb8ded0a9a15f42bd8c89085e03b425788110e922074a5984bd1b4e377c5ffc43917fd307e2178c5490671fdc6f680570af6013441987ff0fde4abc64484392966369a419cc9b08e920563fb8ded08ea015c644842f102a32f4026846f255e36f421c8da71a621fc44008c1e902b015c3fb8ded191210bc23a854d0afa03b425788110e924b1c6988dab1b4e36f421c846b255e37cc02884f919dd1fde23a854d0afa10ac3fb881509d637cc23c846b197a36f46d587ff1026500240ac4750fee10ac2be978d106620dc9638815095e37fc65e8c9b88de36f460fc4551a951fde23d847708da10ac2a6857d0fee13ac65a8db51b561ffc40984af01da32023fbc42b0afa5e344198837258e205425784c71b5603b463944c7993632a223ac4c7183e54bc23a84c7183e1fdc671854d0af215ecbb48c1d184a4d146738bcb0ad615a45658d03871e) (ReplayFast.packedGroup 6 0x241d3839b07520e945418d67063e09b4650826f04c230546c88d3d16ce0b54a6d83af076209ec13c87ab0f7a0acc15a810b02121a0433f81ca95072bbc6a994b7199e041454182d30616365433e8aef1aa609bc130826d182a364469e8d5719412a0ea5b8ccf15de354c1d381d303b209b460a81b119420b7c0cc8a8294ef2bac53b8dcb1aa529de57594b7199e0e9c0e981d9075609b460a8a7719412bae5758aef1aa630561308c9e95df2cb41378c151b212bae6b383a707520eac1d28aeb069a2bba60bc03d0332029260ac3a7075253ac6ed8dbf1b06365467a8cce980f0e245c94a778362066453b4bfb874e0ea417f82c897c319f46ca4b97863e354a5aad44529bd2d3e18486dc95af07f4040874695a7014cb944a578fca21ac97c49ffa8d2222a4fec10709ce27de33d84c293e31744a7449e988de013405f4975830e07cc2b581b492e7155444e471f8e421c7c25a85050a6625b641f882c904358e40b743fd8756197439f40578afa015c1fe8579104215ec2948c3480af208429688210a52015a356c4ab15ad015e4b6856729320ff402b857d0af625d44b98bfb17aa4fbc9ff89f115a612ac1c5838f186e2d5461c86ad0fed25b641083fd00ae15f42bd852d0a8214a46a78bfa90434d141fe857d0af227dc5eb8581104230ec4f4857112d927a61fe89e890430ff42be8579104127de4fb85690b0127de2be83fd0b124d142c0856713ee2f1c1c78c1a93ef07cc1fe857d158d062e0c7818a93434abc02881b892d75c142af486588721502409c5cf0c851a161af958487fb25ac2948589039e07449fe868507fa15e4600958d17dd1a1602b840b0d0a56342a08c148d0b26842c4840b039e038c1fe80570af221943298685102526861fe85790a52524c4fb958d13cd25ae1fe85790af630fc1fe8c1692ab0d141db493786b60eda257c1910df60de21fec3fd0af215ec257852d268a16049c9893712d627fc623493787fa56342b48c1f07fa015c2bd8acb07220e3c1c48939166e24dc5cb86b30d56503cac7825b2ea64c82257c3fd095e255402b958d0a82353a4aad58d0af62fc2257c3fd0af215ec6038a6f0a4212bca4989a113f912be2bc83fd0af6015c36b895513fa30949ff942b15be311c1c784ae92ab0ff42bc857b0956309462286532a0d204e40986c300ae144c269801928623052409c6c30a564d321fec3fd03a21536294858887fb14a41fe45418baa0f7a219c1a5027d0ff602b843307fa1ce42a08689169d150639c96230cae015cafd83f7092a15042ea92af00365c322a0c65300ae15e44aa958f0bae173c2a08c15102655f460643fd8866015c24f84a10d0a0fdc1fe854d17c2186c33a8c15272615e452b8ac1181a049c3338ceb274a2d7a4aac579182a25522a6c3c70baa4abc1ef801b0a992f861e380570b0215042e7860b14e311c450045419b2637b427884d719de4e946ef44338866150424f4685aeba1a2434281dd0a2515062c0853916bd10ce2a0843314e214e42c0443380ae150434487392c46195c32d84330b6d29c602b85d50bae29c44098d7f1b0e363421586672f31204e5f08813089a36e468386672ec92f86210841f1bd1204e96387e10ffe204c68895b91a3929c602b85cf0baa16e46de8d931bda37ec21084f109d25e746778df32da232f22a0c73917c21502219ca710ca61ce49a6958d12de2524a4984ab1169015e21997690866015c2c0856727264d14614857b17960e3c5654c298866015c2c085690ace307e2bd8c26982f5634bc8418b831600c260acc151b0e108c63f4c15885a107c6354be18e6a1254a5085128a83144428781db0e72128202bc4330af215ec2a0805712d6311a5afc5890d8658d202bc6c30866015c5a7c51314e3073c2c44a01ae8216da2a0c43300ae16042c4856f039e15044f9c6c30a25015e21985790af6015c4f98c470b0227fe2b78c2493e710cc02b896ba68a15ec2bc8be127260e3c56f40578866015c9a2857d0af211641fb8bd712d630ec2c481f312db0e3c56a496b8af215f402b843308b20fdc2c088218ade305a22cc589039e5cea02bc43308b24e4c02b85770b01015e2bc845908662084a49896b0b12074c02b896d13d315f42bc8c1692db0f242bc86530d1a1284266850d07fa25b49a7496b97e627a42558c2888b310cca4984330b02208421980570afa15e42c481d312d6116453489f3186227fc29089a180ea31fa22cc65308b125ae219856f0ae215e443289ff134229c44b5852118fd27fe2bc857b2ed2301a4d0c433268a15e42558a0113aa0e3c4d0486590ca30024b5cc0d13fe01d4538445987921a34250849f099a134c1fe8459005a16da410c43303a216222a6c4590b6d115e9e393ca88770644a10443388ae15f42bd85290866153421d8c2f2b1a30722a6c96b0afa15ec61c958d184d10ee296843b00ae15345a7857f10412d3e294843327f6161c2b38c150a9a1a6c2bd8b5f17fe2d3a60ac57b15952d7e21985670a5215ec1c78bca886714a42a685790af630fc61284330ae215fc2b78adf188e1a6c5af8bff071e2f825ffc361265d25ae2b4967b2bed21964fb84ab1881212e4f384ab18411bce37986f70b6d20de329849e88af14a422b445f8b96137c38382f72d95115e22b97910a5a117c21d80571042153238ac6ef0e31)) (q (ReplayFast.packedGroup 6 0x173410c8deb0112087413c82dd25d61e643dc92c301020d9c1288c9326f216546ea8db105721a2429c80ff09a5022615a8d130436357410c8deb0216173c02385cd079600240ee81df03a60764658808904d6350c1b38c93045e37546b88689061a1ada15acd130436357416e810b008e173410c8deb079600240ee81df03a6076437f8713043a32c4044826b25d6350c3ce83670f9a324c11783971baa35c40ca8115061a49f210ecde31a26086c6ae82dd0216011c2e6873703b24bacbc08ae30f3e37546708763297e557c2a795251a85042e689821b1aba011c2e68def05ca19f410e88530f3a218408586ff0d3d042e10d8d5d05ca2dd410c8deb021609e61328d428217173402388530f3e1fa42298de30f3a1f343b187990f724b0c10d8d5d0cfa0b9410c8deb18a200241cd808106ce0ad49c3938b26f20ae419083230c02180c13c8db1021619fc2388c6d1e3d114e27a95be843b344c65882191bd609ac6a1821b1aba19f417280470b9a214c1b387990f3a324c96188611baa4de46d8860b0b1631846368b451bc5086e1d383a9043637bc10e82d305f651cc670421da9da375410d96af1bdd086ea768dd507962cb42e683a70d32553467087af09ca4b6210cc3a7075208646f7821b1aba376ca76954d0d16344c6ea8ce1059613945da421b843a31ec10d92c30f321714023845325d5086e10e8c7b0436350c2e2804708a64bac3cd886b043a02641e58209011208646f78b1306ce1c2464993791bc6375467c8db088a7087404c83cb0412022410c8def03ba077c0e981d905ae57046b8421d8436350c658821d1a26536c16e92c30f324f2a10eccb10082086c6a182191bde35dc0cc934719c1086e10d8041008e32c41338d1284370eac1d395231b6208646f785c50436098c658821d04c2344a10ec0830bfa0b749e594030f321e7c963876308a602942978389297e324c6ea421b87560e9ca918db107963384082821b0132099c044421b877600240fd8cb101060664052875d0e8e016463e4219843a344c023821b09c63754a768d5d05c219f434c85c50c360eec00481fb0e6e0e9c1d5870525f61c5c3cc879b0f7221acade8db12a4a350c2ff8367056a215c10c8af2843b086c2718dd529da357427d8ce1022a13d46f186990c3600240ee873703be074c0ec8717043a32c413394d3035e350c18483671ae20c7c54b421d8436138c6ea870529da35742e2821d1b6254946a18b13254a536a10ec21b09f633842718dd500821c1439b861b0d321c5ca768d5d05c219f41dd800903ba077c0e981d9075217f404195bd1642474c43783090ec635c4050831f18fa01d451a421b8b8a0eec1d383ab0436350ca918db10bfa31cc658804126fa020c3f087eb0fce21846378ce105f217f4004821d1aba53b46b78dd4843b1ee40fd867d020a215c3a3821d056d31be3d0800903f631bc6898dbf1aba19f442b85e31bcd31be1d383a927960b4c1728c6e98e7099cbcd8d12843731cc10d8dd498e731fc6398cb098ff53b46ae836726e931ce6398c7b84da344a10dcc731a2631ec6ae867d021a086c9be826d1961086e2ff85c5077600240fd87e12586215c1368cb1010256dc10d80410e8d31ee2ff85c507960eec00481fb1b7e53b45968ce11baa0104040937d020e19ec3f087472586215c10d95b698e70e9c1d48b7505a60bec1728ce118df51cc6ae4c6d89c613d46ea85391bc531ae34782d098d316743214c5f85124cca07bd47b06f21bd435b408783ea022c9b1873d0cb6021ca4940f181e206fc07b4c5b8742052c3c84c5581924ec4ac54a1194223152627c52d2689284662f81f7189e284414f898d03ca0a5450c83b706be28cc622807718b5317e14f898d09564d142968a5298b751245294c578dea58a262ac2a114d5314e2cc85a50d6d313e52f85712e9e28946278a6d03e251941c38a3c989f07c414a944314bd313606f8c4b8d1a362a623c5750e39311610b80c70c922254a1380f4856b19f41b382b498770d7c61cc6c50dbd30de29d84cc88af171c22b4c35926224bc0184c2f82e230a60f59462984b182c2334c1f94862dc41a58b30982b0814100827497c32fdc5dc838317392e5eb3f94bf06250b8e104976f22de0b8c808470188421c02577d46701452bae2e285bf0b9249d2541c5bf2dd129de0209360936f00fc97594d501391c06a3580a288af00fc22b4681840a26da1f1d2db25250ebe1d481512be20abe362833e855b060c0d8427b80a617641f1410984f60b4c0848cfd00120e9c1d582ad1a7a548c13282631afa364465085fd0b8e4f2c157803f28061e7c37f87050ec6365460b80a5199e06541c4830d060e2a5c5cb8d66855b042467e8009055a0d9c6a983af1b2a349c63643af82120ab41b38d53165a33f401f83a9074e53ac6c1827b0012214c3cf877926be333c17f8c6c855b09ec0848cfd074e0ea41d78d5329d62cb46c1803f0d020bfc69382ad199e36543cf877926bd1a060848cfd18da002233fc397013a0e4c38081ed03950ebe1d7810919fa0ab401c8c68855b09ec169810919fa0ab497543af84f60b4c0848cfd00121e6496187b9045e359c1d7859505720ad4007821704950ebe3dc92c304f60b4c084938704a20224007830d17c20ae213dc10919fa0024a5d8c6c82132bbc6a98a77189a) (q (ReplayFast.packedGroup 6 0x423c1e1823f23f9017621e88c5122216c4017805d0bca247416690730552249483982e12b4e112486045e5887a017448885e5087a0d5c46345e5918a41f42f2835f0055179648883ad071a592ca44895e80bb10f4488805d05ba238a02ec43d118a01742f2823f047608c48df832d221d238e471802f003a050a2f2c5b1005e007416685e50286238e1e491851fda13944a845e585ba2442224c5b1005e167c00e86b728f6051202ec43d122216c4017805d059a506202ece5311fe3a9c2e688e3087a2444a0c843d078a0f246b28953078e3b547748ec7113e16c401783b9065a0b3c734836500ba33f425c84b507a61f843a487470892179247fc3c91dd210f448885b1005e0f1416b8e93059a0b3c6b2836512a633f425a895091c700ec0238e52918b167c00e8212915f171431092f31115224e0f583592d4920fe1e183c920564804405d03909ca495a3c3c7330e2d140e1e283c7173100ae0158503128a50ac498402b99a60a942818945004a0074017802b186a15bc2818945004a0074017802b186a18d43c3478f8a325c22281c50311c60f0c1e389310ae202f4240478787860f1c23f45039262334c47f83c5078e1e1c4a08cd7127224d43c7893d0a064f6c45788432c5e202c4968b9927e224ca3c7c5671989140e0bc857903ca334c47f80c70c921d041d183c5078e0f249ed84b510be210c41f878f0f6a202c1c485031126562c44b920e8f0f24c466988ff07460f0c1e283c7079232f449988c50afa03340f18ce10aa6159c31c893d090624d40bc8099024e06843c3883d0eb24f6c0a5891a997b0f141e38cbc99a70a5c6694cff866a08aa67ec3c70792249421d895699ef5bbc11f96f299df07349974ced9cde1c247354cd3852a334a675c361076d339e03993b299c71b0cb11491b9236359449c4cd38532334a670c3c3078e18e423f49698ad625a266ec52d1541335e36185292c45334e25189331282191c45780c907860f1466989450e8233749c2843f1259334e4578cd31282128c49984a919ad33760f488c499af00bc012802b003a30d42b783c307923ad476e8ee109ba24d2251c65f078a0f1c06f84a299a722bc03988c499a34964272903a999f0f14660c3c32b4523be1e283c70ca6128a45ed25523f6138c93348a591de00bc1e1801d27de4fb4452973711ce22f409f80751982333c75d84e51c71333e27084dd1c593316b3d946e99830f0c1e48e351dd613dc75b4969830e51ba477c96911dd32f6329849a9967037c93f4969996625a265ac2bb055d25a61e183c7090225a2659c0bd12d132c634884cc995f14acbb44ca9871e042a555c10b1556538a652c35d25dd328e37784d284d7328c17b826a9947328c7e382e11f61328e16f82f920ed3286388873e993f150c0c94c9b8d661b8264ad02909ca490a171d76f05c528761e283f9143a27ca648c6070c121cfa644c6890d6d289eb028a130256289a642cadb17ba0e3c6214bb78d66176a1cdd2b307352aa6b2c8c8515520e3c5db4c8587025c3a640c86b0c4531fe84790b509ca3efa0a9c15313e531f634484d298f71ce436f4c73adb65b7484a85bb212531be35486af0b6d28de5268387146d2e6e1c88b9a98db4044275900a98c3318481b84ef2089318627884fb24d9314602083d0976b165415c4b4fa01a13cc9054ae395c62ed45a7830b237e13c47fe4bb589de13ec81a4b4fa08613c49354ae386120c3c5714b459f860b7c83a4b21808a0f42265c3c507f2054c2654ae3a37e13bc8e444cb8a26132c2db4aa18ade160254fc0ab098d291e5088a46952f0d9c676825094ff11c4a7448778ca6487a3d7c7170e771ccc36c43db87c20f6c1ef470b8a52524a37cc70b10ee19a233fd3dd0261180e367960a85c70b8c84b46018a7259fa2c5cd7329b112ee12d86f906f90f8e02d83c10e921d1c25d94b287370f8c9d543238c2614fc23343218baa1ada15ac68904f314e4269426b85ea0b747fa422fa7f203c210ec59b0b561ada10cc34f289507760da94f10361042ea688aab2d0e2a82044c10b0112042410e93731a25042e00481dd03be074c0ec826b1aba042c6708dbf05fe0864689410b8216378c1358d5d29da375439b81d303b204840ce84e1036a08bc6898ddb1bde1c6499f422f84d63574a768dd50216378c270819d020e0b4c00481dd03be074c0ec8043026a1de4443845f1bde349c10cc22f1ae1042e10c8def04d63574a768dd505a60224084873b056a0c846f587050646338413c810a86474cc42ce821a84f319ec273827886430ad404494ef02110ad610c8def04d63574a768dd50112042439d8cb1056a37aca9c8ce1007a4d7c3bb879d10a6042e0858d12856b08646f7826b1aba53b46ea82d30112042438285c319ea33840288dbf2662344c2ce83e72d6636c210cc26b1aba0b4c0448109074e0ea4a7885d50d16376c65882d11a26006443183e71bd608646d842798b96010ca6086a484d71cec10e8d1304d60c3c5a7426b843a344c1368ce103a6076465881b1033209ac10e8d1304de37bc004873707520eac6f587170e0a2a7c10b8a7e84d73384658819903a607640d8821d1a2600240ee81df07520e941858d71063e281c1ac8a98843b0824b9e421b88f24faa10cc4571b89042e17e86dc811308646f5826f0216344c10d8d5d008e) (ReplayFast.packedGroup 6 0x9aa45ac8a7052e229c47c829911f622d446a8961129203244b7864727ee25c414a8741125e07b49c248fb916a23544b08949019223a40f2829912de191c14a892f0e8a4e1247cc8f711d223e44b888a7052a232c4978381124d23e64538295071e24ba47bc1f3289123be1ac974a91ab037c32f8680918f25b444e48a7918e229c46a48c7918e240c467c0bd0c723052453c8cf119623ec453838111f9233e45388cf11f9231e45388fd118e233e483838f0706235446788fa91a716cc2d086b6919f081c10286b4918f080410288d3118e233a469c8a70549233e13a8641120522fe1af82070406331419d48a7917e23bc453835f11f1229e46788fb122223dc14f88a700e6081c10182a911a6397c1198e9692230d8447749019d020d9c74b48ef840e080447788f7062256142ae48ef919e23ec1c2958511a9239e0f4807302d5234e4538207040222fc0398e44919f081c10288cf06ea07345ff48cf840e081435a88d511ee4eec1c8890686fb06441be48cb840e08149dd48c7816a0a5c48146598cb20a4a45cc73319de0de21f5c3eb101220ac249872b2b9d22de0938129151122ce2849350914b08e411f9052914300749e1480d8da21cfa405c1af0f1f022ca0b45e589ee13948dc45b18e721b622d6c6c10be104be0228107025e0f4a251cb9f070e301220dd02b25fa1e3c405440fa39e128c20d841f081e3b0a2d3c38d15a1167e7488e9b0d063bc2281c8b900ee2572251c41b1d62105475a441b883610b421391ca887b00ec8e9440d89de13648f943c989d613a426a91f8878f0e2459e437d840e081437d837c878b079c0f288ac878700ac1c6838b15b900ae5ae838f151900963a293f2803b00ac00e8ce3087a009461a8ccf19ae07d44a988c712a205340f596a50fae1dfc0b78121024e239c05883b9a50606c2015c025003a1d146718c350056128c66788b3129e12a406485ad29350a7640696a4805700741d6944f004900760158ceb19c60074667891080bb07ac3c19596805f17241e9401d999e0a7400e8ce30ace252a00eccd7087a01741698c35005e00741e4852d12a6255c4a88143118e04a425a8ff90dae40c44a5869b0772257a14ec29d19c6252a14ec3c707862502066d6c92da900966718503004a10346678c35078a247445995bb053a253c48080cd0c9a085c14087b30f8a524466b89528a07167c4ad8025116e103448f85e5186a10f4469814b0b4e00ac0f5817319ae140c3be897b12ee20acae845a7804a0a7c45b459f804a58bc45b402599c610340128ccf1239009601285e5081a169c1158c35199e256c2cf8e61042e0a64480459f887a0074012805d0b4e08ac2d8802f0b3e1b5c4508cd3005624041b08217059a084c4888e711c820b9472f48a1887a007461a802f07860f240f68cd7118e254c4a88b7f02e61af4b6a877d027e20ac4b4897912ad179667185ad199e17922d6cd111142231a206c40d06ba0d7c21e8ce300ba1b5c2d683c3078a2294ad18910914b00ac2cf801d04260e341c588a500f2232a452d64b12be15cc45248cb87860f1484382f72bb916b667183c3078a568c463440d926a103429688d3186a0f0c1e2895b00f2232a206cca9054616b462293c909460f141e48d6519c610344678079114301dc45048cf986a0f0c1e288cb99fa3a72206c8c712a6053420645ad878a0f246b28c350b62167c2d685a70292076c4778ce3081a233c45088cb118e01dc683440d83d61034688c07900e622ca206cc35087a0f0c1e283c71d3a3a7c75081730f021dac206894f091a4d2c4594d0787d63a7a67ec40d1d3d32a6654802a881b10347514cc18d7a25e261ac3c5198230d44638ce387860f1421f4ce1891a4292654ccd3195133160e7932e997b10a489d4c3586b230d2654d32f039e4f24622c6c5068130d61a283b7005520862bc812710412e6637890fe95c71ccc38c4aab83d65a924a2cf71128a3e3a1dcc3c3078e15bc1dc4979896a58224a2c4e31f31250623f8271090124f615d8310927307341bd4935887a0172499c0bd037124c626d91f2925b135480348c58d062312492c7432935233612482748a371d14337443d924a10f449688c70a362332496c51d0a3e254221ec5190879249628c8ce312f214642d8859f0b5a169c4678521087a254a48dc073188923fe041860504a1238e362833c918b043444fc36705724a7c9bc483f89524bfa35ac18506e916d62bd8579098911260fc85c70bfa523c97543e399522aaa1dcc64108fd01761e183c5239e112402e843d077216d41f186b5221e08d411888e3217d1ad611f8241047243bc41f905287c710f47348ef5046608dc729883f1d4d0ee622483b907c63bd42df8237047a39a472993c904da09bc13b82831c323bdc73f80411a7e56da1f1c05d06ba3a9a1dcc43d089201741dc835d087a0f8c1e283c72352469435a93c909464c5c4a743e38476090485f43b98076227c1dc83c5079209b41378261118a238c41f91b7234a3da48e091250bc20204a8787e107c6548241fc59f26920c2c41f895091c72b8c4a848c587860f1c1208235229a48d4934910f2d72222c9e487e104ee572a224c05d087a0f0c75c8449233609048fe4449918e01cc459835d08911796151895a88930f0c48e85b521f2085c14b890080bb0f0c462805d1d72)))) (q (q (ReplayFast.packedGroup 6 0x242a281c381070a243210dc023018e0edc1a2855d054216341c28913117e086c99487b30f8a008c10b88c10a060d9cb32458d800e081c10293bb0aba163445f89168b1b001c10382052776242c011802d0402080c00d8217125205140958faf05ba3f222acc21700e6140c29ac3671cbd144e02b8d408a07008c1018205042e01cc72e43c580ae35621bec3850aba22a210dc8dd070a2422003c0070a06008c13b821b06fa23841e282a5119e24ba1bec50312560f14011827706fa0a921e2c1f3040216842d7820501620a8c13a86430a2603f21bec8cf12e20e0c493421b8a06001c0ca892a819723f423240078a06008c103820506fa0ddc1ba87a30dc605dc0e680cb128624844bf834d042e001c10d858d0a69086e42087c5292215344be40078046032c3d18921042e140c4a18207040a0dd40c288f5039a0d9410085a10406111c0038275071624542c683c50ab2415443192c310ce56f4826821b29e20c622acc3c5040e08141be83650b6608042d082030ab2436441f86990632086c9d290d12d5e435a29bc53726f116362a985868ab34de42e38537a58630aa003c0cb0f462484103820506ea061447a8271088e008c10b850312860804101838b000e411c798819f0ab243643b186f90f3e332486840078196140c4a18207040a0dd40c288f5071624541b287a3124209c42238023042e0d3410193790c0a02143d68763000e14dc2ac8f331e6a3d04687830d1e11156601f88ff12e114de10082031e3a412c82d8199061a3eba003c36526f24b0c3cc87ab0f7a1eb43b180cb0a06250c103820506ea061447a838b0f46248413884470046085c1be8201040614dc8248f1d000e067c47f8577121d14de103820310a6001c01f8f328197081c1028375030a07343d185030046240c10b80cb11c20d3429b855904e2081c10283770e6a0dd40c2850311c21d0c223838d11b20df40eb887b0b1a008c2d483b30faa1ec49d4849f11d516a60f688d31145163610382010406081487290d920aa43c41e285ff010a1c146879115061a3f3a2acc38d00460df410b82710ab2230c2c3455986fa0d942d98207005a08041018205220a413c86990e30b8e17fc48384d3220114de2818207040a0dd40c287a31206032c470834d00460df410b81cd02ee0ddc3718365040209d429b85a90b0d14de470838d11b2081c1008203040a14dc78e8f331e623ce44888f350c0a02143d592c31a1e1ef43cc8f09061a3d0400388528a6f23841c6802311e2081c10182050ab2218c01f88ad21a6438c04093870b1a192c64989b70a6e22543db8846915b00fc101820526f2020c43d90d90df24344a7e8cc890f723b447848638402080c102904726f2413a2acc8f10402080c3d687630ab21be443188ed20a9218e01f88ff11d1156696187990f5a1d8c10185591992554487d45598402080c10290470ab2413237cc01b10c5156602094de8197008c2818207040a0dd40c287a31206085c1bb86e306fa0d941008203071e0e4449d8559019622b413a887b0b521be4823904f1e3a4de449787ad08ee1d8c826804111fd1be61c882070406081437c8f331e623ce44888605010a4b0c68787991e123324a9c8f368df30e3c1c88023007e24bc31c88ff127e1d8c32487410f3e554442986f89223080c1028f3126f23ce247fc02304ee080c1028639054a038ca9480a10106434a2d4c01d0b6616842d785a914e121ee102838f04020df449d85590722008c1038375030a1e8c481821706ca080c86c90551e7a020401f890f0f321e7c961876311fe4e1c43d864b10861ed444a80a0921f080410190551e7a554488848ad84e20f161be8365040e08042d08203040a416487390dd2226230c8828605010a4de468792c31fa61e6410d8cc921f9032e1be8503071e24ec2ac83910f46081c1028375030a240c100861b0e0a09d441f80cb078a02d4497483f86fa0d942d98207005a08041018205208e433486c90df0b8e53c486880471926134c86b40cb8402140c102861b04ea0df41b282030196415482d94f1209a1714461904f26f224bc44b92c32d2e219c828883f1159230e00e85b30b4216bc2d488c2819700742ff8201040a186c13a809906fa0d942d982070b4216bc10185a90b8e032c87290e929e24384664879925864de487188c388e62802065c37d0a0624ec2bc8207040a0dd40bb83770dc60d9401189070a66211c3c581a11a1e032c62d88c2920f1a0c5d88c92920724641c788dc91db155447648d3816a15da281c29f0a051e8e1038203040a0ddc1ba87332bf1140e46982a11302008c10382010406313c4ae85030bea39b472b8e97042e0b7449089371229091610b93290f460912469c2a10046157448180c711a6230448981e90c921d049c28c4f121d234e103802d0402006c4694903840e08144548387072222ac35a88a2920359dc13a48d5840e0814480455dae9e081c10083610aba0c4245ac35d040e080c47148a78192526a011c8a7052e008a458c1eb06b2009214ec1ed0e8a0a72340c1ed2d49144e2b892868047229c45a88b10a5a23542d9802d004616a42c085890886159c0e781d10812134c34087390a2523f62b3846891632354b1f829904021684101801b255e568c4a688b112b212a4a2b48fb99ee5bc470348f983b60a4a469c8d30286) (q (ReplayFast.packedGroup 6 0x1b141164de38c3236426efcc910df9361600f8d849bbb24dc2044dd98d1a4e5a6ebd605144e29aa6eac937080d374e66382249ba307bc0d94dcdaa6a0b326e5cd910e7d37261ae895b0db536f66de96f708525a826e3c937080537162d88c7b12b60d8a6e1cef723fe10a49344dc18d8a0d74b4d4dbfa74608aa6decf6f1ef210747074dbb9b0e49ca6dcc4f7189936d662684fb275d36ce3048db18dea16da6d7c3f90be136b6214841d239a475c26f91d09b4f00744914da38a72549a6cec4fb09f247ea6cdc4f109e613b49034d998bce10126cacea3236210748d14d918d9a1b242db454f8de6062c2a74d8d87fa00726c5c6130e7d3626369873e9b0f13ec27c920485c70b8c0de8429202d3616013815a9b071a3c9474d818daa1cfa6bfc08d01c135f6a868134814f579c0538ebf08223b3265ed61d1afa32f473c4d7d8822104c7404d7b922a1b6a6bacf9f2c8e3dd26b9c49f2eea568a4e0c9c1069e275a6b8d6310e665a6a6b7c6f12c6135b636286da99ff17b467f4d67842a00243478339192216da6b2c7330db53586af98d611c9210bc8494d618842108c72b41ad835a069c0f04d5da52610fa6acc32d2a11355636f86e10b9e24526a9c1130061353e07d80f903c132262ea8c88930b353c6a989850256260a6a9c1270252264a6a7c98d136a04944cf4d4ba71a54a22a4c6f30a91350e0ce87091529350601e87790ec6570a69ec11702b534b63e687609a4f527ca914859977612a45e145f98bf22162692d52915ae1d72690c03d260e028a68ec68f0599346630984688a8f151c2754d158e12188a689d0b10e1242b2688d70b0765343e379854e86e70dcc12f4d0d8dde064a683c08314d911760c5845d012d33f6856819b1e4933ee0c68cf7831200c2049c09308cd33be1a682170435338e48480fc99b3503cb3f4cd780e607a41ac94250d0122e615d88b899a710e44594ccf81ae0a4a663c06300be0782662c11f0d2a223a260c67b098125ee01d897a996b0b4c9b94cab8b924f82654c2e72a9131de27d884526de00ba637c027028531366268c6f206213d48034c6f89ba137c8084c4da05a40fa61bc09103c130d6362959e985703243239384982b07c49ec42918522597a0b3cc1502ce05a40b28fb282cf391c0b38e22982b5adc7294bfb8a525da2228c59108a12e7e2ca86a496bf199c97c4a83833226da536d3cb007e331a51eca4714da0e0c51e4a71850609d2504c67b2a4128060078c16932b272c4ca89e293e31c148e949e9842600549994981a79a08aa4bfc26d091125f61ab8353148119fe022867e879f011409a936f079d25ee07689fe92f31a942ca935892ef0b9cb9c496992d22b124b8c3e107be00542cc840492df197c1d58c4c92db15a49f748d99aea23624b4d66315592586a068a090706282a4afc6bd2c1122e61ad88b9198a0cfa4aeccc5055d256e35986ab0b6d2566af0921c92af044c183814292a719f42e187050bfe1a9443f92c30f722a5a260c10709ca13024a8d40f05a1253e20395a2929b1b0c36e494ba06649ec8054943893e126c0e885890a5a14a42034941a9f64b1c956493f8ade121249dc649004924de03295a8926b0374018492f838a05ca495c91f04b636ec2db4929816e02ac47541338d1257bc9cd400dabc24accbba40018002003409947958f2a0fc2493c6ef0e2d248e39c86da9243014469745e78bce5cc2463c8c71981007600e8c6e923f0074b2b46f3803a1bca0c5c01d03150ab600e82ac830700740c1491d803a5c5a48cc01d2e89245e00e93ce922b0074ba94913803a5d62488c01d2845243e00e977c921b0074a0f4175803a05d2162c01d0589242e00e958e92130074a4e4907803a5232481c01d2711240600e941c91ff00749dc41a3803a068a47ac01d269d23ce00e930c91e3007499a48ed803a4a5a475c01d253100c600e80308b6f00742db48e588e2530a016c5952555006e016801b0285238690b8e5691bf041433e94c891bb4194b668e4291b3002468d823719f513ae0ec873e881b13ac206451b8c92146a1f1c3ad07c523560f697788a07140c84048d386ba32d2467c691186d114e2e484529187173454148c1811627a245fc52916bd22ee23689f0915b1afcb9f48ab82262fea02bc05719b122a602b8d809147015c63b487b80ae3732431c0571b91214e02b8d2c9083015c6b6483f80ae34323dbc05719551e8e02b8dd08df3015c6d6464b80ae370a2d7c0571ba516a602b8d9a8b43015c6e340d7803a09dc01180d68b1b5afc424455983fa3552281c23b21e50df61bf968683030604b39421b83da1d9c3b587b10fb2225439183b2800f086c9fb80068437081c10280072776086c46f820106fa16a446c837f04d6238414f83b70a0615bc38989008a0723641bf88e10dae56221bec37d040e081400393bb0436237c15188f31176140cb1788e48a0717d403c88d486fb008c13b837d0b1a0a921bec21b1146081c10280072776237c0118203126e23742ac88ba8437081c10280072776086c2d088ab06fa140a2d4c02d003605122d0c29f0a07001c10382052776140c358820120cd16360038201040a18dc13a96770ade5c4438d421b81c6081c10280072776080410d85030b1a18dc13a96770ade04da2c6c0e30436008c2aec2770549140e28189230716) (ReplayFast.packedGroup 6 0x1b1496649318d621cecb18492da4f624c4276892c926349ec498894a8dfb5d7437e4d9b9b3631b2966c9032599346624484830a7e3462990cbf717720e3c55c52bf975e2f441c08ad0a21f4c8488792bf17bd4cfe1c6838b15894a7e94f8406a66b52b4b8e8b4892a32544b3f5331977a30141c78abc9bd337a4241532585ee5a12990d4f5221d4c6eb6996c6a62f13642798fbca61b4c3492f84db20854c3626c84f3205d3f3626c84f31f994c1e00386d9297a1afc360890ca5fb27342548bc682eb18dc0ba8674a5df1cd414948218746208285ad0b51f7e139c86052e38a565cea6ffcdff20dd4b66a1490a909c642ca916d23f228648b4462917ca59b16b447a52ad825604a450752a790ee19d2952d2a516622a241c78b528dfb1bf46c452a58b4e2f441c88aae8b4f0e2c2d341d983b206c2516ca2d1826279c2548c20a53f4da42f35023928e4aca42ad0ad204648b48a18855249943760ea90dca0db41b42c34657893a212432b958687370e6caf04de38e72378a6dcc2cf2c6e566a6dac04527bd045e08b95f0989b36d462684f91b714a661b192978d8a1b622d6c2210b59362e6c592969897183c2304279ab6216ac13c45478a8e312a94bca2306b22cc2763c11b022e3b1c165527f8c1e119a939c6fd07f928b64f38c211792304c3a288a686930d5c1a98349145946962b393eea1f357648d290f8a4af294c5a181251579362e1ab83531485183e3078d8aa4ab3464ad6977aa46b04940b8521f92162122309c60f0c26360290ec539099d352e2ff8d4a904305344104b4b967e2d2c5a8521783de4f62907c2e105ee41ba852c97d214a2cba8fdc21d102547e6bbd8dbea3e722b4481904ea3a31dfc47346118c2a18446c451cfaef60d8a8e6c35306ae291a8e5c3a90d8a32428e1c5992a5546de31e8d7aa34b5764ad284f724e1372e1d48dcaa0673e4c0cc9022946b0d641a68a348def593423284630dee36227cecf9d033240ca8d1c0d3194143ae12b90ea920f1b1448351858e12067cba1514fa8fe189a8a6d1fd206a13ec935513b81a617c447a5115a22a548a88bc947095e548a6a0c1991a81445625795269b47120c6d1848891fb23f4244511389ba495a888c96907122e461c78b90a21f2a9c56e83831565441648584a0a2071ccc39a85f0a1ff0104ab144818a8a14ec240433b85760cea87cd20b09f2480a879c56721e34da47e750eb844216da874d2db12b359fc4ac4c698b5631a2872c2f505ba3fc2871c743114d1d5e442875729f5437e17b9428a1bb073c0d8497b884625ea5afc5bb16bd2a0e17a8a8292a70b844a9412f89ca04ba651c6eb19450ab600382ac9b3b13cc6ce4c77808a31da86cc5c71625435e345895092ef13ec4bb40cb8c2e032a83ec04f2ad11bd637a907ca0db0134836495d86be2572405c4731015434e25493f49e3b1a4c78e50d18a7211ac2cd8467004e16742694fcf842a3f3a410c1e31041287650e973a93ff00ec4ff40f7830a03da380c5bf0e0121761df885c858b081c1624907ac5a241a866d2b32bc1402617a82f72001379e07081e09b3713a46f34c6da012366c6365009a3f6480427c900891fb23f42414de789de379a065c0950195416698d9058a14b0d645105095867e58b44764ded97220e245e2433b9bda080c19d4db989c236e48fc5093803e4cca840cbdf07222aca488d62d122141fe16c834706aa28ba5cdc35912c22e6a83ec2c306ed41ce661944525fd4166521834d14612426003890896f32de45264b9b86b2416451f4b2385820dd21e3c3c716450df61be8b9aa0cf0e045d24db5a75e36d49e08c4ca0cb2a1c597838f169141661c08df2a0ab02248275053a0de42a485088c520c1414632a96fca09f24546f2870d0e7d41366639332a0971a2418c50478e0a3b9a0ecc18703b140fe0f383b28fef578482b46358fee18d4b565039827204ec01848a5a22e22948878231217d377e20b8ece83b3076427581851bbd40b60a6902ca06307bc05980fca05b05cc1f5877c90f321e497c470180821c02815c64f0ca23712805d07d237e08fc75350078c9e19444ad89229ff308541138fcf80124e8a7e4d4bd11431abc4504f3d8bce3752224c3bf08913ce633a93532b5925664ac86029e6708fc11891029e6343ac11c8e9c8a9f1074727454383ea03f21fdc3f907f6153a0c5c18b0a9506362d2818d0a8600c40c493689e3f075404b88ec9dd71b4c7754f1d86e2046c1684f0986f6062468e8376831f1becb0a418d831e063437e4f0786324f641684b7986a22de2778cea9238608fc83f4dd181664a0c6e84eeb9922256a6eed283266e4d0c6ee4e41842e4ea26d7ce4115f51b2e3658dae9d8f0e9c0f04ec3800e007438b4eb18cea1cd4b6f4e918e7a19d273fcfdd22aa13e48a74e79ad7a39a6734842f0846467a734ce9d08423aaa72fc10f2c493936b738e4c9c9710bc7254e5d882e106472b4b5796ae3974912842f1d99397620b84191e01390610b8b7a9c07001c0184dff8cfa42ca1b7c36f1b0137ee85f82411ca537de11382250b32547a6f9c961142937c603481829bdf5d7434783189bdb364419f4deb80a25caa6f4c4890ace549a363cd9106851436286873e89971b1c26594a69bcf366c81f4db1874e1cfc9928db09bc71ccc6f14de5922a1b62116d3d10db6))) (q (ReplayFast.packedGroup 6 0x16121e4d499132a0f2459583c3000e0994138863d0e321ccc39a87370dd623c4378959b2ae217c401091d723eb14b42948402a3af5bb4889cf3505492cae4ca83c904ca09bc13882ff00aa2cac8895141999e0a92889c51906ba14b42c393ef039a0a9467395a3221e4cec16092ef06f5339e5be8c03177a294c9ee89dc9657265417f83c904ca09c438c87350b0e4fbc0e882a505264cec21f95a314a62af467389dc932b52641329271132a0f248874a2d8d1a4e724cac3c904ca09bc138863d0c8226540a0826b1699265638c86ef000e23c439b8733068a0c642638939222649fc8a0852d0a52265414b91d71459265615282252dda100c89d43c9a9320f22206d72723e90f2613283c9278e4f049e143c987920994138840d132a1614b2d8141039a0a9494a810b12c2339c83249958282313434890f90a5a2cac2fa9334881b16041378319079209944ca840d0a5a14a4a6593f124e249629b3d76b212d47d68fa84df241549c6b3d8374881b2654137831912720f24132940f0a5a14a4206939d27e249664b0807924e110362d2840727de2aa420692710aa217d492c527192d2156c833d0671789496627a8ebc932b09bc18c89950a52532c862d36d212208fc40a5091a18a5d9c848499584de0c6449c83c904ca503c1ae852d0a5226542d2939d27de10349b64995845639aa40ad2712406138c92c440d92c201e4039899487931c6437783c92cfe174c62643c98e321bbc31e800711e209941e487370e6a0d8c0a09367189a0a9440a85292cb50f2638c86ef0c7a001c47886eb0c5a1904132826f04e20c649d2840d27e20f248a084c708cd450649c87350e6645029f8d6f51d6e137c760440d8e321bac377826f06324e9431e800711e21cd4399864104ca09c4206936d098e24e46129141a22614b429491410be2100cb7691d7054945061128297051235ccbb05113a6ce4fbc15243c98792444c27a9140a2270f248899200a4b70a4c152520798462f241c18ba6917b294c03989dc8d23503cb3f8690881b22f4206920709ae496a348c37706ea1a44af753eba47e493427191e8a7c3061c2a553c786ba4f1a353c0070dea0dd448186a6a7bf54c478e53dd8296335a9e7c93904494f360398c2ea793137c8f253c785fe3364626448189024e929e1c14118994f06b3f940f26793c761138dd31e3a3f3a82dce5b219208e482d53b985ba0bdc8c893b1847e3a6a9d7c4f509ba42f29c3ce5b05c239129b2c6d726894bbe06b92eea65f2d4c5448389164d4c967e182f921914a9e2669637102930561d2933f182a483ea07857696db1f341cc4af395e6085c5b6418d800e0ddc1ba818d1b6547c690796688127182c0494ec79d8e0b328ebcf35252632ca8a0c4df23e1336666c94eaa09759fc82584d2a1874c9485982f91f753cae70382411e55295e52b86209a1b089c7e786f1042a002411382251ba63f3c00f80211a1941fe11d824121851bceb8093bf205e138c8064551abba5b148eb841d2415077e37985508323075c0ef8f3c831f064425782c1031d064e94f801f0042064a61bd12d22824522046c08d186d3bd636195ea9b4f4d942014d758a5a1112471cd7511c638742128e0e91c7109c2188f788c6b15bc31a4235a75e3bd44718c450d8a054436d951d0d16369c1398ef5275e31140e7932f02aa0754af683a9046a4a9c9c395a321493bd611a93af05420d225b7c6c11de90b6616c907f14820d2c5b74da79b4e4c5211ad05704de415c73c826d04c208d26d3c0070c9e19446d348a1800e1aa445053afa7522d9e1379056945728ac1ac835116cd4ea60039007a00e19d21ffc15707fd4e8e6458705190d4e8669a886ca71b17fc58b50f59c6e13ec77c50cd835e505a1ffc0dd07fd4196b3e968b132d3cc693d90649b4317fc6d04a57a5e60f4211ac66321ea08d479890cd0b8a295c6284175800e05d278fc1db1e3d023e04781e08f4f1e9c9bc53898e2e249cb894db18be236c29c3c675087e24dc43b53758076011c7234d2b8b8a34ac9b0536f8c5635528cfd6ff06ee0b041bd803103aa075c0345079a33e3a7411f9078a38f0a64af04da59b4a49f287acead21ea08e48e3536391c60d229afcac917920e045d34b178b8e2c5c97542db9d5e0bec71542d785ae0bc416d8e4485af3a6c16b8e5aa69f04e40d152db80ce24428fec015080d37ce136831a92c325846f98a4d070228fa5bcc741185528d651a8b78a3cf3f3c82651cb83ea5bea805d775201546c663d86749e4338347b6823f1e41449e2988756a01757b420095af0bd60d0279ac65f1e693bd636184069bf7479c6fd8ef508423ae26fdc42f084647f21a6d00b1bf608f41a64f3581be0a4a11acf352c56090411a8f3e9e633cc48cf4939802a5e5219ecd9106791836306932f239624e463550cf83a21962866d1271cea08e48674f359eda383411c8f34a0f70e6c22146a783ae0a4a0c9c193126d0fee1fd93a48d431a9c2c786a0962b43349d54a1ba3623a8c11f907a869b08ec77a434986922c5450f834d14352c561ac8351162914469a8850fa5b64a4c28785110bda427a9a6c117059d4d0e485849aa67f31ac168859d2d0109761bb837904ba33da966d68d17a142061bf838d175d0f0e1e19081166949ee99f8bc507222ab213ec0c7042e09f43da87809297) (q (ReplayFast.packedGroup 6 0xce01986d7268a09c401983c9086618bc36b85cf04ca128c6fd850d04e64dec9c984810785143636b840f0112001c18086ab2e1a16042c48567039a0dd437e44a380660f2436b8265094609cc9bd84452669128e251827100660f24219862f0dae1b4c003826506021aac4ad85892926159c0e682a506ea49ca251c03309331b5c2c044338da6204c69c8c90879300cc36b82e38e261602044c1090112109c2128c828327154417b9086806700cc9a28c6e832307a448d4119a772416a066c8cf03223cf429e8118806735d406680330792099413782710daa284424c8c6f074a0ed414f8c910a52128cad195e105c64ffc2b3814103261a4447542e3ab4658346b083a5238610042038dd5002a008403095870866305424f873506ee0b8c0ca87a685c70b8c99744a3874a151c25193ff02821c4434893c104d652a2251c3a50a8e31a459f88e52c2e050494786b50a1a128a472d3c1273a09aa2a3c007044e0894af096fd1e3a374c2cc85a5002a008402f8547086629fc9a1826b16822d0c61b8b47095226ba3d3d2ef1a7623ec9dc87a68e230504472466d870e2e7224cc0cd006652e41e487110c5a190401980cd0daa35d4132826f04e2360463783b5053e5bf4649866d093214a49fb856902320504475961699275bf49fb95a302822cfc13593c12c2d31be01980cd06c5284614a8362932b41d482482391c8914369dc905b05c2143427190708ae710b420f842b1d79033694b8d75075209942b98529019a568c9a88f350802369cb9940cd806615cc14a83c91aea03342b893f7051b284459f40cd806615cc14a8529079215fc6ba83a902821b54798826f0c8215a4650828b051a04640668bee835706ac0d281e08ae70d7c1e48d75006609941378271054a038c2a196ed01a247d4ad185731e6206542b8899514232ee41c68bf68ae735d413882a52dda150c06891f52b464a0c1e4803304ca09bc32085732722050459f90c32d560e145ce48eb91f6515c06693af14223f2c0cc8079084238ea472c0cd168630141c88abc8cdb1c4465085e70cc1157600b8c6e80670d84019450d9d124384118906a8497398c1198ebc82df4e9429d850d145900ce1e4826504de09c430d803302de2394238855d11d60b4c1a282a504ee4acc1258bbd18062fe44ee81ed0c8e19b2125c8e31ac2583469d92ef16ea4bac04087990f3e1e74961876310c22214127824b29be478c2ca8cca91cb0f240b7803304ca239439d88c32906481a472c8eb054a001c0b788e491d705bca49455d888a05be01983c904ca09bc138852d02de190423882d30ae24cc4ad18d612c1a34ec97792eb16ea443c3cc879f06ca4b0c3b188eb001a59542ae938a91d7038c14b95e12a5259520b7c52d00660f240038271192623ac8e1816f054a0eac2bf8bef2b46576c82e93d9240d324e01983c904ca23ac461c8c30aed23ae1e480330a5a1c4447582a5075614641ae86d51b0214a467383fd0cbe574a475c3c904e21b548d148c3a81e443a019c3c9000e0994137835d0066428c47581390276230c15283ab11ca4174b9291c30b62575c66748eb806623ac31f862f123f001c6f248eb84de09941ae8033214635d400388c3054a0eac472873b0b621cfc361906291cb0eac31e862d23e5230e0199492890314844b04033879200cc2b884808f4f5c7c97546f3923a40c2240c033123e1b541ae83c904ca09bc1388c69031a0a94240831919b25b5437982391faa0a2c2bf81d88903247c138826f04ca0f246ba803318d2470c0c682a507560b4c00382ff034a04ec461905d2bae576c79a95a30902516c4724481800e025c475939d20a62fb20c6c00702df07bc48e80fc8067247c6ba835d0792099413782711bba18fc317816f211211c415292b306ba0b4c17f893900661a9c294856723ea532cad18c3722224962019c47107560b4c115828b051235cc6df85a5090243cc1b2818d00661e9c97792eb2852324c3cc92c326f239dc11f913482df0d7499b928302de422618c8cd91bdb4c6cb6a823f0de505be28c835d068a048417f893906ea14a42b3929f2b4625a4554896103c62dfc0b7877f0fae2aac6f64ddd8792247c36a8d7506ba099413785770a5215fca078ddd054a0eac648864320c60c64a389088a0c7470c49c840720c537768e182711bba418ead19320923f1b541ae83c904ca09bc48f90632111247e388863d0daa001c13882ff23460a941d583fd11ea247cb2085290ad2532a880c23918b93b4e76982312201077e8e194e903bd34de2e58d3725d5468e99b91a28e0303b438050a38632336420d505d83564172831c2150012468c650828b054941760d288c303c1414e5fa89db095230da462c8c50842108c76b48c5a45e10a476848c3923a244c15247cf8f9e0e5a3d3d05d118a230c85187a707a1324e8b08c9323b530de61b92d920a6458c8f28d3b25de418a844c31919b20332462d06b2112231484650a3a146138c853528fa8e64a3c349c69329050dc60f0837126994f1e4768342a7871bbc65853af95b612ac4cf536783323e8a977c8c30b961704905525993c630442548bfca3af12a45ed466d895219b24cac995167d43c68789332a12342449d7936687934fb41e44b2b847e4fc24cacdbd210e154465e80810b9626da1e4c3c90b011bae1ba85f1839a) (ReplayFast.packedGroup 6 0x1592634cf031c760bec72b44bb800e0de425d904886fb37941be906e953f42049664a1b9f2e0664813445b88b616da4c0d13701023dea1e6c5bf0799230e0f581ed131921de7ea8d1c82ab1ce4301834302aa21da40ac1991c29204eaca8a0a87fb13848cc401d803a24541fe449d8872127236ec4d71f791b2e1ba8d1719ed196654f90cc851f0a3c6bf460d92c201cc4e441df8cb218340ef8639006611dc24c46598c1a077c31c80330be211dca4c460d989e183429681df04de099432c82990c6e18ac22195e10ce6001c36e830112b61b2ca2493930b0207341ba88a512c2230c28e8acb1a062f2a36ec36304e61a1cbbd46598da6001c1528d8d07565aec665460d83be17c4319852d0c1318ac48f458598d23142206c40d1029077e0ef862f20ce173c00389150dbd077e00381df0a5a4dba0efc6dd20ce1ac42e7826f04e20994409860920fe18341d58d9b03be19643f680150b0a30e46df90ce8cb30994138826f0dba419c83f860d03be1ac41d58d9b1026470c2c28c3903a2260432c41df8d620eac6cd83111026470c2e7800703be1fb400c8c39267e435c6c885768fef286c3fb8ee3047a393a3fbc241047642ba0efc3112386001c77a8c3909a2260432c81d70ae6077a306c3110d62204c30485cf2d020a941d2860d1b3600643f687f6a0ff1b7483386b104de4fa483f83a5052a366c3fb507f8dba419c35893e9054a0eac6cd84449de33bc483f8efb047a395236ec3b70db91b7e29686de8dbb1b74851864104de18e415283ab04e65d7414590568dbb001c851863f0c5e245429686dca14714b483385cf000e4dbc8fd862d122a1b7a6c6c00723f60a94316870d1b19419e29686e09b37204c3688c9093833b8485190ac931f27044c74d678c5a46da45ac8b51acd24b628c8d9a9227001c489465d8a3224b22d6c65d0b59241e1ae8906a05b017c8334dc98162485a6a9c2071aa536ce28f902c899716742654795877a1e526b3c6c51b9124ae1038d669197232c49548df85ce237a50ec52b1439305660a859d273936466d9948291f302f4b124341857e36441a0890311f1476e0cf819d1e1d474604094df2702093a8d0ce15223308fc7ca5033830606da6fdcdfb206543ce0f981b6a047044c81150c5a3764682811d5cd0d260b22804c57103712cae78f833e8e2b42448628b2b081915a68118f3482370b34165811b2721024e2b48714811f024c0478c249be34a1c9458df1036d3cce2d286c92c65068e10a800903452d4e5a98b3107062c9a794cf2905d20bb41758fc69e53402484282f91f6531a6020955a8fef1fdc2204b619b660dea51fd3f126d9077e0ef857693473e8c794823f1c35267602792d087b30f6442aceed1ca208cc73347a79c9a3b4c79983d88be317c49ff85f10066174447b83de8d5b28a428e8b608be309941378271006617442f890f308da11dc32085810b0e4abc29481d1002a014483a91f5068a0a9413b86ad10aa37ec3d3870720c51ab64ce86ad18d24eca4ced07124b2284451f838f09522eea356c6ad133a12944d1511192d22aa425589c9ad1e270c4e48381134943ce2f89013a82600ca634c42f0832404c0ce9220942729cc509838f1495190e1c789ca8be335cc2968033222200cc87982650ba2190c2f880330ba243cc634826f06ba44628d1d2fd179d44663f6801900a25a42888c4770b01440e3a283b311de1f5c0e291d08be3503ca1b85770be143ce29680330ba218b448f50f1a62e42f426d8fc6a14708fc924508984de515a83ac49f093a196c20340dda566578406e46ad894e1ab24f7c9f9094a27ba838c999158612a455d47a78f4e2b12835cfbb2152139c8594c15a996061c60a5067851e08924d1c9a313ae0e3c5015063a1663b9c11f9250a0bb3b74854823f2481414e00c888f911e16949735049a20616da818c1991f293f561d382c89f97067c7924dc7ab32371a78ecc3702153a2e49b91f4926b104474547a7926a2692240c4810f4e10842118f029e0f401481284291c653bae0e885869bf706740cf8f129bcf3be42718ee89227244c2b94de585ea0b747f44ddd802e084a6eacab917de155c5f9416f8d1a05ba6d3c1f30ae251926b9c52d253134e6a33950e9a1f00ec0228e2299cf0b4c99a4a2d89a228b418c4ccf835624e2665d1c31dd500c605580b70061324e10a8009269d31be1969536986f012493e880502220dd2592cb25165e0e045434b95966a2e541c28ab281bb127424d80dd2db130569ce94cb0b4a343a5c8ccc721e12d0666383331bcd0f0e1e1810b0d22313253fcd17278d15ce0eb81d10361050e2ae814311da044c1a143719bf615cc1b8842508623ad21b8c57323d6109c7714331865e0cc41b884eb03c124d65708ab7053a2b62475c8eb126928dea548a372cea2b1251bc391070a2e924b4c96920ce28dc5c84a3f93960e3c4cc4a3786ca0e244b44a11978630444d7c38f158524d617b891b9e0608c488c48eb85ee239611f82331ce1046608c93b905c24e1c824823920e91e9e760842f24151c4651b837f071a28fa1f1c37702150f1e1198e2486fb0b7c7dd410b878e042c1f1837c8d57598459d43c787c60f1c085418183023c1a2a3c0d9126914365988aaf070a2e4a251c37f1545120692891ef08523b9a219c11718d50f265dc838b1571)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410a7b2d3431ec946e61378fc6a35714a4b9d519d80b6544ca595199842a0024a81805f00c606b223ec47d0cb11146963874900b6123422883f09aff4d4479a97211afd464e1b38e84a18b464c86291c4a327464c8dc84e32339464e8dd84df233146461b3824c87ab219c43792c30fd2094400183d4933b26741ba4e918e661ce440641bb9d220e9c1d281bb016202d42864e9184e23a428c1cdfd0e0a37e28b7c263287a0a5412f50b7a6e655cc17e8b5e933b0e9c0e681d7030a2672827c3032a89408e020955c9f830674799c4f718cb0114632813498ff04c49e994c48dbb1b7463f4d85a5fe020ca704d67830a408c1ba4d0384c60dea603d1f7241a139c8074bad9d5e0b947434acd8b921a9252ac04514aa3d4c7d58acd1f312956022870509f600bc68187e70fca218443586a50b2a19f430f86671eb51a3e52a900e86631a3c1984bab85ba50a25d4cc7b209d2dae9a386e095af020401e810503322b5ca9e4acd8bfe4b42552d1b31ece46d47fb8cf523552a2685b84db1f81249e15f8f328dc71c149a7451b9b0a023219ac7331f9e0cd2286c1370a1a0e045b5450d9476301c95f850d1512460c28d866b8c6e404a28dc13716d60e0460392bf0a1a460c5ce80790d62024c5d587170dc64d7c290867117f62ea20bfc1df282504de54481371336283c9af962f1572148455781eb05462eb43a2850d068a0d7454d814b251e01e4a1241378a1a301c95f8175155e04dc1ac8a0e826f2abc5d68aa50a1a301c95f80e3026e17d40bf41378a361a04a728137158d146e07184ab02ff45bc55c41378d621f6443987db0fa6146c3358a7b0c364acc09b8927088e154c0bf8acc964f01e40f587450bea5c2c9474a89980e4afc2868d71180e4afc28686b1000e359a286c50d164e2a941bf8a88964f0e041c58b2696d7301c95f8aaf17260e145988b6b1772460eb17916f8a5a077c4984b6b881645bc5578b93070a2cc460392bf026e154c358935f0f0e024c5e696bb1b822fec5b5516f980e4afc5578b93070a2cc435880070c6e18f4316891520261b6a338c14d03c6155c96681270ce12dae5e58519118e2daa603cc072cd62aba603c38f180d45769bf8c7b23f1074e2c481d327264d1431b8577296a001c319862b122a4c0431b86fb06e225a2655c4fb1955447e38386a0a0ef09b40dc4b5fa3222d7c9d890769feb0d741574f6587a21ea43f24e9b81fe05125afd1911d362d7c120915c96bf09bc5af467f82ca13c4213867e96bf464c8c885bb16be45bc130826d223e3d942ff804125a2460a5afd19126e60c2413682611fea3d9488f803d0332537c3b2887116be460a3d4c0810f521d7c43594d9014a0e245894ef9a4023c0c76084251df148069008427085249aa900d20b086248029a7d4db06ce4d363d587cd072d4d0e02280411e354cfe1518c20845f08bc340510d8aba4432494c0071252437200ec62d0c7a001c6bd870d003a0a92997c01907c14c5e7198e151dce33d477252fd8c82504a92dc26324b545061309140a5df02f405b87ec81df07b407752e7928e4a4424f4b419682374a8fec3df07c216648fe4cb39afe32ca6f8c0071be14b66a6f944516253b1e09d805486630cc4763508d8b3a1664abd46dda11a13c436e508da11a136c7da52d18cce108452b4a098782282264dc52d0dbe326c48a52cd82f24ef242cc85913954b2e0d78e5e9afb19f40828d7ca5330504810528f86b20eca943c14d0a3e51d2939c14d0a3e5be2920c529268948ce77384fb1c650fae064934b07d61d9a916d72f2665489e17394c484a317fc12852218e0a3df290dc00712b52c661a783551631485e24d84a103b6023a8fdc2e72b89142e285815aa3cb2fd44ed84a917d946be5fc84a913b9427631b803286df0dbc1684335866a089a6d6ca3f1b5a1032848c67d1a6d41fe11c961a91bf41fc90691e1201e45b489b83bf0c0a0d9c46f41b783de06dc09c813b121141b6506838f14813e766f28e8f22fe10a48b14f159e2a3e72764d62f20d937362cc859d1b9902ce05983b899c3338484e43b983de0ee2293cec91f29102620285270811412672b81651f853bee6f291629d9342bc8f2924e9bbf377c21784171d91377e91084191df5366e6cd842f1bbd366e91384191e0533de7739251083a486a0adc06502b52dfe1968ec694ab06647bd4a2f96fe29540a78a2e921324240d544a39e624e6c2514b258bce101a251cb2520920e2c2514c9189b23ada479ca3f04764242389c5c719ed196e8be91af05aa48b230ac6d1192223cc6cd865b0e1a2032275c23d04763af21b9c7131acd024604884eb0c2a0dca480c40308020054b9143c987922cfa1ffc3ff120147ce041977ea3cb341c91751e3a46642e47cd845724b946de2ff8da8a1af240407e50cf95a6432418950cda366432e7728241249d43262ea881696c3001c5b050c7a33a17947fd50a386ca5532840caeb20ff41fc90585c3241141fe2dd85bd24194126b388aac99974b2c6654da98b8636a27ead38705ba0bdc74d4de59bca3a5c2108e889bcb10bc211916a9b233b9c72782e51d1d3636904842f1d7d0bc68ca908705e215425a2d0e5168935fe9a882931e6a597268ec5c92a7d340e7a78fab12a63d8267bccf7218e170c8644cf78b8216f42dd90ca99971bd42db45658336) (ReplayFast.packedGroup 6 0x2c843f087eb0fce1f943dc877b10c221ac0cc8b9f16be3eb408286670c460e245da92d0973f108402284fb199a3f943338705173e34aa40ac8152a1e1f9c43087eb0ef61f843dc81991f323fb47ad4ff1a76e40c484090290fc21fac3f387b90ef621840cc8f611f563fb627d8ccc9fd306740cc8fa499031c1433e86a51902220a786c1052a2d237e1858fe911be09b47be48df8ab23fa40ce826f0616420417e88df22d23d548b1916b1d1245b423986670e0a45842fe861d10ce1d2496382ab22be3c34245977504724382786d51b04ce447246fc5591fd20674137830b05fa0c247f68f0d240a482434790fd08e600348ea85e104c2237a786cfe905a609b41308f0c9fdf07fc9824fed8cfa07fc2ac819d04de0c2c8408fed1d763ad475f8ebd1c1e11cc33387050bc63acc1df85fd10ae219c30e4fed8ab20674137830b05fa0c247f6920524121a3c23985e304ce237a7f6c559033a09bc18590810e0a08e49018feb9ef211cc8ef903304ce44d27f4c1990ab13f9e3bd8765025a498c0094fe583323d8a7f1c26122713f7e4bb8d7d006e3afc4a982611ced3f760ce93669fb33d740b28e0a9fa719f49f34f11807a3c42577c0ed15dd3dbe6dd83cf24093d967d287051f4d3c66a6b86a09e2300dc0228e0e9e1b42dc7a14f0b8b8a3d926cec2a504c20a4a0d8c1f103611b8e8ea91290dc63dba636c1991ee124b66368d9d125a13dc9334f0784c2455a739c19d03323e9a4bcc7050b8625e26d4c8690b2a36a2696c199007a041433e8367257604d268ec199204533362e481050cfa333263bce772c1a3a1463b8e7292f701dc4e4402f9a3a00ba2c9d76d13311566137835d0b260c2c1848dcf05fa0b4c7f990411c7a19f42de897b1e0e09b41308f191fbe00d41b393a71a5a156481e846b20393c1e2f085e3202a4a4c7e9497b86160c246e78593201e41042de8e3d04da09844bd8f18913716f444d4d2d8e0e067caaf8d2d072d25ee7ef808112f6409a44dc70709ea226a713cf0721b63c1c217904296a74e8431148698b861a9487b937c8b27164c18583091b9e0bf416982610e0a21a4311886d10c2389c5a98fdc9c4f21b44308705216e2d4c7f8486990d242dc7f886671fd121a67ed86671fb9164e18583091b9e1c142e182d30b2a189443688610d42165418583091b9e170c38282fd04da19f4786862510de1d8c2c988691fc6014c2ec83e71fde3fa40cf8fc51c5121a62ca830b0612373c2e1870505fa09b433e8f0d0c4a21bc3f4867b1fd619dc2c9804108a613bc1e88fef1fda0ac42848e271fc9164e136830b0612373c38285c305fa164c43485950cfa18947868fe71fc621bc0418d5100821d8c3f480a107a2129c7f44e27882638a2434c3090616373c17e82d31c4e21a47f34e279c4e0c241858dcf0e0a170c16993a12b79389e184830b1b9e1c1413685930b863c448019005259e21bc3b194f91c59164e136830b0612373c38285c305a6164c85b8fd90bfa09847138f0b0c4a21bc3b194f91fb53f66169830b0612373c2c98869a16e09847ec459384c20c2417e8fe70616373c2e187050bfa406c18482fd0616373c2e187050c4a21a43a6886d10c20b4c85e85930b862b4caab8fe8a17b1c142e1869ea16f1c142e185ff1626219c7fdd2c30f723fea80dcff120363f74819c3670a6d40a6211888a9ff719f454b4fc788d6445a44dc6a521ee226a7dcce3d1d323c1463b8ebe9e132a1c510812716851e4e1d1879326511fb69fb96aa86670ccc6e947b3a0523eec01b8e4e8ee757d43d9475fa6e610fa3adc35d188901ee01a812d0eea1dcc3af875b1f7201ea13cd0d10fda005c00c8278800b00149754ec982ca04c274fc1050cfa544244fc2f9020a19f444f4d83820e0be49788c7492a3047c196869512a1117638286a0805300a422e44cb8b56132a455c8ab1b0539762e292fe996707ac94745578aae4b3262fc0df19652cae0fa8ec88cd719043354b2380be317a0c4c18916450a3e02f828e8f4f014c3d34341800e467a103c20706810f6602983d892970ea44a54a7fac5a2caa0a1c00714fd006e00d814294af171452b4b9b874e3c2222ec01f08b916ce1d68b9a899716cc2654e4b800e40ca6f3d6b51bcd2d4e2de869e831f51640c7425d800e097232bc1d70cad081610290ea953f2a7c5a94d9b8ade5c6267bc1f52d112386028929c83cf078c0f281e7130d153e6cd8cf68833238420c8e5d1c9510662a79098882f105c8d384191d55105e20b842f1d3d3dae26f8e3489c35bac7b58fc709c242f27b5c4df09f23ef24a4d1db1ed606647fd466b8cd6077c14f826504e24fdc94193910a1919ae33589490c7a18b46bd90b70d624fdc1e450b78542404c1db4661852a2bea303c6070cc141160ef9352a08738ec2108e2ca05300e40218e32a0230d841524f1b84723eba71fce3f215e16fc8454e3f8b8217348f54c2d9c7e1d143a18c2c9c7f2f3c3a08bd09b9f46e48228dcf202240a42e291bb1c7e222c3f5876520863f1c1368f1b26b64802821ce3f047e410a800c52f2efd3f8629889409b9f38fc8218dcf1fc209bc8224fe1a0864afc78d8fe1048240027f0c23f1f8e098485b8fe106ce471295fd04304da373a43cc5c510f149aea2292f8a40309847f051b99c7e410c11f91b8a38b4e0c81451bb8842)) (q (ReplayFast.packedGroup 6 0x21842f185e129e631d47048e111c32334c70b413182061c142de82fd02623d6c7c39033256104c608187050b7a02cc2ac82fd05a6199c2588f590bfa1874433886f0e921de41558f5708723d747ec84f3026112c62ac81030166102c1698c770e0a199c311886f103212c2265c0ed20e508162ac8f1104de0c2c840810301660bf416982051eaa3de47078f7b1eee1c1497a8d7d1ee613cc7ba8483087e142490e82b1047200842d295771e6d08162ac80b3081609bc17e830b06120b4c1028fb9240a45b42418105088a10fc8f680ed0996348233cc7b923f5132e0848c070a72142465884cd243a16ac01388fd092a3602102c10305fa0b4c1028ebd0cf247aa128c5fd01064d64a228c16840b09bc18590810ab23c44081870525b233d408480b30906111421f8489176a3adc73b8da30a72142424a8cb11b01040e137855905fa0c2c5af8103006e08141368251241a3df40cc8c6084a30b4c185855904de0bf45af81ff020a040c102908104da02cc2058b210fd6132c3b283bb006e1f8c0cc8fe701023c1c7e282508fc72c843f1874d006e3eb446f8f9889971d947d581991f8a4942102c26f06160814265826d1f59132e137830b040a494c2ac826f061608140cc810305fa2d7c08280b308160b4c076807b02ca49b421c9229077a016c56b8f06840b1564081830b016620540cc826d1ce63eac235820504723d02102c30b1f1a3e642ec805305fa2d7ca99886725861d2404282ab1ea63e1421c80672bc24a4c58a8cff04aa132c102481584da20542ac8103006e0bf41858b5f04c227742358fa71aee454a4eecae113ba20542ac8103006e0bf41858b5f04de09844d28b9f01da35dc8aa913f0b7641ca5cfcfab1ea63d942dd92f908d6219c7c692c301092b864ee8559020600dc17e830b16be0b4c13089a50c4621bc43887630fa23f141cb83671ea527762ac8103006e0bf41858b5f04c2269433389dd1f5526967cc8d77229120562ac8103006e0bf41858b5f020a09bc18482d30aa61c2438e881504da06e456e8261134a199c7d58d771cfd269601b8ae10c460a8c43789a50ef2333240ac26d06161564081803705fa2d7c128cf991aee2e7a081c30b04de3c1417e8b5f0ab209b4710803d0332040a059c30b102a09440598c471a5709b47104c47861609bc782855905fa2d7c01e81039aee098474240b38616094408180b315a647ba059c0b3020609441858ad3241527766bb915481672b4c185826f102a040c128842f13ba02cc9068667188e0944081826f061648342ac803705fa2d7c40a80bd1efa31866bb8fe2988f0c2c56182a3133203b4136922093bb59e4623867515a62b0c333920c816710bc1288103102a0c2c1848ac50166278c0768ad3017a3df2128cad304a11e36218816514b509462ac89dd006e1e3412885bd0206205417e82d30e0a318469591631afa13e48f4847323b240cc133912c9a571e3438282510cce188c1698559102a09443c689dd0e0a09bc18583091a5621bc3bc842f0aa613e438e8131158a02cc03989e29a570bf408182d3102a09443c689dd18c234ac8b48705085e15bc05e8ac49a57199c2de87050cfa2d4a63bc105006e31dc666c073025931de33e87050b7a1de4443869e98c31e34382855913ba0944081881504de0c242448bb51ee210bc2b78ac50166278c0398a5a976b00dc2de870525b22a8c130912c9547199c6a48fc493bb1e341288103102a156417e830b15a63ad474487050cce188c43387b923f60d9c1308c768f1b2b4c081826f1d7e09448f6842f102a0c243c68abd0166277407692a28f1b040c1378ebf04a247b4217878d0e0e1bfc1858309180e2a8c1b0896904c21a42551c26f02060b4c18585591d7e47b4217881505fa45b408285711edd22ce11c90fc8f1b09442de8103102a09bc2ac82fd06160c241698ad323da3afc8b6842f006e4bd46be91f709f236ec3c6856f158a02cc4f180ed04ce3dea3c6d1370d220d9c5518c4717490946081826f04a22b4c9044251820609445698ebc8d47098474042518b86040c40a855905fa0b4c12884f915a6480c8b591eb0e0a3fac33cd16b0cfa1c142e18fc508bb34d43b042518ab200dc2e18103102a0bf416982510e0a35f2128cad322d5040e40a826f0ab20bf4169825109f64b943f587e70ef62184422810308ba463a081c2fd0ab2094440a92e50fd61dec42283c509f60b4c02281350206040409892df0fce21843f0874904de0c2c5758bb523023a646b191870cfe05848c4823921ce22cc8b994b3299a123c3c6882f0a0a19e43514bb58ab2094497287478fca21ac3f3886109f60b4c4bc42518ab20bf41858b5f020a0114169881504de2bac1e5848116421fac3b287e10e924b0c6da84e51e6607fc1dd830904a22ed49298fb91c023dbc6309261199a48a402d82ab299a1d1c91e848b00fa14e43098468999b22cc11c911a976b0f2c2ac82fd06162d7c08282d304de2bac40a84811b6a2c843f092c30fd61d94128826d0ab20bf41858b5f008a2c843f1874d0fc24b0c46f8f9929b62e7e130914891bf199c6a392d084a3205418583091e06494487c82511f8a3eaa128c30b04de49d417e8b5f08e648ec46f808586ce021412848df84ce455240acad311be0b4c184830b05fa1564137826d008a42047f888150842) (q (ReplayFast.packedGroup 6 0xc2415593a71f710aae0cc82671c3d04c6205807b00fe15641698131055619f42e18705005e09b49d38e0f0332072c9a784f91cee3aec1cfc0b304a23aca017c04509f600ba1b5c3670c090c9638285c300f609bc2ac82d31d7613e47ef42ab8262102c2ac807b020a01fc185830905a609b47108199274e3b047858e850b8a3ccc2c28eff010602cc76d41cb807a06646be413186160bf42cf840b00f6156418482d3040a5b540e587050261072e2ac807b020a0c2c1698ec1008a17141e98db50fc206643dc8e210572099c8c941318b86254c35288870fd232ac75b8e7719ea099c70740b38a72251a03dc2fd06162d7c03f826f0ab20b4c059871d00f604c49d38b5f22d213e43838c228263170c09881ca80f7463c74c9181231a16f401b842f0e0e0674aba9187274e45b403d8bf681670bf403f826f01660aac9d3916c855702cc17e830b16be01fc2ac82ab274e45ac74491630cce0c9421f836b22c209441368f5486d74e9c130911d0bfe187c437886d0ec621849ad8c751eaa45940458474864b0bf41858b5f016601fc9d3870522c645ac3338efb04de2fdc5fa82b7acf219d2155c0b305560bf403f93a722cd0aae17e807f01660aac9d38e8885570bf41858b5f0e0a1564059826f055608160298204855745ac22287af0f19081603f92c482630f2c6f2813122fd02ce05982fd06162d7c2ac84fb00fe08145f78131879604c2102d17f1d2e108c5f741318852379474740b385fa0c2c5af855909f609bc575804500fe0b4c2058cab0fc21fac3f3881d0ef6218405981072d9627dc98c92de8167156417e830b16be102c65587e10e920f2c21f844500fe09bc059918f1d32461c0988103162a08e48734103a43a009c23a40b38ab20bf41858b5f08161d1c655407f85a61564059840b02060044137830b15d601fc0e5c4fb16421f9c43087e510d625e203fc0b3081609bc185801115d6156459087e710c21fac3bd87e1103a1ee408183cb05fa0b4c7f6918f1d3201fc0ce8fe5231a08e423990e7088a10fc58a84ff0a1213048c3407f88162c843f388610fd61dec3f087b91fda13ec02283cf0cfe4b7c07f9189230e01fc9b8413189fe1424a59917280ff19dc295939680f713ec20583cf01fe1c1c44d807b0ac50046137830b0022154c38e81030ab213e41848707033a41dc56e407b8a5e19dc269401184da004403d85591fba040c13782fd03323de47b0807f1f5101ee00881030166156417e830905a616f403d81990e0a04c40e5846b040a3d6c7058f590cce17f430e886710da1d2443082ab1eae10e47ae84f30d4108162ac8199020616f405982d3040a10e413090b71e923d2c2798667190108162ac81030cfa1c140cc85bd05a642dc10282611e8908161de85e11fde17f41308f4683971c140cc85bd1f263d7c333867d190213cc78a957f1efe0ef42f0939904c23d320e3c4f302ca00dc74f41318ab2066470780b3047210fc79b835d2525029633384ca80f7040c17e855904de3f9433e810503fe3fa42de80b308160c24169868f033211ac7cb8e1f1f1612c47c184392a2e3e82008c205020609bc17e801100f63d847d48fa300ff170c382846b1f1240cc1308f4e80f702cc205826f0ab20bf4169803d00fe3c04927926f231e03b4235810500f648e40b2808324d2027c21c875d08a2489203fc55902060bf4169825100fe02940e3876110c204c20e3c1030e0a170c2ac803d25b23f1435141318b861c1433e869e814b462c235917880ff48bc23592488023040c059840b0ab20bf416983450b7a04c401e83ed0e0a09440528aa3089e07fc082867d1afa18141b4836b09e60e7c22e801100fe12440e585df0bee071c192869f25920ada2fbc2d3020619f42de8d350fe5177e2de866516a50c963828605073e0da433e81050b7a1cb435d83250eb21a7c3ea8887111222043bc87d10e9a04b41cc8aab0bed072e0b080eb00f5071e01e81cb038e0574398812d0fba1dd43e583b3073112462ef85fb2609072e24881cb299a168421c85a888bb0b4c2ac81030e0a19f42de845d182d113e8be846b22ed02961288705007a16f4227867d014a1a7a302d3d723f50296443888911061d8c3e8886b014a028c1cc862300fe1d14333949a889f3a542358e8c87db156401e8103016609bc17e82d30c0a3a6477e810508d63b6404187950eba1d843a487b9258e21843bb91fb195204d41f694f308723bda1f6cee50816110c76685190bc212341f688c7089d1e562ac803d014918161378559007a040c2de80b305fa0b4c3ca9181249607fc082867d08d648c41df80831fce2224a799247087248642f087970c0a09848a347958ab200f408180b3081609bc17e82d301da1e548c6846b22f6020c04f875d0ec211443bb9173087246242798ec88f2b03b42ac803d0166102c13782d3020a01ec0b287950fc611ac932843924460ef402d82611a4a45423f1c0ed246e10e490883bd00b60984692913c8f2b04140ff803d077e020c04f95790eb904c608185bd0166102c137855905fa0b4c0988f631c3e3e947cb81ff0cfa11ac7c584b11f0610e47d084f302ca31fa258c05b0bc212343ca82610c0a3d42098c2fd026211ac7af8f930962386a098c1030e0a16f42ac82fd026238547098e0b0cce0efc2fe81ff0cfa1874433886d10ae) (ReplayFast.packedGroup 6 0x4bb4070848b242e03744a1929f18a60d94146960d1ac2225c47588c52ee23aca233c00928b607442c481db03ae4c7c0038ec70272151c2338e8b1ba6568c6d88be088cf00243ad88d317211176af0945688a30a8c0ef86330c720f7a227c0731485112e0ef8449a96a00ca211ca23068e28c220dcb19183d0fb625584a513c90f4e0ca83d314be4ab451143d3824a049c5a643cf8c6618221d5c4ef09e2373a1d4c2f90e0a36a21d3c2f5008635321d2c02f211a084a18cc40b129d083616e820c862b0c640178314873f171469f888486d7010443c430b85d20b541758fb0848f0da41ac83ad254a0eb4151965306d21d140f5829715d25a943eb877f0f4a1f543d887d910e6091cb178f30848f02d4324830b0bea01e40b98669048e071430d8209119a09fa1b4ca29071e2812185c519292509e613c8c3309562fe213cc4a9094e300a084c1e90f0651d202cc263241d0046003826301761b2a004c0091ad62362004c10900b20f2c004827b00224dca0fdcc292b2d06ee1df80832a8d04260dd81fa801309e462e8109001109e600482330462320a0fdc73d1ad24cdc0ef41e783ce5a0c409408988d609e202cc0590112002411881098472346a044c0590012320c1198c5c80b309bc08483bb001207ec044830b1bf2320c2e2803b00b20da413682611bb632dc6a28d5f010235dc3d4819503321d3c67480ff009e0c3c0a24369801208c468d430b86160024119910086170c2c01794ba86170c2c1b58c66861708dc0044089821200240448b2d06d21eec023830a86d31cdc38b8009074e0ea41d5826d04c2327465d8cbf19321c141b38af2861706ec65b8c9d197632fc13a82f70bc619f41248449194d022608483a707560224a918261061637e468f8e01190e10a486f430b82120104185836905ee37f411f8c8a86d3042466494290f3621ac1b48db7085231c21b4d5bd230608fc9d1430b9a3634146918c5d085217f44f840898212010457587370e2e0eec00481fb06160da41cf8c8318c6322c9d185e30bfe46dc8e9930518b202246bc86770cf652bc63c439f80820e9c1d2836b1a8a216c6fe870525b2474c0ca897a86d708e40044369801237e411c8c868617026499b4309820a04b217ec689295d0aae3878fce840b173c6aa88ff1019072e2848cda82c31d1481f4135805e4dca098c68b064102ce01793550032547204fd76100ee01e44c4407f9ff632b203dc70506d500be136807b05fa19f42ac8131006e04140ff807f04de0c2c1698205210200bc0e581990556482404f8d2d026a44dc3b88749016647541de805b0bc2533497488570916112c31391e0816715640cc8131006e0b4c03d82fd1fa60c7413792931165027e137802f05a6156403f807b02620bf4102830b21020aac9048f0d23fe072c0cc8037020a07fc1848d87180e02cc0b091d5020614248f083bf23da2c5407690fd013e0164a6e416185a642040e582ab1b0e301c05984e724123c346c98d8f033200dc08281ff077a016c8ce87550e961d443df87ef0eee32a48fd94cd025a47b44af814f06d2123c0b095408167260404180b323c10aae0e581990555072e33e8037020a3ea47bd84fb085236d41e983cf0fc20e2433c402f84de0c2c102908100f60bf433e813100fe156418482d30e0a0e7c0e588e3005e3dd47868f7883971c140cc81cb269e09444bb84f3125a106c8ee80b322610e7e17e870504de0c2c1029081026201ec03f855906120b4c1cf83ed0332072c9a7825112ee4efc87c91350166477a1f6c7050cfa3de401784232c0d0e7e17e870504de0c2c102908100f619f4098807f0ab20b4c130839f079e3d0c1b385ff1ff61814433861f0cce31b21e7c429005d0e7e3828037020a066467a81cb269e25dc27c912f22660e7c128912a873f19f40ff853902061b8c1cf84ff243a133401385ab08cd0e7e2f083bd233a52cc03e87ef0bf2119a081c50902050bf62ac813100fe09bc18582fd04da4e9c93a8fad03324834380925285fb09b413082050ab204c401b807b06160bf47be969d22710bf618582610ab204c401b807b05fa06644d2842315de4d8217ec2fd04c20c2c2ac813105a617147cc842314a90c9614f8bb88557041427d8c6482630c2c2ac807f00f604c41558325073e09ec7608e85079e01146bb8d2a879f0e7c0cc8d2a873f09ec169867d0e0a0e7c27d8de115990e7e33e81051cee0d9c6ab826d1c1d0c96155807f026209ec2ac807b020a0c2c18482d3073e0f3c38283ed12ee0c921f6c26727650f3e7608eff0b8a3f021cfc2ab00fe04c413d855900f60414185830905a60e7c76085c504ce38840cc8c652daa02cc76d81990b8a020c60b85850eba1d94963887125ae39742528ee6873f0aac03f813104f601ec2ac830b06120b4c33e85c30e0a0e7c43f86a509f65b54059826d1d660944707439f855601fc098827b00f61564169881d04ce0f3c7078cf5073e3ada1e7c7050cfa13ec5668869110621acade8e13128e02cc29789fd1c2d0aae03f813104f601ec137855906163c1475f83cf1d060aac422877710210f3e185826f1e0a156403f813104f63afc27d85c900f60b4c1b391fb0f7221fca62413180f601fc13785590616102c0988f05079e3a0c1b391fb0f7e1fa465593a71d7d0f3e1378131081601fc2ac82fd0616)))) (q (q (ReplayFast.packedGroup 6 0x34cc96b44d98afa4b5c40387a10eca12f4325803f263a4f2ca7b874f00ad12f63a888a9097a1be4679886308d61dc225ec751115215f496b88030ffe208c3f784bd09b21d342d0883f15a621ec20584391a6216a23b8d3a70ec321ec3aec8a30eb708fc41f4751808232323a7c2d3032a23823a6d2d7100e1e842e192a8839307249b0474b88da36ac37c472f882221ea1e6c57b084a148ca8083cc8e4b1f9c0cd88328b931edc37c88a90b9213ec22a44538af2114c27a970688ab36ac3fe95be820709bc08141c9a61234c2081c2710f6e16bc39782710e96077ca09883f020632e43cf87e9115256cc45141038b5e1c940ef9413107e32e43cf87e90f32172c13288a92b7e4b1c3a484e30a26168432584550df2040c2d481c911451c9613281df04e216bca0987b70a2620fc43188a90102172c392474b84ca1edc289883f007e32e43cc879f258e1d8c6d5955f0df211c4431472f84de09c42d7874b054600cc397474b84ca038c3db8513107e02042e582f7136e2a0c0cf80572a72218a397c83f108208f443d472589ea067c81143ef8a5225320e4c57d0af6016c20983ee83831cbc2bc81c103921c94384819f0ac2214442687650fce21b405195b9270a188a1fac7f507e91cf63b988948e5b0abc1a4463b94b60d645e2437386e61ac4571969a899b54642664535ab4612e4a9683e08973568c1ed9212893f5aa4b0784ce88071cd4191849e86a30d442008473030a4da2079c1ed01e50e261db82a486a314d420141bb83be1904809409b9432026c0dd809b14320e248e6835115ce3704576438981360d14ac28b11143229f48e6835115ce2bb445c838915e106ee1ac8af8813718ec57c809b189e06ec50c8469135607a40648aff00ea36cc9208b0a837711a44d584a7189e2bfa04dc63b15f207dc50c846913562c246278aff160a5154ac68b110b124ffc586852914fa2c2c943877d0f0220f43b588732d26502c25c809b09561cf204dca1908d226ac03a890501c203c4062809b054206ecb098b0e8c771cb4573838b071a18ec53e472d8e961f6c3b687d70efe0eb423489ab143207a43a68b0f0e5a1d3c57f8075095603d411781c5013205ac090819914fa07cc9ec474f88d2077c296939314fa0e3c4988b108e9b1d2c3eb877f075a11a44d58a190e5a1d34588838f14fa07cca248aff250e1534585474d8d622e623a5c3ad08d226ac50c81e915560ecc587874316224fdc3968a7d0de20e2c31b963115cd1d1e4568fc88e7f0864220473d85422c3a396caf915e25c0c1c1863ba7ee2c42234c2a308d20a5c50c8b0f03d60d6455587d70efe58bc57f92730e162c2a283c1eb029a49cc28f877d0efe20ac3eb97470a0d13b62768a33068e2892276c355069e2c6a234c29f052e2be20a3cd9b0c76001c2b78cdd0d5255bc56992af002e00642768ef519b62a84396873d0c12161c0e681d1028e11a448791050996234482b473d8c8224fa276cd9b0dae2a8226aca8909aa13b47de47379dd6441213cc40b04f227ba398d36b1b9e3dac71c41bda02e08fc0de463b8c7615bc2ea871c8667266c56384a9159d00260048332840b0024102472d80123a4228dc0090a351c1e0048ba88e030024965408d8012023237ec00916811bde0048e8a8dc700248ae41b7801206da35dc00916490cc6004833086df00241b746a58012397a351c0091211185600486148d3f002495344b7801212da347c00920991a360048dc6819b0024066467f8012333a33cc009145905be004816e835700240d54433801210ca0d6c009035919a600491e68ccb002437e463380123762315c00924fd045e00481168c27002430946118012184230ec0091b71183e004913a8c13002430746058012312a2fdc0090ded17e600491f88bef002479e45eb801236622f3c0091b7d177e0048d888b9f00246c045638012374a2acc009198d151e0048d4e8a6b002449b452b8012179a285c0092601132e004880c8983002465044b180125172248c00918d5123e004959a88eb0024bae447380125cca233c0092b31105e0048898881b002447a410f8012043a1e7c0090e7d078600481e0855b105c6ca428d881a120451f842f08524f249f54219888655ba0ecc307100906969cb80092c6e1a3208dc009011a097a070c1e9285d037608d93ba811f07ac10c4055abc25b64424401b801218dc15181df0c6618e400382710ce609bc00d808f1bde243406e857321ba0f7c0f98055055a07642f5806881bb0024003826f003619cc0478def121a09c431b85ed03e60762047c271003619cc14c86370546077c319862b0c720a8404783df03e6568c9ec9334811f57841ef80090ae64374003823506c61b1c0f98330803700241378673053209c413286370546077c319862b0c72001c150931f011e245498080dd106e1284af0823501c20d8c944855d003630941918019281e4b8494586c681c3002415181df0c6618e498f8299011e19cc150862b0c6e0994138826f01ba1284af0823502720c341ae83cf0a1606ac9f640dd80120a8c0038915263e516c9f681f30b1211840d281ab1d16025cad1828d1d8e40e478f8cc7046a36c417f88dd1b5e2e74bb08534811f00240ed81d10546077c3198639263e09bc339829904e2099431b862b000e0a84a2d8589011e24542948467221a) (ReplayFast.packedGroup 6 0xbbc17482da85df391c1778e228897114c22a8a0c87d7112ca4c410d800e1b6c086878686330534b00429b8e1e0f3a146c14d03d201d41f5410d922e18a431885a5021a35ea09bc1370546266c25e8ab909822b1c2538a0f00ea07a49a587670f62032418c828d15a212fc557829b187629ecbab8a9a897f283c3a1949b068a12fa260c319097a2ae42c09353296a0dc218cc2a31336283c0f484bd157201d428c8529159605341f58ac726a6504c18c86d7054209bc55783591cd21fda18cc4bd141e0a8c4cd81e9157201d428c8529159605341f58ac726a6504c3298ac909820c6401089390c665b52260cab911d216642d18d7b05420d1455795a307d2141a146ca0f0546266c25e8ab900ea07a447484c30a3214a45648acb029a0fac563865326a618a43189413122a130428593c30e1a0a321f5c4a707d5130e25e8ab9141e2b2429088e9098616c42a08370898719d4314863120a912f6a2481f7155e073c2968a0f0546266c0f488e906b20ccc563829914f6193425e8ad10e860ecc3ea87b12eae225454d82150d8a0d0c61c929706ba04c46ba44bd8546077c3a343338546411209bca0f159e12f4557874503d60d6465987d70efe13144cd8073026e2ae419997491596130ca08433393362b3c3a28ac70666229a09bc99b159e2abc3a2835903d623545938c2b14f608545638f3504a604da262c4bd155e1d145078cb30fae1dfc1ac81eb2c5e2ae4939870b1595130e28e8ac8897f0d3c61c8a9a897b0a7c0fb8ac9141e2ffc45b8141133612f40398e32897b12ac6278ab88923077c1ef4471aab254ca22ac12702562882226c44d273e3adc2788ee888a7049c0948a86889b38b471b84d71c690aae1558c5283b34fa4028868b03b20c1c2ba8320800b0bdc2e5867b08be14c443f8889103a1e8400284c28863007c96d4411904a1a24afd44058e0a3c6430f42c385860c521fbc21f120d0f3636b840e878b17fc8c842d585aa109c2128f0085ab48242188ebe82af3efc27d90c080af1014b24815700ad0ae63ce85950ea50ad601c96b08563044c0d196a284d34bcc86c4205867217b411580210921072e00388fe804709dc01189028027004c3c941c98026316a0e0c01328ed06ce0098758835b004c3c841459aa6425208ec27111410436386820482070cb47fc4057835a540a009c8a3020609b4009402d860e58ea009c02d0026114c43d402d802604343d185c5028a047402b87b7008200b49b0979d0fc21be440e81c1078a0f340d941c190f604343d181c90b521edc009804126c21f84961811d00ae00b4827954d107e0d9411994d9047a214c2898841050635620d9ccf90c9504362bd81cb0c9615e40e0802d023a015c0a28c8f078a043425f881f106a209c3e08683002606cc2d08523084e228a0e5c145089a21ea0e0c11d028a00b402b8c8f078a004c2bc857b021a1a0c26b84c50b42209c3e081b3805a1b5c43d884105aa0ae411e8367038105160a281b30f46218c00987b7008215e40cf855f10a221343b287e72abe33c40e0c51304d220fa0a2c8630f6e067c00984dd0c9613a42d0811d00ae00b434494af0b5206cc3d1872f028a004c3db857d0af61734adc85850fc2002c40d41b390c6004c08e80570f6e00b49a381c1107d04763db8013008215e423887a3023a218c27b87251119047600984710f46171401681b30c961a243db857d0af221ec0e485a9023a1684278842508aa1be415a82b10a7213241fb8c00823b11c43d1887b039216a401681b30c961edc00985c50d12072c284811d0562233c37c979d081615fc2fb41c98f6e004c0208411039111c643d81b30c96004c3db85790b7e113443184f7033625acadf444d802616fc01687b7089a1be4bce84538852228a226c4710c1656c401382b483671edc00984e513be208c3f3937d0f4633c40a2c26f107d004e009840b115221ec569875c824715ac0c381f3036503fe17a9550802703fc3db88a900ae051400987b710c6066c09187708207040c41f4123ae6e15f42bc8abb2b1a2b02009c057007a15f43b8846b08ee1be43d183bf010636ac40387650f421134569883f114607e49e594f725aa048c0368012889b015c2bc857b0ace1134ba48c3f15be049c537444d8afa15e456a8c31024e29a20a2c1b90ae21dc207fc7b7028a22a4451887b01fe1d6c016830f028200b48648439292903fe01a802d00a21754a9c83e70f461be4226880710061d94411823f107e0c3c84180fe828b16a401688a927d221ec2298d3081ff014401685790af623840ec81450c960f1407f978488a71fcc3f8884d10021d2c6d587a30df211ac4318579033e1c242b043cd8d0604342da402d805a1edc1368760820708fc43d402d820616bc3d183cd10c61c0c22988a9097a20fc2ec802d00ae21ec451824126922102016c2f909f21c0c2b2884d10da213c443802d25b912f643d823f11450f362d781030f4612f432583cd0b4213bc41f84d91152172402b81150e9a1be4300921d078a142417285a90e5e50a23a6c5c30afa1d3422a44d9897a192c04484d90df1172625e864b0b8602641e592e509f617243f3860110c2489c1e244ef8b5e040c3d184bd0c96170c2be87051aa21be430083c505c242dc1308512879b1d3c45484ef079a21ea3a7c4bd0c9615f404486f90bfa)) (q (ReplayFast.packedGroup 6 0x147418c428d8a3e0a32004c1d5001118ce1ac8b268053005c0144431802a10c215ac047056918c614a95e08c2316fc96845a7847e41fa282c1eb220513f628e867089630d149b141b7836e571a248c0071995109e00386ca87a70f4c81d900d09ba40ba1e9d71b09ee33421b9c14d03f509eeb3686cd0d92232a122d7712eed053e1c7813681fb07bc06a80b101f9037605b8c93035212c2009c01314ce053c09b80dd071e290a06ec0dd189e293a0a7c0dd11ee293a06ec0dd1486004c53388c9029e0e341c78a23026e24740588542829f03745218491029e0a946c590590026299c1c1838f147604dc0dfc18505764a520a7c0dd131212445328a43053a29740f6840b0026299c3a0809f054a17d468880df0cbe08541498253070628ea06ec49114ca004c5338741076e0a7c4c484ab052a037450b81bf0bea4cac43a87b126520d7c518406f80de0314a4d40dd892229940098a670e820a54b9a8a16802703741228d8b00264fdc0a7827a802703741228d8b00264fdc13dc137028209ea009c245092229940098a4f0bea0dcc9fb86d70a8204dc0a083d3201a40d42138e3a86e703741228a2314861c5c378837f1475091612296310de203749fb850c848b23241b9814f82fe427206ec49114ca03742fa8013149d03761db834509222994009835f053e027c5188989052a285c063824480274fdcb1784fd1476004c0ef929a802704dcbb189890d62288c1c58a43052a285c06384fd14761ac451181370716290c14a8a170d5e1aa42488a651192077ca1a8a6302f20edc1af8a3101ba004c3088149029e287453044fd83be14b427e8931144513f61c2813689230a8424844e18d8632bc48c88ad0d5e23fc1e7449189fa293c270817f09211386b88850506e21384ad145058cea5c442a085b117f61384ad544fd948623240ef88f70a5a1d1c09b838f14cd124614c8a4f2b460dc4af084912e221386294935308e512468448a4f0546124404f817f142e568caf08e6d046a085c518835f06ba290c511801b0c6e169a248ca4f084210bc0bf8a4f2b465784731823304de39220c0d3a7030214b40c0844320ae019c371427b87a612f20dec23f2049060624885412e2a0e6424a851904f60f2c29483df07b61b6c2ce8d650d721b140de85530afe130c5278a2f17e22fbc282882d105213f40938129026e060459f41bd892214a41f0801907be16749cb85410db61b1449183db04f65c541cc84e1037a18c418d8a23169a01e4398463185a621dc7db41bd863621dc0de8b3e89c3426c85c8e5109c24f52248c5410dc105fe24882a302fd12462e8849104e2099414f94130ba2102c335928323862d84a9795c70a1918a61238b3a8c3f3ae46488ec08c3707cc2b8938e8c1707b40f48a4a88472f3c25589cc8837307c20d84228c0f11d4139460184a609d22fbcb39167a5a4c54242ef85de34ec72480351e4517b60a093f7043917962ea868b0395172632a86510ca6424cb2645b584da391a2d7c047271916a6b3f88be87db47941f68c19094e27aa2d0c10505be4ba20dac1f30ae206d22bed5e12dfa12822bdc99100f2278a2bccde314fd15d6027802f1a5d06ee5b3829f052a080c31e862d0376089c30388f11b9506ee2f485ed0aca06ec36d45658e1a0f3a2b0c1b9276604da2afc141097a112e22592568a7b14f4335454b8282564425e453d881652d473c4539828212f229ac4030bed123e39987392906123a291cea7237e14f42918539238216ec11c90ef235a111422186670a963da401a80ed014a46a429a91c713d5152e136930e8a7b4c3c29e8ad3233514f629c91c10b7600eca8787e504da09847b487a9224914e6137834c8a6b11ac8c291bc8a63165469b45239d4e46fc22182972bc208e487743fda18e17941fe4513975a391a285c0471a1d011602280432ba9142608982ff0dd113beb3d854a859b0b2434982cc89af3b6c2468ece835b06b442344c9a302451c8139253113e48c224ac52d285910e691f90ad249a19ec27743a785ea0bdc6e743998872504c21c83a70732125492e8eef04f608fc85d449588720f6a1d3c4390a1247f21ccc43907be16641f08015080e14241ed84d710ca490c21c84d707b65c541ef859907c200542038509203e219421c827b09ae50b41ed971507be16641f08015080e1424854927925f61e743e6870505ee576c00c80170b3a16e44b8861b1f1e09440cc922b074e0e646cf849506ca0eb4285923f0806173c552831b0991142e30d855309f21c7490344efa57222243d0935d263a38e226cc04305ea335226bc43904f62194a1683df07c20f6cb8a92790b320054203850909ae13647938e51217203b43338bf50546276a26bc43907c200541ef8599080e142413d9715285a49e41ed886509ae136626c823f0cce08cc71a82f51cce11ec9c68e7c89b33e6c8178eed24be03b417d823114da442c040847b2295135e728842f21711326167872c83bf58bc0ef44c5acce134418a44c38a6a568c25c83e107be434429e80190b3a5852260c257054912fe5aa92f8897b3fdc7158ffd098212fc7ff823f0b763ecc13084bd24d63f5a260c6671ffe12fe137823f1f6512f613682611e1e4d6c7eb44558d32146437044538d36373a195c217112a1cac19542ef808200ec0238e0685cf19f4173937085b7) (q (ReplayFast.packedGroup 6 0xacc1c9802f069e465a03fd34723de013c13791ed04c244b42ff826d1ee201fc8cb802f05c2458c83e836529b24b0c41c42e18e0a0b841b3867d269e355c0ca8e9a80ff09bc8f6934723de1c149a08261225a17fc17582ed22c619f403f42eda68e0d140278261060641f46b2948310090bae17682eb23de4d1c80243a989f60ea2301c3ab1f6a13cc84b4153a9d6054c16445f18ba2077c40b431f863e3c82229c12908a5168615a92ea8a7b06a493e453b8932373c17b8e2289330bd417c8e5a86974c5c76e4347868e2a14502834f15010d1e1a58a0b068e281a1a5c35506962a62234d14f0dc511269c98140881b243c20644179c46381471884571c790ffe0cc8f6682a3073c0ed815121ad0ff61fe84bc808b01147da436da1463a1a10dc2631ce905ae98992ea824b03940b5409b87fe33ac092809b189e2af204dc3ad148e026c4c28075024a4ebc0e081ff8bea3b8a092c1c1075a291c20b809b03fe1d044c281e9024a313c5a19735089107fe56e812516b9026e1db8417075a291c0e0834503fe052c10d89fb11ce0a543be809b0f621924baa421b8296086c473877d0f621f0c19584488437267c1c889b483ff0d7c54e8b8d07222c6a0e0c1c103fe2d6c1ff91cd07d600cc2349435188507061ff8adb188205e410d81ff16b60db44fc81e514d6375c8e683eb00e60d7c5c5814b07420704063844888d307fc5ad83ff07222b6a224c2950135105ea2a802483ff29ac0ff8ceb17b9086e10d8bdc87ff4ffc012436d86da009213dc27b079d0fae0a08dd709790db614f836d2856310a1b6c6ff06da321400386f286db2f741c68b5a843729ac0ffc02527fe2b6c1ac838f18860e041c58bb316b61ac4378929b006614f20fcc5010549052669485d1296a268208bc1f903fe41ba019c1490066077c08b94b50931045e0a4811707d617c20a4c2a10291074e19693de829318e40ef814903a616020a4c01b0c7218dc132821b08a20524a0786d70d2215dc93882ff189a009210dc1df04ca18dc31c86d7282605040a4920f078506ee850823f245d0566883924482930a842864117a7de077c151844881d303a40d6401d800e0074320862d0c7a35ec3838615037503661298f3480df1b3422140258e5e2fbc3a8801301b2146428f8c1d004a1d6c3a6949313ce0a9425381d326a6304a012c7511792004c1ac81eb0e5e2fbc03c896312ce045c04d84690532279c61085f50e8a224c2828c2b0c6608bc01288ef00de1f546098215007a1ca40e180c30f8e3cd41248253174e0e042d0836c822f1cbc5f780d90026147c60e86c30ea22f241ac81eb00f2056461082a313ce031c3ef892519de086c6118b85042a18dc20b974c81b3045c06c87511792004c1ac872f17de0a6414b8c2113ce1d1408481c511dd045e06c872f0ea22f24009835903d62fbc03c809b022e49cc0a48c1c82b317d449d414981b21cbc0098bef00f214a476f41178f021dfc3b587d70fbe1cc499f89e681b31cbc3a88bc900260d645f7875b0136045c4f382a5094e304c3298149170a056460e850707d25decbb993770936036419141598e5e2fbc3a88bc900261d6c04d811713ce05245c282a5094e304c32986cf079e05643a6852913e614ec4ac414986b2052cba882170e421c8c39e41178eb6026c39787511792004c1ac81eb17de01e44b282a303ea30844498633094a1f5c10a821718261dfc5c280d524e605cc60e81490c06119c08b83ff25051d6e3978bef05320a5c425475180260a7c4f3829501361cbc5f782a1184212ac0c8872b17091cbe3a88c4f17920e2c3974751969a33ac3a88bc88eb314b49d4867506ba40aa3a8c75116991d4e254934a8ea314b43a988f70ea11d4e0ef89308ea304dc1c78c228e9f22f403c807713191d3629485808afb089402f857c8827104c49a8e968827104c21491708e97175c182950a8e63224c009472f91ee04da396c7b10f860caa198c3b506611cae1af83b68e4b02dc05589068d9707c414a94428c4b1afc34b45dd802a007c10f89108bb312ac25289cf13160d3c4df42c78b560b1c12f458f8b8e5b5a23bc1df282611dc9f745798c820a7c085448d86ba042a22dc6d708850c7e795823d04763872100c5d9040204d4130826f1e9e3ea42ff831f1f5619c42e1870526b23d84433886d0e9221849b986cb0e4a3e7c78b8c751f3655fc9d38ad30d2a047c9cb967f1f02102c70e84ff0a5e52c44a085dd08b63e221cbc1130dd10c7e9b9826f1f5209847a785ff026a1764029820105a60c3c1828f171ec204141b3831f1f463f7438483970f921f3496187b910da2a5c2c78624863f3d3c7b083671eda0f9c7c485791f2a553c44b87ab091a1ef47c082b325260c7c79f46cb8e4a3c5c279869905a61b2c1378f4f1f5217fc3828f1926b11c96130826f1e9e3ea418783031f5619c47b043a5805e0e9400a90528a9b07cc2a647198ace160229ec7170a7a1c6237cc91b20b5155e37284fc8633155c3938318882f105c37893150ca23b0a078c0770ed603c2371cd27128d06a60d781a90b0d1b3624a843e8c3f379c30f46cb84c20c6a168c2d106291b26853823f1db51ae613a801b00651a4e60a93e08b7b0ef42de956c8d07421c17491948ce30b8485b4655800e09c4803450586b21412326d3ff0281192e23c84948633) (ReplayFast.packedGroup 6 0x3ee07d854711da158a1b9c50d079235bc99040eb816a0d2cb178001047e0f2c14b829f06e612b48ba80ea86e70824b4f434b869600021b5c0330fed0d2e1a58e4f07960a7c3fb9457095a568c5d594291d1e0b4ca67434b81c609b470a826104de39ec77282b31dc643fc2fa836a863b01ec85890b320be27c207bc5d5028217b42ae80f704bd0c26027813d02261a8a176c0e31f2e54a48a342b38b8a16fc927429180da3e52123d6ed03ea568ca4992830ded0806151964f048d076e1a487392c6617a425841c788c2118c2cd8ddc837700940098127026d06b651a8383145506961698eab1e02387476b802f1a0e395a0cdcd390145065e1078ec682b33cb411f8fa8822f049c01241078d861042080d32f034903ae151801315f62ee45fa8649116103965dc837317e1035e47990c48143314c36d409d81ae060c0f0407f87960002038c11507f64e5a01cc70524a10006000807b005301c42848071026a515c019802921920c349f486d71242110c83d847b08de09d2014c13520c647c401980391c9e3b8c7728e8f0b8200a403f8e7a8053418c747867d006600a472791f104c6385402dc03f1a6d00e609a906323e200cc02d90af249e45fc01c87052121016e09a906323e2515c11f8dff006642c4382906f022e19c4830828308f6106484c805b0bc216f42fe82632142548c7e3911506ca42b42458fcb0f9e0fc2038c7f726e609bc18782610606015403881db219619c492882411dcd01c68d991b50ce24562014d0471dc9000603d8029000209bc09a809d00e2433204ece33204a090425e4071826a098402a85ff00e209dc01e819923a101c61368135040201b67b382411c290156159912280031fdc014807b0376393c3d9827728ae0a0c830800100da015485482d306fa4cec84684c908f211bc8569127214101b683081fd006642c47dd8f252b6e02043d6876300aa42a41e081070eaa01b40cc809c80ab0b4c662837c8003515c141906103fa42bc727803321623eec3d9827700aa3c94adb80810f5a1de4050800121520394038810512a241ba038c7630ef201c43aa40e5a8ae393c1de83bf21324284669933b011205648378cfd02ca0c22038cf2500e201b40968cc319fa022485040018ef2393c1e081070eaa01c402d80012132136c1cc815881433c94adb92c310ce1eb43b1808103fa16ec68492f90142537c2f980eb00da03940cb819b19fa11ac85083bf0eae21743aa86e70202041c0d6853280ab418401990b1215e16ec02a847908de428444292c310ce344c9674055809a42bca2b849502b24a847278fbb02ca00cc85885bb0f6642cc21c80550e0a33640e341bb8f6600a403d81bb037908de196917e8377515c1418277037506f60de8e32837700dc019828f0bfe171ca2b823703763b9c17a92eb0f324b0c126836706ca3a3c1968d0a837700cc147823f24a20bd42ea85c725d64d5c3cc91a12586221493b81ba851f501c9274237a63a1e6c43585ff26b1015618e832d260641ba01bd145047e39ea014c07b00520984a2b8055006e11ec22d8037066a11ec02a8237076a0e4c004808d08860a8414885590d1e0784334829f2db2168c14792910df60bb424d429183ae024414895c9095e1274176c94708d6526211bc03708f601542218237065a559411396fd004216941b74237862a35ca02ac03700660984a2b80550b32166c2ce85d516464ccc113826321865b8400f832d06be097c2a182a52e220de401982452bde0d2a02ac03704c2515c23d803307ca098c957801526665b64ab282250b460df412f8055062a0d7c33a82a501c637244249283222a128c9cd85270bea18a202ac015044a5594019823706be015211bc015044a4ccc0198541090a0d741554055802a5b6488a80550cea0a9201bc2610fed00a603d82ed006e08dc00387f70052089c2d1937300a6326ca1842b3a28a090473d41db9d1e09048bf4029a6e60c14af0826d00a609bc68092a11fea07540e781db00c623b41ba868f2db200a46b89369099500de3fb826f219a1fdc136858b0bae16ec12084bd224646d47b383ff006e0aca2ebd025228a494410080370332170c159458b9dc638cc73d8ee71c2a16ec01e8199056508de87696c11cca08dc77144399f76170c3d990a920d6360caba8cf5087242ac3258f2485db0bb403d407f8bfe01fa0e3cfbb038e41ba176c1350066515c17683e304e9132603792d287c70e4c19696fd0066074c33a80fb05490e4e19683b527bd0bb609a945700660bb41c982750c96125449980b508de0a941da836106be0df43d980331a1a1b5c4e084c91a861c247dd950520310e4e17680332e220ddc151813500660a8413a864b092a3ac4499846f0c1a3b447728e331c9e136477042ed826a515caf0844305da04d40198275009a50c4a5e42ed826a515caf0844300664d141528275016a02c46fb94a52dc21cec38b83e285d719d42f294bc80ff19f45d88ffb286501ee75a91eb00f608fc845407b84da09bc1308f7123da44b403f9005007a31b403d91ef26820ace38292d880f701ec8b183050d16175c136807f200a31b47b8803d04c244b413791ed0b160d94a6382ce80f709b403f900518da3dc401e8261225a09bc8f682df29b60d9c03d8105269e1eb43d591ef1aae1bfc3bc87bd0f9a175c33b86b70612))))) (q (q (q (ReplayFast.packedGroup 6 0x33820fed0572d324a0c14b81fd0b32168c134827503ea046c19d856284d30a5c14f9699250606dc0ef826520ae12b423b95a30cd625a40fa83750576158a0fed0571646150a0fcc2970b564a0c62b81f9006609d4b4c81f5023507e62d28297124e089c82b41bd86f60dd41828d6482ff37d46614151ab461b14218962d095a054462241699ada4e52038c68900e1055e0d4878e8293006c0a4412f84d22232081c01b236102ce00d93e280fb006c9a94055803619d201bc157192900a600d8029006e0154857827500fa0b4c17a82dd204a45fc02481a9100901f601b8055003600a49279145215e198c2d78000806f00a402a90af04c602ca014c29900fa04bc0de810300fa05a402a8663000200dca2b8029008e05fa097c001079601f402a812f28ad040e131807d0167040c000407d800201540fc80b31c9e00d40b48663085201f20fcc05503f200041e58d6083f30154727805503f21ecc0b4826320c217fc3318a57000107e6014816900aa098c83085ff0cc622bc03d416980aa006c0b490b080ab09b402a41698036501a081c05505320f2c0819457037a04beaf095a305ea50a2081c0550fee040c1e58055016604bc1b886d7090104be2e6801b20c6515c147954b14ee1fac3d0820d22fe08fc747410380aa0a6422e8699003619d43278651079601542ed95a302065884a1482e51b2208fc8bf410387961a6400d93e30db601542ed867503965c4414c86250206515a03eca570b22356a02ac16900fa0a6433180b3025e4dcc03d823504c20104af095a314ae17fc02a417f8bfe5784ad18a5682d301f400d90cc825f01f4040c01b275101f6059801b00fa09848a380812e2204bc38b82a1249e04d403d82b3005e3b94214858504720654884810b074a0dda097c01b00fa493c09a807b056602cc9a38a1b04c23b948a384292a7501f600d813500f60acc059804105320a8c331807d268e4d541508261002a04bc04092f90bfe21bc52b8763182e389a097d1451cf608e40fc90d480fb02cc09a807b00360acc020802f0cc601f4130812f2c1a45241e892f325ed04be0209543097d01f6059813500f601043318261025e17fc6d0807d14ad059600d941482c7006c13a412f9fb60ea48a440b39c2a02cc88c8f2481670a4400080b3025e058c7cc84fb0aea3c4a0b1c001268e1b5c78984f11f2104be00083cb1f1e25142728168816709847a480b3281e02cc1b280331f2e17fc0008f950b7e04bc7cc83d526b104be019800107963e5c7ca85bf02c64d1c9aa8e152c0e3c4c00c843d18fa3e3cb718391025d02ce0008f950b7e058c1e581651f324d1c05996071e263d6c08282df275905960198f970bfe07f401780011f2a16fc1dd89531eb60e9499e907d1e763e3c78985e30cf6165c63a416384e6000470a803b0796058c7cc829100663e5c7ca960702ca3c4c2ba8f8f128a19ec382947c82cb00041738f5b04720e9479d41639c2a05947b3816302d34d1c789416582ca1b5c7c8416582fe3e640b48f671c2a0594789956704e74684792416982d238520bfc45500021a6428c83cb00663e5c70a8073088a002c39d87170e0a15ea004c0090122078200dc01b0c7209cc0bf843e803709cc31c817f2b4618dc150801b26410dceace800084e7471c0198451046905261398148862f10bc7e1427383be4bf20a4c1df296a52642e892af003200546f58ad304e6504c0a48d291176001c019862f062e0dcc1d58c7d12b616042d485190b0e074483a8901076216b415243b1876249648388949276657948d7855b134603b432143b1855a3b142ec8a13276a263c1d89751094e2e221b9c1df15a637ac18b803306350c5e2e881df1bd62b4c139950b03be37ac56994b500663ca41de414983be0522139c45103be52d40ef8477006609cc18b8373079600041ded4991a5206e41de9065037212ac5b2965116750ef60dc8f3084e7077c139437d869e5242139c37d00660c4433984750c6e09ca1d5c4ef0b0214a466d437d80660c44a0986411912174423694b506fa001c62985490d6e1a1c69481b906e609941bb83ab293244421d5c1b91bf62a545468a910aaa196a1bed4b51a5200cc13294132506374418883750af10dce01985f106170c2c25e82f505be41a21b5c31321920c421a5d3ff167d087636985d5053611d410e8c530b6d0c262e5858e85db51fc2be4237955a26645619071045d066e87890b482af13ec271901e81d70e9c98d406d807201b411f80ea80db01b47608e2d09e63ae2075d14d07562d3a03ec48109f6389a036c3ab21e900e63018157211d002e03f807b069608dc214806d007238fc075829f2c5e038c11f969f1e4a42c42568a77033627fc87f90990fc20654005807d010641842f0874921420fc430b848b11fa0dca11bc03900fe38fc03d834b01d60a7c7ca90af2d3e1fdc25695a3111650a43f582d30f420d8c106823680db0dac01cd62f15a60d2c075826104de0a7cb1780e300f60acc01c92b52d324a0c1e887eb0fca1d9443582ed06fa0c247a485ff16264d6437f8f99268e0ee4798802f00d90c2607190ff014601540ca8199033e00bc7ed91430612128a1becf9521fe451201cd2b500f610a4b069607249e352ca2383670dfe00e43a58f9c81d70a5c136845d2c5e02c405a829f04e209b4075841906e5) (ReplayFast.packedGroup 6 0x1c2c02c81010971017602e805b0a860344b7691f529250176ad1843f00b1016e005942b2926125437f81f500be00cc13680f918e61a94131962f00be00cc02c80e51ac2389cb0682f51b2e1682005c29f03ea002c2c3405980be0a8c02e80a48017017c02c800b010e0a8c10086aa80170164005962f00ba129405a96ed2506030402d80b115622a2c1c68ad8818307d402f81352b461bdc1b840b1a5065bb40fa805f0066016c0a094930dae1bdc2fa8b570832153c9db83a70e0a01e4514405980be4a94286802f00b2016a043c02f0181017602f8345053e0174043962701622f1452d8ac502c21f6c3c493ef0aa6159c6028c0f071605e45a49453005e026402d40c1816a016a058c08703ea017c1a2800b054602d414b96ed0a862bf406094930e16161c8d293ff0d3e14642a980d32d4e5a943eb87db0faa1dfc3e987b10162199c1c780d32d4e017c1a2800b15822af45068abf14f212d444e941104fe4e0c7cd40b180be0d140438297016a150c060870b234a4ffca49851901a65a9cb5287d70efe02c4b768afd071e283455f9411047221f2069c05f053e0d145208bbf17822bd45de8821155902c604393ff016a150c06096ed052e2bf402f83452d4e5a943ea87b105020e3c53c4087864a021c058805d17ed02c69fd814e810f01745fb805d0546021c192800b01a602c40c6838d1695034e14f9320810f0174b76858d010e03540fa870b0b0e33dc0d3853480bb0a7ca158bb900ba07d44b6942b00be5bb42c6949301aa4fbc04384030a56576c233817727ee1b541e780d3089602646ea83452d4e5a943ed8789034204da02ed42b2926146402f829f068a002c15187ed00262ee40128127071601741c08b3f02962e740698b7b0de209ea067d085047e472202fc05f2c5e2b4c06740e58016039421095e881cb363400540cf80be09b4b17805f076e150c06880cf01ca091c9ca90a5041e241a072d28303ea58bc38596990d1a568c02f80fb29261464385962f076e002c15180cb02a22ee400980250e8a0394090812707725aaa0a8d62f00be09841378543019e4a0c07d83b728564ffc68c837b12d103ee13696ec815f0e5c94040a9a7565dd41fc840880bf415c0fa8587052e02a42a1805f164608b402d82aa81530a5c14f90570e1658bc9a881f50b0e080c07c8b2b016a02bc054870101f6195c0a893df044e0c4415593d082a302a405880af01f21b141d78151212a07e449e90a50abd07e60588297054618746f986b112d107c636b818083bb011c38184f5025d06de13091128363011c30841a58066002413a40918ac65bf4048400985060cd4152835b076a40b4b7e8008831f107c628418780365c420bfc01b056d047600d811d056d0566209916b22be1074744413397da438c5fb411b92fa157a08cc1e91481032e5fa80cb014a0edc5e18a1114b20d640658c110e86589c05e972513c2402428c81212799032e52c80a503824fdc561812701962f0c08c86b107de30240a6851d1b36024c6068dd502f21c7c1ac81fa8233032c5e193f714b202945a3835507d5032e52c93f7014a33ac5a3835707d502960658c1127ee2b0c01980a519d61ac438b8bc30de20e045d140cb97ea2964052834502321464065857102362f0c0f5874307661f5c3bf835d27de2e044f08073011d046e67580a482330294b9280cb935e33ac5e140a5814a05645e140a5814a14640658ac3168e0d140e0829f13c2296409493f718221b5c22981a90d0a2e040a588e70efa516c5fd882b181a330460440a581962b0c5a380a502662f0a052c0a503822d1c52c80cb15860a7c4f0811b25da1a1439d85b10bf20f3c455811900e61afc3618ad3273a187a08dc1c108a6046a052ca5901962b0c5a3815917860a7c0f889e1014a06a40bf8ba3030a07740e082630d2201cc226417f870e046a052ca5902b22f0c14f89e101962b0c0f881c1168e04a40bf81b1290e43740c38c7d014a01cc71b417f81962b0c52c8159178605fc3658bf482ff0a7c4f081c1168e04a40658ac3068a30441c3868517462e0414a8d6702962c04124827d11cd05665a380cb158604ce1c6811ba7ee3042065cb47070a2e8c019839118224a6c36b8b4707162f0c1da829516020a7c4f081c10256065406581d30ba629640398e25042e0d7c5c040cb968e0e446088033070a2e8c94d939b277604cc0ea82612a86569c52c80a5838214744f98c0880b75a6494181b7052e07e40fe805b0196029414b8335095a00cc003921f087e09d415195c9095a0a7cad18de90a1a4c84a20829b2535032e0fe829700b612b4019827503f2032cb4c9283036e0d7411296fd002a008449c92af08861b5c1b7831481c7056470f40cb80b607f414b80a58b32568202dc1fd014a016a046c25f004e131c168405b853e23ec0198e6f0a860344b7681f504ea0d1414b9699250606dc00582a305a61c2ca49962f0b0e102436b80cb011a4a6c0c7869f01c6199c508854f0832484c382867b00b5038e737871311f6002c07182d30df206948f187050cf600d40bf8d371c99023604694392cde173a052c1fd006609d40fc82972d324a0c0db82d3000e16642d181f52dda046c360870b2926161c37b86d7019612ec307818f05fe0b04268857724f2338c6f4800b01c639bc47d87a70e260f6422b92d5014a)) (q (ReplayFast.packedGroup 6 0x22c59d80e107d2562c407876f0952032408640e181c2146459a8a1f0a3a116459b410da8a2287a070c10d0a5a038403a821701162cec2549591253104360458b3b165e01d410b80e1150a079400e8b79167903a61f48c5481c34ffc59840758116085c03a8b331662563459c8279165e5d2459b852d11ee33743268a1f150a079c59e8b352b2205340bc86e50a3a4f6c66f80e909f901d659980752e9214b447b8b37143e2cd4ac881410a3a408203acb2f01162cec2fa8217165e287c0458b3b003a2cf43a080e10ff621cca518ae5042e01d4a3f83e9166a148421a40e1803a20c44218b312b1a4ffc59c85f7150a2cd42598319117e2cda049c76f0f0a03840e294748117085c0458b2f0052129c03e8b328117006c59893ff0c6a042ca24852d030e07346ba82eb06f1014e05986da803b012c029808b021a00746b8408b809600cc38e856f27ee00cc0298d6f06c21432029c04b00a6077c3c395fe80a7012c20e87170e76012c20e871d0ade14a4025841d0e2e4f0c02993f70282012c04f96d50049014e294804b01262b4c08d81470ba20f841cc83db099a1c5c38e9679002e0c8c82e817f09360e12025c04b079e562402586d7076d012e1e785810d5e014c1e783810096118413f86a90d621b5c296852902364f0c1fe808b045a0d2480582a28117046c386873501160ee4244847f11a2125c19e408b8dda1bbc38686f10e6a4b9c13a808b18be08b2029c4610d521abc20680528237051c1ef4053879e1602025c6af0d62084c025804f00a6006435486af0d620b8c36882410aca09a408d4241879e1aa400c8053009e012c17186d704fe1c6c37784d307fa0f4c22e82410ac111761e7805300961222171c3cf04fe1ac49fb82e30e36328c32e8f15091204da1e7c6af0d520f3c0e5802308ba08b2192c32500b111769b283b6879f1c3c2ef83b70d5e1c3c358825b27ee15bc28643818d624fdc0a0427f8702026c9fb83cf156609fc22e43cf81361ac41c093f7071609fc5ca438181361ac49fb8a8d166a0e04594827fa92e009212dd77b079e2e6c12d827e88c31aa435781cb28c1026e150809a88bb0dfc1c58aa687e7006c9c4419780363ce205bc0b7032d04660f681188153019c05443bf83520efa102c73904090b4600d91c280bf102c02f4207840e0b420f1c1e307e50b5e16b8512800b137c002405780ae100222dc3590a0d113e22780a488ab0d649e64453a09e26721ddc01b07750ae62e393cb05725012228c48105f2389a226c077034110f60ef84108847006c21e822c8823104408d843d0852108a21ec2651e691046210852926a210a408d801b28fe08b2192c4b5016909e610b84ab1675046e208801b03be0e141fc843d0292108401993ff0a52193413c8c5308521004ad1811a84f30fe41928279052e373c34d81f583ea034c2538c3c83eb12ac25281f4852f289c2558296864b0fe422580cb0566373c34d8324887b104400d864103be0e1221cd1950abd10c6213810a883b006c20e442980660eda208c0330821108e00d822c88431084171c2e3006631ec303442180661b8220fc22104591076019801c882309bc3fb42eda5260bb2139c6c304e51036265802304590b2e494851685930b2498582ca8537193c14d440985321402201ca5b07df01cc0bb42d9894e306a045d3f7076e529413d808b286a4c9c99c862b0b461b4436282d90d5e0fbc5b7840e85b30b642af43ff851608b21fdc35b052a089215ac4b70bcd011628582b5008906de7978c6e80b7010c02d400b801621620d2c00b036d01c600581a48013002c0044007800e01c20abc00b02ad05260058148846f002c11b43f9801626ca10ec00704390fc60058658813b001c04e43ef800e1032122c00b0489026e005809a87db002c21143eb800e1d6200ec00b00390f96003869287b3001c27043d5801615ea1c4c00b07110f4600591108783002c26040578016015a1dfc00b1b4900c60038030877b002c24f43bb800e1d1a1dcc0070e6d09e600582788763002c4f343af80161d3a0f3c00b03cd0eae00390388753001c36343a5801636721c2c00b07d90dee005859286df001c67d4357801646621aac00b08f90d460059010867b002c92d433b80161bf219ac00b22810c9600591ae85cf002c46142e580161832168c0070679062e003818a856f002c8d142b380164962155c00b20c9027e005809e854b002c4e442a3800e252a14fc0071e3d0a6e0038dc4852f002c4c242918016202a147c00b282d0a0600588c08307001c0c1427f800e245213ec00b138509ee005950284e7001cb0c4269800e242a12fc00b2b29091e00388f0817f002c05f422d80160a92113c00b1371085e00589ac8407002c4e24201800e16da0fec00b135107e600589a683eb002c4fa41ef8016273a0d0c00b1321063600589ca82ef002c4f1416b8016276a0b0c00b13a1054600589d6829f002c4de4101801626c207ec00b132503ee00589ba81f3002c4cb40e58016260a06ac00b1331034e0058a0281a3002c4f540c18016261a05ac00b13a502c600589c6814b002c4e640878016276202ec00b13d901664ea800b8016589c02e800b27ee07bcb17870b0b0e4fec02c835100bf130c46784b880bb03f4005405b82d64362005c05b23965bb4005942b29260a8c02e83992c5e) (q (ReplayFast.packedGroup 6 0x11141b8930700aa1944327921b0542015e9c98f3080a702a408e826d00ae01bc04495a300fa0594070857f07e20114150805304c609b40c38089023a006c33193210156520c0d38ce7067639bc06f88dc81c34fb4a4c932080af02246ba80a9030e01f42f5852b04f6015c9f640a9830e01f4054852d0a5211ca054c0892b4610fc054826327fe061c08e82a1017625a41a08f308153014c0b2826327fe01f40c38089023a02a41f1843f2b460ddc150896881bf17fc52b938d2d9d022604480df017a125206fc0df017a022607084790b0e073404482a101fe014c08e848c81ff0134070826308f2014c09a811d05420d8c02a86510542193c90d818705323fe403e973717f6240426283411cd625a4887854f09be484a070c49501bf56049834089830e340a029c1030a5a0224026943100a502262968529054208d49a880890caa568c85284388113006c9ff93ed06ae1022042c5210049020e1168283017a09d2020c1990ef21d8c500812c800b1c0c17d8004807b000c751400589f20ae2001c08501123abc0208e9d02923ab401e8ea10bfa020c75487091c8e136417b9359097a0014a8288671d4a000c963892120022e5a042c03d0106010474e8149010a09b4242408980823a740a48ead007a3a840418ea90112037c25e84d91c8e03841338e7481c3010474e81491d5a020c754803d1d42037c25e84d91c8e3aac2dd8709206614dc7f08e8706ca3a94182811f2a39037e0208e9d0292020c01e80891d5a3aac2dd8ea11d521c241318e7520660db429b4089890a4fa42b0403d81063aa40208e9d02923ab401e84bd00a202142378e0d1d5616ec3338d1510ce21c496187a101be3abc4ab8e8729b6083404440df80823a740a48ead01063aa43338d1510e21e8465c8e47209e3a1c33880de8113037c72340858082060474e403d9d56020c754819d00823a740a48ead0b76199c0c0846f1c1a00f468a84bf10e239d43d0826101fe391a041c0411d3a0524756808529e2383475585bb0cce020c25e803d03323614070408380823a7404285d500a20f9c75081d91d0e3aaca788e0d02923ab40418e4705ba115a042c0411d3a021423c8180810b02140208e9d00a2022408682d3256e0b5a086c0891c8e38340208e9d02923ab422b80e19d4211ac0c0408984da38340208e9d02923ab40418eaa810b12f475780411d3a052475680851c1a0384750808919ea3a92070ce0d00823a740a482511d59021625e80411d3a05247568eaf0b86098c1368e751c8e0b6c382805a8083010475680e108220b4c0428e471d460f2c734942881c301040ef8eac810b01041378eac808301040428eae8083038475484f50081021608693470109010608a8e0d00820384754888d0fca21ac3f388612556165434e40858796021408ac0e11d5209b472393750e120454097821a822b04341368e470092038475483cb09ea13a426e8eaf0a463a9408b82fd022a46540d192c1285103861e5811b0796038413083cb010904361e5812b021a0f2c136812b810a391c74e84bd02363aa427b82f516e9046e74e812b02363a8a095ce9d052212f41368e4705ea39e4a14411b84da3aac7238263224206c208bce611d5608cc2da4085810a415a086c26101c3383474e80411cea17fc75586111d4502160428eab0cce3a8a042ce0d1d3a021472380e11cea01042e2847b021a18842c88eab232a356a086ce9d10de1fa48ca95b881c301042e284bf1b424e340ca82d3025614e2042ce9d008217141308e750bfe4be452b8867258656dc13b95e12329020e9d3846b1d42020ca99886710de4b0c3b18c17097a413c743808501bf098473a40c58c6210fa052c23f21f5022eb1e81fc80d7004c03588f7018901ae062806b068a41642968c3880d704dc06281df014a022c5e380c900d62f2c0a6807303d2037c3a98bcf05322bdc1d180e10efa1ec40d9943f02f21434124940f17990386062806b17960534052807303c60fac03a40df814a01ac5e5814d0ed21dfc08b88e68117031419980e1018a14b42c481d109420fa401280a500d62f2c062852d0b12073c47b8137029a01cc0f4808b0a3a049c0b6877d1056506c28688d316e10316052807303d201ac5e58bb9051a147c5e3801d17a203145e78c2d07da17d4b9a8af701be197c08683e926a210d406c8107067a1fe45c9945b107a2f344b98024821b02940358bcb17720a345e381e9018a2f3c00e8c2d2e6a51fc57b410781b21432062cbb9014a01ac5e5828d00fa2f1a035c54d018a00742868ca5254900d601a806b2c21031677a80c5004a004c2908bb92e922f1c0ef8b71029602940f49059089e14641b183eb179e0adc3a98c550ed20fa43bf844117f6239cac0810727d2049c0918136818b2dc427f80a50026113c82c81e9029605cc3be87810f621f0c3b587fb10e60cac57b811b05a6043401785291ca60a645e78753178e0314ba48bb8818b02945e78753003a0fb461685f50cde03d421a84371992191406283f482ff060411a411ba0b20d8c086c5290a45038632f822c8117077c09b8075025614b40a0801301162f2c28e903701c22f3c81a86672041038629683bb2549022e296808b07b232bc45f8c891ae9022e04595fd08360d8c2a5408bae920adc5e78bc7014a04dc0f283e9089e315203ac075042e) (ReplayFast.packedGroup 6 0xd846028b49038e03bc1f7812902e21df43e1835f16920d941f78b83055251b4605852902a63a4a077c3ef02ee07a40658bc50e8a1a0461787d70fb604843bf876d17ee05cc0e280ef0132301409390091589071e1f7803c838307ac1d987d70efe24bca4d41b1811a475c04341a78ae224ca041ce570cce3962001c0030105069600183fe8347000c20f419780060a5a005c003001501c600180708013000c00440cb8006032a0c3c00303490606001823682ff000c1fc4175800607020b2c0030c15058e001838882ab000c1e8415180060f020a1c003074904ce0018350825f000c19a412d8006284a095c0032c9d04760018aa88237000c549411780062f6208ac00302a104360018ab48207000c5bb40ff80062f3a076c00317cd034e00180d281a3000c06840e380062e1a06fc00316c903560018a4a8167000c5f140a980062c1a049c00316a1023e0018a72811b000c5f540818006312203ec003171d01a6001822c80bf0d94a75405580060acc00181f48037006400d88a480a70cb41644029848e1864100401b80523f32001c2a1000602cc36f800300aa006c1f595df1aea000c0c386d70886473c1b185e504520552014c519033608cc986401f803e39ba013c3cd0aa100867ea86d72831007e3828019a0b6239437c400380fa000a00bc18d01aa0e3c0bb40038006014c00d8017002a007c05980550c9e23f4a1886db00320d8402f4019800600a40138529030e11cc00b801f0036014c02a864f11fa2b4c9ff893900420054957859d272e059400c84850afe1944034868f0102215402f82d3082e50c431a808d09ce339420c9330811b1be473882331cb5020600180550ca2193c0b2802700a6006c00b801f11fa00842948015255e16749cb8019090a15fc034868f286216e49ff893915a649e4014866311f639bc04080ed20e639340498ce51da502066e78003005218d4029801b11f639bc076870507a9017e001802700a6006c00b801f00aa193c47e80210a520054957859d272e0064a188ad3030e11cc9ff8939005218d40408dcf00be02341d7869b080601e4226408d80a6006c6348e3d1c5e38142388e3080bf014c00d805e8103000c9ff844b0a9e1064672921280d3009c00180530036005c00f80550c9e23f40108529002a4abc2ce9397003212142bf80b328621b6c9ff893915a649e4328818708e6059431a81d503ae01a482881d32b420d7c1358f31048a2d5c2a784190b3e1c1469b405f848a105a00cc003030e11ac0cb96030b0d005e00193ff0c6a006400b82a11e61005e00d8053010200bc13a800300aa193c328921b116a05940c393ff00a6006c6f4805f002e01441ee965f0586072a02fd2af0b3a023200cc00300aa193c00d81650a0202cc0c3802723ea4ffcad18ad3003250c495786db0b3a017c1ae80a9011b023412c836f2916380a02fc02723ea006c0b2850100320a8405995a328621b6c56983630006006c0b2850101664ffc31a805304ea042c16281428033000cad18ad300aa02cc0138529002e006402883dd0396017c36d82a100aa072c32781650166061c04782c32cbe02a2047c363011e0b1c054408f80060ea434b81cf099e159c2c3405f80aa193c32881650dae486c34582a103b60ab2013c02700be037c00a808e81bf017c1b89431260d023e0c385eb242902160398556804f009c28c805f80064d149ff863500aa4c1c328864f24363cc2013c0030a3216042b39345005210ac2168415030e059402a8ecb0a5611cc874829a8007004c013805f0a32000c00d808f06c224c407f808500bd023e013805f0a32006c9a283ea804f0a84071802700be1464047837108924e4c04f844b01be388a07fd3932641038e07f802780060d8c071805f0a324a5c0258027191210ec02f85190b024e4c2bb40ff80be146422240e38006017c28c8363252e012c54f40df80a60bbc035801b18e6009c33180df1d66383c75f8d850bfa0e2c58b40dfab721f9443587eb0eca01ac0138053003650a406f80e31db20e2ca7b40df8cc60e3431140938d9248ea047c003026a017c28c8371088a4d149c983c880bf03fc09b810327ee004c0018345004a017c02e82a100d607ac3a183b3185e1f5c094877f0202023c1ae814e80bf037c00981e901fe04dc0f9944902064fdc03e8003068a017c0998093101e043460d8743124a0ecc0e29424821b0324453828d124a1c8c613849317f614a41f48541081d017e07f813703e65124012810327ee01f40018027003601542c481650b0e4fec32886d70a52100402f83bd17ee2fc45f68bf309ae12d43828eee820707cca24809e81ff00a40868003020600bc16982a100d6009c03e817501fe14b41c78bf705b20172086c1030542006c1f5809e82070654150801d254903fe029801b0cc63bdc70c8ed51ca617f464b4003800606040bf844506664a12001c0030051009e03e802681c301e406040038542027c035801306b2000a013c0530c4e058c070802f004e0a6407f8465002e007c91640ff8b46166c4f44027854203840178027002e11941b185fb0c264a5a013c0e1005e071c313805326aa084c2cd859d08ca009c150940f07e60d8c16786c50686157486e810a81c34e9c11a85c900a9037e150806a8153014c0b140898932388a037c2b50525014e08e808900a6)))) (q (q (ReplayFast.packedGroup 6 0x197c75f816f0a22108a043c93900a24324b51873b00d209740aa40598b1200d601d802d00d60164043818d0232007406c8bbd0aaa156c5e08aad2b1a2eec3a98767101214a486980bd0069021e016805900d614a45de8a41177e021475d800d00fe2b4c0348a711cd5021600e80d90ace15c45e0855715590166000806b010a00ec25284ab03de018cac680590dca4ffc294816101f213f405a40858076007404384ab000100ee07f8175010a0354016803b01da159c08a80cb00ee007404685211de6156c9c9810c810b00b401d80ed2b1a045c065852901aa045414680b2807705d401680cb01aa007404686e5022a01dc01d80b309fa04349ff80fe807700b406580d50a4200740468555022a01dc2948ef300d222fc2c493931dbe073c08684a72356049c08b8e370cbe05ba016c02d02ea0074046803b01da1b9408a806b02ca0354039852d27fe162408681cf02f213f40599749117e16a408b84b301925a4c42381c90722040c7fa802a8077030c035402d805a01ac296973700d24acc2358444805b14b401680c700d600ec5ea8bd32e4a2ac40f78719148a02145eb403b81a200b40359725018e1d0432384a901f202d40b0871900b2162401d81cf072203ec01588d304f900b603587192e4a031c00e97370b121b0c45f85a90aa6079c0e681cf0a2a12cc1f480cd01a200b406d84a9156229140bc96930722211c015878b1fea514c5b980e70391036e07c81ef2d260e44421802b0f6a3fd407d82a51c824a540fc40d180020f2c22240cd80b22f5c52484a900e63152063c06b003a021c52681e900e614b49ff85890e322adc5ef81cf17d203345f2851d029a13f406384b50e4e4c42066c01d010e5d249718bdb036203a2063c14d024e14740b640c194e201a2058c2d51b8502be1899281005501fe0a4807e81530c045bf409386220c2c015408b8bea395a03acf29063600aa01ac4470069018e01b801d0342018c072838f0181018e9ff801280af369c0f9818505e64a54a3c81bf04a659fc16087330e6a015ca42829300c64a4c84f8d3d00620b2c168830304e9015e06d8031122500d6091856b07c900ae015803700e900ae04980d1019a1f6c3b68057015e00ac05881ed0a5a193401a81c501ea05740af9020806b037c06880cd01265cdc2a9852d0e32015c057802b0fb61f4c3b687d50e8a02c405481ed073a00740458a9511ae236c54880350366502406380c9088e29d49598a8a806b07b40e1817b02fa03cc01a80f481170334049852d0e320074045838f16c5022e06f80d101265cdc2a987db0f121f5c3bf87d50162015c0f6839d003a05e40d9808b024e0494a2940df81260344066852d0e321f6c3e987d7105e02c405483ad068a0d3c77a8c39068e13b458e8319163d03460578893016103360578057005602c405481bb0a0902be05480ae8187159cb9b40b1815200741b440a991ee024e0548093016200ac02b8745048a526c0e280a900262cfc5a68521021102c61ac8013015302a49ff82450c9a02bc01585f51e1238ca057c01d015d02a600e93ff048a02a4057c0df071e046a054c02b1dc501ee3a280730a0a0704477822f09e2030c68e402b80ae00dc015807480af007401b8101044e4ffc03a838f01f900ae03d801d00ae00aa045c38f16b9015e03d801d06d2022c03d87450952007402b8b59152a5d2409386ad08a9015e03d8056811701ec255801d150e0e3c06c407b895623dc1a54057895212ac1c78a8b150e5d24547814d0a3a335a01bc037076d00ee1d086bd10bd00dea4c809b06c200cc00e803b0ae205046278037268a1b5c02b8dcf00f60e9c34d80d91c4e2b4c18b8e2280f7091471e8e3b0e0a199c06f4057832e112a01bd34500ae00ec2b88c4f06c2050404d81f70dae14a406680370001015e01d8571189e0d840a0809b268a1b5c03f801d00f6568c02b923280bb4a342d888aa8077313c01d4057848a0dec1c880d88077027c00983610e5607dc00e803b004a04a40498101015e2cfa01dc03b00ba04040a780d102d60e1c1c885f5016204dc0c282950ac6022a01dc3450076038c0a588e7052a1df439680a8807700cc1a2803b00ae02be25581fe80af015c5bd8b3f070e052c1c88b9d11ce04dc6b382950efa0924a1d8afa807738ec71e86670bea2dec0c88660805b05d45e984a902c1005e0068e3f1ac2393c03d803b06aa0a44850888b0fc24b0c1319061063a553c016906e801b0f2c000852d15a6054c24a846f02e205cc24a852d015e0134a1881530a32051c237847929de02f4131817700aa33b40aa800d065a1a4445f80ef019641b40058a2f19ae005a0bbc31504d605fa0b9c495028e14b4057847902a606a4131850924e20552057c4950a5a0134a18817302ee02bc1b5811311f103be0778b56815f05dc057817e82ef3ca418d817e82e71254237815302e34acc0344153892a11e4a4c40ef8a9e1c0c6ef40d994b6015e02b863b12aa015e0e380d906ba054c077851900ad03660bb80cb02a62f1434087db0eda07a4201875317fa1f543d887d70f8a03bc28c8b8302960cac581939305da03644b4415381de14649a240ef87de00f40a98ba501de06140b881a9036a2fda0b8c61b17ed03be1f780ef06c22d240bb80cb158a48d43be87b1052a2c0c063932906be2e0a0a9c1c701de) (q (ReplayFast.packedGroup 6 0x415c1458263001a53bc1408031005217bc10c4031800a0054104802d0baa0c1c82b800d0016006c49e9293043100b6104801520ae0134158807480370b94016400585a6082400283ad0852006c17f830100e249e418492eb009e007c47d879d03322db200dc3b7000b082401882ff24f20b4c180803306124bac3ce886100d209d412a8253050e030400c804f1cde007c47d8cf5000a0944735801504120c0400c82ff05a60d7435094eb00363b4c2e7846b064500c603480150412415c03f8a70805b16cc01e4015806200b400a8295005600cc00a820906c60cb417a88eb009e044caa6853d0c01013e1048064806300c402e802d05fe0824180806d002a0a54005803318e60b4c2d0879d10c20d1415380b102ea0b9cb5287d70f8a013ca2680a5042a4cec2878441145e0c9c5be404f9df2013c350405d805a08240198c7305a60bfc2d080310a32005414a800b0f3a2184180834500ba02c46f682e702ea5a942968bfb0fae0ebc5298a2f264502c608f904b05e653aa02ec2ff060200cc104805917f613446f681750bea3c0c71d8f0118ea3bb2018c35d005b0054104802d018e044c01284210dc255341298275006249f2016c2d3005a00ec28192932b3a0322016c0150a06017401d807905a650a419b833904420a2c14482bb052a002c02c801d0d6600f4495802d0b650176370805d04120c6c16980c300c20824058869501ad030e104831b00c20b4c104803b0a063bc4664944d25261e742a88861223d017615f820906360b4c02e80b180c2082401d8ef101ae13d4a578551285101761698b750075013e77c870501610056027806901860054012805c802b082402780c3019a005401582f500c9029612582310149017661d805c80cb019411f83c6819b026c0344015805633141968dcd019a03ac08992b7002a06da066c01d2a15030e099804f809e030a064d4290075030e0618069019200940668c3b2519033606180c9004a1b82064c0c90186140c11280152d4503260618307186a01a2061c0c3018f00ac17482f50979030e03485032bc2082401d82d3085231cc2d0879f0fd2568cadc403b841200ea05cc04b191102d602b80a081670aec46981d506e902761a7837d29561a0204ac1f30ae202e4725408d8dae09aa032cfc31fa208c471d4063826a1112030c52d002f009400e8061006e01a4a3f806500660c3400b854f06e62d5c3828054802f0194012835d061a00bc019834500c200dc034947f0a32002c294801d0242032c06c8a2f0e8a07ec0318a51003e12a4a7288a7018208fc00b4065811a1a6404a803702d2019404ac09500c2568a04ac02500a2433cb8a93ff2d450236030808d2b4643242a7408d80c200dc034947f00ca00dc034857f004a4e5436285dd011a131c0a2804900a25b0c2b39255090618fc3178265040e068c45a408d827204ec2b8856b035e0eac04e860504aa0a7a032c01d01b200dc005803d071e02341bd402580c214b4012404fab0a01a2018c26300620b3424785dc804b0504012800d2e2a1ba4088857121e50096012802b009e02d403280330352064c35c871d01b202cc1c684870016185c04a916e80cb4fdc05a802500560bc406c80c3007a019434d83ae8187561485240b5804a00ac36b804b2b0a002c3418097871a0362027c0250056013c0c986d70d05013e0d78025009e1b5cac2843d00d201e413a404f835e0094027841104ea561403c8068809f013c0d780250d724fdc04b81ab050a028601b8068812f03649768113111e00ac197836301361a6c00c408d8ae2027a027c0250ae200ac04f8fd4804b00ac027826d04de4dcc13093470ebe00940a093f7209e114c04b80d90ae219b2012c26f268e1c743af804f1a5e4dcc136802b014202340598dad004902ce06c838d070e2e74a1e800a814309bc9b993470ebe1c74130826d009e4cb409e8427146e025e6de8551014e05641708cbc811b09bc9b9897e81134da41154065819e00f2030c5290a5a4d44044808d00c2025c187905680c324e4032806103e619fc2c340979aca1aea046c52d003a4bb42038b6f01410226296808926a200dc046857f012e0504976864d28b647d42b48068812f04cc1ae8d7f0a36094c1428287021e173c0ad81e10356327a046c52d26a200dc00e8587039a07cc0a0893905fe04cc8fa84070d764a549b4958d020d022613181a91afe04cc0a04087861e00aa042c3a7218601ac217808880f30984141905680d70e9c992405980ee01e4031403b89d641e201ac253023900b610f961f067e0af40188a71041e380c0c1809704221824100400b801600b401a818d00e6290201ac07701c1002e016803b006a01ac00583cb010a01a43a6848904c60162042c02d006600d4005806904ca3bd402ccd7f2b3900ee0358567007600d42fa800b079601a47718371094a12ac2bf852902c20c940f7896f1dd900d6035802d006a4ffc5564035803a00b406c80350ab62ef201ac02d00d62ef40348195003a002c5208127006a02145df896904a61a4445f4035879638e40a082d3285239549a3804f2cce28fa005c035007600b402c806b0002160423580692566002c25284ab03dd016602c8035007600b475e85890bea38b40f996431481016601680350076007402c81f30002160404383711d7a002c333806928fe) (ReplayFast.packedGroup 6 0x14bc8f98e4d0a7e15140dc86dd221d0006034828704a60544180802f079600740148003023a0b940418000801f00ac1b0802b005e001c004801f1cde000c0348253005600bc0048019062a098c47d88a506ba53ac0cd86a1110e20ec0088059001d00460018e2319ea3942007c0030a4a169c824400780560d84001802b005e001c180800f04ea02641a2800b00d2005405e801d176e004400bc2e5054a0474041822e8023004424882230d4d0056001800b005600bc0038301001e31ccaf18045068a005472c8e571ca639147118e431c9204142ff84f1275a18440ba807b076100560018069005e2edc1ae830104ea1ac413b80452bc60054055801725265b3cb7288dd1e6a0e7c2fd8e4c802f110404f401585ca1a9c9f2809e801f00ac1b08003000e00ac017827529e20c040348277001e39647228e231c8639541b385ff049a1c240ce934c801f00bc13a94f10602003c05e801d0dd60b92007c5d5005e539c13a4007801e000c0158007005e00e422283ae800f00ac0178275001e01c4003400f800600ac18a802f1cb2395c7298e231cb6390c27987050bfe101435085f310fe221c44492c314121de43e88e51001e09dc03483ad06b6017c1ca400f8bfe0284127824d257a0a5400795830015001e00180a1052a00bc13a804d062a0074003801517f61cec2d886d90cf2520c0cd8205147a169c4524015800642fc8248012800f02fc172873b2dfd000e001800705a610f2001c015000e00cc03f8003041201bc01d804719921e7c3b1827104ca077c0498017063e3bc4aaf819f28523a0403b80a2802b001c019807f041209c401d831f069a1734664879f0fd2063c3fb400780420054104905702c6001c001820914e20a0c1448295009203740164021802a000c1048092802b000c10480150056008436b831500c200c400c8e6f1cd6009c131800d11ba0774052402780560104013403180061b5c18a8061003a0d741b08007041203040d28c930092055c14785cf04f6599c0c58d170111009e10482750056001c0018e6f11f6012c01f93cb07321e7443081f1062a009c030805103e637c2013c00707320824737802b00060c5400f801900c20144b338e6b08d2541422f8ed28043005401580070062008401383710095009e1b0800b003a0d741318003042a4a4c02d81a9016e02ac35a831504e61a640138441019603641c18b691472080c04e8ba080b74f942079320809750a40524031802a00ac003800306c200841319581062a06a4026802d84f6109c2864021802a00ac0998361000e000c104827514e2054412982871cde23ec01f93cb0f3621ac28680210053007418a89750cc90086186806c802b082400382d3005a0efc13a820b0006005416e93e900520a541da8021222e1b4c4ae8091000e4fa41048013000639bc47d80a514ee1fac3b28141032a028ca7b80731d1900a6003802d002a082416983bf04ea002c034837f071a094c0258bae800f000c104805b081600a405d805d012602bc82b803105a650a401d800d08f211bc1eb8219000e0e6a02ec02900b6102c02e806505a650a41ae8d5d0149019602d802900ba0194222405d88f25cda014c00300520824049827520ae01e4034958512ba4f3a014c209005204cc13a8a7104a60a1c12b801d05a6082473788fb007e4f2c3cd886b00da1b5c38c866480530194014844500b500a6015805b000608241eb8275003a005435b868708ea0a1c034895d01ee3fe4014405b8006082402e8263015a02ec02d8093015e432401882d30076415ca14816305a633243cc92c3000609dc1fb92930826029c1e28cbc80b7017405d80bd04c6016c169801d06ba04cc1b080a9016250a406c800b068a0264052838f034a0a24949837b09420602058c0a900b20dc4169800304121b5c18a80612cce1c545ba8e891d7e39dc4a98ec081530034038c4790b01016e02e80bd04c600ac02d801d004228dc61b802c80bb082402e8275008701e40b14031800600ac021806f047600c2037c23d047e00f202ec20904ea01bc004805d003a04cc1b080d904a60a1c12b801f19da19942b6896880df017400e80d9041209d4050829504a652b2016c00321ca08fc016405b80b6000c11f90e52192005202ec20904ea01740048040809f00d4152850512c10106169820911f639bc01f93cb0f3e1e6c435806d061a1b5c02788a51a821484020406d841239bc00c801f0a624d6202ec05d06e20196015800304121b5c012826a8043000c104805905ba008474b84251d110176015805900b7000c1048fd5219200b2021c2e9007900c616e915a805b000c17a82dd1c51005600193b8800b0e4c14480a8800700543458003000900560018015072e000c1d3802a80530bd40274005802a012c1904003802a0824002800d000600a418085d5052a415caf0821880530054001802905fe0014a77830905a6082413182950726013c737801f00b62372014c02d0009000e014830105fe0014131806904ee002c00a800d29de0b4c10480310e76010c001969528e2539a021c00d06021cec03482890516098ca7782810c32247ca38806f28f209ec0e684790b0500c61048019009e39bc45288dd09e6010c98e85ff0f321e7c96187792b6a0934007958280530054002802d0baa4bbc00a8005005a175434580690412))) (q (ReplayFast.packedGroup 5 0x415c0218015008a000c06e8049003600c401c813e800714b40ef8001001600749bf8003002e0e341c587110042285200bc1df000201d482b80450016007400b873f2526019c01d8029003500ae04a802a804b0b4c012404b816600aa023c0b50055011653880a0808306f4015403f8bba028201dc7250055008e01180a0807306240154035892200aa018c2d31e3900be169810a805b1bd401540038006059a014c93d0055009e169975a80435a54050401f860a00aa00cc2110055005e359802a802b0a24050401184460282007c20f0055002612980a0800b0d4c0054001806e00041698009004a001400781350dae1142007c2d3004a1b5c042400d803a025a004d39300110016000800500124fdc06c838d0015002600082d3068a0074006800b00120aac1c5838d0256285414e863315b208540c3400d803a0004004800300160164045812a80130074002927b0001001e9498142800b14b49c9852d00c60014ab08000800b001400082d3003a001c004813108890026001806b0a76006411c82f91f5d001e0018b45132a0b7c00340058a5a0004ab080630012001400082d3034a533c135821d08890016002800d026a0312002c00d04c204d400082d3000a009436b801d0785003600082d3000a0094006808d07260a241458330801b00041698005004a0d8c196808c800b018c002800986be517a002c00504c600041698069003a0d8c196821f088a0134218400580020b4c060814106be4a4c22083b505a6002405c800d0d160012006c0032b4e135404d400985a609ac39d85b1211a096c029400180560d8400040079e36388a000c00300021464015802f068a002c0048007001a1b5c1ae801d003e036402c8e570bea01f404780d32902052cba8877d0e421f0c294832901020a9c22d831527fe0fa4b8a95a2801b000c015802f000e002403480010a320d1436b835d003a007c06c80591cae17d401a807d025a034c13a8f352902026402a80f10f01001e0048069000200ac0178289051629c4006800719261b5c1ae801d062a07cc02b8432800f000c10a800b005e0d1412f835d003a4a4c84380cb2d4a1f5c3d28006801314b4000400780060d14121805906f6100c1c7800a800300ac000800706c200bc090806904a600749c9800300160b9408e8083009d001e001802b00020c3417f802f000e39bc46e89950ce20062003c001005600bc13a81a9000e24e41fd4007800200ac01782750352026418682ff068a01a400e873b1122000c00b800a800300ac1b08003001e00ac017800704c6002447d8e6f00d2054412982870002578cb678a770fc24b1c00e86650bbe) (q (ReplayFast.packedGroup 3 0x11c51c807304050026001801d000e036400583590012011ca7f400980160d64001906d01b1001e005800100b200f41ac801d000e011c0d686c5007e00ec0158012800f002c1ac801d12c200240258a35071e4f12000c0330001000e01b81df0002000c0078007004a2daa003c1df000609b400880150a5a43742b9801d00021b8463d84410e960abc00340158a5a003c001826103be007400086e1004e4dec0174011801e32d4001400f8006077c000800f010e419a007c003001e35d40d393a6801f000c005800f0032077c0008261003a006c01680410072008c1b7812f002200d400f90668007077c00e80010016) (ReplayFast.packedGroup 1 0x1b80070002000c0058005007a0164006400780020edc00e80010006002c00380d9001200f41c1838f06f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36216 : (runProg 6 (evenMask 217) (s36216,get4 s36216 0) p36216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h68 h76 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7117,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4897,Z7762,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,(R Z5769 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2713 49),Z6710,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R Z7235 u116 116),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),Z5102,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1972 u104 104),(R Z6015 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4332,Z7371,(R u1 Z408 1)⟩,⟨Z1318,Z5470,Z1318,Z1318⟩,⟨Z2191,Z6198,Z2191,Z2191⟩,⟨(R u30 Z3190 30),(R (R Z6881 u68 68) u116 116),(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4726,(R Z7616 u104 104),(R u79 Z645 79)⟩,⟨(R u30 Z1503 30),Z5614,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R Z6543 u104 104),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3436,(R Z7006 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3701,(R Z7153 u104 104),(R u65 Z25 65)⟩,⟨Z961,(R Z4969 u76 76),(R Z7791 u116 116),Z961⟩,⟨Z1830,(R (R Z5799 u38 38) u106 106),Z1830,Z1830⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6730 u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3976 u76 76),(R Z7265 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5127,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6062,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2988 u60 60),(R Z6821 u68 68),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z459,Z4466,Z7426,Z459⟩,⟨Z1355,Z5520,Z1355,Z1355⟩,⟨Z2257,Z6227,Z2257,Z2257⟩,⟨(R u63 Z3233 63),Z6905,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,Z4763,Z7651,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5666,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6590 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7029,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7170 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),(R Z5002 u76 76),(R (R Z7820 u104 104) u116 116),(R u20 Z990 20)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5844 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u86 Z2799 86),(R Z6748 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z300,(R Z4066 u76 76),Z7286,Z300⟩,⟨Z1267,Z5152,Z1267,Z1267⟩,⟨Z2107,Z6099,Z2107,Z2107⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6847 u68 68),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4544,(R Z7468 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1392,Z5543,Z1392,Z1392⟩,⟨Z2330,(R Z6323 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z6931,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4835,Z7680,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5712,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6627,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3561,Z7049,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7195 u104 104),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5023 u38 38) u76 76),Z7842,(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1918,(R Z5966 u68 68),Z1918,Z1918⟩,⟨Z2855,(R Z6767 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z349,Z4146,Z7322,Z349⟩,⟨(R u30 Z1295 30),Z5191,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2143,Z6150,Z2143,Z2143⟩,⟨(R (R u124 (R Z3123 u116 116) 124) u128 128),(R (R Z6865 u68 68) u104 104),(R (R u124 (R Z3123 u116 116) 124) u128 128),(R (R u124 (R Z3123 u116 116) 124) u128 128)⟩⟩,⟨⟨Z576,(R Z4590 u38 38),Z7589,Z576⟩,⟨(R u124 Z1433 124),Z5576,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6439 u116 116),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3376,(R Z6968 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4865,Z7746,(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1760 u106 106),Z5738,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2597 49),Z6670,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3632,Z7081,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7132,(R u1 Z7 1)⟩,⟨Z864,(R Z4909 u76 76),(R Z7766 u116 116),Z864⟩,⟨Z1817,Z5776,Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z6715 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7249,(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z5106 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1976 u104 104),(R Z6023 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6808 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4370,(R Z7381 u104 104),(R u1 Z420 1)⟩,⟨Z1328,(R Z5481 u106 106),Z1328,Z1328⟩,⟨Z2217,(R Z6205 u104 104),Z2217,Z2217⟩,⟨(R u30 Z3197 30),Z6885,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4742 u38 38) u76 76),Z7625,(R u79 Z656 79)⟩,⟨(R u30 Z1510 30),Z5629,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6555,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3456,(R Z7013 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7157 u104 104),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4978 u76 76),Z7796,(R Z966 u84 84)⟩,⟨Z1834,(R Z5808 u38 38),Z1834,Z1834⟩,⟨Z2781,(R Z6735 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u86 Z276 86),Z3994,(R Z7272 u104 104),(R u86 Z276 86)⟩,⟨Z1236,Z5135,Z1236,Z1236⟩,⟨Z2040,Z6071,Z2040,Z2040⟩,⟨(R u124 Z2992 124),(R Z6825 u68 68),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z475,(R Z4486 u106 106),Z7444,Z475⟩,⟨Z1364,(R Z5525 u106 106),Z1364,Z1364⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6242,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u63 Z3238 63),Z6913,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,(R Z4804 u38 38),Z7662,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5674 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6598,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3521,(R Z7034 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,Z7175,(R u65 Z66 65)⟩,⟨Z1023,(R Z5007 u76 76),(R (R Z7827 u104 104) u116 116),Z1023⟩,⟨Z1886,Z5861,Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R Z6754 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4086 u38 38) u76 76),(R Z7291 u116 116),(R u15 Z309 15)⟩,⟨Z1282,(R (R Z5158 u38 38) u106 106),Z1282,Z1282⟩,⟨Z2122,Z6110,Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6852 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4554 u38 38),(R Z7473 u104 104),Z512⟩,⟨(R u20 Z1396 20),Z5550,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2342 u111 111),Z6342,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3318,(R Z6939 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z739 15),Z4848,(R Z7686 u116 116),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5718 u38 38) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6639 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3598,Z7055,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3811,Z7215,(R Z139 u68 68)⟩,⟨(R u86 Z1109 86),(R Z5031 u76 76),(R Z7846 u116 116),(R u86 Z1109 86)⟩,⟨Z1923,(R Z5990 u68 68),Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6774 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z360,(R Z4154 u38 38),Z7331,Z360⟩,⟨(R u30 Z1299 30),Z5430,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2147,(R Z6158 u116 116),Z2147,Z2147⟩,⟨(R u63 Z3140 63),(R Z6869 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,(R (R Z4596 u38 38) u106 106),Z7593,Z585⟩,⟨(R u30 Z1453 30),Z5588,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u112 Z2377 112),Z6458,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z6977,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),(R Z4871 u38 38),(R Z7750 u104 104),(R u15 Z763 15)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z6679 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R Z7100 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7136,(R u1 Z14 1)⟩,⟨(R u86 Z908 86),(R (R Z4914 u76 76) u106 106),Z7774,(R u86 Z908 86)⟩,⟨Z1821,Z5787,Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R Z6722 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7253,(R u65 Z237 65)⟩,⟨Z1168,Z5110,Z1168,Z1168⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R u113 Z2955 113),(R Z6812 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4384,(R Z7392 u116 116),(R u65 Z437 65)⟩,⟨(R Z1335 u94 94),(R Z5493 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2237 u111 111),Z6211,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3211,Z6891,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R Z4750 u76 76),(R Z7631 u116 116),(R u79 Z660 79)⟩,⟨(R u30 Z1519 30),Z5653,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2514 49),Z6562,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,(R Z7017 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,Z7162,(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R (R Z4982 u38 38) u76 76),(R Z7801 u104 104),(R u20 Z973 20)⟩,⟨Z1838,(R Z5818 u106 106),Z1838,Z1838⟩,⟨Z2790,(R Z6740 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u86 Z287 86),Z4010,(R Z7276 u104 104),(R u86 Z287 86)⟩,⟨Z1254,Z5140,Z1254,Z1254⟩,⟨(R (R Z2056 u38 38) u48 48),Z6082,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u124 Z3004 124),(R Z6839 u68 68),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z482,(R Z4520 u38 38),Z7448,Z482⟩,⟨Z1371,(R Z5533 u38 38),Z1371,Z1371⟩,⟨Z2300,(R Z6282 u116 116),Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z6917,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4817 u38 38),(R (R Z7670 u104 104) u116 116),(R Z718 u94 94)⟩,⟨(R u30 Z1619 30),Z5684,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u113 Z2537 113),Z6610,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,Z7040,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R Z7181 u104 104),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),(R Z5013 u76 76),(R (R Z7831 u104 104) u116 116),(R Z1048 u22 22)⟩,⟨(R Z1894 u38 38),Z5935,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6758 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4100 u76 76),Z7297,(R u79 Z331 79)⟩,⟨Z1287,(R Z5164 u38 38),Z1287,Z1287⟩,⟨(R Z2133 u106 106),Z6131,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3100 124),(R (R Z6856 u68 68) u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4564 u106 106),Z7484,(R u79 Z550 79)⟩,⟨(R u20 Z1402 20),(R Z5556 u38 38),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2347 u111 111),Z6402,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3323,Z6944,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R Z4852 u106 106),Z7737,(R u79 Z744 79)⟩,⟨(R Z1735 u38 38),(R Z5724 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2573 113),(R Z6647 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3604,(R Z7065 u116 116),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3817,Z7221,(R u20 Z149 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5048 u76 76),(R Z7850 u116 116),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1958,(R Z5998 u68 68),Z1958,Z1958⟩,⟨(R Z2885 u24 24),(R Z6778 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z4170,Z7339,(R Z376 u24 24)⟩,⟨Z1303,(R Z5447 u106 106),Z1303,Z1303⟩,⟨Z2151,Z6166,Z2151,Z2151⟩,⟨(R u127 Z3154 127),(R Z6873 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z589,(R Z4618 u38 38),(R Z7602 u116 116),Z589⟩,⟨Z1492,(R Z5599 u38 38),Z1492,Z1492⟩,⟨(R u112 Z2389 112),Z6474,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,(R Z6994 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z787 79),Z4877,Z7754,(R u79 Z787 79)⟩,⟨Z1788,(R Z5755 u38 38),Z1788,Z1788⟩,⟨(R Z2645 u116 116),(R Z6691 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3645,(R Z7104 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z7145 u104 104),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4959 u76 76) u106 106),(R Z7780 u104 104),Z935⟩,⟨Z1825,(R Z5793 u38 38),Z1825,Z1825⟩,⟨Z2750,(R Z6726 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3882,(R Z7258 u104 104),Z247⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5116,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨Z2965,(R Z6816 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R Z7396 u116 116),(R u65 Z447 65)⟩,⟨(R Z1339 u94 94),(R Z5512 u38 38),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z6219,Z2242,Z2242⟩,⟨(R (R Z3226 u94 94) u128 128),Z6899,(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u30 Z688 30),Z4758,Z7646,(R u30 Z688 30)⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5660,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u113 Z2525 113),Z6571,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7021 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7166,(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R Z4992 u76 76),(R Z7815 u116 116),(R u20 Z980 20)⟩,⟨Z1846,Z5827,Z1846,Z1846⟩,⟨(R u86 Z2795 86),(R Z6744 u68 68),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z291,Z4046,(R Z7280 u116 116),Z291⟩,⟨Z1260,(R Z5148 u38 38),Z1260,Z1260⟩,⟨Z2096,(R Z6091 u116 116),Z2096,Z2096⟩,⟨Z3018,(R Z6843 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z491,Z4532,Z7452,Z491⟩,⟨Z1382,Z5537,Z1382,Z1382⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z6924,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4825,Z7674,(R Z722 u94 94)⟩,⟨Z1659,(R Z5708 u38 38),Z1659,Z1659⟩,⟨Z2541,(R Z6619 u116 116),Z2541,Z2541⟩,⟨Z3553,Z7045,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7186,(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R Z5018 u76 76),(R Z7837 u116 116),(R u86 Z1057 86)⟩,⟨Z1900,(R Z5958 u68 68),Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R Z6762 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4134,Z7303,(R u79 Z341 79)⟩,⟨Z1291,Z5171,Z1291,Z1291⟩,⟨Z2139,(R Z6143 u104 104),Z2139,Z2139⟩,⟨(R (R u124 (R Z3118 u116 116) 124) u128 128),(R Z6861 u68 68),(R (R u124 (R Z3118 u116 116) 124) u128 128),(R (R u124 (R Z3118 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4578,(R Z7571 u104 104),(R u79 Z557 79)⟩,⟨(R u20 Z1411 20),Z5565,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2358,(R Z6423 u104 104),Z2358,Z2358⟩,⟨Z3327,Z6963,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4858,(R Z7741 u104 104),(R u79 Z749 79)⟩,⟨Z1751,Z5729,Z1751,Z1751⟩,⟨(R u113 Z2577 113),Z6659,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3617,Z7074,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3829,Z7228,(R u20 Z161 20)⟩,⟨Z1141,Z5092,Z1141,Z1141⟩,⟨Z1968,(R Z6006 u68 68),Z1968,Z1968⟩,⟨(R u49 Z2914 49),(R Z6784 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4318,Z7357,(R u88 Z382 88)⟩,⟨(R u30 Z1307 30),(R Z5457 u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2155,Z6182,Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R Z6877 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4652 u106 106),(R Z7609 u116 116),(R u15 Z622 15)⟩,⟨(R Z1496 u94 94),Z5607,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6534,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z6998 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4886 u106 106),Z7758,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,(R Z5761 u106 106),Z1799,Z1799⟩,⟨Z2700,(R Z6702 u116 116),Z2700,Z2700⟩,⟨Z3652,Z7112,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7129,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4902,(R Z7763 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z5771 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2718 49),Z6711,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3845,Z7236,(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z5103,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1973 u104 104),(R (R Z6018 u68 68) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6791 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4334 u38 38),(R Z7374 u116 116),(R u1 Z411 1)⟩,⟨Z1322,Z5472,Z1322,Z1322⟩,⟨Z2209,Z6199,Z2209,Z2209⟩,⟨Z3194,(R (R Z6882 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R Z7617 u104 104),(R u79 Z646 79)⟩,⟨(R u30 Z1504 30),Z5616,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6546,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3437,Z7007,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7154 u104 104),(R u65 Z26 65)⟩,⟨Z962,(R (R Z4970 u38 38) u76 76),Z7792,Z962⟩,⟨Z1831,(R (R Z5801 u38 38) u106 106),Z1831,Z1831⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6731 u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3978,Z7266,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5128,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2029 u111 111),Z6063,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2989 u60 60),(R (R Z6822 u68 68) u104 104),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z465,Z4470,(R Z7427 u104 104),Z465⟩,⟨Z1356,Z5521,Z1356,Z1356⟩,⟨(R (R Z2263 u48 48) u60 60),Z6230,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u63 Z3234 63),Z6907,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,Z4765,(R Z7653 u104 104),Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5669,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6591 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3508,(R Z7031 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7171 u116 116),(R u1 Z43 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5003 u38 38) u76 76),(R Z7822 u104 104),(R (R u20 Z991 20) u24 24)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5851 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2800,(R Z6749 u68 68),Z2800,Z2800⟩⟩,⟨⟨(R u15 Z302 15),(R Z4078 u76 76),(R Z7287 u116 116),(R u15 Z302 15)⟩,⟨Z1268,Z5154,Z1268,Z1268⟩,⟨Z2108,Z6102,Z2108,Z2108⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6849 u68 68) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4550,(R Z7470 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1393,(R Z5544 u106 106),Z1393,Z1393⟩,⟨Z2331,Z6330,Z2331,Z2331⟩,⟨(R u63 Z3268 63),Z6936,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4838,(R Z7682 u116 116),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5714,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6631 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,(R Z7050 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7196,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5024 u38 38) u76 76),(R Z7843 u116 116),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1919,(R Z5970 u68 68),Z1919,Z1919⟩,⟨Z2859,(R Z6769 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z353,Z4148,Z7324,Z353⟩,⟨Z1296,Z5419,Z1296,Z1296⟩,⟨Z2144,Z6151,Z2144,Z2144⟩,⟨Z3124,(R (R (R Z6866 u68 68) u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z579,(R (R Z4593 u38 38) u106 106),(R Z7590 u104 104),Z579⟩,⟨(R (R Z1441 u76 76) u84 84),Z5580,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2373 u38 38),Z6441,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3378,Z6969,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),Z4867,Z7747,(R u15 Z759 15)⟩,⟨Z1761,Z5740,Z1761,Z1761⟩,⟨(R u49 Z2598 49),Z6674,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3633,Z7097,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7133,(R u1 Z8 1)⟩,⟨(R u20 Z878 20),(R Z4910 u76 76),(R Z7767 u116 116),(R u20 Z878 20)⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u113 Z2732 113),(R Z6718 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7250 u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),Z5107,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,(R Z6026 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6809 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4374,(R Z7385 u116 116),(R u1 Z423 1)⟩,⟨Z1329,(R Z5488 u106 106),Z1329,Z1329⟩,⟨Z2224,(R Z6206 u104 104),Z2224,Z2224⟩,⟨Z3198,Z6886,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4743 u76 76),(R Z7627 u116 116),(R u79 Z657 79)⟩,⟨(R u30 Z1512 30),(R Z5635 u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2509 49),(R Z6558 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7014,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7158,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z4979 u76 76),(R Z7797 u104 104),(R Z967 u84 84)⟩,⟨Z1835,(R Z5810 u38 38),Z1835,Z1835⟩,⟨(R u86 Z2783 86),(R Z6736 u68 68),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u86 Z281 86),Z4002,(R Z7273 u104 104),(R u86 Z281 86)⟩,⟨Z1239,Z5137,Z1239,Z1239⟩,⟨Z2049,(R Z6075 u104 104),Z2049,Z2049⟩,⟨(R u124 Z2995 124),(R (R Z6826 u68 68) u116 116),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z478,Z4510,Z7445,Z478⟩,⟨Z1366,Z5529,Z1366,Z1366⟩,⟨(R u124 Z2276 124),Z6246,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3241 63),(R Z6914 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,(R Z4806 u106 106),(R Z7667 u104 104),Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5675 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6599,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3522,(R Z7035 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,Z7176,(R u65 Z67 65)⟩,⟨(R Z1044 u22 22),(R Z5009 u76 76),(R Z7828 u104 104),(R Z1044 u22 22)⟩,⟨Z1887,(R Z5875 u68 68),Z1887,Z1887⟩,⟨(R u63 Z2821 63),(R Z6755 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4092 u76 76),Z7292,(R u15 Z314 15)⟩,⟨Z1283,(R Z5159 u38 38),Z1283,Z1283⟩,⟨Z2125,Z6118,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4556 u38 38),(R Z7476 u116 116),(R u15 Z518 15)⟩,⟨Z1397,(R Z5551 u38 38),Z1397,Z1397⟩,⟨(R Z2343 u111 111),Z6343,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3319,Z6941,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z741 15),Z4849,(R Z7734 u104 104),(R u15 Z741 15)⟩,⟨Z1712,(R Z5719 u38 38),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3601,Z7058,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z146,Z3813,Z7217,Z146⟩,⟨(R u86 Z1112 86),(R (R Z5039 u76 76) u106 106),(R Z7847 u116 116),(R u86 Z1112 86)⟩,⟨Z1955,(R Z5991 u68 68),Z1955,Z1955⟩,⟨(R Z2882 u24 24),(R Z6775 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z364,Z4158,Z7333,Z364⟩,⟨(R u30 Z1300 30),Z5431,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2148,(R Z6159 u116 116),Z2148,Z2148⟩,⟨(R u127 Z3151 127),(R Z6870 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,(R Z4598 u38 38),(R Z7594 u116 116),Z586⟩,⟨(R u30 Z1454 30),(R Z5589 u38 38),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u112 Z2378 112),Z6462,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z6978,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),(R Z4873 u38 38),(R (R Z7751 u104 104) u116 116),(R u15 Z764 15)⟩,⟨Z1770,Z5751,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6682,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,Z7101,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7142 u116 116),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R Z4918 u76 76),(R Z7776 u104 104),(R Z914 u84 84)⟩,⟨Z1822,(R (R Z5789 u38 38) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R Z6723 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R Z7254 u116 116),(R u65 Z238 65)⟩,⟨Z1181,Z5112,Z1181,Z1181⟩,⟨Z2002,Z6034,Z2002,Z2002⟩,⟨(R u113 Z2956 113),(R Z6813 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4410,Z7393,(R u65 Z440 65)⟩,⟨(R Z1336 u94 94),Z5509,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2238 u111 111),Z6214,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3220,(R Z6894 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z669,Z4754,Z7632,Z669⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5654 u38 38),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2515 49),Z6563,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z7018 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z7163,Z35⟩,⟨(R u20 Z974 20),(R (R Z4984 u76 76) u106 106),(R Z7805 u116 116),(R u20 Z974 20)⟩,⟨Z1842,(R Z5820 u106 106),Z1842,Z1842⟩,⟨(R u86 Z2792 86),(R (R Z6741 u68 68) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z288,Z4012,(R Z7277 u104 104),Z288⟩,⟨Z1256,(R Z5141 u106 106),Z1256,Z1256⟩,⟨Z2083,Z6083,Z2083,Z2083⟩,⟨(R u124 Z3006 124),(R Z6840 u68 68),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z483,Z4524,Z7449,Z483⟩,⟨Z1375,Z5534,Z1375,Z1375⟩,⟨Z2318,(R Z6283 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z6919,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4818,(R Z7671 u104 104),Z719⟩,⟨(R Z1631 u24 24),(R Z5690 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),Z6611,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,Z7041,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7183,(R u65 Z71 65)⟩,⟨(R u86 Z1051 86),(R (R Z5014 u76 76) u106 106),(R Z7832 u104 104),(R u86 Z1051 86)⟩,⟨(R Z1896 u38 38),(R Z5943 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6759 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4112 u76 76),Z7299,(R u79 Z334 79)⟩,⟨Z1288,Z5166,Z1288,Z1288⟩,⟨(R Z2134 u106 106),Z6135,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3101 124),(R Z6857 u68 68),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4568,Z7485,(R u79 Z551 79)⟩,⟨(R u20 Z1405 20),(R Z5558 u38 38),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2348,Z6410,Z2348,Z2348⟩,⟨Z3324,Z6945,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),Z4853,(R Z7738 u116 116),(R u79 Z745 79)⟩,⟨Z1736,(R Z5725 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2574 113),(R Z6651 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3613,Z7066,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,Z7222,(R u20 Z158 20)⟩,⟨(R u86 Z1121 86),(R Z5055 u76 76),Z7851,(R u86 Z1121 86)⟩,⟨Z1959,(R Z5999 u68 68),Z1959,Z1959⟩,⟨(R u88 Z2889 88),(R Z6780 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z377 u24 24),Z4178,(R Z7340 u116 116),(R Z377 u24 24)⟩,⟨Z1304,Z5453,Z1304,Z1304⟩,⟨Z2152,Z6167,Z2152,Z2152⟩,⟨(R u127 Z3162 127),(R Z6874 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,Z4626,Z7603,Z590⟩,⟨Z1493,Z5600,Z1493,Z1493⟩,⟨(R u112 Z2390 112),Z6478,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3413,Z6995,Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4878,Z7755,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1789,(R Z5756 u38 38),Z1789,Z1789⟩,⟨(R u20 Z2654 20),Z6695,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3647,Z7105,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7149 u116 116),(R u65 Z22 65)⟩,⟨Z936,(R Z4966 u76 76),(R Z7781 u104 104),Z936⟩,⟨Z1827,(R Z5795 u38 38),Z1827,Z1827⟩,⟨Z2753,(R Z6727 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z258,Z3885,Z7259,Z258⟩,⟨(R u88 Z1217 88),(R Z5118 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6043,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2984,(R Z6817 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),Z4428,Z7397,(R u65 Z449 65)⟩,⟨(R Z1340 u94 94),(R Z5514 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2244,(R Z6222 u116 116),Z2244,Z2244⟩,⟨(R (R Z3227 u94 94) u128 128),Z6900,(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z689,(R Z4759 u38 38),Z7647,Z689⟩,⟨Z1553,Z5662,Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z6575 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R Z7024 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R Z7167 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z984 20),(R (R Z4993 u38 38) u76 76),(R Z7816 u116 116),(R u20 Z984 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5831,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2796,(R (R Z6745 u68 68) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u86 Z292 86),(R Z4050 u76 76),Z7281,(R u86 Z292 86)⟩,⟨Z1262,Z5149,Z1262,Z1262⟩,⟨Z2099,Z6094,Z2099,Z2099⟩,⟨(R u63 Z3036 63),(R Z6844 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,Z4534,(R Z7458 u116 116),Z502⟩,⟨Z1388,Z5539,Z1388,Z1388⟩,⟨Z2327,Z6302,Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z6925 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4827,Z7677,(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5709,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6622,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3557,(R Z7046 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,Z7187,(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),(R Z5020 u76 76),Z7839,(R u86 Z1058 86)⟩,⟨Z1905,(R Z5959 u68 68),Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R Z6763 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4135,(R Z7304 u116 116),(R u79 Z343 79)⟩,⟨Z1292,(R Z5175 u106 106),Z1292,Z1292⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨(R (R u124 (R Z3119 u116 116) 124) u128 128),(R Z6862 u68 68),(R (R u124 (R Z3119 u116 116) 124) u128 128),(R (R u124 (R Z3119 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4580,(R Z7575 u116 116),(R Z562 u76 76)⟩,⟨Z1421,(R Z5569 u106 106),Z1421,Z1421⟩,⟨Z2367,Z6426,Z2367,Z2367⟩,⟨Z3352,(R Z6964 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R Z4859 u38 38),Z7742,(R u79 Z751 79)⟩,⟨Z1754,Z5731,Z1754,Z1754⟩,⟨(R Z2593 u116 116),(R Z6662 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3618,(R Z7075 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R Z7231 u104 104),Z163⟩,⟨Z1142,(R Z5093 u38 38),Z1142,Z1142⟩,⟨Z1969,(R Z6007 u68 68),Z1969,Z1969⟩,⟨(R u49 Z2920 49),(R (R Z6786 u68 68) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4322,(R Z7359 u116 116),(R u88 Z393 88)⟩,⟨Z1308,(R Z5464 u38 38),Z1308,Z1308⟩,⟨Z2156,Z6186,Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4684,Z7610,(R u15 Z631 15)⟩,⟨(R Z1497 u94 94),(R Z5608 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z6999,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4888 u106 106),Z7759,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,Z5762,Z1800,Z1800⟩,⟨(R u49 Z2701 49),(R Z6703 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3656,Z7114,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7130 u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4907 u76 76),Z7764,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5773 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6713 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,Z7237,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z5104,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1974 u104 104),(R (R Z6019 u68 68) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6792 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4341 u106 106),Z7375,(R u1 Z414 1)⟩,⟨Z1323,(R (R Z5474 u38 38) u106 106),Z1323,Z1323⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨(R u30 Z3195 30),(R Z6883 u68 68),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4737 u76 76),Z7618,(R u79 Z647 79)⟩,⟨(R u30 Z1506 30),(R (R Z5618 u38 38) u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6547,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3439,Z7008,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3704,(R (R Z7155 u104 104) u116 116),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z4972 u76 76) u106 106),(R Z7794 u116 116),(R Z964 u84 84)⟩,⟨Z1832,(R Z5802 u38 38),Z1832,Z1832⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6732 u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3980,(R Z7269 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5129 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2036,Z6067,Z2036,Z2036⟩,⟨Z2990,(R Z6823 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z471,Z4476,Z7429,Z471⟩,⟨Z1357,Z5522,Z1357,Z1357⟩,⟨(R (R Z2268 u48 48) u60 60),Z6231,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u63 Z3235 63),(R Z6910 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,Z4767,Z7655,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5671,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6594,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,Z7032,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7172,(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5004 u76 76),(R (R Z7824 u104 104) u116 116),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5854,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2811 63),(R Z6751 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4080 u76 76),Z7289,(R u15 Z305 15)⟩,⟨Z1273,Z5156,Z1273,Z1273⟩,⟨Z2109,Z6103,Z2109,Z2109⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6850 u68 68),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4552,(R (R Z7471 u104 104) u116 116),(R Z510 u106 106)⟩,⟨Z1394,Z5545,Z1394,Z1394⟩,⟨Z2338,(R Z6338 u116 116),Z2338,Z2338⟩,⟨(R u63 Z3273 63),Z6937,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4839,Z7684,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6634 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,Z7051,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7199 u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5026 u38 38) u76 76),Z7844,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1920,(R Z5978 u68 68),Z1920,Z1920⟩,⟨Z2870,(R (R Z6772 u68 68) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z354,Z4150,Z7328,Z354⟩,⟨Z1297,Z5420,Z1297,Z1297⟩,⟨Z2145,Z6154,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R (R Z6867 u68 68) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,(R (R Z4594 u38 38) u106 106),Z7591,Z580⟩,⟨Z1447,Z5585,Z1447,Z1447⟩,⟨(R (R Z2374 u38 38) u48 48),Z6446,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3380,Z6970,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R Z4868 u38 38),(R Z7748 u104 104),(R u15 Z760 15)⟩,⟨(R Z1762 u106 106),Z5742,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),Z6675,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,Z7098,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R Z7134 u116 116),(R u1 Z9 1)⟩,⟨(R Z889 u22 22),(R Z4911 u76 76),Z7768,(R Z889 u22 22)⟩,⟨Z1819,Z5780,Z1819,Z1819⟩,⟨(R u113 Z2733 113),(R Z6719 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7251,(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),(R Z5108 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1978,(R Z6027 u68 68),Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z6810 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4378,Z7387,(R u1 Z426 1)⟩,⟨Z1330,(R Z5489 u106 106),Z1330,Z1330⟩,⟨Z2229,(R Z6207 u104 104),Z2229,Z2229⟩,⟨Z3208,Z6888,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4744 u76 76) u106 106),Z7628,(R u79 Z658 79)⟩,⟨(R u30 Z1513 30),(R Z5637 u106 106),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2510 49),(R Z6559 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,Z7015,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7159,(R u65 Z31 65)⟩,⟨Z969,(R Z4980 u76 76),(R Z7799 u104 104),Z969⟩,⟨Z1836,(R Z5815 u38 38),Z1836,Z1836⟩,⟨(R u86 Z2788 86),(R Z6738 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z283 86),Z4006,(R Z7274 u104 104),(R u86 Z283 86)⟩,⟨Z1242,Z5138,Z1242,Z1242⟩,⟨(R (R Z2051 u38 38) u48 48),Z6078,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2998,(R Z6827 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z480,Z4516,(R Z7446 u104 104),Z480⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6267 u104 104),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u63 Z3242 63),Z6915,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,Z4815,(R Z7668 u104 104),Z712⟩,⟨Z1606,(R Z5677 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R Z6603 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,Z7036,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7178,(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z5011 u76 76),(R Z7829 u104 104),(R Z1045 u22 22)⟩,⟨(R Z1892 u38 38),Z5915,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6756 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4096 u76 76) u106 106),Z7294,(R u15 Z320 15)⟩,⟨Z1285,(R Z5160 u38 38),Z1285,Z1285⟩,⟨(R Z2130 u106 106),Z6122,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6854 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4558,(R Z7480 u116 116),(R u15 Z519 15)⟩,⟨(R u20 Z1399 20),(R (R Z5552 u38 38) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2344 u111 111),Z6346,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3320,Z6942,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R Z4850 u38 38),Z7735,(R u79 Z742 79)⟩,⟨(R Z1733 u38 38),(R Z5720 u38 38),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2551 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3602,Z7062,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3814,Z7218,(R u20 Z147 20)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5041 u76 76) u106 106),Z7848,(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1956,(R Z5994 u68 68),Z1956,Z1956⟩,⟨(R Z2883 u24 24),(R (R Z6776 u68 68) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z366,(R Z4162 u106 106),(R Z7336 u104 104),Z366⟩,⟨(R u30 Z1301 30),(R Z5436 u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2149,Z6162,Z2149,Z2149⟩,⟨(R u127 Z3152 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z587,(R Z4602 u38 38),Z7595,Z587⟩,⟨Z1473,Z5597,Z1473,Z1473⟩,⟨Z2383,(R Z6467 u104 104),Z2383,Z2383⟩,⟨Z3397,(R Z6979 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R Z4875 u38 38),(R Z7752 u104 104),(R u15 Z766 15)⟩,⟨Z1786,(R Z5753 u38 38),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z6683,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7102,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7143,(R u65 Z19 65)⟩,⟨Z917,(R Z4920 u76 76),(R Z7777 u104 104),Z917⟩,⟨Z1823,(R Z5790 u38 38),Z1823,Z1823⟩,⟨(R u113 Z2744 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7255,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5114,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2015,Z6035,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6814 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4418,Z7394,(R u65 Z441 65)⟩,⟨(R Z1337 u94 94),Z5510,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2240 u111 111),Z6215,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3224 u128 128),Z6896,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z671,Z4756,Z7643,Z671⟩,⟨(R u30 (R Z1522 u22 22) 30),(R Z5656 u106 106),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u49 Z2518 49),Z6566,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z7019 u104 104) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z7164 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z978 20),(R Z4990 u76 76),(R Z7809 u116 116),(R u20 Z978 20)⟩,⟨Z1843,Z5823,Z1843,Z1843⟩,⟨Z2793,(R Z6742 u68 68),Z2793,Z2793⟩⟩,⟨⟨(R u86 Z289 86),(R Z4014 u38 38),Z7278,(R u86 Z289 86)⟩,⟨Z1257,Z5145,Z1257,Z1257⟩,⟨Z2084,Z6087,Z2084,Z2084⟩,⟨Z3009,(R (R Z6841 u68 68) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z484,(R Z4528 u106 106),(R Z7450 u116 116),Z484⟩,⟨Z1376,(R Z5535 u106 106),Z1376,Z1376⟩,⟨Z2319,Z6286,Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z6920,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4819 u106 106),(R Z7672 u104 104),(R Z720 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5692 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2539 113),Z6615,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3540,Z7043,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,Z7184,(R Z87 u68 68)⟩,⟨(R u86 Z1052 86),(R Z5015 u76 76),Z7833,(R u86 Z1052 86)⟩,⟨Z1897,(R Z5954 u68 68),Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z6760 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4130,(R Z7300 u104 104),(R u79 Z335 79)⟩,⟨(R u30 Z1289 30),Z5167,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2137,Z6138,Z2137,Z2137⟩,⟨(R u124 Z3107 124),(R Z6858 u68 68),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4570,(R Z7487 u116 116),(R u79 Z555 79)⟩,⟨Z1406,Z5560,Z1406,Z1406⟩,⟨Z2354,Z6414,Z2354,Z2354⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4854,Z7739,(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),Z5726,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2575 113),Z6654,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3614,Z7067,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7224 u116 116),Z159⟩,⟨(R (R u86 Z1127 86) u94 94),Z5088,(R Z7852 u116 116),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1960,(R (R Z6002 u68 68) u104 104),Z1960,Z1960⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z6781 u68 68),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z378 u24 24),Z4186,Z7341,(R Z378 u24 24)⟩,⟨(R u30 Z1305 30),Z5454,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2153,Z6170,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,Z4628,Z7604,Z591⟩,⟨(R Z1494 u94 94),(R Z5601 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2394,(R Z6482 u116 116),Z2394,Z2394⟩,⟨Z3415,Z6996,Z3415,Z3415⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4882,(R Z7756 u116 116),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1791,(R Z5758 u38 38),Z1791,Z1791⟩,⟨(R u20 Z2666 20),Z6698,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3649,Z7106,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,Z7150,(R u65 Z23 65)⟩,⟨Z937,(R Z4967 u76 76),(R Z7784 u116 116),Z937⟩,⟨Z1828,(R (R Z5796 u38 38) u106 106),Z1828,Z1828⟩,⟨(R Z2774 u38 38),(R (R Z6728 u68 68) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R Z7262 u116 116),(R Z268 u22 22)⟩,⟨(R u88 Z1218 88),(R Z5120 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6050,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2986 u60 60),(R Z6819 u68 68),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z450 65),Z4432,Z7413,(R u65 Z450 65)⟩,⟨Z1341,Z5515,Z1341,Z1341⟩,⟨Z2246,(R Z6223 u116 116),Z2246,Z2246⟩,⟨(R (R Z3229 u94 94) u128 128),Z6901,(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨(R u30 Z690 30),Z4760,Z7648,(R u30 Z690 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5663 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6579,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7027,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7168,(R u1 Z40 1)⟩,⟨(R u20 Z985 20),(R (R Z4995 u76 76) u106 106),Z7817,(R u20 Z985 20)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5836,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u86 Z2797 86),(R Z6746 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4052 u76 76),Z7282,(R u86 Z293 86)⟩,⟨Z1264,(R Z5150 u106 106),Z1264,Z1264⟩,⟨Z2104,Z6095,Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4536,Z7466,(R Z506 u76 76)⟩,⟨Z1389,Z5541,Z1389,Z1389⟩,⟨Z2328,Z6310,Z2328,Z2328⟩,⟨(R u127 Z3261 127),Z6928,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4829 u38 38),Z7678,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6623,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,Z7047,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7192,(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5021 u38 38) u76 76),(R Z7840 u116 116),Z1063⟩,⟨Z1906,(R Z5962 u68 68),Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R Z6764 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,Z7305,(R u79 Z344 79)⟩,⟨(R u30 Z1293 30),(R Z5177 u106 106),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2141,Z6147,Z2141,Z2141⟩,⟨(R (R u124 Z3120 124) u128 128),(R (R Z6863 u68 68) u104 104),(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩⟩,⟨⟨Z567,Z4586,Z7577,Z567⟩,⟨(R u124 Z1424 124),(R Z5571 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6430,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3372,Z6966,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),(R Z4861 u106 106),Z7743,(R u79 Z752 79)⟩,⟨Z1757,(R Z5735 u106 106),Z1757,Z1757⟩,⟨Z2594,(R Z6663 u116 116),Z2594,Z2594⟩,⟨Z3619,(R Z7079 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3832,Z7233,Z194⟩,⟨(R Z1150 u24 24),(R Z5095 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1970,(R Z6010 u68 68),Z1970,Z1970⟩,⟨(R u49 Z2921 49),(R Z6787 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4326,Z7360,(R (R Z401 u68 68) u104 104)⟩,⟨Z1316,Z5465,Z1316,Z1316⟩,⟨Z2158,Z6194,Z2158,Z2158⟩,⟨Z3175,(R Z6879 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z633 15),Z4690,(R Z7614 u104 104),(R u15 Z633 15)⟩,⟨Z1499,(R Z5610 u106 106),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6538,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z7000,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4889,(R Z7760 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z5767,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R Z6706 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R Z7115 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,Z7131,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4908 u76 76),Z7765,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,Z5774,Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R Z6714 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,Z7248,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),Z5105,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1975,(R Z6022 u68 68),Z1975,Z1975⟩,⟨(R u113 Z2943 113),(R Z6806 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4366,(R (R Z7380 u104 104) u116 116),(R u1 Z415 1)⟩,⟨Z1324,(R Z5478 u38 38),Z1324,Z1324⟩,⟨Z2214,Z6203,Z2214,Z2214⟩,⟨(R u30 Z3196 30),Z6884,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4740 u76 76),Z7621,(R u79 Z648 79)⟩,⟨(R u30 Z1507 30),(R Z5622 u38 38),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6551,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3451,(R Z7009 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R Z7156 u104 104),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R Z4976 u76 76),(R Z7795 u116 116),(R Z965 u84 84)⟩,⟨Z1833,(R Z5806 u38 38),Z1833,Z1833⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6733 u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3990,Z7271,(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,(R Z5131 u106 106),Z1235,Z1235⟩,⟨Z2037,Z6070,Z2037,Z2037⟩,⟨(R Z2991 u60 60),(R Z6824 u68 68),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z472,(R Z4478 u38 38),(R Z7431 u116 116),Z472⟩,⟨Z1362,(R Z5523 u38 38),Z1362,Z1362⟩,⟨(R u112 Z2273 112),Z6234,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3237 63),Z6911,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4802,(R Z7657 u116 116),Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5673 u38 38) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6595,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,Z7033,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z7173,(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z5005 u76 76) u106 106),(R Z7825 u104 104),(R (R u20 Z996 20) u24 24)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6752 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4084 u76 76),(R Z7290 u116 116),(R u15 Z308 15)⟩,⟨Z1274,(R Z5157 u38 38),Z1274,Z1274⟩,⟨Z2121,Z6106,Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z6851 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4553 u38 38),(R Z7472 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1395,Z5548,Z1395,Z1395⟩,⟨Z2340,(R Z6339 u116 116),Z2340,Z2340⟩,⟨Z3317,Z6938,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z737 15),(R Z4840 u38 38),(R Z7685 u116 116),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6635 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,Z7052,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7201,(R u65 Z130 65)⟩,⟨(R u86 Z1108 86),(R (R Z5028 u38 38) u76 76),Z7845,(R u86 Z1108 86)⟩,⟨Z1922,(R Z5982 u68 68),Z1922,Z1922⟩,⟨Z2871,(R Z6773 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z357,Z4152,Z7330,Z357⟩,⟨Z1298,(R Z5424 u106 106),Z1298,Z1298⟩,⟨Z2146,Z6155,Z2146,Z2146⟩,⟨(R u63 Z3136 63),(R (R Z6868 u68 68) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z581,(R (R Z4595 u38 38) u106 106),Z7592,Z581⟩,⟨(R u30 Z1452 30),Z5587,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u112 Z2376 112),Z6454,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,(R Z6975 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4869 u38 38) u106 106),(R Z7749 u104 104),(R u15 Z761 15)⟩,⟨(R Z1763 u106 106),Z5744,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),(R Z6678 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7099,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7135,(R u1 Z12 1)⟩,⟨(R u86 Z907 86),(R (R Z4912 u38 38) u76 76),Z7770,(R u86 Z907 86)⟩,⟨Z1820,Z5782,Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R Z6721 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7252,(R u65 Z233 65)⟩,⟨Z1167,Z5109,Z1167,Z1167⟩,⟨Z1984,Z6030,Z1984,Z1984⟩,⟨(R u113 Z2953 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4382,(R Z7389 u116 116),(R u65 Z434 65)⟩,⟨Z1334,(R Z5491 u106 106),Z1334,Z1334⟩,⟨(R Z2236 u111 111),Z6210,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u76 76),(R Z7630 u116 116),(R u79 Z659 79)⟩,⟨(R u30 Z1516 30),Z5651,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2511 49),Z6561,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,(R Z7016 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7160 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z972 20),(R Z4981 u76 76),(R (R Z7800 u104 104) u116 116),(R u20 Z972 20)⟩,⟨Z1837,(R Z5817 u106 106),Z1837,Z1837⟩,⟨(R u86 Z2789 86),(R Z6739 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u86 Z285 86),Z4008,(R (R Z7275 u104 104) u116 116),(R u86 Z285 86)⟩,⟨Z1251,(R Z5139 u38 38),Z1251,Z1251⟩,⟨(R (R Z2052 u38 38) u48 48),Z6079,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u124 Z3002 124),(R Z6828 u68 68),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z481,(R Z4518 u38 38),Z7447,Z481⟩,⟨Z1370,Z5532,Z1370,Z1370⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z6916,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,Z4816,(R Z7669 u104 104),Z715⟩,⟨(R u30 Z1618 30),(R Z5679 u38 38),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u113 Z2536 113),Z6607,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,Z7037,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,Z7180,(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),(R (R Z5012 u38 38) u76 76),(R (R Z7830 u104 104) u116 116),(R Z1046 u22 22)⟩,⟨(R Z1893 u38 38),Z5931,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6757 u68 68) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4098 u76 76),Z7295,(R u79 Z328 79)⟩,⟨Z1286,(R Z5162 u38 38),Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z6130,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6855 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4560,(R Z7483 u116 116),(R u15 Z531 15)⟩,⟨Z1400,(R Z5553 u38 38),Z1400,Z1400⟩,⟨(R Z2345 u111 111),Z6347,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3321,(R Z6943 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),Z4851,Z7736,(R u79 Z743 79)⟩,⟨(R Z1734 u38 38),(R Z5722 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2572 113),(R Z6646 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3603,Z7064,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z148,Z3816,(R Z7220 u104 104),Z148⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5042 u76 76),(R Z7849 u116 116),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z1957,(R Z5995 u68 68),Z1957,Z1957⟩,⟨(R Z2884 u24 24),(R Z6777 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4164 u106 106),Z7338,(R Z374 u24 24)⟩,⟨Z1302,Z5443,Z1302,Z1302⟩,⟨Z2150,Z6163,Z2150,Z2150⟩,⟨(R u127 Z3153 127),(R Z6872 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z588,(R Z4610 u38 38),Z7596,Z588⟩,⟨Z1491,Z5598,Z1491,Z1491⟩,⟨(R u112 Z2388 112),Z6470,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,Z6992,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z786 79),(R Z4876 u106 106),(R Z7753 u104 104),(R u79 Z786 79)⟩,⟨Z1787,(R (R Z5754 u38 38) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6686,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z7103,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7144,(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R (R Z4957 u38 38) u76 76),(R (R Z7779 u104 104) u116 116),(R u20 Z922 20)⟩,⟨Z1824,(R Z5791 u38 38),Z1824,Z1824⟩,⟨(R u113 Z2745 113),(R Z6725 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3881,Z7256,Z244⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5115,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2016,Z6038,Z2016,Z2016⟩,⟨Z2961,(R (R Z6815 u68 68) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R Z7395 u116 116),(R u65 Z446 65)⟩,⟨Z1338,Z5511,Z1338,Z1338⟩,⟨(R Z2241 u111 111),Z6218,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z6898 u116 116),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z676,Z4757,(R Z7645 u104 104),Z676⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5657,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u49 Z2524 49),Z6567,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7020 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,Z7165,(R u1 Z37 1)⟩,⟨(R u20 Z979 20),(R Z4991 u76 76),Z7810,(R u20 Z979 20)⟩,⟨Z1844,Z5825,Z1844,Z1844⟩,⟨(R u86 Z2794 86),(R Z6743 u68 68),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z290 86),Z4040,Z7279,(R u86 Z290 86)⟩,⟨Z1259,Z5147,Z1259,Z1259⟩,⟨Z2090,(R Z6090 u116 116),Z2090,Z2090⟩,⟨(R Z3016 u106 106),(R Z6842 u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z485,Z4530,Z7451,Z485⟩,⟨Z1381,Z5536,Z1381,Z1381⟩,⟨Z2321,Z6290,Z2321,Z2321⟩,⟨(R u127 Z3256 127),Z6922,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4823,Z7673,(R Z721 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5706,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u113 Z2540 113),(R Z6618 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,Z7044,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7185 u116 116),Z88⟩,⟨(R u86 Z1053 86),(R Z5016 u76 76),Z7836,(R u86 Z1053 86)⟩,⟨Z1899,(R Z5955 u68 68),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R Z6761 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4133,Z7301,(R u79 Z340 79)⟩,⟨Z1290,Z5169,Z1290,Z1290⟩,⟨Z2138,Z6139,Z2138,Z2138⟩,⟨(R u124 Z3113 124),(R (R Z6860 u68 68) u116 116),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4572,Z7488,(R u79 Z556 79)⟩,⟨(R u20 Z1408 20),Z5563,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2355,Z6418,Z2355,Z2355⟩,⟨Z3326,Z6962,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4856,Z7740,(R u79 Z748 79)⟩,⟨Z1750,Z5727,Z1750,Z1750⟩,⟨(R u113 Z2576 113),Z6655,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3616,Z7070,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3827,Z7226,(R u20 Z160 20)⟩,⟨Z1129,Z5090,Z1129,Z1129⟩,⟨Z1967,(R (R Z6003 u68 68) u104 104),Z1967,Z1967⟩,⟨Z2912,(R Z6783 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R Z379 u24 24),Z4314,Z7356,(R Z379 u24 24)⟩,⟨(R u30 Z1306 30),(R Z5455 u38 38),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2154,Z6174,Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R Z6876 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4640,(R Z7605 u104 104),Z618⟩,⟨(R Z1495 u94 94),Z5605,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2399 u106 106),Z6490,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3417,Z6997,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4884 u106 106),Z7757,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1796,(R Z5760 u38 38),Z1796,Z1796⟩,⟨(R Z2668 u60 60),Z6699,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3651,(R Z7111 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,(R Z7152 u104 104),(R u65 Z24 65)⟩,⟨Z960,(R Z4968 u76 76),(R Z7788 u116 116),Z960⟩,⟨Z1829,(R (R Z5797 u38 38) u106 106),Z1829,Z1829⟩,⟨(R Z2775 u22 22),(R Z6729 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z269 u38 38),Z3934,Z7264,(R Z269 u38 38)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5126,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6054,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2987 u60 60),(R Z6820 u68 68),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4460,Z7422,(R u65 Z452 65)⟩,⟨Z1343,Z5516,Z1343,Z1343⟩,⟨Z2251,Z6226,Z2251,Z2251⟩,⟨(R u63 Z3232 63),Z6904,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4761 u106 106),(R Z7649 u116 116),(R u30 Z691 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5665 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6587,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R Z7028 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7169,(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R Z5001 u76 76),(R Z7819 u104 104),(R u20 Z986 20)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5838 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u86 Z2798 86),(R Z6747 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z295,(R Z4062 u76 76),(R Z7284 u116 116),Z295⟩,⟨Z1265,Z5151,Z1265,Z1265⟩,⟨Z2105,Z6098,Z2105,Z2105⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6846 u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4542,Z7467,(R (R Z507 u76 76) u106 106)⟩,⟨Z1390,(R Z5542 u38 38),Z1390,Z1390⟩,⟨Z2329,Z6314,Z2329,Z2329⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z6929 u116 116),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4830,(R Z7679 u116 116),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5711,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6626,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,Z7048,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7194,(R u65 Z126 65)⟩,⟨Z1075,(R (R (R Z5022 u38 38) u76 76) u106 106),(R Z7841 u116 116),Z1075⟩,⟨Z1911,(R Z5963 u68 68),Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z6766 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,Z7306,(R u79 Z346 79)⟩,⟨(R u30 Z1294 30),Z5178,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2142,Z6149,Z2142,Z2142⟩,⟨(R (R u124 (R Z3122 u116 116) 124) u128 128),(R (R Z6864 u68 68) u104 104),(R (R u124 (R Z3122 u116 116) 124) u128 128),(R (R u124 (R Z3122 u116 116) 124) u128 128)⟩⟩,⟨⟨Z574,Z4588,Z7588,Z574⟩,⟨(R u124 Z1427 124),Z5572,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6438 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3375,Z6967,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),Z4863,(R Z7745 u116 116),(R u79 Z754 79)⟩,⟨(R Z1759 u106 106),(R Z5737 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3620,Z7080,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,Z7234,(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),Z5101,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1971 u104 104),(R Z6011 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6788 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,Z4328,Z7361,Z406⟩,⟨Z1317,(R Z5466 u106 106),Z1317,Z1317⟩,⟨Z2189,Z6195,Z2189,Z2189⟩,⟨Z3177,(R Z6880 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R (R Z7615 u104 104) u116 116),(R u15 Z634 15)⟩,⟨(R u30 Z1501 30),Z5611,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u112 Z2493 112),Z6539,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3434,Z7005,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4895,Z7761,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z5768 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6707 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,Z7116,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36216 ok36216)
