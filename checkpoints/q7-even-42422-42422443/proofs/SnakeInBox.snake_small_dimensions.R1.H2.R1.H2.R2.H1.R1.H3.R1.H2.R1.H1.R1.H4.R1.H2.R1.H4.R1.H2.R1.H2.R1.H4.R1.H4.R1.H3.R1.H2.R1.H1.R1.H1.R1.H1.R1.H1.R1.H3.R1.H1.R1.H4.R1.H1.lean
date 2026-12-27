import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 917550) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523123217) (lf 8707773004689676255240) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 111063023042616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400971) (lf 10939367496) (lf 1400971) (lf 1400971)) (node (lf 3825623077) (lf 1135023662652096584) (lf 3825623077) (lf 3825623077)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 9002947964452679057476) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237015) (lf 16912449560) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 12819185706) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763703452) (lf 891820483057057828) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 974959)) (node (node (lf 1319063) (lf 11274879016) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 7231790284410349322248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 8560136020396645777450) (lf 16577798375) (lf 16577798375)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 12482871354) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123159329751184) (lf 846758097832935444) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 8707854095871248138296) (lf 16309182643) (lf 16309182643))) (node (node (lf 94567664795780) (lf 774698308261478416) (lf 94567664795780) (lf 94567664795780)) (node (lf 7852236837) (lf 1008926169741606988) (lf 7852236837) (lf 7852236837)) (node (lf 138003542139091) (lf 120956211920916) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 114362497499206) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598996) (lf 756690504137375772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 12819300408) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 1098989367538040868) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445859000902036996286)) (node (node (lf 2214797329) (lf 9150593959243499175976) (lf 2214797329) (lf 2214797329)) (node (lf 12101532530700077023240) (lf 1044909887320260616) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915945) (lf 127554758180906) (lf 136904835915945) (lf 136904835915945)) (lf 3162443))) (node (node (node (lf 1105927) (lf 94568939356204) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 14227767372) (lf 15906349229) (lf 15906349229)) (node (lf 8929188018558074372242) (lf 8707628896098669903892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 7674755365147364638780) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059465) (lf 79172353982480) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 860280996443275272) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 846770192460890148) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 8707800062571324244042) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 1062957271447273535) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 7305676356389798494246) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 123156845821996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 9002776794681489833992) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 107764085456946) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 622659) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 9002839851673342902292) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 8707908141265799938108) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 92363808899096) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 105015977410596) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 1044932977064558628) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 9003074071839315427408) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506840682645) (lf 9298113862040845713436) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115943860034904130) (lf 1062972121565462608) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 8560226090190170095654) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 3825541159) (lf 927836088755142700) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 103363220307976) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623227781164) (lf 103366441533496) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 123152819290158) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843418185) (lf 8707800026287440527368) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991999184976) (lf 9002920936257845018680) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476885643) (lf 10939662412) (lf 11476885643) (lf 11476885643)) (node (lf 4094058517) (lf 1135030259721961544) (lf 4094058517) (lf 4094058517)) (node (lf 118211661586583) (lf 7674755343157132083220) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 120959433146436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 7516782616) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 882810542271004722) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 13153894436) (lf 778327) (lf 778327)) (lf 2105583)) (node (node (lf 1269911) (lf 117659019165736) (lf 1269911) (lf 1269911)) (node (lf 44535120453701) (lf 8117233999950018412552) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 7453367404769078444074) (lf 16040911015) (lf 16040911015)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 936830091722522644) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566579) (lf 7305793462074738245692) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301985295) (lf 9664266256) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950965997588) (lf 123152819290188) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 138003542139035) (lf 8707854076080038838292) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 9002947965552190685254) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 12819333180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 1062963868517138468) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658034801)) (node (node (lf 15100813469) (lf 9298275998224501112872) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 7231871349203642138632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542568) (lf 8707908131370195288106) (lf 128108541542568) (lf 128108541542568)) (lf 3440975))) (node (node (node (lf 9597689991) (lf 94568939651116) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 917580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 7231925398996240449556) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863572) (lf 114361826410556) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114909770817673) (lf 8265069165716397735952) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 891817738707189768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 936842186350477348) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 8707908148962381332554) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164982626875818004) (lf 927827290380402716) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 581699) (lf 909835989198389318) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 97867675353126) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 127005875314855) (lf 94563100852268) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140421) (lf 8560090965708674318344) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 9002902918560800620594) (lf 15772246187) (lf 15772246187)) (lf 3277149))) (node (node (node (lf 79791760605869319544422404) (lf 14228676692) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 63225610002451) (lf 16643981424) (lf 63225610002451) (lf 63225610002451)) (node (lf 117112149942421) (lf 8560136008302017871892) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 954857684640038936) (lf 1946361877) (lf 1946361877)) (node (lf 16644513974) (lf 115461539381284) (lf 16644513974) (lf 16644513974)) (node (lf 123709890977949) (lf 936849882931986468) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 134154512400466) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832345237) (lf 981870488190664732) (lf 14832345237) (lf 14832345237)) (node (lf 125358554259650) (lf 14765514844) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443580645) (lf 8707908129171172032550) (lf 16443580645) (lf 16443580645)) (lf 3227941)) (node (node (lf 57727112241161) (lf 1008900882047959084) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 7453367386077380771848) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598572) (lf 7453367412465659838520) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 116560447045686) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843418129) (lf 127552476479496) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 8707800052675719594040) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611021451) (lf 123156241973344) (lf 11611021451) (lf 11611021451)) (node (lf 7852154901) (lf 981897974504865868) (lf 7852154901) (lf 7852154901)) (node (lf 1108007568553951382) (lf 114359142055956) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 8707854102468317904964) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 7516815384) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 12819251250) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1098986069003108388) (lf 1827031) (lf 1827031)) (lf 2056431)) (node (node (lf 1237135) (lf 136350717116456) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 765686706262540296) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 8707746001783609655338) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 1597464) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 13825065032) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211795902611) (lf 1044916484390027284) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706443) (lf 117657408552976) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1008919573745631310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 846767993437601828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 134153707094086) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 10469572636) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 891820483057057855) (lf 139100905906333) (lf 139100905906333)) (node (lf 106994141370981130044981282) (lf 14764703780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050849)) (node (node (lf 319523) (lf 100067101294636) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 8707610875103090622472) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 8117396152626348228658) (lf 7315742795) (lf 7315742795)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 3154452497) (lf 13825343566) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 97866467393556) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 9002947960054632546364) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 10469212184) (lf 5570453523) (lf 5570453523)) (node (lf 3825655849) (lf 105013292859412) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 828760191729549348) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245757) (lf 127557308317776) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958036) (lf 1008892084881031196) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1630403) (lf 1062958370959122502) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8560136018197622521894) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 1035920284480454790) (lf 1008900880974020652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249052440094493458500) (lf 7674674271766769500168) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727060930637) (lf 9002947954557074407474) (lf 68727060930637) (lf 68727060930637)) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 15033720928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133602945163411) (lf 116553870311496) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206549) (lf 7453367392674450538516) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 7674755369545411149892) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 12482723864) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665770) (lf 127556167467044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218709) (lf 1062950674377408548) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 134155183489116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270363) (lf 9298275991627431346204) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 15839518828) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 8707664936990316838954) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 31338833158153) (lf 100063074762798) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125265038) (lf 8707745983091911983112) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371768492) (lf 8560172056890246201400) (lf 138554371768492) (lf 138554371768492)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 136351656640566) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 8707908112678497615880) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 127555697705016) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119761) (lf 92368640737296) (lf 11611119761) (lf 11611119761)) (node (lf 3825508373) (lf 1008922871206674508) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 9002947938064399990804) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 9003074065242245660740) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31337759301641) (lf 119854284357656) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124061) (lf 1062954527366152242) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695248) (lf 1098987168514752548) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2023615)) (node (node (lf 1318945) (lf 1134999473396187176) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 882780298319003656) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9002920928561263624234) (lf 62129453998121) (lf 62129453998121)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (node (lf 7315365933) (lf 917576) (lf 7315365933) (lf 7315365933)) (node (lf 133605092909203) (lf 7674593213570546450452) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 9002893916859104002108) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957257) (lf 136349106503696) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669491) (lf 1135023662652325972) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1044926379994693668) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9003056051943247773766) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 119857237147676) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429847708) (lf 1004417079266902084) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876163) (lf 1062970465587003428) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 1400995) (lf 113261241024556) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 7674611221371986198536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 103366038880306) (lf 16040960235) (lf 16040960235)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 1335368) (lf 13356032135) (lf 13356032135)) (node (lf 7583670289) (lf 138552693194836) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045589) (lf 6936804515414115024916) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 129754989428796) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 85769423388696) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 14966489108) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 909824986230177828) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 8707854109065387671632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684861595) (lf 8043735265026314502172) (lf 12684861595) (lf 12684861595)) (node (lf 46734412161093) (lf 14966931530) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8707745999584586399782) (lf 7047258149) (lf 7047258149)) (lf 3440925)) (node (node (lf 2751782949) (lf 1008900880974053420) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 9002839845076273135624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 134152364916786) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539297))) (node (node (node (lf 1138699) (lf 16644333688) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 1008919572671742024) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364884) (lf 8117450179329202356244) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 114362363281476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558702747794) (lf 14630469656) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648923) (lf 860285396771553322) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520916) (lf 936852081955274788) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056891) (lf 8707908158857985982556) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 11274666024) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 1099008059235991647) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8707691958588081111082) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 7046766601) (lf 622638) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412365) (lf 8560181037701221892104) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 108863999754296) (lf 7449731119) (lf 7449731119)) (lf 3375473))))) (node (node (node (node (node (lf 286725) (lf 3506545) (lf 286725) (lf 286725)) (node (lf 101166412513416) (lf 16643981358) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 114358336749576) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 8117477220718175928376) (lf 7584194665) (lf 7584194665))) (node (node (lf 1663115) (lf 123156241842248) (lf 1663115) (lf 1663115)) (node (lf 3825623061) (lf 1117010363385823304) (lf 3825623061) (lf 3825623061)) (node (lf 12618104422856248672278) (lf 8117459186528457113620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554793) (lf 115461874925636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 5100863512) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 14966669354) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471708) (lf 909834881834975268) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 115457138689183988937637950)) (node (node (lf 1319055) (lf 11274911784) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 7305577260705321746440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 8707709972986590625834) (lf 15638257863) (lf 15638257863)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 116560715481146) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123159329751184) (lf 882786895388770324) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056519836713138) (lf 9003002001051137835064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 94568470151306) (lf 9664053264) (lf 94568470151306) (lf 94568470151306)) (node (lf 7852236821) (lf 119854284357708) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439131) (lf 127553281785876) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 8117504250012521594950) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428896601853558792) (lf 8264898035527627112476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 14966784056) (lf 4094009373) (lf 4094009373)) (node (lf 123709890896033) (lf 13959299108) (lf 123709890896033) (lf 123709890896033)) (lf 8658067577)) (node (node (lf 6509830169) (lf 9298167911833444024360) (lf 6509830169) (lf 6509830169)) (node (lf 12101532530700077006856) (lf 1062924286098178056) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835899561) (lf 129753781469226) (lf 136904835899561) (lf 136904835899561)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 927836092177694764) (lf 2617319431) (lf 2617319431)) (node (lf 129754989961386) (lf 14362001484) (lf 129754989961386) (lf 129754989961386)) (node (lf 8929206032956583854226) (lf 9002776801278559600660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 111063291478076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805715081) (lf 927820693310636048) (lf 10805715081) (lf 10805715081)) (node (lf 135801968418983) (lf 860285394489851912) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294605) (lf 882798990016725028) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 120959835799626) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 954848888547246108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1062957277017636932) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 7674611237864660615206) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 11543642156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 7231925392399170682888) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943787) (lf 8560172053591711318066) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 1597516) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959873587) (lf 15033303136) (lf 3959873587) (lf 3959873587)) (node (lf 134705007206611) (lf 7674692292762348781588) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 9003074060844199149628) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 1008898681950502936) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 107764957872164) (lf 136901614297257) (lf 136901614297257)) (node (lf 105181121517887267174711324) (lf 1062947375842476068) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224522429) (lf 120960372670546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894365) (lf 8043744272225569259548) (lf 12684894365) (lf 12684894365)) (node (lf 97926681079912863791333380) (lf 1098992671106433104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8707800042780114944038) (lf 7852564517) (lf 7852564517)) (lf 3440927)) (node (node (lf 2751782921) (lf 8043735273822407524396) (lf 2751782921) (lf 2751782921)) (node (lf 114912858267791) (lf 8117414143935113560072) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 8117414170323392626744) (lf 139104127639725) (lf 139104127639725)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468488) (lf 837769591349788726) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388905489) (lf 9002947931467330224136) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 114361557975096) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 116561319690324) (lf 13624369291) (lf 13624369291)) (node (lf 7852236851) (lf 136347495825480) (lf 7852236851) (lf 7852236851)) (node (lf 135804116066455) (lf 111060607123476) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 127556503011396) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 136347495497752) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 891817741525762098) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 990899676335603748) (lf 778319) (lf 778319)) (lf 2105567)) (node (node (lf 1269903) (lf 119858042454056) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 8559955857719852957704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 7674728333653995716650) (lf 16577781959) (lf 16577781959)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020455122562727954) (lf 945837291111481364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 7453367414664683094076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 9664299024) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1117015860944044108) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 9003001981259928535060) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 120959567364166) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 7822194192156302082076) (lf 3959660571) (lf 3959660571)) (node (lf 103916399599773) (lf 14966816828) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397716005126304) (lf 1098992666072973348) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 8658034785)) (node (node (lf 15100813457) (lf 819749693805674540) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 7453232278088559411208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093864) (lf 6936804531906789441586) (lf 136355080093864) (lf 136355080093864)) (lf 3457359))) (node (node (node (lf 10134560903) (lf 107213927350316) (lf 10134560903) (lf 10134560903)) (node (lf 3154485289) (lf 16643981388) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045651) (lf 7305712375291212873748) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 8117504244514963456060) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 936836693155233928) (lf 1008885488885170192) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 909832137216704520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 11408850980) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 115462680232016) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 954848888547278876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 936857586962661446) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 7674674288259443916838) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 127005875298439) (lf 954857684640268332) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 9002812823478508863496) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 114361155321906) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 14362894422) (lf 92918464454791) (lf 92918464454791)) (node (lf 63225878437907) (lf 16912449648) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470319253) (lf 8707709960891962720276) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 8560181070686570725444) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 376856) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475176) (lf 1564708) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 12348489764) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104127525053) (lf 9003002015344788996178) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 9298140883638609985564) (lf 121508719730837) (lf 121508719730837)) (node (lf 116561454579844) (lf 14967079004) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638241477) (lf 6936777505910978658346) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 3825541157) (lf 1116987273641852972) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 7674728314962298044424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307833233580) (lf 7674728341350577111096) (lf 130307833233580) (lf 130307833233580)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 117659958689846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192777) (lf 129751499767816) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846332147) (lf 9002947957855609290808) (lf 16846332147) (lf 16846332147))) (node (node (lf 11611119755) (lf 138551552344176) (lf 11611119755) (lf 11611119755)) (node (lf 4094107685) (lf 1008919572671742028) (lf 4094107685) (lf 4094107685)) (node (lf 1108007568553853078) (lf 8117504222524730900500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 9003002007648207601732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 1008922871206674456) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 14966734898) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 909835981346619428) (lf 1827023) (lf 1827023)) (lf 2056415)) (node (node (lf 1564823) (lf 138549740404776) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 801715503818375176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7453376411968333201450) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 14227767368) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 1062930883167944724) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566549) (lf 8117450201319434911804) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 8265123246295321624660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 882796790993436708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 8707854103567829532742) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 10469605404) (lf 10537361547) (lf 10537361547)) (node (lf 103916332482716) (lf 891820484734795844) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892581) (lf 15570108452) (lf 1892581) (lf 1892581)) (lf 17249018081)) (node (node (lf 352291) (lf 102266124582956) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 6936741458422261956616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 9002839868166017318962) (lf 7315742763) (lf 7315742763)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (node (lf 7583686697) (lf 123159530176596) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158293) (lf 8560090972305744085012) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 9002956967253887303740) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 85766739034136) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 860280997248581652) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 846774590507466788) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 129756331606096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 85769423781916) (lf 10537361557) (lf 10537361557)) (node (lf 1663171) (lf 1098987173548294214) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9002857875967457067046) (lf 7315726437) (lf 7315726437)) (lf 3522841)) (node (node (lf 8486322021408760414342) (lf 94565516771372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285802504260) (lf 101164197019656) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930605) (lf 120958225186866) (lf 68727060930605) (lf 68727060930605)) (lf 3473761))) (node (node (node (lf 92368171745412) (lf 15033983072) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213598867) (lf 123151745384520) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 7674728321559367811092) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 111063828348996) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117108525670533) (lf 589848) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 129755190755364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 1098979471933243428) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 129757942218856) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270359) (lf 94569274638376) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 16376127604) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008067021611204) (lf 9002812842170206535722) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3162411)) (node (node (lf 57727112224777) (lf 12482723886) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 9002893888271801679880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8707746009480191049784) (lf 1957999) (lf 1957999)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 100060658991158) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573265) (lf 765693303332306964) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 129754720993336) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611119749) (lf 94567664025616) (lf 11611119749) (lf 11611119749)) (node (lf 7852204069) (lf 116555749425228) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608357357961242) (lf 115458653700116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 111063962566726) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 31337759285257) (lf 1135030259721961496) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 1098983324385181746) (lf 8389107771) (lf 8389107771)) (node (lf 12986944728738600452128) (lf 936859778536783908) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1958111)) (node (node (lf 2214830105) (lf 927833889731887144) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874249) (lf 909801896485879816) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 114360618450986) (lf 66527500509225) (lf 66527500509225)) (lf 3211591))) (node (node (node (lf 1220741) (lf 11544059948) (lf 1220741) (lf 1220741)) (node (lf 59927477723173) (lf 16643981384) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361344659) (lf 91269397528596) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 7674737350748855124028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389081661512728584) (lf 138548129792016) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 9298167939321234718810) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 1062940778772611108) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 9003074066341757288518) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 123155772080156) (lf 14698111123) (lf 14698111123)) (node (lf 138551150084252) (lf 13154902084) (lf 138551150084252) (lf 138551150084252)) (node (lf 1876131) (lf 1098999263142838308) (lf 1876131) (lf 1876131)) (lf 3219847)) (node (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 93467615510536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 8560136024794692288562) (lf 16846266603) (lf 16846266603)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 1597512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583637521) (lf 14362214486) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 7231952420594004721684) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 134153036005436) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1116978477548142616) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 105014769303588) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556749) (lf 936846584397053988) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 9003002014245277368400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345243) (lf 8265096193911231774748) (lf 14832345243) (lf 14832345243)) (node (lf 55530505183301) (lf 1062972121162809418) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852630117) (lf 7453376409769309945894) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 31338833174565) (lf 94565516804140) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 7231970428395444469768) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016382146554406048989228) (lf 9003001997752602951730) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162467))) (node (node (node (lf 5033517067) (lf 16644595832) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376418857106) (lf 113257214492744) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 8560172037099036901396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 8117504248913009967172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558232961156) (lf 15033171992) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393267) (lf 860288695306485802) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197329564) (lf 12616957988) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056887) (lf 9003074078436385194076) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 927833887449923624) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 666607514057605128) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 7231970447087142141994) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 101716168335497) (lf 14227767342) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434573) (lf 8707754990291166740488) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943823) (lf 8560181064089500958776) (lf 16040943823) (lf 16040943823)) (lf 3408241))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 127555698237606) (lf 16912449582) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843434513) (lf 8117504215927661133832) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 8560199078488010473528) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476787339) (lf 10939662408) (lf 11476787339) (lf 11476787339)) (node (lf 7852204083) (lf 1008926169741606984) (lf 7852204083) (lf 7852204083)) (node (lf 12618104422856248573974) (lf 8560181044298291658772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 8117513256112264724548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 116553870278680) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 860288695843356722) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 936856480001851428) (lf 794719) (lf 794719)) (lf 2105595)) (node (node (lf 1564833) (lf 113260972589096) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 7674512142180183867400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 9002857878166480322602) (lf 15638257831) (lf 15638257831)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 117660227125306) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034097808) (lf 891794094777729044) (lf 15034097808) (lf 15034097808)) (node (lf 2007157) (lf 8707908139066776682552) (lf 2007157) (lf 2007157))) (node (node (lf 94568470102148) (lf 100065222246416) (lf 94568470102148) (lf 94568470102148)) (node (lf 7852040213) (lf 1117012562409111628) (lf 7852040213) (lf 7852040213)) (node (lf 138003542139083) (lf 129752305074196) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 8560226107782356140102) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 9150341751067296202780) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107757) (lf 882810542942093372) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 990906273405468708) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8658067569)) (node (node (lf 6509830161) (lf 1116985074618597416) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1098953083654012936) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 134151828045866) (lf 136355080093924) (lf 136355080093924)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 981879287706239020) (lf 4764803079) (lf 4764803079)) (node (lf 3154468903) (lf 14630469708) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056095482002) (lf 6789203541226405904404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 8117477222917199183932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14026940553) (lf 1008885487811264528) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 860290892048072712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 891806189405683748) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 127556905664586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 1008892084880998428) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1062957271447494724) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 6936777503711955402790) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 88859811120682653817520134) (lf 136350985551916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 7674647250169005228040) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 9002893911361545863218) (lf 16846250187) (lf 16846250187)) (lf 3473755))) (node (node (node (lf 79790579942186610048679940) (lf 13826023502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7717969971) (lf 136354475212896) (lf 7717969971) (lf 7717969971)) (node (lf 121510330785941) (lf 103364025614356) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 7453376426261984362564) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 1134999473395925016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630952) (lf 108864469516324) (lf 12416630952) (lf 12416630952)) (node (lf 123709890978005) (lf 1098976173398310948) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527069) (lf 127557442535506) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832378013) (lf 8265105201110486532124) (lf 14832378013) (lf 14832378013)) (node (lf 97926681115941660810297348) (lf 14966997074) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 127554489745446) (lf 6778560549) (lf 6778560549)) (lf 3178789)) (node (node (lf 7046766631) (lf 954857686519414828) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 8560136001704948105224) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 9002857885863061717048) (lf 139104127590573) (lf 139104127590573)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 127555698237576) (lf 12214403126) (lf 127555698237576) (lf 127555698237576)) (node (lf 62128917192781) (lf 115457848393736) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255348851) (lf 8117504242315940200504) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624500363) (lf 117660831318102) (lf 13624500363) (lf 13624500363)) (node (lf 3422855189) (lf 138546787516488) (lf 3422855189) (lf 3422855189)) (node (lf 1108007568553951430) (lf 8117477200926966628372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 129755526299716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 138546787188760) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 936853737799548978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 1044942872669356068) (lf 1843423) (lf 1843423)) (lf 2105535)) (node (node (lf 1564827) (lf 123156577386536) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 9002677715489687502856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 107763548586026) (lf 16577781927) (lf 16577781927)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (node (lf 7315234859) (lf 8043735281518988918842) (lf 7315234859) (lf 7315234859)) (node (lf 120410953392339) (lf 9932406804) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389599349) (lf 7674728343549600366652) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956871) (lf 113259361976336) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 136347495825484) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 8707908119275567382548) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 127556637229126) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 10469359644) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021037) (lf 990896933999181884) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564843680) (lf 14093533220) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 8657969249)) (node (node (lf 123156108116112) (lf 11543101484) (lf 123156108116112) (lf 123156108116112)) (node (lf 129207314800843) (lf 91268592222216) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080077480) (lf 7674674294856513683506) (lf 136355080077480) (lf 136355080077480)) (lf 3490127))) (node (node (node (lf 11208302727) (lf 1335342) (lf 11208302727) (lf 11208302727)) (node (lf 3154485265) (lf 16912449612) (lf 3154485265) (lf 3154485265)) (node (lf 51132995624981) (lf 7453286327881157722132) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 8560226102284798001212) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1204243) (lf 756690501989793816) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 945860934235734024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1044928579017981988) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 8560235120479169036368) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958042) (lf 963856087936237596) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 680003) (lf 13289119814) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 101166210285606) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 819747502366670982) (lf 963864884029227052) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59929625501773) (lf 7231952413996934955016) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 8560226096787239862322) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 92918464454789) (lf 14631067738) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816619585683) (lf 138555109113976) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206597) (lf 9002857866071852417044) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 8707755023276515573828) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704458261) (lf 12214255640) (lf 5704458261) (lf 5704458261)) (node (lf 16644513960) (lf 1826852) (lf 16644513960) (lf 16644513960)) (node (lf 121510733455517) (lf 990893079265738788) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131228) (lf 127558113624156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832607389) (lf 9150593952646429409308) (lf 14832607389) (lf 14832607389)) (node (lf 125357547602052) (lf 15570821224) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 7674647268860702900266) (lf 16443613413) (lf 16443613413)) (lf 3326245)) (node (node (lf 2751766537) (lf 1135001672419770412) (lf 2751766537) (lf 2751766537)) (node (lf 8191291231262545068174) (lf 107761266884616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817644) (lf 107764488110136) (lf 138554371817644) (lf 138554371817644)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 123157516910646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 134149546344456) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 115461069619256) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279621) (lf 9663873040) (lf 10537279621) (lf 10537279621)) (node (lf 4094107669) (lf 113257214492748) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 8560226080294565445652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 8707908145663846449220) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 116555749425176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 990896933328093234) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 13288128548) (lf 1843297) (lf 1843297)) (lf 2056383)) (node (node (lf 1564815) (lf 954855485617012776) (lf 1564815) (lf 1564815)) (node (lf 57729796874309) (lf 828737101985251336) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8707755008982864412714) (lf 66528037642313) (lf 66528037642313)) (lf 3293509))) (node (node (node (lf 1122437) (lf 13087506460) (lf 1122437) (lf 1122437)) (node (lf 4094009381) (lf 14630469704) (lf 4094009381) (lf 4094009381)) (node (lf 133604958691475) (lf 1098959680723779604) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 8560172059089269456956) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 927820697673220230) (lf 123154966773776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107957927) (lf 9298140914424935563348) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 936839987327189028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 9003002008747719229510) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 116558702215196) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198956) (lf 936856480001851455) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925349) (lf 15838576676) (lf 1925349) (lf 1925349)) (lf 141304157634784)) (node (node (lf 417827) (lf 11543314476) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 7231889363602151653384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266859) (lf 7231970451485188653106) (lf 8255266859) (lf 8255266859)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (node (lf 7583686673) (lf 14227996756) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045637) (lf 8707664924895688933396) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 120958896275516) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 85767007469592) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 882810540257738772) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057741) (lf 882803388063301668) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180221) (lf 134154378182736) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 1116978477548535836) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1004417079669555274) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 7674728331454972461094) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 1035927981061849222) (lf 1116987273641525292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 8560117987306438590472) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 127555295051826) (lf 62129722466349) (lf 62129722466349)) (lf 3490145))) (node (node (node (lf 92368641532038) (lf 1335408) (lf 92368641532038) (lf 92368641532038)) (node (lf 837769598262853778) (lf 7516815432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 7748515297854340235284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306077753) (lf 8117477227315245695044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 622616) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 134153237332004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 882808885621522468) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 134155988795496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 819747494782418984) (lf 221207) (lf 221207)) (node (lf 56630151028807) (lf 16376389748) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7674674290458467172394) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 3825541129) (lf 102262098051118) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 7674737322161552801800) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 9002893914660080746552) (lf 7584211023) (lf 7584211023)) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 1116992771199991862) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15034097870) (lf 801722100888141844) (lf 15034097870) (lf 15034097870)) (node (lf 16846315731) (lf 134152767569976) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907479498884) (lf 774698305845559312) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7852204053) (lf 1135023662652096588) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357895706) (lf 8117513229723985657876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 8117477228414757322822) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 136347495825432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 882810542673657912) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 990902974870536228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1958079)) (node (node (lf 2214830097) (lf 9298113868637915480104) (lf 2214830097) (lf 2214830097)) (node (lf 12101532530700077023300) (lf 936823494652755976) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807456308923179341512744) (lf 8560226092389193351210) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375433))) (node (node (node (lf 1613957) (lf 11543273516) (lf 1613957) (lf 1613957)) (node (lf 12684992683) (lf 16912449608) (lf 12684992683) (lf 12684992683)) (node (lf 8929206034056162730178) (lf 6567806583544469602324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 108864268189756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 79169938063376) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 9298276029010826690656) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 801734195516096548) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 114362765934666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 10469900316) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 14966882372) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1062977062656868388) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 117659287601196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 8560054936911655288840) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 9002857882564526833714) (lf 15906726091) (lf 15906726091)) (lf 3424599))) (node (node (node (lf 1122313) (lf 622627) (lf 1122313) (lf 1122313)) (node (lf 1369119578441187344) (lf 123159932829786) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 12544308438262509879316) (lf 7674674278363839266836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 8707854098070271393852) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 837761893560287256) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 105015306240036) (lf 8120639529) (lf 8120639529)) (node (lf 51132995575837) (lf 11945787428) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719037) (lf 8707908152260916215888) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805813397) (lf 954848890426392604) (lf 10805813397) (lf 10805813397)) (node (lf 42336097181701) (lf 1062963868517138495) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 8707755006783841157158) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 22542605918217) (lf 1116987273641558060) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 7305757404690416893960) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630434348) (lf 9003074055346641010738) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3195235))) (node (node (node (lf 1171595) (lf 16912769148) (lf 1171595) (lf 1171595)) (node (lf 8929061901273685835922) (lf 981901273039798344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 8707745989688981749780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164280) (lf 8560226106682844512324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 954848892909928580) (lf 917528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 860290894329774122) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811344028) (lf 1044938474622779428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1007735)) (node (node (lf 86441664369572614215221262) (lf 100066832859176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 6567707497755597504520) (lf 118211393151111) (lf 118211393151111)) (node (lf 108203214782563847118569510) (lf 7674692304856976687146) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244337)) (node (node (lf 128105521160359) (lf 14362001454) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 111059801817096) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 8707755016679445807160) (lf 16040911055) (lf 16040911055)) (lf 3441009))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580040) (lf 981901273039798318) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750395977) (lf 8560226073697495678984) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161873) (lf 8707773031077955321912) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624270987) (lf 123156241842252) (lf 13624270987) (lf 13624270987)) (node (lf 4094058533) (lf 123152819290184) (lf 4094058533) (lf 4094058533)) (node (lf 135804116164807) (lf 9002902902068126203924) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 9002956971651933814852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 123151745351704) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 860290894866645042) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 945863679390810148) (lf 778331) (lf 778331)) (lf 2105591)) (node (node (lf 1826977) (lf 116559507521576) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 81372987424776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 7305793452179133595690) (lf 16040911047) (lf 16040911047)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 12483166266) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 909808493555646484) (lf 1728595) (lf 1728595)) (node (lf 8121131123) (lf 9003074058645175894072) (lf 8121131123) (lf 8121131123))) (node (node (lf 94568470151300) (lf 102264245534736) (lf 94568470151300) (lf 94568470151300)) (node (lf 11363716797751540088852) (lf 1135026961187029068) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 121510733373595) (lf 134150351650836) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 8707800060372300988486) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345582600) (lf 9297915703657241051164) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107741) (lf 936853738470637628) (lf 8389107741) (lf 8389107741)) (node (lf 1013431976714698912) (lf 1044949469739221028) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 8658067553)) (node (node (lf 10805813393) (lf 1134999473396514856) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 6936723444023752441864) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425576) (lf 9003001993354556440618) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408207))) (node (node (node (lf 4765048839) (lf 1008900885470511148) (lf 4765048839) (lf 4765048839)) (node (lf 3154436111) (lf 15033172044) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 6936777493816350752788) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863588) (lf 8707773033276978577468) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14027071633) (lf 79172354015248) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 882810539452432392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 909820588183601188) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 129755928952906) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020867438799962132) (lf 85769423749148) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 565315) (lf 1098986074036666436) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7674647266661679644710) (lf 1925315) (lf 1925315)) (lf 3326217)) (node (node (lf 100616656707719) (lf 138550008840236) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625469003) (lf 97865662087176) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 108863597101106) (lf 16846250155) (lf 16846250155)) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 14228414548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7718002739) (lf 138553498501216) (lf 7718002739) (lf 7718002739)) (node (lf 134704470319301) (lf 8117414150532183326740) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 7674737355146901635140) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 11543085080) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 111063492804644) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 846777889042399268) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 129756465823826) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684861589) (lf 8265123215508996046876) (lf 12684861589) (lf 12684861589)) (node (lf 97926681115943859833552900) (lf 1062964973599031378) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 129753513033766) (lf 15906709733) (lf 15906709733)) (lf 3195173)) (node (node (lf 31338833174537) (lf 981879284283686956) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 7305793433487435923464) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554371817700) (lf 7305793459875714990136) (lf 138554371817700) (lf 138554371817700)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 12214435894) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 120955406614536) (lf 53331750395921) (lf 53331750395921)) (node (lf 7718199347) (lf 8560226100085774745656) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279627) (lf 119859854573658) (lf 10537279627) (lf 10537279627)) (node (lf 7852154917) (lf 1135043453861691464) (lf 7852154917) (lf 7852154917)) (node (lf 999917328870719638) (lf 8707773011286746021908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 134153572876356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 119852807847960) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 945860937054306354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1062957271447273508) (lf 1827035) (lf 1827035)) (lf 2056439)) (node (node (lf 1826971) (lf 11275206696) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 747672307484622856) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 8560172049193664806954) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 1335320) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898341) (lf 622664) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 990873288056274964) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131109) (lf 7748515319844572790844) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892722831) (lf 116557896908816) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 138546787516492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 9003074038853966594068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 129755660517446) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 102265050841116) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 1044940129527726140) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 990907372917112868) (lf 876645) (lf 876645)) (lf 17249050873)) (node (node (lf 303139) (lf 1008900880973807660) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 8560036922513145774088) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 101167015591986) (lf 1925227) (lf 1925227)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 1597486) (lf 13355786375) (lf 13355786375)) (node (lf 7583686701) (lf 123159127523406) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158341) (lf 7674647256766074994708) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748884) (lf 8707800054874742849596) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570207763) (lf 774704900767711256) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 990896930509520904) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 1098971775351734308) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245789) (lf 120960238452816) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164998020038606868) (lf 981870486714155036) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 1062958370958917695) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8707691956389057855526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 1035927981128999074) (lf 981879282807144492) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59929625468997) (lf 7305739390291907379208) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722712141) (lf 8707800049377184710706) (lf 62129722712141) (lf 62129722712141)) (lf 3408225))) (node (node (node (lf 79174032212100) (lf 14631329882) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213631667) (lf 113254932774984) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 7305793440084505690132) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150697582724241866934) (lf 9002902928456405270596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704491029) (lf 100063074762776) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 120959097602084) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1044936275599491108) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 129757136912476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615939732) (lf 9298167905236374257692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 15839256684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 97867943788586) (lf 15906676933) (lf 15906676933)) (lf 3162407)) (node (node (lf 7046766629) (lf 12214255662) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297806) (lf 8560172030501967134728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 8117450199120411656248) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 12214730806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843385361) (lf 9003001974662858768392) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 120958627840056) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611021445) (lf 85771570872336) (lf 11611021445) (lf 11611021445)) (node (lf 7852236857) (lf 981901273039798348) (lf 7852236857) (lf 7852236857)) (node (lf 1794139) (lf 8707800032884510294036) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 9003056050843736145988) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759301653) (lf 1117009263874179096) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124077) (lf 1044940128856637490) (lf 4094124077) (lf 4094124077)) (node (lf 70925010313297) (lf 1062958370958917668) (lf 70925010313297) (lf 70925010313297)) (lf 2023663)) (node (node (lf 8191210140627507527822) (lf 1008898681950765096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120437257) (lf 846751500763168776) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 9002902914162754109482) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 15033172040) (lf 7315234853) (lf 7315234853)) (node (lf 120410953375891) (lf 6936723450620822208532) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 8707746011679214305340) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 9664593936) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 9298167936022699835476) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 11140382756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 8707908146763358076998) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 117658213859356) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 936856481008582724) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 16375513124) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 1368227) (lf 11543347244) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 7453250292487068925960) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 7674692309255023198258) (lf 7181262891) (lf 7181262891)) (lf 3473749))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (node (lf 7583670313) (lf 136353669906516) (lf 7583670313) (lf 7583670313)) (node (lf 51132995510293) (lf 9002812830075578630164) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 127555966140476) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1008892084880637976) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 12819005460) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555702301) (lf 891810587452260388) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067049149) (lf 8560280156475442823248) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 1134992876326453276) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 13557555274) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 107763280150566) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 1384489) (lf 927836086473424940) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 8707691939896383438856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 129754318340146) (lf 68726792233005) (lf 68726792233005)) (lf 3514795))) (node (node (node (lf 92368641532036) (lf 1597552) (lf 92368641532036) (lf 92368641532036)) (node (lf 1089973376620322978) (lf 136347495530568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990909030104334484) (lf 107762072190996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259515496) (lf 8707773037675025088580) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 12819152934) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 909830483788398628) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 134156257230956) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 837761893560336424) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 1099005865245966440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 101166478721066) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 7046897705) (lf 589870) (lf 7046897705) (lf 7046897705)) (node (lf 44535523156041) (lf 108860778528776) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 7674737348549831868472) (lf 7584210991) (lf 7584210991)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1053944578930204834) (lf 12482838586) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027440272) (lf 828743699055018004) (lf 14027440272) (lf 14027440272)) (node (lf 16846315699) (lf 8560280143281303289912) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571773572) (lf 8264916043329066860560) (lf 85771571773572) (lf 85771571773572)) (node (lf 4093943829) (lf 981902372551442508) (lf 4093943829) (lf 4093943829)) (node (lf 121510733439179) (lf 9002956945263654748180) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 8707773038774536716358) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330320810210796666888) (lf 92369446043676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860077) (lf 936853738202202168) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 1062960569982205988) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1827007)) (node (node (lf 6509830173) (lf 9150566937645734903848) (lf 6509830173) (lf 6509830173)) (node (lf 12101424440460528091144) (lf 9127100424) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751456828358694338600) (lf 8707800044979138199594) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424585))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 13825065036) (lf 15906218155) (lf 15906218155)) (node (lf 8043744303020015894674) (lf 93468420816916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 8560181066288524214332) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14026940559) (lf 1008885487811231760) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 105012487553032) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 828755793682972708) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 8117504252211544850506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1044942878508122180) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1099008059235991588) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8707628889501600137224) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906726059) (lf 7674728338052042227762) (lf 15906726059) (lf 15906726059)) (lf 3490135))) (node (node (node (lf 40133852209159) (lf 1335372) (lf 40133852209159) (lf 40133852209159)) (node (lf 11216124825265393434640) (lf 14630649946) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12544308438262509764628) (lf 101165002326036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 9003002003250161090620) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 11274616856) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 105015708942372) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 990889780730806308) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 9003056057440805912656) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638229) (lf 9150539909450900865052) (lf 103914654638229) (lf 103914654638229)) (node (lf 46734143692805) (lf 1062963868517261392) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 114360350015526) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 57727112241189) (lf 8265069181109560524844) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 7674692286165279014920) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824868412175078228012) (lf 7674692312553558081592) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3228003))) (node (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 4094107699) (lf 1117009263874179144) (lf 4094107699) (lf 4094107699)) (node (lf 1098999269653250196) (lf 9002893894868871446548) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259417144) (lf 8707800059272789360708) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 116558702747780) (lf 16643981336) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393259) (lf 882810541734133802) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 1098981670956531748) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1007727)) (node (node (lf 1319067) (lf 102265856147496) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 6789068426640514777096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 103365502009386) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 128104447402121) (lf 15033172014) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 8117477194329896861704) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407344877774) (lf 7674755362948341383224) (lf 131407344877774) (lf 131407344877774)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p30136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34be355830e985734bc6158449185d34be22b84511a5d3ee61aa84408fdb1fb43a2c7cb0e893ede0db8585039d0c461a183109f6b0d0c35583109f671c8c31686c49f63155c2cf4faf9f5e3a2c1c98e689f5f0e641c68eac9f5b0e642ab83649f571c3c3828698955f2a8c55784bf15513ea61a186130c2e0c327d3c1b300f6085a7d2c55d06cd1e563e587949f4715b437386468d6f14d429b86b69f4303bc0a54f9f8ace16147bc43ef8a1a106c05783ee8ff7207440f87fa8def026404986f700a200927cec55b0d7a177a7cdc0030ec93e662b38d0e9f2f3de439787209f2b1a1c34787209f2701ec10a4f9184a6228a2b1cf910ac6157c74c4f919a1e156c6884f8f8a9e18dc2f34f8d81c61112158c33f05611d0e3a1878e9f1700b41b14f899cf20f3c7674f87804a3c7413882c89f0b020c1da4f83826e04cc1da4f818a2217c40128131032d1de641487789eff141428f81491efb1f3c7bdc81f0ead3de635386a50a9d029e2e085fe8147028c00580a683a306dc0e84f7781060eda7bac5690d1a169a7b9c6a909de1bca7b8c12d09393dbe04183b89edb159c2de85ea8fab1f5c3ea4f6b80763ca40124f698d4604bc1794f678a1a13cc294436d807e0db27b2c63f0de13d8e31080e304f13d86308854f0cbe192a7a2c5311e8a177a7afc2d7141d3d7604485430a8214f4112813900493d6e0ee8f59837a206603387670e8720643a14f57807603d21bac3751c3215a47ab8cea86eb33ac1ba8f579c3a0a94150828f18be37846d78f5581ae3d4e01d869b82ce03d234bc69b0e0e1a5a7a8c7390ed13d3e3dd88290e953d360f981bc9e9707bc11481bc9e8b1fbc40b87da9e8707bc67547f1854238723ccc3630bbe1d063c8873990121fc2314c2451aed0dde301859c86eb15b470d837506ee33ac2b88ded0066154439c8ceb0ada08dc70d437599d615c46f68033068e15b470d85510c521d041ba83628e8333ac2b68e1b1e8a15c46f680330aa21e543a0876b0e7307bc0de4629878a18a21bbc76b0e821e543b287390f3233ac2b88ded00660d1c2b48e190aa214e429a8f4318be3d2c1b183c5079e0f2c7008e171c1605a401d809f018a2f4c1db83d507b637e42bb804506ed3d2e2b88ded0ad2386429d85390a662c84591839507160e647058df917a6013c1c1803707c6009479480c900dd3d0e3b587410f2a33ac2b88ded00660d1c2b48e190aa23d0c70083c506c60e541c583991c1637e45e98f3d809e00d479e4f438ae237b429c85351e963d0c1dc4f4b99d615c46f68033068e15a470c85510a7214cc1b3836507960e2c1cc8e0b1bf22f4c1ed804f07053d0e22884571c2e127c70a4f3f99d61e861478e1c8e7b19b408982c886eb0dd4314c0831c010dd67a583470aa214cc03c801f00263cfc3c687910e721cf43d087db0fe23d0c70c85670ad233ac70d8e1d035e3d142d885df075218a41ea853107060dd46fc4f439e963cfc3c687390f420d1c2998079003e004c1c58df907060f541d485b71e853d2e0198cea9e930e5470c4f3f868e15442998079003e004c79f8e1d0ada15a470d8e1919d616c41c58f451bf20e0c1ea83a90f421ce43b287ef1e8f06f42cc85da9e7f0d1c2a88367088e3cec22a844f18be385c70a8f471bf20e241c68e0b1e7e2f4a7a3c01f0a6e006c221813f088214cc009800b16422c8c1c184890162065c0b080fc9e8b08c47a1c0811aed3d06009800b00dd3cfe009800b1e7b03140374f3b8ac200c422d83669e73152c29b836e9e6f19b408984909e6b067c0be851d0ebe20a43e64f33854a3872798c6830d121c82797c03d06d93cae0838657024a19fc3c0c7510fae205207fc33f020a1964159867f0f0220a440540f98d5212ca03bc0ff001a03e203ac077001201d2296c50d0a5917861a98f2a8bbb16140fe82bb00aa074a297c5e10a5e1772796cf2901e93cae2e4808d076d3ca606a80d3032d3bfe37385ec8def054c0ae8093032e034c77f46f58dea1c1437b4eff836e027c012815302ba3bfa78bc1bb1e2d3c9e28983ee9b13205c3d04cc78e721e623bac34f0ee91dce2d985b1198d000e40b87728003000c00085b304291ebe2d985b11b111cfe39f87ae8fd315dc1bb473b8e761fa2792c56b1e451e6e39d879a9e470d3c1b64f218ad215ac68847758ae211cc1b747718ee220643ba4f1f8e5219ea3b7c8170edd1d263e988010e9117c60868111004917b62f885350bd93c76087810b00493c6e354813709653c6606b82788c9f01ac03680248c93193c29b86489433286416f82d511d9286650c82d311fd3c5e06b861704f13c56099813707713c4e385870906a20d4c1f94f1187160e645fb4f0b856a0ba20dec1af037937960db853f04de07526d9cdb31e163792781cf031e2209fc1498cda9e2336dc1408cf89e173c2c67f82811b793c3e386870504320c426d9cdb3052e09fc1498ce49e1b1c343828135061d3c2e142829b19a53c2643b882d04aa213a6f2cde51b6736cc14582a119a136ce67982871b6537966738dab051e3792730c6050c0e3982464c8c914f23c14783ca73083222f2782c41307fe2a4a464c8c91552231c20a8a7491932324460ca87081e2302464c40708160fdc4644a79881210341fd8a789e0736b467482871bbd3c060288eff80aa065a77ec03b01f9) (ReplayFast.packedGroup 6 0x319422d8e30a0cf062c065506580720daa831c5c91e4d41862c58384a0bf035c07d505d8356416e398852ca0b314d42a2864aa0a708648294d7d846235f282bc0eb029113d639884f4a0ab1eec3e68520a0a709b40124fad8e623eb2828c1310266193a827c08f209b02547c042f5841e04ac17a504b826204cc01242f586420bd2824c37107e5411e06d9045858209e23e1c7c30f4d410e09a8fb4a08304c4078816ea07f14847f18126a07b1c1c38786f2a0771cc435586f2a0731cc429450378cca1c8281ac3a707af17e41eb50338d5e0c3c818c61b0e4140be39d8766a05b171c112502b8d660c42814c6a909ce1bca813c4d90e4e147a812c0f91ec634ba811c71106210bd635082f4a04316fc10f501f8ae20dba80ec7bd0909406e0d28061203314847f18124a02f00f41b55015829a3dec3e7851aa0271db43cb501189ce14a224ec6a3074e1272807cf1d0595403605483d8a0171ad425b5009812e024401250078076027a802c6af027209cc18947898ba21c94270812d0d3e0e9c36387890939400e3ac874f02411d867bd8760904b1b1c3aec75d1049400605780ca9fff04bc24e4ffd809a07427bfcf7f0a3d3fee2c281d09ff315bc1b444f5835213d42954ff7835214b27fac13709693fce2c783849fe304b4266869f09391e263c488229fdf1b9c23f4f519ea2177a7f6c1410d6a12d27f5c7d50a413f5e288842d1e353eb627a8f8a9f4b020c0524f9f8bea0dcc1ec4f93835614a27c8cf7b0e993e3e0d5852c9f1706a42944f878ad60da239fc73f0f253dfe3638f718fbe1f3a7b2c7950ebd1dde3bb87629eb7012402581968faf1a7c3eb4f4b8e4e136428e4f3581c6188413d48298012005407e46f780761bda413c3451f0d207e2b68f8e903b141479a4799868e1e6240bc19f1efd20460158f5a81ff0b6407f48098a1a3f5a400c02d1f591ffe12d8f908fef06dc7cf47e9868e3e923f2c3471f151f8e2db8f928faf141c7b847cb86921fa23e3c72f1ec91e2e2ac8f4a842706cc10942178366085a10ac1b304290eae1a583aa8a3f141428f437986920de2159c33f056507160d881c4838706c40e141c1836207021d4c34b07510abe19f82ae85e30cf41784249868209221b1c34706c50d861a3836086cf0d1c1b3449d8a0e12721ebc50b07ad1e163c587848ea71e2c3a947b98fae1ee23adc7d70eb51eb63eb87ac8f131f5c3e347518fae1d423b6c7890ed91d1e3c487468f631f2c3d847e190021ffa3d5c8010f5515f6408857c8f6b20443da477f90221dfa3dec8110f791e7e408879e8fbf207c40e47c3903e1f0a3d1c81f0f451c0e41487028e6f20a439b47c190521f023ddc8290f751e9641487a48f0f20a43c347c98fee1f223bec8090ef91f6e40b87da800f205c0034703904e1c0a2bec7e50af914c63ef85308fbb1f7429847db8fb614c23b1c7e30a611d7e3f0853082fb1d8c0be47378ebe05f2003c737000d1d5e0cf85050a3e1f3c40f87570256052c40e86a10d8a1f34782c8290f0e0a441794509807e11bc1b742f3867a0bca17ac33d05e9126e283849a8907142424144858a1212121ecc50b07b110ae2048f04869b0d34215451d8a0a147228cc5050a31146e282851a9a0f0d0c68340f98a1e03e2697c3431a5d3f0e1aa8fc29f3315ac7cc4fa78b6e3e9a7c1c3531f053e161a98f849f1b18847c64f6f86a63dba79dc3471e753d9e0d48f669ed30cf47b44f7786a63dda79cc03d1e710db61a7836c9e5f0d3c7974f1b89de3c6a1f9c51307e508760dc821c844306e4110421f8372087a257c50f095d0dae1a7836a86df0d3c1b74369869e0da21ddc35307750ed61a983b487670d4c1d94f1983763c621f6c51307d90fae28983ea87e3144c1f842c7868a0b1a165c34505950b361a282cc887b0d5421e431386860c4a186c34306190c2e1a1830a83a706dc0e941cf836e073a0eac1b703a9088e0dc822284eb06ec13a4279837609e2222c355088910fe1aa843e839b06dc0e6438586a20e1224ac5110929124e28884928923144424842c5868a0b12164c345059109f60dd827c84ef06ec13b427b837609ea112c1b904490e1e1a8838687070d441c1437f86a20dfa1c0c35107010ede1a983b687730d4c1dc444386aa110a246c5110919123e288848e8a53143429444b78a1e12da259c50f096512c628784b0896b143c25a4f1586a63c52293c50d0a4d149628685248a5714342954fc186aa3f0279bc5111e6d3d8e0dd8f628e7b0d1439e4fe9807a3c922eec1b70bb91dd601f87749fcf15a43234fe582423f8e3e8874f90221d3a7f0c0d901f91d863b0817c9fbf00c41b24fdd8a7e191a3dfc7d70f7d1e0e40887829fb701440cb4fd99efa3f321b2c34706c93f5e27885289e1f04f47874c9b9936114c2278c769937326c22d8e8288830d542204fd58256052a742c4531d093f4e39584d31f9a3f460cf87d902961d763c5875c9a0f1aac1864c2b9856341c611844d1a15148628285209f9f1f44407c811101d3f36282819f09a614727e5ca5514b610a452f4fc98b0a169a775ccab1d2611447754fc78e0e1c3c37644418c4211027e2c355069e11ea729cc6d1ca6114471c444181c61102187c343061d1dde3c487769f8703642214fc18a1e144421e4fbf8b1a16243904fbd88a22fb27ddc2551405)) (q (ReplayFast.packedGroup 6 0x6d688081b515ed200629e85e68fd7041c84b87dd8f0204823e5c25513f506d60e681b480d3011403445318ada179a1bcc5450c8d07361a1879b039a2b8c5848379050e0a345a38b2515aa1b9c0b38336839b0734575426b8c2a03642358fb8839b0d0c0e6826b050e2dcc2988b290f1b090419a45318dce2ca2135c79b21ea2c6c1358b170a62075c0f990bd158514c63c680330a6206f23c6c343044e408457c822f218a2c1a298c38b0ada1dac3b387950e760d947d884470ce2192c32486150dca2c3c2248b14839b00cc3cd90f50c4a0a3c14d8b0516162c5c1c581cd03ae14c43b587670f2a1cec1b286311f6114c60de878b044e408457c41cd868a43220dac1b50f360de40e68af1051e2c5a0e6caeb0f3643d41a2828f00662c2c58c838b0fba07340eb87eb0a610de65718269851e2c220dac1b504d20de487a8343068a09ac3c6879b15ba2c6401987cb0a7a1f740e681d70fd606f4113823121ed1fae0eb857722091f763e5853d00660d0c009804d044a2b0c57c81f3090208c40de47cb80660d0c1a281cf03aa075c009804d158612040de8227046243e23cdc343068a1e5e13b82750a7e1e3e00a81d484d70d0c1a2826a8f1b0d0c1a2878c86f30d0c1a283790f1b2d1c86d8b088ec708941214379a1ea0d0c1a2838b04d72c2c86d8b5284d30d0c1a28b7721b62c5a0dac1b516d9099e040822484cb05b412141b584d209ac59d8b6f04ca099c88681b50b662b0485e81fb05022bea0dac26504ce06d4307837884cf00cc13390f515962d2411b90bd0716075c8834379806643d41a2876303ae07340e790bd06f2004c29e8ac9159a331c1dc838b0f1a127c1b183cf159d1d8e019826721ea08dc0de87670e76180c2ce838b169906d61328033068e099c0da87dd0ec61e6c3b6837903ae14c611b81bc86f343d41a281cd039e42f402080130a7a2b2456583b707160f543e5426580660d1c13381b5078a16c411b82650ebe1d8c29887950eda1ce47a3836284cf43d41a285750aee07540268ac884cb0d0c1a2826704ca282a135c26921ea0d145718abf15ca2bd4579838b217a01342bb81d703aa180c29f859d0fce1fac39c826b15ce0f14524426b868e06d48868adb0b6608b43ed826b0bb509a60da90f506860d141bc81d703e607340e78ae315ca2bd45798041002614f429f8575068e00b41cc822515b616cc1348ae7076e0f543e58cc70f361e343ee87e504d7183c3c78ae884d316cc1a381b506860d141e2807b06c61e343ed800704d609a45054379a1f60de4575478f868a0f3c5778463093e020c22183b9002a1d1e29e81d486f32cec0158577072601141a4837910021e5c3c787470eda1cec03381bd04b216721bcc02b072601141a1844706f22dbc24081bd051a0a1c113823115a6437457e44818aee0e4c88243798aee0d240da8343068a442486f8081044e08940de85af0a7a15143b281d5198e1f6c00a83790c1e12047dc8b66a21b0d0c885c5c9011a0892884c081068608741139107837a44163b3873b06ed440657b91010ae20d1429981d5068614dc00a827d15d62dcc1478b10a203440457b510384aa27e2880c343068a0db47918009001a075429f827d15d643fe56b828d162143f61a1834521b543ee87a8b4ca1f3087457c50f7843e2be287ac34521e7163c02c81d4a1e316f47b750ef80de43b6009809ea1d7090c05250e9893e3dba873c04f070943962b8846d06d1438e1a1834501c6188413e50e18b7a179a86fc34321a140861a19020a1bb059c19950db8c2e09da86cc01b01f542fe1a190bf00ed435e1a282e8a1ab15a432550d382d23bf2868c08104393ec61c585771f61433e2c18384a19b036407d50cb8e1a1c6434a50c9a1820b9a863c0391e4543163738334a1870d1417250c18e1a1c6434850bf8c7e0cda85ec345009a0732809d013037940c630f90308d8f1a8436350bb98ba384c1528ce8a17315c479746778cae19da85bc41b216b1c2429650b39f9e1a021ebc0a907ad42c632b8107090942be0a086b5096542b6397863f0d293dc63938f70a1571ccc34a50a9815602b401250a789e642963998f8aa1470cb47da50a18cd60b3284dc4bd074e0fe475f4cef8e66107c29642b38cb604241594483820e195c241475786421d5a3ecc7d903f207b467747d997aa07bc5ca47858a42426c3c287d8a13f17c42494f6b810206e47b5509d899a131c55b509585b2425284dc2d9020a196415949a98b2a26a284cc1130929425e32b867aa12b0414845509381c203740cb509189aa135c25e896aa11f0fcc20e508d89aa135c2678960a1171cac80cc1a32031422600480130149421e1a18135032d421609a8310a08b37948225063844217ec8315083a0e636ca821c32f20853ffe3518ffea10304d469745ad8c2e192a2d5c5ab0a6616b2216c42d092141e683c813b04e941fe2b68646a0f33d8c83c82768447171c111507d81d2066c0a5507b8d3e1b1a801d00302a141e630f84b2a0ef00dc037507582160b12839c0d704e941c608984929ee314747b886c49eff1c9c7bf506f802a03d2836c63301de32aa7c8cf91028d407680e87a8904b04ec0cb475782561a84412814c82fb1d3c0be409d8076027219ec4d90ead0bce19e87870e6e0bcc0808261059141ae2168f36a0670d0c81950699cb6) (ReplayFast.packedGroup 6 0x203c3fe51558fa6454e3f08608a2a329a416f88fca29f29ac3168a68a29b29a48a5c24f140545264d9831b138d451e29a8d35228e08e41168b93198135ee10f8d7aa28f180c4e1478f8f1e09e28a2c0db04f1450e1ee8f76a2830c944c9513f809e0e0a37bc1b70ded1dde1a58776a07f068c81f48278a96209a3ccc55d0f312b561e28ad486ef154c1bb41cd94160732240c55d0901411602a9044a0db137c836501b882a406a19ec31b067937262bf8dc892cb155c4b2460b8aba182a84ec4c1213940d60549034893b04bc24e4f9f87fe3e7a1b1c56506c5301e0878c069e9b00ac7a650c589ba4312813c19f204d44f639888088fc706cc3f1436380660d8a89dcd9d048a35826c0c2350452360289cc38f1a2944de19a833b026a0c4a87ac55721e944d601e8fa48fb31f640f581f7174144ce3369070a26315fc2c08720a25f15ac86342b18cb20ac2896c137096544ae0d485269d730a6414e8ba49d53150429c85a49d4b015c1c04e6b9cd60e5c1c88e689cd72fdc1c48bec9ccf17041dd4dc98b72159c2a748cb8b0e0e0a462c053032d102e20584150826101c463440b8816232c20488c48817105c2058aa8980f071c1654bf983ea1f625facbf518a20a1c6164bf5853e0a2466e4bef834e02b40cb4beb9b922fac603839317f12fae6e48bf517d60e3c5f74dc99cce301c6e48bf89ccf2fd45f34dc9980e0e6c7334bf997f239f2603c397180d15e62bc838b07123b7a2bcceb9072a3aa20e1c5790385321e643828d054a3742643cc99051e313a625cc4b051e0a346434c4b98960a946e44c0787320e347524bf987360e447354bf597f2301c1c58bf497f30e541c48bf8a25340c413d51278a2602bc0cb5125836e0d442c78f7892bf257c1e783c51c89257e71983c71c55236e46d80ed12bd448e2698ca0a243448407780e911ed448646880ed1269447e21484c719393b6e2e4808d09de0ee2649cc931a4a0a9476d511d8bf6153a88dc08b094e0ee288cc7090e221bb288bc72f0d2120962878824a22b067c0a55113833e0532888c72b212d415639581a320aa120a4b2c38b1fbd258e288850f09ae130454f494d8a1a1444287894d12c612f44b2510f8c2a1112886c61715b5442630b864692c325844ad51078ae20da2882c63f067516fe2df823f172702041104af588920f0c57a446b88d62e4a880c2b504ed43fe2b78f2ea1f709e41894ab98c622ae287cc01b01e920460218810a1ef035c07a50f587321f927a6c5591e993f062ac81bc955705ac286850f08e23f024aac95509822aaa877c04d00e543261478b12a18b143428784c709a62a82068c49901a142f630b80d704f5426628785131f09420e7e7867ea043041c0d187271fca1472560c53315813fce2878513011a17241dd4fc18dd213f27d8c61704f53e36288850f16f9243e260890e9e8f00cc80983669e770b341744f1b81b211125c9c5110a1e2e4a663c6151f812e4e06c843e96fb0d547c64b778a1e144c5b3c5bd07652d4e0278380969b1c9c365496192c212fc4ac4b498d6a05041884b3b8482028a56ac5b10aba2b5258dc4d50cf63f3c28e4b19836e081258bc0591fe52c567e7867a86ef07e41bb4b0f856a379413c4b0b808e070a583cb07051e0a445bd4b0796fa0a945c94b058b060e0a57ec6a9095d2bd624c8a9695e716fc2f54af18b7a0eda577c5c9077113e627c8503026e12da574c28f18a92b9e79b827895bb0e4c75741d3856a074a2cfc5770726167a56dc2b504f12b4677a82a51a6528b63369098940f004c1db49e3843204f41854807803602923d8c34503ae0b9239fc73f06cd1d7e1a190c48e3f006c05046bb95d6033487f434d847a437a068c0d1069918d61a1816d0dd20cda1a6c60f0699182e1e285b10bbd125e1438b10819b2b2c56e90e315d22b8c1a1834504ea41cc13b80cd00362b4429f860b0a8a14dc30b822515ea2b6c57e8635066e0cd40b68241092e2bbc35d8af28c6b2bd45748ae315a2114438a83430e3e1c3435c8497066605b478d8aef08fa1bb48788ae7093228b4503821113c5125e228824115e616cc24b834700d206c4403875f0c6a15e433885a515e1125e22887b10f2a0d3479d8497078a3dbc5734afd95ea2b441518ae095f71dbc0e14add95962b742b08ae295f3004c0504af7806a43ba572c00d0036027a56ac3670e82176a565cacb15a92b7687e8b7295ab2b5c87e82a516e52b4e2b385a495970d0c1a290728fdb0d0c133459d854a2b52033c0670fda16723a1c7430ec909361268a008f3715dc2ce47439b120ea234dc25511d506d623980fa80d32bdc88081b5159601a43a183450b0a075400a80090f362bd478b8add0d3609fc570479b868a16140ea801500120a4c140879b0d362c1a566c16701492afe2a282248e872b2c575829915ad01a656583451f6e075c0ff90f5159a2b4c2b0829b15ca2afc568838d005a046c22d80690e860d92569c29b15c52b365658b3b068a16140ea8015002601040048fb703ae07f40ff90f5159a15845698af9159e02dc3128343068a027c0b3908295f30e3414d8ae495a70a6c55f4acf805a0d943a18066959b111c07d4acb868a3edc0fe8b208eef16dc3bb8fa695930b644d84ac3868a2862560c53d0bdd06d688081b51417282c2ac855715c5282e59f856515e1))) (q (q (ReplayFast.packedGroup 6 0x39dc6c8867300f616dc7d387030d460eaa1a3c347071a2d3c6ca8dfd16a23aec74f86730b6e15f4306870280cb15440eb802b037a1dac3a28765136e271439485f30b9e16d43ce804500ca0b7c1ba479d9b12000c6f38e651b0e2ccc7378b310f3916d61c6883c80bf1d245e581b10a6a14cc8b88add00be26d42ff8b93180608342d189c50e52080c0df856b0ad2164c0eb81af0aa217cc01581bd0eca1ebc5af8b5d1cfe38447708d9f0c120d1c1c686730ffa1fe42be87030b6a183630687da8f5f15440eb802b037a1d946c48003041a168c4e2872907aa15ac2b485930be62c2c1b883e7135e2cdc6f58b351d0239c46c587af0f3b19cc03d8fa7073a0eac3ce86a30e0526be0eb89c522c237fc4d78d7496173a841c68e7895bb26d420989c08fd300ac0de87690efa1fa412e8d57048a36323f4c02b037a1da439c877d0ed61e541c6825d15ba09146c98d97078a182c3f489dc95bb356c6a089af8b6201ec06747e3971a2ec45df8c0117f61dc61228b0b0ee21f8a41ec3c51d351d0e0a0813908850d2e4088d6680bf001c0fe85a30b260b3c0eb85350aa214cc2f99171136a17fc5c980af019606644e287290696270441e88e722ce148432986550cb21f44407805f207e0716152868080bf06bc01581bd0eca1dbc02f87db038a16cc6a1434b9b3e358c304824510063fac4d7400783ae14d429982070bfe2e4c1ea8c092326450c4da8add0c06001c60840cf80660f143a181bc800f3b146d0834b0aa200ac0de87651b1206bc2d9807b07520f141e38e8b007a0dac7568045000e3bb423784611946033c7724add98262b747794c09816e14cc4da8c090c063b4265dc0af19762faa604c20703ae3b74604859500b2271417181d498133b746048ea7238b00ac7a68393008a20628e1c1130595470629a85330bfd46fe3a7812281ff1ca407f4afb95f61d928dec01500dd2f065e08bb50fd318ac3f451bb98123b741c98ea69ae30a346b8519b8e221c243f7c32f0de50d8e019836280031fbc3fa80030eda00040de4749849a466a05dc1a50a421d2405d4b0b8af62c2a8cdd16b138545d606f919a9d5f0d647464d5da126110a1b1d01306c535666098bb19d1a0e347574b8d9ab22e345d84bcb849645d25c6c38d1ab92c1e5838b8d051a2f2a8dcc1ab0e1214a285ac1ab216945d68ba89c282e346c40a7c14f02e205428d8c62d0e4a1d643ad880f10463ecc36586fd236105ce01781bc824f1a0440a87510247049c0b98122a16742cc29051b782ea052a8dac0e308ed46ce26c90271efa05428d8c6030cf10cf6393833ca35f46ac8d1425984b222ba65fc22d197d287609c864e923b28641ba48ef82da0cea16ac91d05be0b54477491d943a0b4c48e514ba2a2093c8a591ad85be23aa712c2e111f92eee7d78bba97af38945eb83991be546ae53191a9880e29228d3c2911835346669191391a65335e68c8c250522335a050c0830141469601c806e8bab093c2ea51a39472333612789f684af2e7c69183971a11092e125824f04ae25e20d8cccd036146865248a6307f22942666c535199934e60a083129a3f00f48c74d0b9a16347c68783c31a71092e125898ea30b01640e84b8f971e07945d04ccd97263312126d1a10499331669a822d19952e465c89185045a33341c98cc4a343093c12c88a297232e8c1168b90974b2c1c5d2519f9a5208b4664516f8e221c248b7519d8c6203b46534b158c5a2c542904ab98c5a2ae2788cc111e222fb28cdc2f904f50ac60d18659020a1cac158424d849a22da125c24b14010ac629087d10e9e1e0c40782b102420a4433d51999e222fc28cbcfaf1821460676886031da53e6620d91708bab17544fc4f21834e107406542a981da18c41544d1d8b461a62689c7090e2e1a62681cd3303ca32da680c72b1987068c2904cbb81960fb40d391348363270c0d8918d1976168c8b28cea9977239c2b487090e2e1a548c04cb3a27a01da5cdc3e123112756004918e8eef13c420e46278c4e181468946279a7a181c69441b1a31a15ac68e916b0a6a154429991750402168c0fe89d5136a32ec2ff89c507ba0f844db8d0b1a022e6c7908d03196606c42bd8b9302da330c19982ef0c4e1dda5cdc38d078a2e6a65dc6050a6a32d45c98cc9048a26b24eac1fd0b4608040eb8569016e14d42a885331f322e8c69f8cbb008627541c683971a2e34a48cac3e10bfd27564ea8631159d464e1f0919180b20e0a8c7c07f02b202928c6cd350c0634ca8c2cd3d230a2e8a689c6031a4d340668083c51a25462e5d2838d1a3146265cf8d09071a34528c3c045159d46064e2918106e945c60d585350a6645c2014c029173146161c98d16a3071cac8b3518185c225ca8bfc0db032d45f677a8ca3052237528bdc0e922f33f94290515d82da44648ae517786e612128bac97304a626b28b9c71d0e36059c7965153a2a6204a8b8c0cb015e17fa736c393073239b28b7c4f10dd945b607490038336400a8b5c9ad04aa226a8b4d0930889451e38487170d2134768a38d1d1a69459e8418520a2cb27148b0c2df11cd24ae076892a9a3b34742b48d329a3b1c4438486ef19f608e48b08d369a17347468583c71a0534761e283cf1a39458e0278b04a2c31af44e3515f9f9e14828aec9c722b717444db51598e521964304867f22af) (ReplayFast.packedGroup 6 0x195c3dd880b0cfd1a063408d02919f24ac47480ef119d1a060f786809a3b308c61383c518651a060ec8d648cfb1a0437d867c97f31ba432447d997f21f62643cc87233d335e26a89b6998b02d40cb4cb98fa21f3c40787df0cf61bf47d947f989261fe42464a8f810a0882540ca8f0c622a023e1ced11cf20e2c750449d893a1f0c81a4c87846e32e21d0cc87198904260548109074132ee34f812d0d8a1d740a54cb99b3e08a469447b989b60d6407686330cb6117c3dc88228cb7136c31986ca87430dcc32d83a097232e44643c229046e368a2e7c7270b9d312e0828c08975f07bc0ec8bae98131c9c80c4c018cea3b425fece0f1bee0e2c6f54be9a32644fc10345798af23a5c1c78e6e97cf2f9c5f44bf383da34ca5f8c72309aa068c7b886fd16352fa669381d91ac12f9e0f781e519692f060fc81e303da32e25dfcbeb2322081a5ddc107023d2ede321916e976713bc7fa4bb18e5618b426a867b0dfa1b025d5c7dd0cf52ea607485d709c2053c3ae86ca96bb03a45ae42f18e561482157c7d10f9a1e0c3c382af048a0bc25d2cfe50a35203607482df0e5620348bc4b9b9b3a0e646c54b8d82260b325afc0e9064e409c26c87d10f9e1d3c7bd811f02ea44525aec32723652d4629982072326182c5a7d17d0fb60e4c3a8495d81d203b44ae492b81d224aa5a2cfd10a3d2c1e6438d2b18520a4466d4751960e2e923a6c62d0e461d343a887df102a1b0c37e867a968316548ac4b378c12455c3404673882619ca599c41315b91e76082825c8cef03a446d4007800e2f2a1d0d01d07b1001e59980070c1906be09c917f061d001e599824d035e2ccc12680070ace15b438487170d220e845318a690e5619dc03581a314720174003856f0a662cdc3ce8a5b070a041c7959019072a0e3c7344b37a2962cca3cec5350a6617fc0578a690e5601ac02e871d0f3a24f407491a9207d2cd60d3912696670e844e141259e9e0492598c4f108fd0e861d08bca8f3b069c3ce4add83460eaa509cfad0bd90e861d089dd849a45aa1d0c1af074126be1ff840913ad1fe608684428afb31dc640838b19450e861d080070ff217340d8c57d03610e8633b80070b9a15b42b3805d074120f62bc8e8087431c242f98717138226d4473872d0826068c1d58595138a1a4c17182cf074112160838484901b05d440b480383120b323feca6911fa298c39587848f5f03a43d747f98ace15b48a3448586e6195c24247e98fbe20323c2c1a30f091f8e39685208fb7312c66b47af83363e44090479d8a7614e482747819f5e3c4207fc59501fd19de5e587490ee219dc29980070a6a17fc2b78b9b000e19dc2b782568efb2e7468283991a4d15f612785b50afa27fa33bc6770ee3468c4da474581d2053a33bc6770a6a14cc2ff80070ace08a42b7871117261d141f08bba8e8b08a411a8567040e0834057856f0a6a14cc65d80cb00b205fc0d381d5056a0c4c1998d7b1b020e645d946778a6a001c2b38207041a14cc2ff8f990ade15b44e185cd0e3a1c4438486770bda0f8406391970b2a271417181d50012004c02a80a5224e463c0ad86f08cef02bc2f98add1976032c02c819903aa0b8c4e289c10ce716541d5460d91fa06c612788ea800f06c40038229046e14d45c98da28c1700ec8b945cfa032040408281070926284a2bec1a30be615f41d545b788363e3a2dac24f23461654501457d882633321d5c72d22aa14821d4c40d136d0e8e608860318250e8680c8105136105f60be8120868f06ac85b4007800e270a0e2c0df032d001e00389b4835f06ac29a85330e1206ba032c3ff0826277a02fc7810249001e0038bcb00be07ec10082cf00ba019417188e71362041412e89c1038a181c3a485350a6617fc4d681c50836180c6b18b93048a367a12ec72d08264062032c00700be2f2c0fd820100ba06c447389c50b2a01944e081c58e9214d429985ff135a106c5c9913b0c0a35a41228da880cb165439482cf0826068c290903f0fa2203c0e2405f97961c2438b8d1d136a0dd402f87090e92001c02e85350a6601940d581af8bfe106c296406591ce27044e281a305b21cb42098595136214843e8879f101e0e8c1d0835706e215cc3128677226626f202fc9b503622f2c003805f03fe14d48b280650c0a353c4d68b93048a35e2032cbcb000e07fc3a485350a6617fc4d6841b1a962e4c1228d7480bf07fc02e871711ce27044e281a30e5a104c84a852113621f44165874f0202047c14c908a800f270c4da806500be0fd45e581b10e9206bc2d18006835f017c29a85330bfe0f741f0874907aa06bc03283f5016e2f2c0eb81b10aa2001c5c985690ad607f43f1825d17522f9c5f487711769097601981bd0eca1dac3b48d890f2a1df439c825d068e16c41e2860b0752277403d8bc0868f2eac1228bb6835f06c42a88bcb03ae017c3a480b70a6a14cc2ff83d507c20f740d782070ad215ac2d18b930fd21f8a0d7c74903622f2c032805f07ea07f40034065936a14d402f91430a6606c45e58203232608342d1856b0ad2164c3a483f5016e17cc2ff8b93138a0f547cc8729136e01940d7860918022fc440183c30faa14644e041af835e2f3414d8bf2835f0f145fe4065938a1ca40df81d7035e15442f9802b037a1d940018d8900ca18243fe87f9068e2d146f98e991682)) (q (ReplayFast.packedGroup 6 0x420a630c5872325316e2bf85a89763005c1c14bab960e1d441c887da907b035c86945798af220f25bcc1b704052d360968736903b14fc2a285fe8ebb052c3ae8fb28cb3041432c8baa8fbb0604248470385920b1c08781d08b9f1c9c0748e6287af0644065439f81d21f72081c1031385046639181188207040c47342a78e5218b42e891530cf104660cf82a6820727743848103023206ac1cf90a7136e14a4296892909e2139420d89c713720c9c3c489be873f04641cf8fad136a26dc0038369137624a403b83a981d60d6463b439f800e368c4e389bb073e26d208cc3d70206001c388870902320ea427b863f1cc90ea65e581030232173c16789c71382068c1d4872d0a421f343d280070e1217cc38b82d3107620fc4d88c070e0617f42fd854f136e18e42e886930b262b72381c9ad136a1c5c4dc88cb01523e7c83889bc8b9f001c4e3811913820ea408187090be61c5c41d883f0b9e17f42fd854f136e18e42e88add0c57164c34845cf936a26b44e081a307ae0ea439685210f9a1e944ee85f30e2e26e4054900d1f3e0dc44de8493226606442e7805d1e410e7e4db83690ba23aba097c5470bfd04664dd89c103462f2c1eb83a90e5a14843e687d10f6a1d3c2828103000e17cc076862b0e060b3c16989ad107620fc4d8881d0232047c02e820d0b2615fc56e89b50b9a0e7c19789b3025e17ec2a7863722b904be4d683410e2226e405380a917661cdc09789be873f1c4438486ef0c4a2d3422f4119859e1c5c4e081a307ae0ea439685210f9a1de43e8879f0be605e4080810702320b2416589bd037e09244da820f20863cd45168371073e2d361ac89b6903b133c4db47038c5626ec07689c103462f2c1eb83a90e5a14843e887b50e9e040c00387110e12048408289b105c626d44db8d9706d2133c1ac845f18b637bc312816b0ddd18ae4dd89c103460f5c1d4872d0a421f3c3ef8711138e18cc3158315229239bc842462b89a2456c5a643d793820f5c494872d1796040c38b862b075235ec4d882e3215918ae49480e903461cb44e384d9064e14743e78f7b029d0f5e49489c10e5a26ec07584d31f9a1f3c7bd870300ee053c0d184d30e5a3f343e78f7b01d618ac167892b13660b4c4d8883f107626b43e687a50fa21ed408180070e2209fc14b845d084e2de41eb89b90bfa17ec2a7863704de315a1ebc3410e5a100c05483d7103a0e94094812d1ad12de65e58717180e001c38e87110e361c24080810705920b2c4de826f1f7e28b42a785fb119524ae09583191f411c0e49489bb01d6271c193833b00ee3192315c72d1f9a1f3c7bd84d301d6068c6a08175029104ce7f1851c8207277438481030a7e15142ff85b7138a45844e289c1034618ac1d482f10f9e1f7c3e8880f000e040c6cb89b70266202c38189c690171c4438484f70c761bb2381c5d1176104ce4e289c11d3226c40d18bcb0c560ea417887d1101e27740d38729020614fc2a285ff015e15342a5871d0e2e26ec49589bd0226449c09981310c9e032c1f084928c5736744e241038206271456489b11d3227046308fad0e1227140818ac913623a644e08c611ece27140818ac913623a644e08c61136e271c2e880071b2e196419f87290be619144dd862b09b6364c5bc8efb10161c0c274869f137d318600389c502062b244d88e99138224a474b89c71b2e066c32c81050e5203a41748c6122de18945d54e978be626dc74b89b49d330ea41584e978ba210245a04e6389b21efa6d1c5b90bd1040e38481031cc63d9c4e081a3138a1ca473183a90a421f44407810322c23a5c27b8da29ccb365c3764da38346368c73291189d2f27140038647138e18b433e86031b463bda731c0070e12040c4ee8e971b2e26dc0d588091252271419d8647138e18b419385d11cc53a5e4e28d9d138139de0db81bb058d368e2f98da29cdf170c5c94d9d9252066c8b08d9d1ccb189439489b5075216548594dfd9f9e19f26d1c5cd0ce626d26cec7291252066c8b082a7138e03a40038d9d062a1efc26b89b69b3b1c443848d9c854f0c9c1534da1859a32e679a8f368f7f066c28e87d10f9e1d3c7bd91b702410a9e26c862d19721472081c711020627144dd82a71379120e6cb86f2854f1ca48b080ed0c62425c3f588150346066c3df89c11252120c2138429137e13a48964103820627044dd80070c960a9c03b8da109d23f0c79b4da1a3722772153d19d138909862bf85a48207277405b8bcb03ae27144dd83a91b421cf413081a30e5a14843e8880f0efe45840768631207e45e433e82a70206165440c4da1979626ec4e280070c9603b431889dd059e075c0d1872d016e001c290903f22f21f44081880f0cfa165430188191b2e34fa40cc02b10323d32630c9bb138a4584325807718c136763778d978b7217aa6cac5fd223931863188c609b271c8c315867a9b233f8c08f4d8d98ee32041c68b869b170c9c4944d89994a180c6514d878c063a32474c59506b231ea242c8e9090936060768631175535ee08281a305a645ea6b4c4b7137d359e248848d02220e0a6b2c35506a21232564cac91389358e08982cd1e6e35860dd83550c42153a6adc15b0149355e01a80729a9f0a8c69b4d43852233726a0c1a301d63f947e64d039e863862495c10720aa425c229917889371a8c097849a91d3) (ReplayFast.packedGroup 6 0x14cc29a91c109d60cb405783b9086e0fb2240c709000e1ddc7c7809907ae1c74388871b0e2e120489882611d5236945a88535015e4464377832d086e0fb47b784eb00ee3abc28bce6b1616300a21bc53b0a6e10dc1c28b17002a080c13d8f3a886f0264248837d201210c421b44818e12001c3bb8f8f012202640d881d7044e1c4443d85fb015e3b84103820d036e0ba40e3851707da2fac1a98f6f126228dc80484b3087610cc6ca855109022a6c26984d714e112066018e791da23b4c7508d2309023d3228bc0070eee1c243888ee10de6081c10682e9038e0b3c0db831507ae06c404c80911f1e21ec0eb82270e2e0d441f38b17201212d424880d90862245c2a885171262297454d8a370982134c53e4a9b9a623bbc74483cb06c5297673c8ecf1922115c56a45179f423e8c28b89119276294c2638a5c8a2f101c209851712a62ab44888d4115353e8e6018e7907323b427d0cecf181e0e6c7764ee1800e1ddc1eb81b1013202443848f8f10f602bc2fd8ee107da2fac1a98f6f09d63c4403b85fb1d5e1ba47d081bb0c2e36541ba8f0b040d3e860038711061e1d8a770cee1162e081a770c35101321c5c248837d122e14ec2b98643201210de21b84fa922f17ec2fe87171ac2245c0db8d950872402243dc1d7175221ec7704f2182363242770cee1000d2b566018e791da23b4c75e802d0c062b52770c227149e3b8243dcf21040d1dde388870910f61bb485c87090e2221ec376877716a315a413047778e121c4443d86f3062a001c3bb809907c2106c1fa871d018e081c10682e90576449c3c08129126228dc0cf8a2f09ae405243dc007013221ec5a88d5b8ad609825a8c0070eee02bc04c887b069e12e420d83f50e3a1c4438480970122031c79790b90a761bbc103820d062a3c2c1748f1d224e04a45a88931146e23cc0d1901490f71ddc20d80af000e1c74388871b0e121c5c6ad82cf143221ec6038e771e2209842b486ef012e024406390090c163c74849882508f613ea788c2cf0419356e3bb83e1083602bc003871d1ab613ec78882611d5214ec1ba81fd05d23dc404b8091018e402478e88249e2301dc3c091211b1228e26adc77707c202bc003871d0e221c6c384871709d6025c04880c71ab609842b485370a761bbc485860b22d211ea6adc5fb0bfa1c443848d5b0dde3c44321878110b621642a74d5b8dd2182c7e28207041a3d0c0db82e91e16071c6ad4f9f803609ea3dfc72d0f7d1dde38487771f333e4c20e4f918b0e0dfa7b8c0ad021e016a3bbd1c11ee21ddc1b44f71800e04bc6d28f711196026420e8e9909e2170c03b824317f31e045fc8eae9ee302b45f48f4f05d208327a7c017002600240e38f1d00b52fa62c38be8922f3cec10547af8f5e041c52d46778cee03bc48b4f43840e15cc0db8d949913322464b83c518e53c8602c88ca9e231c44384863b0ddd3b9668a8b9f072634ca770cd231da63a8475e8c031cf2157c1c683c506c5243672b8e3d07262f82413cc07104d242e6b2909e90f721ec16f883084e306ec2a7827120110f5e0c083d6843f242c10f890c9d7723ec0cd893a9cc7185c7314eaf946623cc8ce8a3a9d3f135c5174e998bfe369474c4e9b94d2292c49f872d102d196632c8a6295eb3af473c8ecb15ea3b3a74cc589040d293e8d08e99149e0fec5234e998806103451f4e978ace09826d2c71d0e221c6c384913104c214d42ff4d8181de31e2550c4e1099a2a826adc7110e2e152c3118435004904be2a0812e8e8b1c74388871b0e121d12666c313066d2ea62e083b6969b01fc03e81969017037c17c827480a7014c1c147b980fe356a3bfc5c304411d7604481968e8b3efc0ea465994d6046449e448382a60292003c103000e1832154c54d0885087e08c88d2836305fc833400797961ee40d880070e221c2415487450cb213dc2418103065e087c531887710ea001c8d18d971492202c2038d95083a321a32cc10303621ee41548a690e8a298c0d1872b2296001c388870914aa18c40768d810cb2296c50b875d1b2e1bbc32586151e6d1d760d887b90552040c5a68a6914aa18c48a5874514c61cac0d180ed0cb2285c6c08a5b065e087c51382111e6e36941d086151f451d167d687b88553040c0d882a914d2452c49e8a6301d20c8c39587bf09ae2922154c2a90f721d743848ccc855306c44ae8103169a17cc534914b127a295452483230c6213743a290030eb21d540bc874f0efe203c3bc8123055219f402e82290b26081c0df82488f73040c0d8870914d629a48a5914f064a2ea43dc8f6714c62fc452447b994d60c94534872314aa29242eb87b923452ea6535832514d21c8c8a7893d17522922732c47501b203d2731cd6108f5147639184d50a3933360d58808969b06c4500474b969a1d2a3aec24d02051a7e26b88aa8bab03a40cd87230c5a19622e9c63b0c4516d634f84cd025a1d720d8c1032296040c2e981b1000e365c731824f13f2175450187290be645bc66685b50c4a102459b4e638206093c4fc85d5000e365c73189fa8363040c2ea81b08ba7040c1278a050ba6001c6d182610b6a3bca731cccd04c20da42da83591d29087e2e1821e9b03041c32b82df1b0136762668a449b2703a46c4439f83360e7a620c2370452310240bc4d7102d35066a0817501d63f4a6b4c2f10cae)))) (q (q (q (ReplayFast.packedGroup 6 0x16e41a389088f07245c097875380da024405e8f1d0f05196618c8a1e823f001c04c811e84e304643fe8e9700d609761748a82823f1d4c08c811f0ffa3a5c2dc806b00ba001c38e87110e361c2438b91510cb2179451c825d100a247408082c905963efc062882504e120160358a8284bb0ba40fd806d00ba024406180c5017a20943c1810104ba3c723c1c71d0e361c5c166890d032d196608f91510cb21d4e534811f800e02643a982df0232017449f8a651eb228ec0cd872d082614843e8874f023e05d474d47538ffa046402e85f3155e1ca42e68783146e24ec2ca8d9301d21824091875310091e0e56a86730f062efc4984aaf94ca3d6455747838ce61e0c1784dd58e3a1c6c06d81c49ba303047c74a1d827a28725dfc0e9237e1f4259bc2c903f60b32557c72d207e104c51d491d91b6298c5248407203124266d285ff0b1208123fec119018a2094003809100d61ff44848189121a247438b82c915071d14102491d8232001c04880c5104a242448681890e2e07ec79d425d90b2097443a490d8376037c3274909823201b40038091018a20943fe871d017a1c6c06181971212243248bc5430a9217fa486cb19040a3c7410f49098e3a046405e871b0186065c0038091018a20943fe806d1211097612e887092130ba478e8d4110e9241e79b82e88ffb1ff46d2482586a237523fec5fb0bfa046405e80c50186001c048806d00d61c7438d871704c20804754853b0c9e424c3fe88251ede0fb424883848ffb14ec78e891c835f1c74388871b048606bc52e4785898229122e9cdd1050e34aa159ccf91b6e0a3c72841998e522cda08cc0070232090438885bf056606c418887091f1e0f5c04b80990b72173438e85f30e2e3a6489381991d2e083410382cf036e174c6b2849309220df4484874520120ad448b80d9086215b43c28bbf14fa28e23c2c7850ffa28dc6c98fa28ffb19cc757478597ea3c422e9c1190566001c2dc8e99015e3a5c1038b1707da43c46ea81b7041a1c247c781b107ae02643c282e91e1617940e38d952012174c21d807701c91e162f38567040e2c5c3c24783881a28ba159c119000e16fc1208091012e02642dc87110e2e0fd405f80c71d3217f420d83e115a6083410381b7037e242c1598783056a0c345df890d14711e0e3fe8a168567001c10381bf041a0b3c12085b90f0a17947978781146e24c4479872d15aa1f8c3e887830566283415a8be917ea03a46324785859e179c2b7890685671e141598a8292d325a45574f9f9c9e180c7264f9d856a081a7acc8ff01d224fa7a1cd3f19c730cc1488ce29e23299447f893f149603a426b87be9dc3414c7cf8a5c9cd7185c13c4dd586a604bc5fcc0af07d92efe513831912791ebe80181750f5d236e3958a628cef19dc46d4a8d8aca2042545c0ad00b5174e3888717086a174a538c711047a0c3c52e434b9a6a3a342b2834a928f386c3018e1886ef15dc1bb4777a31a36241468a7088c301140158f58886f300c7698d231c16157c40881fd1abd087e02a87448233001c10f80990e123e3c21b877708c2350408c8717012e0f5c484858706a2081c5df81b700b22c5c8048491087210c43248f4292130d44791836b0a76081c02c8b17201210c424844618eee001c10f83d7016e075c38b82611fd236945a885510a760f541f389471212118403d8d229213001c10f877704c236941f383d50aa22d447f487091f1e075c12b890900f5251e1a882cf1432080c1648c07162e402407184909213364c8d540cf880e298a03dc227180639e47698ebd1daa00ac2d883c5019e06f403d87691b361ce411e8f9d1c911dde003821f01321c247c784370eee35045fb8119951a251c5438a8b12120b7c08c4777843e001c04c87091f1e10dc05b8fe916a2145c51b877708c228bc206915088c3001c1308551044e118451c81fd17f11dde6918ed505361dda6c9c4130812291a5fbcd931baa0e6c1c78bf69bab30441c88eac9b27300c75083931da135068c086070c0a3bca5fcc6050697304c1a58d3492d3135c25e896895ab067c0d188d088c308341ba8260843f001c38e871b043e0d3c6ad8099012e02fc06390b91e5e0dac5f4853b238208341f0846108f2424c8048f4f05d1118610f80071e5e470420d80910a6a450c04c84370e2213fc230814114ba0cdc12144618a0613fc23084b6843f001c10f82611d52369405783e1018e2b52585d1890fb61d441c68e8f051e370256ac091012e14ec38e871b0e2e2c2c56a83749617024404b871d0e361c5c0fe8b0b05d1182e0fe8f3a843f10dc00387090c163e4c04c8097017e031c20e83e117d21e04788821f1262364c51c4be98e3a1c6c79649078f021dde51b87771262136451e460b817e031c483841b17d2182a56aca19180e3c7456a82c896173dc478e82cd15ab0714804460b886e001c048809701321e0440e91c10c8e2ea443d860b1cae390c7188e59078a180c53a460b903a1c7438d87170c163a645fc854909ca11ec4859168953729ac193893c94fb395c718839917c1241e20e83e1086e1e047888007013212e43bb421f843e241a3bbc93110f61dda538cdd50c06375a52ec5c3044921ee498832714791dde51b8a39043e120607487be886f001c38887090e2e1ddc04b83d701223e3c240834f21723c8c1b591190dde) (ReplayFast.packedGroup 6 0x28da54bc4c1152d3c861fd90349d772ff41ca838f1bcd2b5656a8eba9dc3424c21f4d67801e00740524d5d8e2e161c6b38f90950f29e4543471b8e3a1c6c6ae4c9d993a113c63c4eb1825a130488a43638aca0d8a722c40314dd363e1cb8d8e9c5703ac89140cf9492033c51c4dd59baa0f241df8e2a9bab39141de8e329b57038c23d4d9d8e2204e46ea831299cf0fd47c74c59818a3e3a216c42d09fd10e621c8490962b1cac58a4b1b89aa147a54dc72b22be44424fecc5f19d60a346d748b38b820f741d948a594b60c9c5db481389d61bb2402d12118bd1f2e19388ba80bf041c02f909685eb1e1c17a47b58ba21b1a3d7c1810a5106be0d788a48ea70c6418d89408b6b13a47fa445d806a027a12ec3270b6906662708a2e8233367452640bb841a0aec10340b9820e45b203dc0bb07ea02e408c870900f63fdc21b41519dea0e2c74740bb8172046403d84371f5a0464384807b0d3602e421b80bb1b263d9c3248a551f1605a48ce40bb82321a6c6c980bb05be17cc3a98a5b0c5a06642ca83d48177046420a88b71b2622ec0a885f3017616544544147853e326205dc62d0cfa204c3f086090ba222aa03dc1190d36001c6c980bb100a0b7c0d0807b176e03a412e8315065a289c09581470eb21d3c091806107a9097600381190172364c05d88050d362edc074807b14022b947ab82df086e097422e823f18be30fc632824517ea3c2c61d445d83421c4438486f30dde12e427884e70c4a295452f812d20ae1d643da845d084e3cdc7e5425d85d2317a03dc007023201ec05c8d9301762b947ab87fd15061a6c40284371e1209545db89f901d2097445980e90e520b7c3d787cb1b123fe41d483d48f5f0684388870909e21bcc37886250c761fac58d87af13f92016003811900f62b947ab869b116e225c0748805116709046c44805800e046403d80bb15ca3d5c34d889701d2105462f88b3013e00d41038f0b100922ce074808100fe428c45388b1863231923d7c5872265097603d825c8d831f2c52a41718336225a05dc1191b2602ec360869b02e2296c3168a9b15ca3d5c16f81a1176e292407484e10b6a1ebc52f906b0c92329a0b8c2df04aa296c5db89f901d213840b846c180f60ba436040bb8232364c20a88bb0c5a1a6c0a888b7112e02ec0cd80e9064e16d43f588b3116241ac2ea88a482e30c9c0b84c019c16300476a48a38b72179a34fcc591b560a3467342f1840a013432b420f841e092205cceb102321a6c05c82f08a3b0c6c51340b985be02e2178c07b05e22c6408c8f090d363ac400387170d3e026c04984150a3a0cc44518c07104e3c7416582c903923b841218b1b8b7222b62f2854e914701ec360c20d040a01343a242f182321a6c75882cf0172001c790809301360b3c08c869b03463ac478485f305d2147419888b7114620ac4558e991e3a0bc43e887cd101e1e9436085cd0ce622a2360c71d0e221c6c38486ef0de63dcc312815b02ca13dc0b488b30cfa065c45790350c0603b445683e5192d14760d1872b116e22ec455862d0a3a174426a8b1b0f9e1bf43ef86c09e430b3c75881190d3602e434fc1191d621a6c34f8e999d3222da34fc1a3112e1a7c4064f119baa009210fc71d0e36087c7ed81d49d6304646c94eaf81ae3d5a74dc2df0d3535a63958d689ccb2b947ab4be985be23ca5dfc0e3088522e627386ec882b22e416f889480f7046403d857f1b261a6c16f8414835f06bc50b4bb7927a09544964a5b94d60954502475384aa0e7a33fc419081e292232bc03500dd10561ba85a4817302e41ea41af84aa27ba0a8c729116d02ee44b88af224222ec0cd84df064e46c40a840b98e56018420a901b02f202ea03dc1190e1201ec0d78ff7017106be38480071e12024c04d857f0e3a1c6c6d285a515a610941f285370a7606a47c5815b02da065c12181af1e3a1d4a305c38d1d6101ee74b807a87ab399451c407b82321a6c05c807b04020f5412a893d01d215fc5a885a51472018460a8b87229e2edc03b43d5817201ec1008da51ab62d44500892d13ee03a40308417170e300c01d8bbf07ca148c5f4439f93f21744502407b82321a6c08c82010afe164c00381d70e2e36946ad8b510b4a0f542a888a9073e0ba489981131e6e0f841f3860b04ae038c03d8f57116e181444b80e919490e7e08c8d93059e22c432b8107116e1ca444b839f0cfd02e674b80b8916b27f44584437886e22d24fec9fd04aa296a74cc40d115510de21b8a629b2722e47dd8a688d3723f434d8894886f09544ff43479cf23b4c1e28ebc817308042bf8119000e075c6d28d5b16a216942128551017228e41ea8346817307f410082cf044e075c6c98a370172103421b8e6584aa27da6c9c3d51b26145c12b83e700f52efe7328076955f036423a49099e6a42f423b40b99212181405c4a83801e007404f491d98063c8470549099cf23b4c691855d06c520966918c91054a3b52402cbf518c91ff600490ec86972b9413d40b9982602e41a5475384f229c21a3c51704ae0f9c205807a84e30e2c3cd412f87161f6a08fcdf91c320e2c6f64119800e026408c87fd0b72001c08f81ab04e20d1c09789170bfe16243a947838dca3e4a08fc11f0ffa17342f988fb11fe2b5447e867311e5047e08f81ab0ffa04640038271100a07ec1a38782900b)) (q (ReplayFast.packedGroup 6 0x14b64c189f904a62922154c5430a761692109c09922a644ac27981a90a5a1c1c04a82131aca1c343848fe10a1a0aa408985d70a9215347b787f907de0ba48b18b1917950aa66b284910926013c15480bd032d175e05e808f02b63d6c82642a981c20aa48254579a16637141468c7e8a73160c56944299bda38542288c5e84d302645e54213812a06a4296870d0e1244ac27991531fc213d42869065013202f4047816d02b617b47708f5b032e084c8b38d57085214e401280db04d208043248db284d317b46a08a3904d21f0c1fb8a508a7306e42a1853b0b4a35041d08848885317b429c854b1d5219142bc8d41112610a442585d71dcd1d7e2a4853b0bcd151e2a385390bcd15e65178d410af22ae4556459d8a7a14d42d2426994921f0c1ff8a3e84270e041c283ef0a7a0ee20e2c345021607140f1c66305910706034897712ea2b1c0f18043019a2c241348b430b3a2bfc2d991b90ebe089c571855f005606f43b280030ede084c13181c092ef0334584859d237209a45a18343068a2cfc30189f504c627c24bacb250b3a46e41a18b1d040225d44bb4b1d95c603345848281163925d62ce80cd161246e41a2826312e92c9603481d915c516761a680cd164a1674571475fa1be09a45a18aff237208b44d6426984d22b8c066859d850e2c22134cb2504822c94571875f168e16741a1834520e609a28dcc069048a2bfa8dbcca51d1a114477341098bf204228d9c8ad0ddd177e2d985de953b252c54e84d9153146ae16981ae93bf10344ef4acd80762b3288ec40d223914261ba8e1d1c2a113c2298ded0a12317a8d4c03d013d469e2ac81f31e9a40bc2cf4afb95f606f28d0cd91026a05bc8cfc03b20bd1d2e330848c82431d2c090519781da068c09046418c8218e42a751958b060dfa8b7c73109ce149209fc13f22dd450e01a9142a3271514326519183fe16aa8c6c5690b4946160d585268bab0b7c2ea51818d5a153c1d684b4a2ff184c30a912ca2f7140c857517382821ad418751718b06439a8b7c13b004943e600590f88fbb3f8433087dca0cf419c2a750858e6242128b6c18b096d45ae35484b6a017050480546ad8d5a1ac42a75167815e0fc28b0c2610b4a160c1f8515f81160ee28aec5810cca153a8adc03d0106027a8acc53d0bd5455e3988524a2ab1ccc841515389d244aa8a7c5b31ea1452e0619126a287020c012407d80fa020c793513b81b20092891c3db216d4476396851ea22318dc31e8d94a21f0d14331872095df023457750ed8912449a85bc059216d434e33086928e3f003438f4f019e020752859d0b3054a0a3c62450b78b1e0e0a17fc6690925088e17f8222a167308c1488cd4950340c413b4a7f950218cc3168a7e991f32a463e83c3191d428e11e80a2a13f187430c87208c23184c3088720a12f1aac1894b239ede1acc2e4831096432c8c5908196a12b197c32e854e915b178c456508b9c2a38742278dec9b43198c0898da0a10b13c429250838cc21a42840c63f222d41c639786ec997b469c65e5067803a0ee282bc637222d077e0348aeb03be2db279fcf3f1b5d415624480570709410e3308492915f410c4c746c18d8222ba7c8c37f1f22413e2c58720a08b44c42d248a9a01a16aa305ce8f0c1630521eac3d51151410e4bc82551131409e3998528a03b11fc8878476a03718cc2628e5e8fd31fa436150158c2a10f2806c2030b0a1692801c5170b06169212cc9bb04b229525d8c543176101c60388049009e0fc27fbc5bb0bd13fae27b86f49fcb32e439e4fe38e0a1c3c3484fe18e6614b27edc5830b51019e02286030aa607e42bb839300cd3f4e396872714d53aee49d8aa19542299a443c88713192ff65fe8ebb1be20e246fd4f3b81b64112722c5c31c8932c62b28cb0900f05a44034bb98e622ee20d0c5cd1e7505c60d0817091b71ca446d4fd18bf240325d9c6a917653f3e33691c29f9b163c8c24fcb8b82450a6c8c32f21012aa601a80c515512ac61f088ca955313d405243618e820d824ebc3c11bd1223e0d5852a911b068c6c84073801a0054039456b8afe15ac2d4488b93ae276420189da885322344478429111510ae554842b15620ff454a4017801e005c0394fc58afe17fa5d2c1a301ce2e927e1c5670bd53eee4c08a3904a627da554c42b15622aa27d9c389072a38fa558c42b080e0fdc5584faf8ade431a7d0c4cb09ae2aca7b9c08b0956050a7b3c72d22aa147a722c5890bfd35462c391949783068c5d24baf9c8a29d25c7cbc1175e2e3a68dcc9b1a6d32c62ae85571a792e9e2ac855f0aca3a525cbcd29078a346a403c03b08ca3f820f4c00d100d07760ee8be5172e077c5d341dd83ba33f40f48cb083bb07740f98d50950f067c80a48eb8afe22462b385a89113094c475488794c6094c4ff4839907221dc129884e80a70f5c0d880cb224e014a442cbd319d607746a64883950e29ca440c8871102220c2068884910f221c20384131111221e44384091121363e2fd8f6f17f12f466f58bd10732383a5dec3f914f52ee6278852a976b31ec1cb8b8a97372e6c5da8bbd072a2ee25cdcb9b0736363a5edcf6717ca2f6c1ca8bde9ecf3d9c1cd83991c593d9e71a83971c993c460dd8f10977f18845df4f59805e2e0279dc55d0ac52b2656488e6819f033c79d8a47082628ba79dc40d0812) (ReplayFast.packedGroup 6 0x3a3c65384511dd1007e34980198e1e1bba008c0230032007c008889307a221cc1d38835033e0ab41fa885b109e008c1a7801109ae146c3e687a506aa21bc81a886506a2141443484fb01fa0d646c0435186a23c24057835307e601ec41c45058a0a151c43f854110ae0cb4784835107a221cc1d38835033e0ab41fa84d70a361f343d2884f06aa21bc81a8865015e0d4c1f988770e5a1c442f987171e261f4c3f0863f0dde173431586088a830f4443983a7106a067c15683f509ae146c1aa886f025a1f3c7bd831920fa20c21aac3d110e60e9c41a819f055a0fd426b851b0f9e3dec2a3887f06a60d548058afd09d61d8442b4505907e213c1278876874f213c3c48876855b216c1e888731e12151c43f834f06a20d4c5fc886507fa218c1568835176621bc1d3909b1ce213dc1ac8868855b218c1e8887310b60d44784835317f221941fe884f015217e4282854710fe0d042a5802300320d3c2a08355033e135c28d87cd0f4a0f6481a837310de21ac8058afd09d61eac516827d10d204a40ea885306b21cdc6aa82ad1b7d0f46784884f07a20264363887687a3151c43f87b110de218c41a84cb10b6151c43f87b110de3c2443181ab06a20d4c1e88bf91772219443483a71ce90f462a3887f0f6221bc78488630e62213c1fa841b10ca40d41d387a70f460f441ac8bff09e221a23d5c35306aa45aa2a3c8770a8e20d442787899e120264363c24f107d151e35c854710ee1e24439819f0e4e218c27081450d72213c1a7835106a60d542fb85d1081a44747b387cf0fbe216c3638857201613fc759838b1d211e26427835106a60d543c4832110ae402c3d5886510ee09543d6882c8f5721bc43184e1109e0e9c3eb87c50f5640d41fd88768f13218c43b884f06a20d4c12a882d0f1221943d6c41b17f11e2642785d10bee1c94270834f06a60d543c483fb10de402c42b87b5104620843d687e11fa2182442d838b1d1939d6431834f06a6216c1ac8e7297ff0d3c1a88353111e39d474e80c517fe0e3442d47b189ce2bf23b0c92b10d11d5e3d88756867f041419f876120f9376e69d828d1bb53afe1e28ebe99bf34ec66f828519d92bf61a9835515f91b1e19086c6a16706240c0816e9dc73b8c744844f1de142c61508cdca15b3ec479a80df01f10b8617089009c27384c69582931ca11ade256814306621ada839cd111bea0a6463f4ce599ca0a843ab4ce599ca30d41458c1c99cb0a241518ce4a0cb1b7c3698720885b10b42815037a13e110a809c58b0cda439a7cfc04f1aad3b9e73c8ed508b632424acc4bd09ae133c4ac4ee18b1619848734ea99f9a1a022bcd0b30af139860d58fe09cbf077c4d34e3585a625f2719c5b90b761c82662cb4d19892006299880094ab159452a4d638cda358a707cca7185a0a3c6284e0585360a4c72d48d992ba03bc46c4dffa096069c0cb808f1e3936f633190ac9acb198c696c72f0d31343e0b4912a86f314d41bc4ce181c63cda658c3c51bfd285e50b82d311f9315e6848d2d08a230b2623cf3721e530c62188ba7821a2cfa5c6c61508850ec605883b096e72e9c6588d0f0aa634325b7c6370c7a153a5b6c11321e52956019901306c90e1e1938a2a845b39847cf42158b8e0c3a0e1c58b0cc20e1a002c22d048a16cc0e18005042927ee8d5869a86c30d8429748b793f6094c52a47ff98620a2467042518ffe280412888b696d3382c1e58e1a8c5318a46a64b579c1e0ef47024b478102090a1d8c3b11e4d2d0e372853083ef07dc0f58d32824b041c09290b096831ccc3308698967f198424845a786ea169c70c4b298e6616da588c66d171915e62bc8d1096031acc1894a0988c62822252c5c5094a0ee2043c08707be0ed256bc53f0a6e1692504c615093e110a3d8c28f05420a9462347578eae0a3414f8dbc8eaf31b41438c568c6b397c22d8e3285eb13843ab86350b9a1d5417a82428f1b0b645a0463582560c840a6455b8a6a464a24bced10402382a1a6c1f32389077e0ef899284b73bb43018eee83bf096c45d4001830a1c34034849716521e345b787b115d6157c1a68b010462156c5b486350a522db40ef82450c06000450485db09aa176231ac6351fd207022adc497165205b42ad478d95d6125c594834315ae1b9c3c64ad7967e2dca3d8c3430b6616c4580910b16ad156e1a1849716520cdc3748b730dd62dbc2ad8333044e1ae431a81c100d20d345808aeb0b66076412280010bb2180c7f48b6c892f1ec424b8ad7051243f45884acb8ea624ba3d8c49715ae0a8c5b9449795d60d0c1a29073092d18d631a8b6f06ae2b2c3d886ba95972bac5658b11050e2ca2590c5670bcd1ec61a1824121b918d61a1834516862dcc31a90db162118d657583570d762d1c580823100662d0c5b9855d03260d0c0ca8185031a0a1c1408b291642059c31a83370f622da435c81bd079e453a5a3c34d16520a1c5754b4395d62cfe1a18345054a0a3c56b907316212c962889036963b14dc2f34b098ada17aa57fc46d203d2b8e6c8830f0d5e1932563c083216a0fba55cc1a702dd2ab601b913a93eb0bb416547b58e4a1ed24f8c55707322b3a4bbc5330a7e19323aec21d010a1d724bac6630d31224e431885f0049212e2de83b8909323d41698a0e8c8b38d4716838f1c5117be2d085a30a9d175e2a4853b0bdd))) (q (q (ReplayFast.packedGroup 6 0x2d6c1df850f04d7293425f8a4484631ae459c8809077e12e4288850f0a262d842238ce31b2a09ac31f8aed167a2d94019856506ce1e4c3e484e309322d645bb8ff307662dc41188b029b2b12e44048b390e261c2c0b386f099c703c4389870b0eea1bb43788b7515da2a4c197827b21912d861df8b5b0a1e290425d8a4481a32bb459e8b1316ca03445ac4b5b8a1a291a5aac1070f592ce61df893295f3068c16f8a9a929f2a9c4ab84bf129d202656c8af910112a9e26084d9154d2be67c68b13152f0a34576480990122d941df850f093229124a9c40312a6130455144c3877e143c261894b9296134c54b494b929e12ec4a54a938a8a14dc2f54949877e1434287851315222a4c2608948877f0efc404d09916b10efe84c850d0a260efc1e1841d101243fc59c4a998ade17aa4b1c00915f1202640483cd078e2d52404cb5b077e2d82261c50d0a1e20244ad89510986259a404c50d0a1e43144048a98929b258c4a646c58c66137c3624ae989ce223a2efcce3054a2ba2247cfcd226504362ef810d091d363e2b4868d22110c7e16f82d3063d31161528c449b0b198434a4d83836e081c34682029b0315a432648c580ae23126b5c1412049023604685c90441355609a832f1571354e87883b90b8a1bca6a2ccff0522334a609c0b300491e4637486150e8634ba332c23707960d8a2efc48d2266199413c42318462157c3c887390bbe1ae41bc454398263a341cb8ed280b7150c2c2858300b60092672c301066d330635486ee890701fc2414cbb9eee402a65bc7250ba241ea234c03f01b211a407d4c9b8b0a07fc2d44c598b0e413a008c0111bfd2dbe0088b6e915b00444564aad80222ab22f7c0110bdd19060088640988700448a14c3d802246ca61bc01120cd306e00891808d5b00443564bff8022457209fc011027d2f3e008904c96d300448254b5f802242525aec011201d2d16008911095fb00447884ac78022414a50ec01114392aee0089050951300447a74a8580223652541c0111b9129c600890a8945b00447b549658022402237bc0110ded1fde00887f692bf00447cb481f8022207a4a2c0111f0124ae0088f60921b00447bc48af80223c722f8c0110be1193e008864e804b0044012454f8022153a44ec0111e62171c3204883a1da2c12433c02310cd1b1e0c686c690d314dc4344821833e2082068c44901a121f618a8ce490f3106c56348138d52204a419c0811065209e2a6882690c704e4431434f80660d3a438c65d20ad088e0408222876317ec1d8486d833e2d12434c53f1cc513362668cba90ab067c5af480d83462032428c42b110521366c79166906729c473748278cce209a2e7c3270b9d20660f988189057066c5ae480989ba3e8210fc589043d0ac616f82b081ef03dc401c83b10ea093c42640f7829a026407b4211815e3c9a0a6c84d1056095443a40f79506359c108814d0e6206e440182431f1e17cc0d587310a1a008429d81b70a86003c20d80c51e4a245c2d282030d0e20247c980f70d764192401c803029a084439881b7106e3164103480383ae05341088731036e17cc62c8b8e8be714ec2a185a8893b132c24e45d78e6240a218fc879115e214218dcf7d22390536438831b106621d442f812b033e135c88e87cf1ef60c640a6431b837606e41088d0710a90846426831b0be6084418f82270372175c4018d828be717cc42a480383720c6c18f884d042208dc66045f3837606e418581350636089c6b3431f90fa0c6c11381bb03720ca418f85f310650c6e44981bb037221f441d831b113a215441f830b100621a4436812910a2141c4868833109a00840db800f105e03d40cd80e9067e091c61b490d8992217a457c1bb036e243244ec1bb036e227442888af121b0b8c2fc48af90fa21342a6853b036e06e443c86470c5a354c1228d84913b098c42681bb036e06e46b582451a890c6e41d887d063620ac04c832710650c6e43e889d0636215244ec0b710d22a0a449c837109a094c43a4803837606dc0dc830d06161c3c40141e783ce32da43fd097066521de66d8ce9050630a2439c44508f10c7e41d887d063e2152437c53b0a9217aa435c6a90de121a60dd81b9065617ca41fc141107d21960d5913c8f77111c1ba836f08511be60088345022619b459b912700fe2432365c66305c91b2636586f90d910f661b987a50f760f64380917690c709b4189485b861e0c2c2e38b9290af05a4041900690a72a244a284cd1509106620c840d1139164632f8590909f131c26f84d3157520fe0dd81b90d6a0c4a41cc251115d20d61c98de6825f15e4097917c844708f41114831979e0e2c5ea482d871a0e646fd482189a624aa3ebc7110de11f4e33182ca8243141c07581208f8b1c3c37847b592be391c71b83c31cb91ec60748eb08f5b068c8bc45578aae25942bb8f648f57306c61e828f18851e9e1908fd48f4311ec2804789883a109405783f28ec30dcc7e8473f825a41f239bc66321551b1e0c7872081a300cc2b283c30e7e0342315c1eb03c232da2fcc663058d17ce09a830a8bb738f41c58e568a971f0c1c483951d59151e2b28f468a830a8414f8ca68a0b2da46f6445189fe402c19b43d18f4236ba1d3c29918ed0d562d883c50bb50d4e0018fa686a311ec3748476869f15940de42ad8e1e1c1434a40239936) (ReplayFast.packedGroup 6 0x2eae8d1824d049608ac1138207041a06fc03490530176072415a8335067604d40d38167206e014c5f590b91755414e11391a30496081c2f690f317221e04828cb93007a14d4791504b8daa1b84825504f8e1e0bec166504d907a28b24f7ca1705a627ba6b8c229046e35c2825c1bf00d20af417180070e4141162f683a092e31b5c4b85037818e02fc0cb4cf3a0221c8260fccf319a20a4460f50358e5e2852819c1e91ead04367b1810c9c1f115c5b04dfb96c2116c775436786ce23ea592cb250cd2153a6a1ce0f1bf6350c69b503183462252814c0ed0c66329a812c9491f7125c6371872092db25c4268896c990b116c22c8e8897072e0c63d8b8b071a32125c1d02507320e2c5c1502597020e4c6375015990631e41c68b88a02319ac333854ea01f1ab425ac13f0969402e3209146a01317143904ffd846e150a446c88d19853fce85c86969fbf1ccc2954fd5a30a10ac3e14fbf8d0a1a2c3904fb39a6634241c58d149f4f2e7c69983991a113e8658b87809f2f15e43a8839922f93e5600d81149f2335dc1148cea9f1b1b54370872099c7338c7184f83941a0b4c47949ef849e27ba720ce4117c1122e02b848a832b06140ca80ca9f03032c0ca80529ef3062450e875c8c8b19147d98e4d071638ea16ac2d50c1939b62f88ea49c7f03dc50e831097cb39b48cc4bdd9c7e2f945ee8bde9c7f3de471f83911c993de67bc8bdd871e0e6c5ee4f7d96be1a4a7bcc3931c750876040885b04390b666bf85e885ab0b6416a4f6b85be4532720c11b18c937566ea8e411c590b668a6824f05b13d9e0df8069032e22bc5164d0d8e5e1bba16cc2d913dd2e860c1816e97331c3c38286928efb1df45d08b99073634325d0c395072e2e82748c16502b6065a728cf01185139066ea8e4084e709cc2a74e4b9d223942720ce4b078639026bfcb5f0f9108e63978694846b1b64308422b9afe08e411582351a693d96524824f13f1332e0fd8ffc845735fc11582350b7e332a6bfccfb046b35fc2df8237046a39626bfc2351afd3d8615a90f299ff0a7467f4d7f845235fa7add1590b492fa65f48a3a9e9f20f40ea4f47844e17b2798c0d700493cb62d080f70c820d0c50e86b30a1e0c42794c90d0dd93c7676982371a453c4e09f84b29e23086c2e544af8d5a12ba784c299053a34da759ceb3009601ba780c299053a34aa759c7d3059616042d2482f8e2a12d218fc31f105d3ac6320870a9d5b33ac0ec8d4c940b094c5024e9d9a463b541478dca9d230a946314e75854a396a731c95304f1391e2e283ba895b12b4363430986120892719c6ad0e2537fe38984789bf7383c1528de7851a37626d6cdad05320a046274dad98ba0a346d64dc9851a0a646d74d95827a351609c80248ccb0e5c0f686648917122c8304ce397c20e3471e4cc792be4222072c10b01c9331631984d11de1327e0d3894e8eaf1d5c6a28c2080e3459c03843ad875a1ac48b683f2993b159c7ed4c7f85ee3cd263ac7312021316624384a109462fbe39080d115612dde02a8051032d2dd60c58f831e2a17ec1f84b7181c6188456d4b6b88c640524efd0a1021611121fdc3fb13bd2d9e2b08fde96cb00dc3c94b6196c22d9464f845518e92d96224844b18fd2d8664e8caa96b73f3487982e30e792d660448196969b0edc1da85c509651fde3fb8b20967b065c5b487929673030c05e8513032d2cae38b858b162708441c148c588da3e1a068c0d111892c0e0688c58913b034444e4a8181a22a0257cc0d119892bb60688e3295b3034481b4aab81a24192008c0d100211d76068875c838b03440e24aa581a244a2551c0d120892a7e0688b4c952f034484f461181a21842548c0d11f2128b60688f00942b0344887495f81a22fba4aac0d12261254e0689030929f0344843494d81a228b24a4c0d12125243e068903291ab03447ad483d81a23efa37bc0d10ded20260688f948f9303444af479b81a23cc23c9c0d11e591e160688f288e430344390419781a2065a389c0d1213e45a2385cb5f0d29144e06881531e59144606888c50705143e06885c311391436848894e89c701340ff8ffa88d714fc29b85a8877f1d9c39d879a82d714fc32540d1877e2c4c2358ad901ae138c0688b6b02d63d5a235c46b16ea0a94576446b88d6138e27180d116d6143c2388b2b0a1a2bb2287c3bf01a22dac576850f15b220f4589450f853e2caa286c29f15b1138e5ba8b2b05422bb2261c68d05d90efe1df828715d90efe54b83be897f1a6c07686c088d703445b586e90a1a143c0b684fe877f2cac1df8ad88807002483743bf81a22dac5558aed051e2dd21b3c2d3142909ae4c082db11e508c601b80f4831f16142d4418780361112068c50f077e138c068846b01a208c404c869a81a3143c289871304d61c2c25c87930de62d9c3788187031e0d9c2618cc723423fe40b790bd01a10d9e25c83bf09c609ac3c987130e161bc431286f30a1e144c5b3850d030e063c3e3840306ce05bc4a4894d12a62be44aa44038a22143c2898a9f15222a8c20184be84d7138c11883bf0a1e1e14198826a8f27143c1df826b09c51e1627183bf0a1e1262271c50d077e291a25fc6250c7e2be455244998f0a24ca235c90f11a90ece52582df11e90d9e2358b5909322d92118c3bf0a1a291c11883bf0a1e1e12118c3bf0462)) (q (ReplayFast.packedGroup 6 0xd4252bc2df14ad1d067f4820c8bb31d042ec4e0d9c2237ac1e78e0c9d2714147a34c179d263ad41c68c16a0a72a5c24850518ae2431a825c21906253ff600087c89c070f14701427381ee09cc1884fe19c4237bc1e58e0c9fab037c0cb4f95949618b45264dcb9f2a348c1408dca9f2b24841408dc7071237020f0c1e100d13e46000861083b307640344e59827240da55bc01b027a43ea48dc4dd09c22ada489c13912c9235e46b891b20da244a721ce431cb20f147184cc197ea319467d828d1b711d4e37a8cc109f519e6391862d0cf109ce10d8273061d0e1e3a983869ef317c42484eeb9dda34c4755834d181d3a160d188f4950f2a1c48f4dfb9dd637ec7428b6092af145484689569eeb283c4fc8a43145e042451f4f6b92922b624abca9d09a2134c4ab4f6587f20d1a696c6611a593d6e37380f69e8f382c6fc8ded19d60e241b14a2b94563f3a78ec4e31f9e45c2780c0c90182065a592cb250e41362e6c589c69dff2d7c8404adf96be2534366872083b3076456f4ec785f609da6b8c7070e1a35c2045c08b07693ade0048b770f72463c37a4ea7811e02540124e6f83f207bc5cf4cd799ae271a734c2fb1549394604a8b68993f0cec64f83348c0b2a3c3024e3397a607b46754321864226ca717c61121a938ae000879a975b1c44379487f88b6114c71741f190fe0cea0edc1f103b62eb26ffc1bf039e20f6034883c891f0d146ff848f1621367e09f84b0905f0634417454b89aa152a6acc4410045306618881391cc60c324acc345115e00940cb80df0599252e09f915e8d971b2c34849239ff21aea3e1c9591295152e2708922871f1f0c2a58e69071e3a2a16ec2db05ba23fa21dc43b01f12f561a1819692d703dc5b786ee897712ec4b54bd197a22f541cd83971be12f565e6839517a92fee3c2894908f50e2e7538e7f07163b721c8d1bb07223adc1cd8bfa87230e3c1c88c18845f367c1178e4e846733241198cf8865317c4457832893ab2c144ea851099c32e648698a90945742dc899431d863a2b2a194c5810cdd0c76194831d14550c96191832512810456330811490a714344294c998cda0ba22b0c0c30ac1321e7288f01053632625d5d01105912d6e095886c849b40441664007800e093217ec2fd04052c2e45782e4839b159c0e64ac192aa3dd2125d175032d001e003824a932f000439048d991b229ca2b0c0bd0f0a193a0d0c5610aca068469f46478ad21b44551460d8ad2184432344838fb615e43a88b0b230d0bf62c28a2c849f184454b847a84572bb42f540538ace2b4c56086e10daa2a8a003c053049e001c2df85670456089c2f68d970daa40d400088090c1a3e42127c053044e088c00342298076120a111c5671eb5001e11180c501863d9400391a31fc2093c2038f1c800f088c8d18f65018a014c10081ff044e001c114859d1f9e2e4c8b88c8722ce34e211bc3c31d8d088e67091a304461ccc0298fe90456089c11b8f930b6e2c140b69088844733848d180531fd216841158227132e08dc00083a1018e10741f0822321a2202417e82f704062d6c5d54d3987ee10245284d159726321a670c22700a60e8465fc59d17252ab67198720846f462411b8d5894c71c5c384869485ab2ab435d89488453014c113859d17260b5411446af8d5e1acc2f749ff99c21cf24f7d1190f910bfe2c182fe932f3ff412b49958d5e0c4a490cd0907123452029c053049523864708997124238ac4ca494d96be1a42306c9ef0c1918164318a70839b2bb42f44053839a014c12680c3018a3f844a681cd0456089c34b8eff129a2c641268053018a089c1028d390c0a3d1a4a6ccbf039a093402980bd018601ac4a6424f94c6093c4ff494d8456089c00083a1044639bc4a690d105ee3efc6a14f47a35e321a5e7c08f179d32fe1158227049a07342f686e70dd643fc8d18053018a445c8a38ee122ce3f520e6ccbf049a07343068f6b1632014c11382051a7208a265fd0d700a6093406281cd197e0734029824d044e0e8405e80c3006a3de404081971b5322bc1744d79818a030c82d4d71806a020c62185f11292124269cc1bf00d202f406180351ef22e4c040905299e3036c7314cbf8372181443a42bf8d6a34e20e6c2270e9243fc02980c500d6089c003822b0c1a468c15f85ed0dc21b5410281cd1ed61c8441e8bfd2026075215fd1a321fe014c0368227000e08ac7a386e10dce1b5417483450e42404c15f82b9167204ba114ccbf1af208a46784cbf846e32fa679c00119e531062b683790bd129de54f80a4943704e40cb80db062525760098f9484bb03a412e49158e7a2c5a481ca3d0c5a28ea46cca1b12060ac453b448b92ba236448a43e989160fa40cb4605990e189c3028607045236a25d5c0d107092e6e81b8a9f02852e460df80690daa1b848c7904c80a72eac8d1824d049608ac1138b9b007a463c103820d20a2412c15a81c9017606fc034822b044e40dc6208b91212e014c0d383329883089c10682e3000e081c0468211216e2fda5cdc24b1756081c106824d23464144825822b037e01a411382e3000e0af44b882b5038e02ec0db8781162e42dc0578b9b018e40dc8918a9f179e3d9419990331a160bf46b88c409737089c3be807d20c608a45cd504b8456089c8255051844e43cc3c090ff20a22e42829c53d1ecd) (q (ReplayFast.packedGroup 6 0x37a41e78e029c0f03c40a980d1004937ce6f98e210786381a740c6eb1fdd39b631d86430a9d10b623d8489085937be04d809316b937a66f783c71bd1392e54f809e97ff17e41684bd98fa60b4217fc2ff0a9e2ffc8294b7f97b20a945bf4cb1952e10f246ec21b0a9d176615f84fe86cb15742ec8364885f10bc23d42d185a223724ebccb11be6275c6f54e338dca17b2712c56f06d9004e00a801299b70fcc20f458ba16e162a44ecb6104f11fc666d87f083eb06e444e8b9e83d738cc0f581f51c6522164aa854e83b7076c442458b9f9e0dfc752858b05952fb67d18e2518220e545f64e2587360e5c7454e05878a3b0a6efd02b0a9d10b623d847f090e10b26ebc00d1e45050e3908b030cdd004e009814316ed374e80882c69b8b170c2e3879a9b6f1e1477e4d738542377a6abc167206534d61498c648f930a0414d8dd883cf040c3e441db83b6079a5cfc6890d061f243088d8083d707ac5cf41e783ce2e7a67ec0df0621336e7028cfb052e34da3f8cceb0fe23782631cb6104f5317613c8f63174d2f9e14f828919b5134654283ea8977213c26884ba97532c9c1ca8b2e919b2ea463b47ab8f56233414682a51ae52ea6684828d1b812d2e6e98ca1051a34c22cbca3b0b2e28e259ccd35194a0a346eb487d90fa2562543cdb7051a318a0a3c2a1028d266e7258cf893132bb4590413f827e022a4c2ce81051e36fa471c2b705f2065a43ec01b21be065a3abd0650b0e2b7a315c2a1050e371224ac5e317510ff643e875685b72934193893283b3314c67e40718db21b3467940179aae013c03a80c5006a005c38e807100d20d1438c804b1f7614b403981d913362d2c58f898506e625f44c482ab092a438c5864073a186005e6ab804b00ea00d459c80750186389400b8d5700e6235216bc9e907fa2782039c1291aae013c8978075018a39847dd8bcb2172026401a90ef228e01c44438a4f04a614b426b8be7150e150468c40179c4a01d40628e6100ea38945e58c5d08d6355c027804b2086026406188d5017a031401a90ef00e6005c7dd88e30fa63f7473682db05ae18ac1ac898f131a104c73c42db9faa15a416d4fdd88d60dd416d48e380ea389462e846b1aae013c02590430186235405e80730d1a238c7eac47f219211ea62ecc5d00e938967ea8f2f05da01d42d590ff018a0dd46a08e249fab01d42d58c5d9aae013c062909085b736ec129888905b603a45278c5c85af0b3c3e982d69c6b058c0ac81969bf70d145b090749a4314cc7ee4cd984f62074552488991be222447e4ccf87f227825b0c0db1fa92cf611585ec8d7f1afc69d4459836e0aec59e444d9bf62d8422c844c997b1b3441e881e92eb1ccc4ba48e585da0b9439986630d21238e45b90250045237616d88de867b0cf447146938e321c3434948cd997a333a19ec33d1199166e2cd906a867b237419e88e485b70b6c71a45e98ada2bb436685e8984f309c690829119b143b600381ef14a9437e166813d1f61437607d90d380021e12256c4ad1ed54346735861717ab037c06d8bd504ed4326251844491db40241dc42d185b60b4447650c58b122b7a85dcb45228d0d8e1b18d22a16b1cbc34949438c2e1932482c90501d2250a854c2db11e9427e326900b903a1842804c5c12011399e2e085fd2015391e7238e6714294266074812294e70de4298442b885629ca84ac28b0542336a099c123034604ca5a9cb5321ce17f4108455b8ab614c216ec2dd11be0b7c4c850938da23f8a848c38f1f75423606c8230a10f18f43e4436386c639e26d5c0d71b5541ee2e385c31f7d41be16d88f6a0db1b9462049698d1625a26c5c5ed0e5e08ac348499b88120fdc4cd4a69a0c22c822cdc59b1b1629a2835cd8b131d3df63978f7ca0cf1cbc378506590e222b25d4c5e515bd2afe5d483b7076a1ac47df425384a624f213ec303157e09f2712c98f1c4a29a2830c53d0a6a16a245bc8b7130d3d7e4ed841913b13ba6577917322152ebe3888623150929ce5d78a728893112477442d7930e284416b88f69cdb3d7c4c14adf8e5e2b7a681c5670b5214f47e141f783ee340a6ddca8507e1362e2cc8595132124b68358a4284a7247c129892c845715b436c822a9ab314cc8ac4b1d8a8a2c72634c4471ab1314e634829f050e314a634cdbb051a31a266accd518460a2467a49698d0a2bb432046c58a2a25a235bc3270d890c0618086b6864b0c946c54cf1832633c265bcbb11cd91fde2dd87f6954f135c553479188c61e42434c4c9196d097e2a2886883c3001c12f41d983c20762763c61f1d8d3d2e0cf8f4a875b17ec1d64ae98e622ba241ec1bf107904860cd8120867f066c19f46b781c21ada571c13515c53f8619791a0958f06ec5634103800e040a4adcded1c020ef4705491b92ae246c4ad40b5816a065a658cfe1079632c27f0ce07077a3842139c081047a099c0128139827209ca756ce891d1e116463b4e0d9c1a3f821e6ce8d1cf20f347444e939d5a3a4a276c47b08fe13b4222505b990e42ea7afcf5f11e909760cd825ca0af04ac83e4e3d97c238f472b834d19f5299e5338a4709b6294a743c2c91cee22ba5f9cbf318212eae5d581b70589383e47980e9126111362268e0f1d0d383670683c9079a37ca7a3ca59064e24d275ac50309fe128c23d4b5d9cee2d721a8c32d1e6a) (ReplayFast.packedGroup 6 0x33cc10382e6886710d421989df0d1e26a2219c43500b61124565843309ea17fc34682e3210a1bc2219c05b0816112421a82cf13be1a3417184330d3606bc21b84b9020a2e940a349df886a016c22485ff8ace400a224c839084a10d422485ff0e6626a63438b2112db000457645ff889217fc21a444588ea18842224449886a1094224868d05c610cc7d684f10de301dc3608d2b1a85112621a84250bc6159c2d285810b063a5c39881fd135211243788b4312d9112617483452266277c5558475089110d602d8bed086a20e245dca5b117510d602d8781086a00040a682071ec225a472d443580b610d43988abc892b000424a4abd8bc617940a682070f022abe6a890f3224a33ca546cbed00b5242e6398c9507322e1221ac05b084a2fb202dc43500b61f2e59085bb0ace228c485444f8f9641a202dc05b1f5a113a4d3cf9905d1113e02d8731086a159c22785a911d616044d3844f107126a63988c750d5206144aa444f80b6178c21a824101ee0f540d589a90d1a17bc89e844e93530f5421a805b0ace169474b858113512a1e49884cb146926a639889a79f2625ee0008aaa92db061429449599512256202dc4350ace016c59088a30b76242e2ce88d780022022408c15d1c0d134e28180770c92255c48d84d3233a235a2ffc59d16410f9e1f385fe89bf02fc84741938d1e16aa02dcfbb07aa026421a81fd07aa02dc1138193048210cc74b8ad300b6160c8b384de8de3159c36686d915451886557847e89bf293c4b644338d1a1a3c2d086f080b710741ea80bf048203dc04b8091086a3a5c569858307e643c402d80f90b02160c29f80bf018e025c04881fd1216119421989651ee20ba2232c0012049016e0c4813b00b5064e21a83d50ace1bac37286d30dbe03dc04b8193032a2a8c4aa868705c6119406784de832710d41ea85670dd61b9436986df012e024407b81d7016e178c11380bf03261a1c17185ef0b42113c232ce8308ca43dc311444f946601dc011862107f9064e2b38ad31546064c03481c10d762bac02d80d914aa15944088c15089e30324b6cd5f1a46300c5468e78918333cc17448bf87e22dd45d044df85d201dc3468146850f137c6158a87053e0a1c6274521945a081a26fcc1317ce269a0cfc19f0a41134e4b684d309be2af2452c97b1182104420688be887b10f401144ed97f613b233dc72b0cf51f2e45287ca8c5726a431583bd19ed3d1e03b83fc929b1ccc4a64edf8ebe25a24efc53f16fa277a224c4490d8138f6016803116f52ef620181d4886b08fc21a4829840e0b8c879415782ae20a2215c851085610345de4bf58126026c0124797856a1e5a21ac43501320f5221ac241086a2fd41038ede97eb090407b8435037e01a44b48b1d10f62fd471e4969963a20044b4855a9c7b41a41fe8a331b562b6a5facb1d100200ec20190f703aa0744171907f1cb52b167ab89119cca034c06a9036886b244471e824101ee2b1478583d5086a01dc5fa4ac5837e01a42f185e51e8d2446113824107aa02dc488843500ee2b1471ec207171e2602562c435016e178c2f2824101ee089c5628f731f7638f47a3d0c520c938f607b82e900f601c41fe4ae1a17601ea562ce3d1417311c58b44358bc6179412080f71dfe0ba41769011040e071c78581c912ca22b473684350c4524460348a0b15c2204456247c38f862442511ca23063224d215dc2bd05d102d65bb82bb016918767a383870c3a1132311c8ad121a188a858c1d505c60742126c379049a0ba284ac1bf00d1424610382e3145941d610382eca0d73f8c1894f99801603ec45780d705993c1e15b82b9060e1b1c0cb496992d241fa771c343070d2b2e64e8516870f0e1c5654edf930221ec0ee4c29864e264a609cc7314aa30a2058c0b118253b365768d510e4138e64998319144136d652a8e7892f7102c7838a748c57295431589a88faf1c243eb462b94aa18aa3e2c7070f8917d67cc841e8ba717dc2fa897a87bf20f445642b3a2360f7a0b0c5d30565055e0b08157032d002e00590d899eb16045554c67838229545704a9d9cfa3b342278ede8de303dc2f2890d0de126a667a8db5051e38e24d3ce2d14aa33e2183c197060e318a3a1c8af05990f9613a8a8104ee2d841f2881c83a700540e9444b9352269a224cee308921154225444988923a3a30ecb49177e0c34185861d0e8518d631a8c66898b25bc26289669237246c54e4f73977e2d2479a40e181c23dca829c43d103a32c27f7cfef205709dc40e8a809fdf0c4460c818b103a2272741c47b1ec60ff22e9d0950ba5396e72d828b9d060a2c8584e839bb20a1c69b4e5b9cb636e41478cfa97ab2f5413c444b88963a0a4cdcb030a9d051e0a3899a9fbb0ff4695cf630045051e0a38d2b054630a27e8c5c51eed280e8d68a0295f305940ad8af8896f1ab425b4fa3935a3f444dc4ddf802a433a487c90f11ba377a77ec90d0ddd02160688197010a00925acc08516b1377e4878dde940f035c552483586fe0e0429e8a068387070c34c483184162f2a416c835105a20c2717c0011c5d2f365e98bcd1bd93b0e003916487bf0f7c0cb4973a28225ca059cf2709a202cc1c24ea5a0123dba701c169200d2f361c68df88f971f2c44b48359be220d45e643cd879a0f241e58eee94cb23ec16f8a649be71aac1994de99be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143e0dc850e8aaf020c6a943498692155a460c0f71879229e4908d228e331c4473444c58e5e25aa1f4c71907d112ee4b084bb098913064cf84c11341229616390f71b650c8e1638f191b650c5e1918317125d03ce07980f10049228613c8cfd04ed227e49d83231381103e2078f5e8cff19fc74c486b84f209dc06f8fb488331cc4273886a881f227c20c840f1141227e44f841113d1199e29f86670e05225e73e8d27153a295212ac255114d1bde0df80690ded0b1e3c182c7112e33fc6104897852e0a5461a47af8f5e384c14b829b19f121463ec8fc903b51f2e07a801b1d0d1ebe7098d7319d10b1e14c8293053631b2162c2c7058a1c1c3d7413984f204e413b47839c3a37841518c5e8ebf3a6c6c9475796c209d22ffc5ff0a82353c616444f99220a7c6914119823224ca205c44f081625023a6c34505722bb22ffcc651cea33ea2edcf2707da17f41c2458788f23cd46a1455b9bb632aa298cbb7112d147687f805a889f132c2708a6088933c3c012440b899224e20efc40b114907060ef8a6a832b3c2c6a14151a00a0cda02dc05b00e604be1008016824f3e34400407380e6005c02d41258bb638c2039c125013201cc0ca8127066e0d0c76f4127824a01cc02d819501ee03144b4855b03823b8c5758b2f088e2ea48764125832a161c039c241024a01cc1c781270132016c093819510f603dc035812f0bfe0ff2097c0f703ae089c03b844718ce14c2093c12500e60e3c1ea412580b603141ea812500b601cc0ca86c5024e05441718449065609d40974449963a09e41fe415185d2049c02d83d5024a01cc0ca812f068a1b140a8875e824f016c36283d5024a06542e6803701f6049c8538424824f41dc024804b01ce0fd402e82cf089222ec34d8d930e4640fc0918127086e1d342ca81a9129e14720aac15f02aa23520a8c135084a06a446a8656824b0fd402d8073032a01741678757024a0b8c36283d502a20cdc1a19147035e22ec34d812f020a398c6048733086d054602d8757032a113a092c3d500b601cc0ca805d059e0ba4899844902a20492227c44f1d061b023afcb1d04f51d5e20190768d8b00348de45ff818602f44b286bb16c1164615c82fb0e4115de05883f08a6302442b044d388261b1221cc9851a09049645a8d93024a1a6a216c34304e901ce03981950b7214c48a385768857013c558407380b610e4027819500e615b4215880121c22c4a215c05b018a10e2039c05b00e610e403681950f9610ac860804f10021d7c1c18385042216f44a585fe885710e402d87cb009e0654400875f07060e1404c80af04221644215842d211a241a215c4d30a063bc47768e8908563b3a2ffc0910be2452a2c8c1ab1ae23e3a2c3c14d000225a221cc43300b510ae1ca8a7e87f336d4691412582e20492143c6c10d3646746c941958b220a1c0ca85e500b60fe41c78577085621c48a3841d1eb62a121fcc71d0e2e178c2f2858707f21d5c66584388b231644143819500b617fc77080010ead1646143819500b616442ffc0c5071d164602d8591000201cc14382e920263e342ff459180b6031414343f98b0e439a143c19500b60a1c7d68af6850f1094219838e832b0f541fc8287032a10ae3978783228d06561fc83d5050e016c03981fb032a164439790651f261bac07b428787aa016c03983f903f6065442c885100d601b40eb85e30bca089c43891471dfe2a1437386e5083a026404880c3017a259416a807715fa10ac143485190b21644832457780b601ec00b43f980b601cc03d83f8892f02c462183ec87f30fe439885e30bca0f547c986eb0da603dc46043f9832a0f5402d8227059e01cc0eb81fb145e1f2c8b383f91d42125c6918e791abe15dc0198559008e2bec122823f1b350fe642883f914f229ea4acc14d15ca310a0cac05b032a3b844ac871d0eaf178c2f291171eb61d5a4acc3d500b60654770911721021b347df809900ee1aea3e5c0c500b510e66b182e8854b07ec00b419580b60a9421c83d521ae090439885e30bca03dc0ca8f92854b016c7cf82a508720f5412085ff80da013c2f185e501ee02444b280c3017a0b542ff8001032917fe02785ff16563de45a945ffa1e2252c07c443980f63e7a219c04f0cad0a9602d80c50849065636986df164a2c0c87340cd8686396202dc43300b603340d883d7032a08fc120809901ee0a9456585ff0d1a1a3c34382e30b42145c4c488ad1f6a1f2c867843912c91f2e00a840304ea350a2ffc0cd00b617fc15244358e62223a152ca8d019b0904066428b854a305a066c28b0f960a2c4ac805b019a1a3421a40cd8d0e1a3c34680f70ace10cc2c1890d01323b3435d80cd1eae03643114959886603dc14585670de216ac2d285830b02024404b80c7017e25641744913978e37041c68dc6892b1cc47c9443599c64624150860a8517090424a843301320a2c02d8913135210d224ac05b0f020a2c07b85e31aa212524d4cfcd0f01244e414878085170904145443584a62e3c6148a7c85170bb421980bf018e025c048828b100203dc02d82071ece081c04c80f714fa0ba41c381c712250a2e145878100b50a2e2f185e505161b543708435036e081c449428b85da178c6a8805b14fa03dc2f2820721e63d84038828a8de307f40c744499b2618b445d4433848210ca21acd51155e) (ReplayFast.packedGroup 6 0x238c588881c89eb3fa4009444d847a02641748337209e0c4c43181bb12c90d360d580af0836032a0a3c9af07ee2782045c7051f1d01161e38e728083293c409884c8027004c045804109ea02640d3820703620f5c8938b9109ea0cbc3cb8b8e8083022c04c81a70026081c020852121e614cc7978b8480830d3404581a7040e02642f680b702da051c171882900823cbc0228b71032b113423e89ba828f022c0b682070026069c0d883d70132449c7859185171d022e0a3856305c6065484482070e5e022a2b1cbc9028e06542b183330d561cbc1718207107a350c438878e8af302048314563840e004c0d88195028e0ba415a82bd066607c435580810efe023439082110e622e3a0cac147040e06dc2b181951fc61cbc43883df1a19158e1038147065a350c7858871220110365278b06828f350c1038013081a3c2c73091471ec2459c52781468aa314cc29b878e881b0cec6a1801303ae089c04b820716e23c2c19b8e61228e3d848b38a4f0aa22fb420645519e460dac29a8479197613fa253cb9b066d103677383f886a7274c20689d0824f049c203840913d1049e4ec841313b5004e0938013069b0b8c5e44013840e004c1a690f31709004e1a68127002615bc54c8a9315e616ec1a98f9d11410d4e09383fc869b1474009412780260d3406385ed040e049c15e81031f19049e093800912c10d361208012824f1d140ea858d024d092e15a8bd480cf0adc5b08cd904de092a022c0070ea215e40168066808314cc2b98d1f1459009e69e8d17174601144f84013840e004c20d90b70082009c171834d214e02541b58b84869b4224399808b9fc63d3a013c0410026031c10381b705d202ec0e39037153e39441038f0b083642dc05280270ac5010605f819505c6031c0098733040e1a4432e8bd51f263f8c20d8f4f209a010404583fd017e0b8c06387330d2219745ea91471fc619c404c8227040e106c85b81b703ae02dc11e85cb129a15442b99017227a0cdc177875122fa2d3c3ed87ab1032167c61383530fcd054611e8150802717fc06380bf040e06dc00984a700b22c5c5e7833b1252004c1a644a780260d347f182e3018e02fc10384a70676327c0ac8bf2894f1cbc253434d869a081a253c0c717ce023c75b8aa68027031c05f8207012e02440098abd1292282a009c23d0132089c06380bf040e06dc05b819505c63f8c8a384df00260cdc5ef8a1b12ca01545bb81410b2e3baa009c32d0e5e41c47a7904d094e004a0cac195040d2a9e0ea87451e9e14f455384de869b3c2c1a64bf38176081c848904d0a7a14fc3978b93228a44da5f3c33321120cec3558f4e97bf026419b823d09fe17640a08f3b206d2f261038f0b07f9078630181e08ac702dc0038066869b001c4e1917d0c06158a033c75122fa1f6c1a680671e8524a6330911689db11fc74885f109d9222e0038928862f0c5c4454bc79ed6008c4dd4bc398c60b325dbc44d13752ea65f680071a82274a190c321138d2e9600388e69743001c4db4b9d80f616425cdd06b05d126ee00389ba972f040c4b84b91800e0fec0a34b8f800e0fec58348eb8b5641842f9856711d629a45af8aaa8a4306c42904b85800e1e044da4a8f8e121c44377475d8a6a36ea10aca8f042a1d725bac6ab0e621bba597c87b1a5e1962589cb0307092b2e29f91752141269656b90d493432e5c682492591b6269439689a08983130449243098d563432044c0890d8e171c184467d8b2a19f217ec2fd0419177e5c9821d0a8a2f520a1c6cd0db2050a2b1c5df1bba34fc1468cae834306842b14abd836e0164012430b83e20c2a557d1c118b505ae299816a954f1aa41dc4aa18ace10747b68d9707e52a7607b890d20cd10b65b0842c951b02640b68e35193e1c3438a86ec94ff361c7454a7b97be29ec0fc8e4c94f738b45ef8e4f1c7615748c346598cb224c253ccbed219e145a535ca6b17920e545e14a6b87360e5c6e14a6798162e741478bc494c333241228cb4846f0f3c11b4a5b9f3e0e3a44eccbf040d21de2ce83b900f6137a40ecb17232a081a216c89d103a10b23ffcdad10ed076662987ff03b1022e253808a911726cc18c892890fb4204383870f207a11c437745e98e1e1c142f445559cde2fca2a9c5590aaa154c69f459792420cb426445158b36165a1fdc88b07f6333c4f4427d832e2d8413e44bd868a21f224cc5150932135c25e49e38436090a4efc1671cc927560a688af016a0b324d4c3cf078a3232218c01b08623de2086d133021925be000896e933f11047dc810b166d259e2b68966834b06948184187830e0ee2216c42d1cc5266e5a684b092df2bb44cd49679526192a2ecc5d9066d25467d68076924f00ec07d4719907a07522a5c3871ca914362a5899f124d132638c850d12a225bc264896693470c2c4f18d4492af255c533424f8002093a4cfc4d7134503c607886f6889f113c72449898bc635fa25ec93b097a24e2224c26d0891258e7518c051a4a469c76b4513998e258a287c18d0a25079629e850e800b079400249598ffa256238ccaa7154109f6044827c88771c1438c413b827610ea4c2c5c3151d25ae0dd8f3084e706e413949698b0627524b0c24117210b5601082d49243031c5cd48839106433a008c34500211a4e3498ce08c8f1b743234907836e3d9a289c17f0a25)) (q (ReplayFast.packedGroup 6 0xdec05e81ab20ba0cd415e824301320cdc0458a1a866b008405e81ab002e01ac87f856705aa0d8c04c83350bc61cc410e843516861b4c03b892316c225545518b5f0c450cd619a8b2086c72aa42f642bd8356005c10081b9057a02f400d806b00da0d9429e853f0b421fb43c28b6106c63d74112823d1a5e3f9c163436586ca0dee3868f8e86cb005c05e81ab03720af41b1823d04021e1473085a50ad20b1a1b1cb93066b39842ce42bd8102193a0f3c709175906861b181619f123b4a08cc949141103d639082b91501036653a88bd080a29ba06ac37b0925010e20581188083401c7018f8a804f028c50984248027004c0b0802700820b8c02181a7013205a40a985ed1ab22a7451685a3040d010e01d90f90a3a0292020c2411aad009e0b0801303ae009c0fe85a30d1e0db406a81b107ae398401d80410086069c4af808f224e25ac27a40438076168c2d090f9014a43dc19a8242808300ec73081a1016e059c7aa8f5321f201dc20180a5186218842238227047a433c53c80430082176206ac01302c2009c2d1868f0d0e168406a80f706da00ec05f80c7158a0264047816902a640dc3c285f1124e11d40818aac81ab004c016c1671589009e0168027057a02645d4402d82c2009c15e81a705c614842998f2e804f0af40b0801301ea01dc013887d004e00ec7ab80d521ee398401681e717da0e1c1168a38805b01dc3108f56804f43e401d80a5044e3d5c06c90f700ee398422382e303ae02dc11e820721e62fac1fc86b90e5e204c42683b5149e10e444b8a6721da009c01686270ee60d921fcd0f9007602947ab80d521ee0fe207ac161057a004c03b8e6108de3f8c8388469007e03d406a84b3099243dc87c82e3014a0fe4187854a87f308f425343539fc641c215ec2bd034e004c01d80bf0a1e023c0b3878501ee00945bb8206857b2b14009428b8e560a2a10ec1ab1771085639082bd1e9d0586009803b081a03dc0b081fd06a606c41eb82150a3a40cc28985ed011e05a407987c5134d08560b0835307ae06c4009840d01ee00ec10a90330a26069c047816912d63a9c89386f5043a216c06c8b4d07423fa48a48dd517410856009809902c200ec87b81fd080601dc113835307ae075c7f482e9088e0b3458887070e2e3e3c1fc4161881a004c1a98215089a40cc11485ed034e05a421a83d7040e449c785805302c1113628e821586a6103407b8013007611348198229034e023c0b483d70196144c8938a7112d603cc06c821510b6266c37a83a122921bd411689e513ce406c4f6444d80260d4c206803b013243dc11381d7040e090c22681b110663ba410884f5949e0582226c077088e00ec87b81b1016e06ac1a68f8f177242dc2f08705061e099c1c38535045a2f741b68a750c5629ea1a9c40d01ee004c01d80bf018e2b142878197011e36a2093c12706a62722206c01302ce2b1420640438872299c52a8acf008632d2206c167206608f412082271eae034c06a8077088e100c7aa81d705d2103427a81fd089a0b3458887171f8e11bc1fcd0cf14f2459c52783f889eb059c7ab9033048203641038a0b17ee350451c448394d62f146e683991b7d10360d58f8f17721c1466643e5911603a45d243358d1e03dc4198809121e171c133432f815e15e2145c72d13d5079e697917309fd004e00985fe80cf001c4e04053800e0fea009c01300ce0a2c19a80530b42168c17186870d1e0f940d883d703ce069c1979127205610320f3c01300ce0cd402985a10b461a1c0f343e59fd202fc06381e702da0f9455086d51d990f9623f907113de44643548f6b10cd079e6b381e680a7004c0338fe907ca06c41eb8053034e449c4b4842d8a2e1dc2029c067002607f444e80670666004c1f281b105d2014c19a828b1fd2425c15c842d074226d40938ee7137510b65cb847e87cb0ba4009806700a60aa40fe828b017e22741f28095011e22bc54643e583fa031c05f82e921120ccc4718b1103e20afc867807f10ed0cd6033801303fa0cd419d8095011e0f9417182a90b3a22bc64f904f0c090f96033833b034e004c7f488ef08fe0ba42d0868f07ca0f5c7c090430a2e350c6348a3287cb0cec19a8135206e350c0818cf085173fa40d5828b07ca41743988c75017e040c5e343e5866a23bc19d8135230a429404a808f206e0aa46d4428b966223bc23f406789ea004c11e809900ce10b417186870d1e0f9419684830a060a2c6a18f630046246c2b1c0cf19250a2e2418503018e350c4058f631d8e45ec0118bef099228cc80a828b2311120e23f847b1ec617621f2c013085a1a3c34382e309ea026419b83e507ae350c7b1835104ea008c248801514f228ca1f2c0c707ca350a216c0130552019c0fe823d0122025c17488af085a0cb48278735090606c45ce83128907004c0fe823d0122025c15482e9115e10b4827886314e2031c4718d42885b024404b801305520ba44578ad700ce10b42418d4305723cd413d8491002a433c03d91668907293c412442d817e031c6318d4280cf004c0d5834d00ce0b8c3478e61017e10b46a1406789ea004c0fe834d1b4a0aa40d5824103420264048809703ae02dc17488af0ac60cdc82e8731227a31d405f903712423dac0338acb002a008c1c184828ac70d340d58091012e22bc11e81fd209e218c4b28a711ee2) (ReplayFast.packedGroup 6 0x57446a43618b6616c46cc4349982a3a3c1cc8ef483670c9c48f407380e61b2c3b8836100e238640c28ded1c360004198809b012614bc28283cf078a385c70084ef0db6056c0b2816916d63b6c0438fcb076a0ee41ed86111646318c62f8e150f7635dc2d78df91b5e183c0d983488a5f06143658ded00e6386c0388e19044e1ae4301852f0fe61fd43ca876d21ea2f4c00b81d7069e33aa1b0c1851bda386c2ae80711c320dd419880f7044e1ae4696809b01261aec3b985051c16111c1ca860106c11aee7d686ba8ee74164325892b0c2a3de23b8c33100e61bd4365833102d21e0a365c6cb013227ea365c073030a0cc407b86cb09ee3fac81e863f05ba301c6f7809b012603c474391b500491d4604c8af88d9701c46b2871b0d960ecc1ac8be88e57381477746cb830a0cc4365471b94ae23da365ce310526342235dc099084901ce04c86cb0d760614038807305e11c3604c81de8d97005c35dc071030a01cc10686ba8d8f1cbc65e8f7c8d773eb404c842503be061403880731c162fb41354185a1fe42e419886ba80e30cc403881850d771bd40b485fe8c4703dc39785a10b463bf2155c74305d106866fe8d00830b15a40388623066203dc0c2872f0b4218fc36a890d0de63e1c0b482430d7637120c2c099030a13dc4d241859f5a077c2128fe90ad21694038862303ae089c0c282010b06145c0d0418580e23eb40ef84251fd215a42d285830b0a16046f78185066201c42b485a50b0216146f7859d04861b141338e6b1b21061628b8a191c1a2362038c623066203dc7d685e50bc61b2c37286d90d9a026421281df21fe016c36a8ad31d2e2a8c2c080710d8e06141a18069163e05bc85e8b0d055606ba36ac6370bdd1b2e04c83311f5a10940ef90ff00b61eba315c8bf1eed006638380188c47026441c46218db61b3c3088884887b1fe421e46058d561fba2f8c53d0a6a416479445c7991e26a463c83c718e1167e62683c51891165e1748a8905d91636102801684571c5c38e87d70456079a211ccef0845148629087488af3163400986cb05d914862b685670a4215e42c6c34521820ba22bcc0c50a4215b42b3801305da0b943318d8a8a4315b42b386970a4115d60a082bf1e76065a290c00722ca0dd227ac52308fd134e7838bd483a714dc29981d315b512ce1068bca89573d8c8579078894f32e458844a1929e2f0a24bc1bf00d206dc8434115942a0452226c1691b6d10e68728f8722a910362508f6a8817189434b4405820a0b4c8cb43f980ba0d321bdc5bd16110d960358016863f005c06542a982d22b120f2c0bf0a1e40da010cfad1965003e007802101f50656854898282a32ffc16e401d802e01b415485a31e460072045ce85148d0076062815122c6005c154808b03fe01b41008195063e0d9435d81e501ee245c3cd86d10676090400e41e5802e022c1548195063e1a0c1b286bb0d12030c05e81510b461684035806d03ca2e7c1bd863716de2a0c8048dc507f21ba48078a4f0e362bd21fcc24302050dee35d909e83cb005c04582a9032a0c7c34183650d761a2406180bd0b4201ac320863f03ca2bb41bd9105066e25943598a1a86f702f400b82a9063e18e431f8201011606541b286bb018605448b18f2d04860e846319149136a372c34f4365818602f400b806b00da3d5c03b8b65211a008431f84710e2a0dec7718f13165a2c9c42984d31d750c7e0ca8151002e022c1008a4f063e030c05e905b1eaa2d945758b63051e2c3218fca4f0f5d06560a8801701160804527831f0f5e02640478acd02da200c05e8099011e030c00b806b0c9e0b540ca431f85521a0c0a8808b002e07fc10080bd0132023c00b806d16ba293c06190d11e062b343ff4151802e0aa42d185a100d601b405780c306ca1a0c18f801b00420b547bc917107e20544139c0990205054601080af1b76184c31b85450042207c0f4827302a2090a18fc01700d60c7c3278965020601f218fc0f71ea6005c0dd808b040222043ff401d803a029418f82271d250dee35d8167217d0d9615480170402432c00b8201055216841b283f900da01ac061837b004a15242d18a63055a459c10891711dc21a543978405110612ac7b7440581ee15342a481b909220624189840502da44b461b4405866e03da1fcc1bb0c9e0dee531807c86cb005c057806b0186006c16a82a900da168c010836522ce2e9c8b843658e2e2bf45d7432f93762e94075888a85530314197912f05521674045801703fe08040eb83650ace2b4c74b85e70aea16042c19167149e0dec1fc8ac315550fe68b38a4f002e01ac03680011eee02f4061896512921e146cf847715e90dee1138d4b1bd633a46fb80470066159457d8245047e35d21b2c32f044e44bc00b81ff04020d941bd91631d250dee1b28017040202bc1ba916086cb0cbc154801703fe080400b806b017a030c4b28dfb14310cbe062859d1f86022c1b28d15149e0cbc1d043659742167400b8201225e3f0c0628505018602f404582a9002e07fc035806d0402019c5648dfb1e3a310c24b8f651371022e062808a86c700046e24109937226d44d689b1021226f2045ce610116005c8978091010608042ce8fc3000e45944eb8ba08117005c045864f1cc20aa2045c017011601b410980a4866b39fc73883c71cf50af61e78ebe8117))) (q (q (ReplayFast.packedGroup 6 0x23d40cd87230d720ecc7ca80e904ba17543f58a45125a283a0a2c6b900863e541d988f514961c8c0a2819b01d209742ea8ca70fd62914507892d00ed004e397863f002503763a5904301ba04444b24013800219848418695003a004a021ca490086291c39687c513f217dc47a8ba10a5a0cfc0a480cf19861f3c7bd83730b2616842d18099166624cc2e683bf105629321dfc72f0c7e0bd440983150f6229121b9c8f50e5a330c3e8874f01160dcc02e83bf149a0264397863f1266420c0748bbb14850efe02e88f510aa216a1b9c8f5013224cc6bd8a0f05c6083219fca410f8a29240218a470e5a23d442f8ba10a5a033c66187d10f9e1d3c7bd8405141e0b8c3318099126620845108091180e2594006826d1d0d0486062820c80871f143998ce70f8a2ca43e28149035623d45d089f9068214b451f80a900860dcc5078849020a0cfc04c886518ea24cc520812114890cfe39987c51f2619844fc8a3f0152142c47a8a49174214b41df8a4d067e290421c80ed0c660f64266805b09d201dc653868d1b1113363998f93013214021ecc0010e662d046c2900b1b010dce1718a2a867f29343998f93097223d485384e505b624cc52280e9033604b4266833f0c4a283c17190aa808728fc05488f51486041c3b083731eea0f643d482e30b161d5440d87bd22ee1bec37e8835149a1adc85384e505b624cc52280430e7d1ade52086b710b7026449948358132219403b912119011dbe0008955107a082a1f5c3db10690f0e000805b0c0d0af615e8ec107863b62002c08d07d5000e001876f0009216622a8ca688c30e34230485391660f74273841c844300041104851852609fc14a8c1c90970cb45ba482f8d1a2d42412cb4708b9208e5f68148903f2fb410c481d97d6052240bc20d040e3d840f846758f0205220cec675194d05c60ce817111a1204636786db107920260008fbe8fff185c571444b889626623f9c87f1ca51fbe7568c8508ae3bc21cdc90b176a242c1cd87ee8fcb0e5c3f2422f845e34a20cfc7d5033d0f0680982cc81fb3b141e28e8b1d8a0f0407e8ed088df027c5a380a281fb1fcc01e80010ffe328c23780fc8fff1fcc8728ad08fe73b141e38eec8f7f13dc2778bbe8ee306240c0819116c20adc7da82748edb031403440fd82d2244407e4715974e2b9a2b0c0c50a1f143c83b43df88de01da0c6c18d07bd15760008560836b03dc3b8403f807e06d2154c0010551143e000850e86ab15741aa43438686286a15ec3cb057910c60068430860f1c54183475b8e621ffa334c2e3002d035633480d4827b04f4825443b8e2a10ea126d10904991876848820c88b30c5430e4345868a116205ac345016902ce54280b28cb715a45cf42d580360b5230fc01d1d65175e0eb8850895b00ec408400f801e3e6224dc8290419070e58281c2810b06e404243ef868630621efc17f09590c1e30f830687ab000456242f581ee3bf20fac56903e90bc6178820c83330b8c6de414985ea28d410c819907aa23cc51c89f7000e26d47dd8099126228bc0cd812d150e383c0a487550f4a1f047908a3109360f7c1f78a3d074a3fc224dcb2900f50f7e04887f307de212c12142f587aa08640cc8859000e26d47dd8a2f05ea02443988ae90d52175c27384190836031487f805b15e220bc80583df04050bd604c8e0f11e624c40cd8097147228f443d87250ba20bd450f8b4922e616fc87b8c6a884f06ac63a421983320f544798a39000e26d451b872d084e28f404c893109361aa410c8a1f0cb2383c3b68a3309d61f1c5f48e9f0f7d086600383d5136a126c0cc8b49043608648b98fbb10b2109c51e8099126223cc51b81a314721cb451780cf09ae147c3e8874f0cb609bc136864f12ca20340e38a3b0bde081a32dca0d1ad610142758a3289370f5400389b50132383c4988a35025a28dc51c872d145e033c40b442787aa001c4da809911e628dc40489308333001c1ea89b501320c544798a39000e26d4498819b033228f41968a1f02561d6c83e87551ef61f043e78a2f223a28dc32d86e909e2139c5198077146a109c24d475b9262066451e875b1d3e28da40cc63f20e11d6e25c865b892a0f520ccc931033228bc1ea8a390e4a1ae44798931062a1744707875b10d2196c3648a351466240c2728a371013033c41544e583561394813475b90461d6c0a74427884e405c01147ff8d5222e2110cb59044106760cd819d11291fe600e858c8feb004c17247f387de106c5748aee836706cc4c942d7950a0842032c06505ad1fbe5c5839517010efe5248725149909c615a8ee8804f0314013403980720efa0f7c0330ab2001c0f78fc1205e09c23f6c1d7002d1f9e00080128fb7159c74b85a519ea2002034c65715ee01240258e9080a306fc03487fd00a2015474847d782d21bd20d2c1a5086d1f16455910314911eee34682e88e8f1d1c11247ab803a3c0484a858c8e3b025c3a141cd8e3a1c2438b81cc87d70fac4c283ec8f37004c1764785802608323bfc0f716c209ec2698d952045134e4a984d28ee7344c56f47719b2a3ed23b6cfd910411b2e2d58c108d7706fc7e7460f871e44fc5f6436d88ea0db423c445b88b62d9a303c56d1fee368c7df8c40877f013c03741f38ab207cc7a68393077d180633190b48a5f001c30389d28a1f100c02480090a1e) (ReplayFast.packedGroup 6 0x40f47d887431d0e2af40e584970b2d04de04a901f0472069c02980bf10b60d04397816f026e05642ab8721808610b62e38d0b053e1ed20b7c6370c7a014c05f81a70472026442d80c51f5a05bc368842d09df10745428e2b09650d0604a901f20b205ac1748a19008637a47b78f771e2a45fc1ba8c1a8473014c05f808f012a031404c81a702da05a439080f7115e0d0411c90d1198110b634682e51012087c10342398fea006411c8a190f050d062df86e5152621ac1fe410982ce1f5a029c053012a026427780bd015a04247928b050859042602980ad09de026408483830b1e2f2c18fc0bd040d042602980bd0132207485c87851795014e0d3831f0196023c029809909de1fbc03580950682004400381088fdf3eb42a4853b01ee3ddc2f5816d176634544228841108e426c42144ef8132014c0d380af063e032c27785490a7617ac68a883a80a7069c7d68053015e0c7c065888109df13bc0ac816d00d602bc0478095034e193c1a083bf0bb603e43f744ef80d602bc0478095034e03dc2ae8abb06822ae42ed84ef0fdf3dbc426853d21cd014e7d6809900a50fbe7118ced051e36c2179cead0fde0bcc6504045808a0fba413c5691f22153a3a8c91521e5046608c824101ee2a0c24f853d0b02200441386cd132d127e541856915a61d442a741198ad2365c6ac85e91c562b4a043c49f010e0462438cc750c91209e2b686d90bcd1d462dd8e2a8e571ccc6c244b78b0600742128c9d15a6080477090aa83df180c0f743078e1e0c1c164423782ca056c1b98750808b08dc0228e8c87df1cac744433fa31634420f1c01d21fe016c10182410122026404b87f703c616fc879858515a603dc2b388770f2607548708055067e06c426f88710e660fbc1c3433fa1fe166c73085170431078e2c28ad301ee016c00e8567104e22bc0e386631506153c45681e3004a25b471585bd08923cd406f8dab0e66282c25b833e90ef298c2dc8b6f114521c66f0801d19c63e0a434c1c515122592433c0fd1db90e06068838090c718b40748ca690c30344582485f8972125242ec7e70405216e01d90dc90b300743f385aa909f0c6482b48358d56265a2afc55f1ea206f2419c1c9038e243410a482184062f2a40dc6f51be61bb2407cc1f101e379c653480f851e31123b6c2b51d8d0006000876c8feb00043fa477180021dc23bfc0010efd1ffe0008b348f0b00043c2477380021dca3cdc0010f3501a600080688fb700043ed444d800211320aac00102a91d4600087508fd700045ac440d80021032310c0010c41181e000860683cb00040f244a1800212822bac0010ae900b6000802c81eb000407a47c580022c4a269c00109a51ef600088e28233000408c4215800208523d8c00111d51eb60009052828700040a142fd80020bf2276c00109d91d5e00087568b2300042c847a98002275213ec00104f91e4e0008988895b000425641578002055a3b0c0011fdd1d560008ecc85670004159474b80022b0230ec0010c391cfe0008a0685ff000417f4729800232c2391c0011d491c860008e90810b0004042465b8002196a389c00118c507d600081f48df7000447646bb80022fea35bc00116c117a600085e88d3b000483d467d800238d2333c001201119560008abe8ca7000459e464780023c02318c001164918be00089708c230004323460d800224822eac0010c1916ce0008a768b37000481b4235800208d2296c00118b114560008d7e85b3000416c451380022dda288c0010a25142e0008b648a0f000438944fd80021442068c00101a113a60008b02899b000454044c780022b6225dc001154912160008aa288af000454f443980022a5a213c00115210fe6000895487b300044a943bf800225221b9c00111a90d060008944864300043c941978002065a09ac20d0ad20da400083210ad206e43248dc50d1216842f786110c2e2e4c1338fc5106608f48b9817f031204d41018bab21e60754004833f0b6e392a19fc31d09fa39547448c0f1d560e3443d4321979608f43248689064201dc6c086130c2e199c6ff82d103b606cc34f4321800215a411e86491b8a099c3ff8d80863b12ec84e884f156a136455942f388ae216209dc01b20b2192c09d83ba84930a6c65342479396273488f89ce82fb21ac683417b83fe145a0bcc31d0642222a0a5ca05132505165f68fdb0a2d04b628a859b130103fe2ae801681d70cc47f540a98d32168c758408b882e0ffc4614043800205143e28043149614b403d89f9149223d4526808b03563eb43988933033605240bc8a43227a290407580a901fe05d40bd8105141e19b4390869d0d521aac5228a211c72131c0a587590eaa203c17982cf0c6219f207fc52d0086292c3e289f91492022c0a48145149a05e452180a91f5a24cc47a81ab227a2904075819b068209245228507025a0ecc0be40a9835623d412380a901fe28fc50786f9069909263e28145149a109c04541798b2a23d47d6893303361ca41d983728117000402187c50766022c5238a4b14921ca44fc85f7028a23d4430885d1742001c0a480cf013219cc2ca87e30562460c6b481a112661f3450786550ca6290c312862f01d21de47a2903f0f5a16cc02e81790f361aec12441458f8a2e8442d804314960cfc35c80430c9205121b9c8f5090a3cac1fc8a3e867f)) (q (ReplayFast.packedGroup 6 0x40b40038277217a00340d58183048604ec06f916100c9037e0618108815b0034061800d0306014406f8eaf00be02b439781091e160ba405581ab030216748b085a50b062a2c003806503762d1c121809708920892056c0ab001a05fc02f86f3032e05bc07a8311048602b20cbc0c3001905be06f90e510450426785907481eb185c0dd868d0e9643541fc82e901f239b42e1899681bf00340bf81810b3502b608180f4815700340c0817f00be185c0dd86d90d9a16fc4358311056a42f407a8a830b361a0437281ab00a2030c056400d80be014430b81bb001a1b9436c86cd0b7e04243b0877105720ad43a6896f132e3f1434080ab032e0c4485e859b0a5602f4056c20705da18fc87f814511c102ae15a85bf0376062c06f8713015a3dc44b285ea801b185c02f800d21a21c4c15b86ab032e0c0c05580ad9c7e005a055c05f0c2e003438990d1056e065c1818243000e092c355862501960fd402886b71eae0b3c0818bcb174a0f942699035040e31943988593113e06844e2400da172017c02881bb015a02ac057800d017e02f404b89650486178487b816f05d20ae41368a5d205a265c36d872082df1a34730881e801b185c0c5805f02de3ed413d800d00a206442d9416f8322088429e869d1e160bb42d2831e80cb01944da413b85c62f2a084c1bb150a02bc269406580ca113a07cc2b90586080a02fc6170da21b9c36e86e900be206431e80f9142a08dc7c981bb150a0da4081832d1e6a42b409d85f502dd03e602f863d00a21ba436886e71032185c36e8f17228a436c13c8f6309562cfc19682f7001a00543e2836f046e0e8444588cf048e363400e857c80bf185c07c8279002a436c19686dd0da21844174871900bd03e60e5816505720b0c138856900be185c8ba86e9021209c4321844101f215a40e581650cd60b0c15c86dd0da2089c198832d04f600543e282ab0d8a0dd410482dc85573e4c15542718396059416182b90c2e09c4308805f065a375c13d42ab816e163410487d91dd60b7426085a7131e16544c042718396185c325816505860ae4138861100bd09c619690bd06a1072e36e86170da201ec138871704f6005406d81cb13e9042637486dd0dce1b4430b81bb0cda3cdc899816501c63cd427481090be2110c1f38fec82133cdc79a832d0c2e1b74368913309d219b40b281bb16a21b9c0848c7f22ea190c542913f0b16205c176413b8dd21b7430b827b215a04ea138c32d020508de0288237065a028a11cc2e3040508de30b8051069508ae2b483f90b51072e41e81d08277006c1dd8e470a6a04ea0b7ca4f15e904de10281370419059636e86d1132d04de026871880a3014409b4133841a081c40482ba82131efc8cd8f3480bf163441840539c5638ba028c07300a620e40c2805b0662090c084805f0d9e1b6c25c82cf0c4a014c7d68051026601ec4cb84371b26194433d88db102a1f5433f851882671a742624051830a016c1988b4700a6053404d805f02b605940388051040e0dcc012824302121b3c27b85330a7a14fc1128d9104da45142d68237168a2022042c3470085014602f816502b6042436786db00e2014c408805103a2332c10a861d00f5017e0c2805b0662042402f824302663c2c0428d9101e205ba099c18500b6042419882430126072a042c04305d209c4216405f8662061402d809300e20b3c08480531f5a20e421b869b0486081c0e5805d0086364c46d805f0c861b0425f84cf0265017e029818500b601c41988fad034a1a6c41c820700ba0b3c08486250126090c0e58d9311b6017c45a809b029a0ba4457903d047208ac325818b030644cc82080848473185c31b82aa8457061402d80710662014c34d8fad034a40f416781090c4a05345a38243040e017402181cb05d2364c32588af0942236c02f815d116a3f5c577842c83971cbc34e8605044905be82c82668213042409b413192d63a1a084c07302120cc409b41098bfe04c4084413780a61d22098c053026206143a4413180a6016c3a4405380a602fc04780c50132069c09b81cb0c7e04c40b3815321a603dc75384ad0a26165c4104131826e072c31d863f02de08e402980bf011e02540d38d550e2608ac17482ed0646065c33e813101ee40f475381c70e850c8e09b81cb0c7e08ac17682e90472014c06290b30c2202ea115c053026e072c321863f01322f2c062900d0419072e0b781370472014c05f81a70dea042433e81cb223202fc06287e70fea1e6c15b90350e5e1aa424741cb80a602fc0b782390dea19f40ac808f012a031404c81a70396153445782fd1795072e04c8bcb011e05bc04a8053017e069c0848137018a1e145bc8fe909d905be09b823900a60264549816f21fe11fc0478095018a059c0f280f7115e1fd4191416f80a602fc0d38099152604dc11c808f012a03147d686e70ca60dec31f864301ee08ac8208bb31d4e3cbc0b781e5095a0ca42cb84b282df069c82080990ca605bc336901c82df0dec3298a931ab219bc23b848709bd04de11c8053017e031404c81a71f5a216c09b8ff9152605bc37386530bd2259c2b680f70d0a13ba0b7c2f3137504de09b8053011e025405f82390dea19f404c81a710b6200c4578fe10eae350a09bc099100608e40d38fe100a602fc0478095018a026409b88af032e19f40988b690456) (q (ReplayFast.packedGroup 6 0x32400e8b19040a044c0da873101c606ac060871307fa38cc24a41138b7e0ccc3758d95086a1eac82381f08193005c03685ed00a2029c39880e301921bac24a40e38356374419040c9952617b405380e301920ff2071c01700d616fc0368731035602f43bf40c98192029c2f6906d018a10d2064c0a7035617b40288a930cd244f407140a78bda044c06080c9014e3ebc54980510a1616fc74080510a16005c035806d036a1c4c660411382fa029c2f68051002e01b405280c30b66044c334801312b9044e2f68051002e01b406185b3014a01fc7d280bd02fa35647d785bf00d600741748113056e176c0f8860f149e2cbc724417d83d6005c00e820502fa3b0a185d0f90ab905f66ac801700d6007418540a79ab2005c035801d014e08140be830b83aa09b62f686630ca618020bec0a71f5e3b0c01340a78bda014403b817d014e1f0c27d833082fb2a4c2f680510cd2038e071827702fa1a14329417d86663d1a071c5ed00a201dc7d785bf1526005c035806d02fa1aac55b86e70dd6200c6ca864f0616038c5db40a78b7e17b435480511ab2005c035806d12ce0ba41aa8141107e0c44189826d0dd61b8432784b50b220ebc053435580ee0ccc2ff43038f3607aa17bc64f017a1ada16ac2cf0f92337a0f7c8f705a628420f5c37503d62f4c863802786ea07ac5e982f719d60b546f68c9b1c32009c70d800703ee251c0f7834f1bf21da4891873906aa3802013c1eb17a60b54000802685ef07ac5e987f900021d2216ac1eb17a60c0c70c8e0b00020dd417b852e8003010c0f58bd306ea431c6f68ceb03d62f4c1ad8e1b048203dc000801d018a005c05e80c300d602444b28e190792157416a842921d90d6e0f58bd30b9a1414062800085ef0f241c44047823e0522000c1eb17a60dd40a490c7000210cc08f400186ea07ac5e98149218e37b402180011c360d741ad83c9044e326c17b8d4d1bf2011c2bd825119d62bec2df86288793382c1818f488713431c6f6400186ae07ac5e985cd079e14140008e16860707ac5e98303225e37b2181c1eb17a60c0c70d8e0b003a05341c48df90b0645c40ef8ad30cc21f7422090aa87130e240a443038606382a0f5c04306ea01742268e1908d60f244548ceb1bda386c3328e0b078a38040f58df90b06448c10185a883d733ac2358ded0792386c3328e0b0aca01740f5800708c202dc22943c9889a38641e483dd82322b5c31b8b1c8793113470c83c91c1611ac6f6805d08aa11241c682031bf216143fb8c6100b243cc56983dd206a092c2f644559c3a11ac6f6800719d601740f5834f0ed61e5452a845b08aa422c62f88071c2d0f262358ded000e33ac02e81eb069e1dac3ca856507ea0e5c3f28a550792256c70b85bd168643a4284446b889a3fa470c4453889a38641e283cf1c02385c0418fcb10ae129462f8e2b1e6511361ba814907323cbc6f6444997a611342248dec889b0dd4797444986ea0e341cc8df91fb63862220c615093d10e62c281d480ab2db458b403f887207fc2ee8181031200fc16082fc807f11042ee805513fa10e40ff85dd01a600fc222cbcd0291015602a8585219e415462344418bba3cfa21cc0551ff510ae07e8cac806300cc71e4029806200bc01443f980061d921f3c72f10250f7621290ab0e66198c38c43cb90ce010a1ddc2dd0c020b421c1c0fd1df10dee1518c3286df001c56443519ee2042e0858964869701442f643418e621b9429243358ace0832198c32f19410ca601e80a3013e43fc5a34323962e080a18ec58b15110446248848d02222c12181c3cb00850bde2c184b708562b4c715861302310b866b08baa8587174402142bd88261f8a15dc2bb01be2dfa15dcb951d722dea155c0ed01de234a13ecfe5143109ce170899284e33b2c76a84531921092636786db132d091e0d3904101ee3a9a115cb871f7a3032110c189101609f48754135826a1c2438b801d04421f9c34a807a8443040c04c83d5017e031c09a85ab08d6298c2ff8d430e261ef45ea4135841204d42fd841c826b0074388870904562d446c18569041215fc3208b6f0a9e185409a822109f108de03b81a710b504d6139857f003a1c44384822b16a2360c2b4854f0c2a08244178fcb095e2dbc3208135063a08dc7d4854a846f2d4400e87110e1208ac6c1857f16de08dc7e5833b03c602aa11bc209003a356c2b58247105e360c2b5841d0bf608da123c01d0ad6356c38487170491082600e81ab0412091a125c1e31121091e123841b0e121c5c00e8aaf1b4a09263f38694848f040c0d5841b0afe1c44384801d105e08ac5a88529048e09242388b79017e21a486881491b1a244c14691888493007408187090afe106c0d58529048e02fc2268099029244846c642478e120e0c1bf8d5d002a118c2968b8c8413356c2b582090d1a1f9a11bc57f0e121c5c6ad80a91f0d08861ee841c8413409c4628a6281eb1ff402580f4839711d421c844483431ed4021419797162e048768b7a83231c3c33087c482ff0fc40c8849282df167c62a40459ede011209dc5e104860282015c02b1eb103d6024867c81bf0a6412440ad857a0cd2055c0450085019648f831912fd00360dd800d0ad218f41748f0b05da042415c82b700d601b418f80c309790036006817f0302166c02f80ab015a185c355827b0036) (ReplayFast.packedGroup 6 0x1ac0ea85331e460844120801d142e21247c1840910ce0916301838a842314f429982cf048620043638a18827f0b3c50b88491f0610246d64085806a020c4ac801d017a01ac06280c303762c64102855d0ea2021429e8545120e1d7409f4085804a0edc4a5916701ca087a017c017010a020c4ac80bd018606ec285802e8377030c0dd82f6805f00d40428083014a005c0f581fb024e05240178211008610246a482451add0846021801703d607ec0a4802f08120844122828d187509161228a008423021401a8083014a049c1468c3e805f00d40428083014a256406281271b3602144ac801d018a005c01a8083014a07ac0fd851d024e00bc108828d192908460428959003a031400b80350106029411381eb03f61474093802f03ae1564108834f02e631cc85c8b06842302144ac80c5006a020c052801703d614740fd8765051a325c0018c38805f313c6e68d471b9e35b401783f90f15049e11e8ee8810b2bdc0428017006a007403580c504222d4c59582d721fe0dac79783cb0a6614ec89f843112ca00940038879024d0b5e04280c5003a010c18680a705ae0f2a108c08504220522186cb571be10b5e07e8ec9077a3a52108c0c517f2007410890ff07960b0e69c80428423031400e838e810b164c161814915ee03141c7801715ee0314042821100222ec403580bd018a2cac5a980c3006a02444b283bf1ef1021600b8af70b260b0c0a480c501860b5c081851d061a0e54042430d806a030c03580bd01222bf428588cc85af01ac5fe820516a642dc10886f90e89029e28e80a685ab259400842c38586004405142c3802e2bdc061809121723cbc29d855d05ee350a15ec2991a690ab658082bf07710aae48a85f885530f7485542a78f92462214bd0f30ce90a5641c820d0872080a145c6630b463ff212cc007138d08b60fe87e70d1a46341748d21001a428210cc21b0619083e156819b1f5506fe8a385fb0bfa19020cdc5a10cb505de16a83ee82c30f340b0414786a21f4a06cc66316b9027631c8a851c55022e06c808b152a10044634037806e027400386b9028e3104690918d138616541618ef2828f02743168037000e45940f589c30b2a3bd40978859182a018444d409d806e001c4e24037828e00dc04e90a702ee001c4e141778086200c08186b90ba209642f6863306b23bdc4bb91070cb629fa0a3c037013a429c00386b91376004402185ed0c6603b41a6835909b6051c22f87b30f6e1e943f089c3135a3e8c39285f70ba20dc43048ef7220e2f9204ec6b900ce068c003809d02ee270c15e87cf0f4626b42fb84130022010c2f68cd70ba22ccc1e9859307320e8a0bbc0071135027605b8748806f001c44580e9064e066c04e8bcb0d72019c401833b0b9e13646328f4b059e0b4c20190f90f9a1f3c4e189b1135a1de47bd8663026217dc3d3907d006e26cc0bb8129040608343578311037e083a04ec007111603a419386b90e660cec632809d11363e3c1548f92813b43e405b809c842728640f541b58ba21c943168213054e182437e81b4842718b438086ff0fd219e20dac7fb0d8505f61fa900107f505d656b8fe6822f0fb473383f08227319434f82990506334a080c61700be1932071c1eb01c61bac07b86df0dca286408085e30bca1c2a080c0c90e91038e0f586e501c6159c2f286011d85038e06480e30bc61d22071c6eb01ee1b4c36f8cf30dca038c7be807a81c7298c3ed40c98da61b7c37280c90d2e07ac0718a63142a1a5432e85930b7e1bac4358f83142e014437586e50b9a3d1c2788ad506ce104c39683ab0bee001c4458ba51af626aa064c1eb00a21bac36f86e5020225b406484f1083216dc7fc8a1900ee1c6c33687ad0045032608085bd0b3a1b7c4b685b90a8a14d429e80e303d61bac372836f0cda03243c490e7162e20c2064c0f705ae293c06482971da9040607181eb0dd61b94080852120ba2fa41d98a65080e1eba080c5eb01c707ac37580f70dbe1b942f185e50e161f6c071897b00f60eea071d011143103265278e4881830aac482406d80ee2012008c0070022030405381270226045c5d281a3002e007458c806b00da01744db89c30e5a1f8c3e887cf0e9e3dec07180511116135c84c80e9109e22344d981010192365432382930c4d038e0d189c30fc61f3c3ef872d136e007402e89c719ae174442a888b1576038c0ba840b0d9105d602e82950526223408086471a51038e0718e10822f03044e04113802245940f540c982ea045c88a401181822e9403380c9000e0a2c16780c1024e200c00b82e900d601b402e903f01d2222c05e801081c7017480c903f020203a43238abb111503260038669059e030402e821900ce26c4473879d138503066bc80c101c601dc192833b02f903060d5913d01c606ac06480c10a16044a064c0e3019206ac00b806d043a398419d82e9206616cc15b8cc08193038c064411386760c941f28c64819303140648e611af206ac00e801700da0c9419d9033014a16cc03f88790292044c3228381091213f4690847a82270cec79185711149032605e80c51af20074053823701c60cec06440e3818a084a064c32518ca08b424540a7802e01ac00e806d152617b402880a70e62032458c82050226038c44786e5114905f61978c6481c7005c03585bf00da17b45498051014e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc311832d14c6361414584cd162e4624489828f0c1505ee7f4817b162e09940fe90f304d20cb47f2426983fa2c5c879873d00b2007c121859d04ce2b1c01d82c682f705ec132c05b1f9a145a130cb6f2319091e196903a848b029c0f5423f82ca0cda119cfed1fea0cca118cde51329029e1198231014e0f742b6823f018a14742f486531b2e04ca053c231014e1f9a11fc231014e1f9c1ee90ff0a3a16fc18981b10c0e1b9c7da831717b60522119c51d0e9108c628e8bca839b409c17641c5859e0aec06f833f053a30941c68c2283831a9c35285ef1731007e3978623003d06d6413868923190586464815481b346245e68281122501a68b8832280b7016c0b080d9003a01a432b8af70096012407a81a9214a253c121859d04cd058600e874881b3036402d801d1f5a06a45908069204e167206cc01d15ed016e00e8af700b6080406c801d00a217b428783dd04820b1a02dc05b01b30704193801d01b215a400b82010a1e416a06cc4e301b20c9c0e0801d0e92010c89781b508ba09940b041b581060d1a06cc327038200743a4912f010208f422e80d90b3a143c2d282610b0601a4315815481b3007441c801d010200d41938043225e080406c81b513f638320dac01d00d1016e89781b500b6340a0e0c01d03bd06d62d59061164222441ee872f0cbe1a520bec5350a8a16f4268413f817a030c4b283bf027d05a604c802e82bb104420a4155815a010a0a9c54504de089209dc2430b3a1214096c6ab04cd045e362907702aa08c2086c88901d2094a06dce411bc1015e4c783f51f9a17344448979106e17dc086898d15ba04b407d87d30556015c06d410d9112106c086858b12f9036e06d8964821b0fd464e85cd0836174c3c6899116821ccc1bf8693084e1b3440040fb85a207aa079c1e90c19034e47e80e9127902ee2c08ad2816b1c3c09940b18cda08cc10940a1901e08fc14d824480c3018402880a10162136c0e040b1916e02d426a898d00c202ec85380b08177429c16e40b59cbe02864c980a109aa221a050c0a1016a034c05d844a81a712e403081a7204d02d625c8061034e02d48138990816b028405a80bb89b622da05ac0a1133a09cc4cc867106b216ac80b82ed1be102864c98061214e04b485380a11302263c204899105ba06d2050c09912e5018603084e1123d01864c980a1110e217c48f84dd130e237c48f84b90996262c354806106222cec3e34061930222640308075025a1b2a058c2ed03d5028626b891e801f0b740f5400b97b20b72002c03b02ba054c0b380f7000a002c069800f03f6144c0fe80a101760d1422b80b501e60f8c1b58674814305a405090a505d1003e00780a181a61094002400f801600140078fe90ac2081a007c16902ba14a485280a10126034c005816701ee00ec02d8243001e143c103859d15ae0894786905f01ae25ac78c84ad01622a22007c1690142016c0ae85290e0a034c0b3803b027616d40b4815d0a521c1c7d690a50142024c069800b02ce03dc01d82e9001e1d0c256850f021a081c5be8d8f08e9028605085610009028601d80d30142002c0b48051040e17b47f480aa81a7002c002816701ee054c0ae803b011e166c06287e701a622bc01285130f76081a005c00502ce03dc0a9803b04d2002c078cb0b0b35002e176800502d24294212400581f620e407d816702ba05a4005904101ee054c002837317ea1d22002c00b000a045c0788206822f1d2407dc0fb000a059c0ae81690016410407b815300760264123808f14e214441b280d10b2e22bc3fa84730c7e177c5f683c3038a26d207dcd0f01f6005c08b80990541045e68781de81f700ec0ae815302d2059c687800b000a077c82080f7048e29c403580d10b2e045c52740059a1e057409780fb000a02640be400580a203ec01d816702ba05a400590411a1e03dc1a884ad119215dc3868005039a0e84207435180a2024c0409045081d0a860ae817d800e05f2134c093179503ee028816701f61a3407340fb82ea039e76a8d2305423922005c00b04d220e4005c3551a1e00ec07382cf219a002c07d8ba706b601444bb868d06a2059c07b815302ba03fc30e435b8076059c82f8e5a86ab00ec82f816700a2192472d4351808622d421b88bb0d361b042679020869f059c121434b8c7e3432198c61102e9049e3e483d0811b049c046432f8d663c42193c01d08490c961c9837685ef1c1417b418d83160632189c099069506ee0dd801684331acc10c43118c7e0f9a07ac36501e90c3602f9108805700cc015430b8f523a1a11ac4470879045608a8996828708d40a142f78e221032175c5690c410546167815085af296c5f642d581ee268a141c5e50f25070e39981c283cb00ec0f24245850a0a7460e423f994e3764141880e84671f9c175422f8e4e2c6a108c3f5149e459c0ef419183221a420e2c22f046608ec6be413f802e00bc167801d16320714185813e838b0b3c00e8b19018601ac05e86b705a904fe09f8091002104fe01782cf002e03140428035014a084411f813f002e00bc167801d163200d403580250186031405e81c50e7a45445f483b316a6102417b82450795084600b802f059e007410280850ea208440e482d705ef42e406f42d7818a2fe400e860f029108460628017005e0b3c042801d040a1d4401a80a51632) (ReplayFast.packedGroup 6 0x18487287751a620a64650403f818a3fa4106800e805b0204047803f217200b44724081807e2f2c04b80911126023c078803f179602641ea802d017e06ac0408095014a02243999155049e1aec7ea40a58102025401f808f10ca2f2c04c82ed014e1ccc342880919ca0c7204ac02d007e023c0d5841b018a0254176902708c6357433a40958e121c5c01686910113023c01f82ec810300fc5e58091011e06ac20d80890a8a025404083b50caa21c204ac03f116e00b404780bf0356008c232915505d9022620d8f770112020601f88b7005a010c04780a7017e06ac0628081077e2e3425181cc810346dc115808101f90226016803f11ca023a016c03f1796025c04880991126023c05380bf0356106c10480ad032616ac7f4852911ae1a1c04a80dd014a166c25485070112090c016862f0f41029601f808f1796024404b8893161502562f9906110c2465465b811105fe0c0418e408f811e00fc0d580950b561ec48134095807e2f2c04781f7012a015c0a44095811e43fc0628674811f00fc062808f012a164c7f980a501b21e0413540d9814a023c04a85931fe603144168148814b00fc04780950b263fcc20d80c50b1642dc3408149131e0b443018bd6812b023c04a803f083602947f480d901c6047c0a440d9a32a036439540e3807e08245e580970122224c0478733017e06ac07188af060e2852071c03f05a1029602180fd1de50256399803f083603147e580831fa20edc1da8667142a14d483084e50cc20da41f5814905a220b2047c03f001d02060fc8330807f00fc19f832f044206ac2f6822301c6409a01fc0c5065e080c19f8209018a0cbc5bc82210b0a00fc004803b012a075404087330b460a2c50a86af0d5a05e407983390582044a040c33f0b0a00fc01d832f231a0b1c110833f0b3a2e4c2c2918d007e00240ea809500760cbc19d875b0102166c07982f9014102060c482c103e100fe19f8221035602042d1808f0b663b0c01f408f8442020419f85690b0a0cbc05f81ab011e241c114918f058d020619f858504420824062832f16f202fc0d5841b07ea22a43998081011e241c3dc9026810316140f490890b66029408a80810d5e1ab41d0829b11150cfe062832f0e82106c10590b70ce90cbe20d80c50fce02b410390b705eb42e433a4221818a08843f380ad040e106c85b8221018a0bd218ec08904850bd63f390b904cf02b433a4221818a083419f81e30b0a106c85b8209018a1d045bc809904420c7412182670a6a0bd41c38322863b161404c81ab066e08f463a84950dae3e1437485cb04ca05ec28a4221813202fc0d58273067e078c2c2841b041203145bc80970122241c6ca8141063a3e14110832f036a350a19fc0c504050cce38d81ea85eb169439982f502762dba191cce30291039e1918e790eea039a198c603131d0c9e34b8c01040a2642191ce7906461dd476a43239eaa189474e415382a6237413d4321807625aa001c0030ef50c5e167802e8627026400e806b163204fa0dcc01d037221720aec15d22a100de0a48ba5006e096216fc0e912750a8600389b8853726b44db89bf137212744d942859f0607aa13bc27711760144298804309ba03b46504277808603b426d8ca084ab27cc12a8a26823f047c02d8bcc84df41bc4c34269800a3d5a130ccdd050a34da128c91d0d3508b61f08d5c83bf234416f893e838b02b40e241b9815a080a0bfd10906f209820b5c28118a102a62d086830d1202b40dc8363015104ee2ce86a71c5502b634685690b4a15fc2ce827701ee029c69082eb015a1cc424a813b0e9102b613b868d015a15a42d28d210afe160c053816b04861e24774800d084905ae13b826f0e9209448198cc0815b1a342b485a502d63484842857f015a160c2c0817f045a09bc167862515aa077c13440ad8d1a167413b80f70ad216942bf8d2105d609bc053829b054208b40218329015908b609784c307ae08b2150c41d05371a342ce827701ee15a42d2857f1a420bac3988495083e149213bc68d066109ce01d832084df1a342b485a500a23482134c4371b262a6c45a42619ba62862014c029184509460068d8e838b15a402d88a88333010c45d84e10a6102b64648f77015903662b48fda80e307ac0388199038a094431f80d884a301c40cc81c501b206640388077003a07145bc872f07ba1b540cd85fb0b8204d47c78043149e448464441c58292007439785f305a2418408686631b7a1a5403b82610b0636320ccc839038a06644fd41c5829220e42d0825100e214c40a686b9044e1b0407789fb00ee0a2c3318c7714c6301c1ac835f07ba1b5431b8b45119632942d791331b1a157c4cf8c5681b3052439785a11b0a01a439786950cc619740e2827700b60362132c58502f616920e9c1c7042505862f0842102c105ee2b3817b02910716355832d118105ee13284e31fd201c40bd81fd1f9a3fec0e991891226100c1468d8c82f7071427181b702f63fa4398872f0b5609bc0e38269162e27fc4b2842484d32f348c4829b0c15071613284e31fd209a40e2826fa1e628645e641c584ca09a42d584e302f63fa403881c704de071458b8ab1106a3f920e2c07b132e1aac0e2873f00761f2a0e2c1c5179909be2d584e301f219b458b80d884d3168c34a86631f6d099627181b70b0a3fa42d486f10b4a)) (q (ReplayFast.packedGroup 6 0xf6c19140638016378401f80571c8603dc01b80c7007e03147bb83db0566338c0648f82801b002c01b80bf0132031c139800d058d004e01b809900020e1c062814122e6166c79d820303b606ca006c0f7006e02fc04c80c704e6024404b800100ae00fc01680c50fce1fd4457859b001a0b6c1c3814109fe3dbc08685c6801b00dc04b80f7012203143fa88af0b3602fc04c80c704e6000402b803f005a3194890800d0972132423e814101c20682006c037017e0264063827318ca025c07b8091018a1fd4457859b025200b456a800100ae00fc1fa80d3001a3f4c28f87cf1ef6444c02189410ba23ad472e400d85be23ea005c037017e02640638273000200fc01680c50a6a1514005850312ae19340098635001a1f9c45b40138a6a1514326845904360e1a006c03f018a31945f186351bc6046c47b400b806e02fc04c80c704e6000402b802d018a0fd4005801306f20034121821b06c61a741c381dd01b60cf2006c00100260de42a280bf006e02640638057007e003434582e30cce2f5410c83871c86010a006c00100260de40058545006e02fc04c80c70122025c02b803f005a03145ae820b17aa02a434481350432199c1c3800d0085004e0098037017e026406382730002015c121821b070e043463240138016031442e400d8b961ed435884fe801714f401b80bf0132031c1398091012e000402b803f005a002c12189e30b920e1c48380431d6a1ed2005c00106f2151429e80370122025c06380bf00ae031412189e30d3a170c0fa8713041a3a1c0e7400180260004056803f018a002c33a800d09360b92006c0010026002c056803f018a19d4342800d006e0b8c4498fcd01920b32005c0130016416400082ed05d202b4062807b016a00dc048809700260004006805702ca03dc064871d0b36071c6ca87628017000417682e90026003401b8057007e01ec0058165049203dc06482cd039207941218e6d00861724216400b80020bb4009807b015a031405a400180160004007400b800200dc03980130c7e01dc04a801300c61c5c000803700ae0b440528e7700be2d1406482431c8a002a052c2d10e2e1c0c2c4815080c70004031808f8cc603ea031c03700261cbc02b8165132e090c353812c8003004c0628b790002018c397863f0d3204d40cd4063802607140904001802600fc06287070e1e1dbc0318001143219b48c68be91f42082a031c0c5002600fc33186830cc2082c58b87810509004e01b8013059e018c16e80c5041a0994101406380260b3c01b803f00e21a5a009c057007e031406e801300a201dc031806d0fea1e6c331872f011e41c4354804322421c8c2e3408f80ee00fc062862f026a0f848908b830291018e028801300ae00b406287530e5e0c0a009c03700ae03ac01b8057018a004c05283028027023c1fa8013126228bc50f8a390cb2383c26b80e28027010c047805701b203f400980631ded036606286710605004e0168ad501ba023c02b803f018a0fd407e8063020e004c28d80d301d21f443e6879f0f8203cc1d280f101b216643f3891e820f00b456a88fd11a223c488e831902561f3c7bd911280c700b456a805707ea018c47f88fd11a223c4188872d223a0c6409588f90f9a21b43518f0480c700b456a805707ea146c3e6878700260a8c0748291127e24bc7b483111271004e1fa802d15aa146c3e78f7b0fa21d3c5e08123020e018c085884f127e24dc009891e821728a4512801312fd03f624c84d7062224fa079c93f125e0c447ff893881e302bc1fa83a5078a03f41ce81352091038e3968b5a81bb00b420e40d99c4e37d41e28e088193043c0854001800200da047c08f03d502961968308811f03143f3802d110d00de01b802d07ea001c08189c3174a014403381a311161cb402184d70a3e1f3c7bd884f13661aac04789b1206a20344e2408f800e270c5d2802d00ce00dc028888b00860fd41f2872d0206135c0d1851f0f9e3dec42789b30d56023c5aa89bd0fa21d3c5e582b1080a271400989ba811f459416990351361022605687e680af029c06c80c9014a015c04783dd0ace022401f847f08ea088c5498d5910de3db400981c11e3608cc54e40d98bda029604781e300ad023e02b8567014e03142d585f3193a063c5e5808f028e0b42047c057193a00fc06280a70889015e05380c5041a07dc02b808f1301015e05280c5014e08340fb803f04d6015c3c0408f814a029c01f80c5105a3aa404740a5848a001c8b28ba5014e0b4c13689b0811f029c01f80c500ae20b2044c0a7018a023c10680a70112023c0628b79014a083c06c80a7018a2de42d08335014a0b642de802d0bda1e2481a90f304050366044808f0b42092a052c0a7026a344a047c0a7005a2f2c20e80af046e02640478095821a317a047c02d083a02bc11b803f04de09ac0ca8359021a31da044c089014e00b40f585cd007e03141fa8be922a21c6c5328a03011e02540d189010c6633143ed8348812b17dc33983ab0b2629b43198348811f0224053803f00a2032403b82f28113029c0f5803f018a19242b689a50dce1b3436c905901ee24ac5f487550f01020670f86031c4100fe85c803f1fd203143f380a70112263c5e5809901020f7c0868d8881133fa406285548103260c030825a807f03147f4820d03d61f6401f80430d2e) (ReplayFast.packedGroup 6 0xec3428025101212a437d8cda804b000c03a803b040200e4291814d004a06fc2114025800600ec03a820100de00e42918373009601240129051009e056c0a491210af900ee001806f009a016c2c640398e66000c7c58af6806f14c4360825501de22c2016c0030071009e001907680030004212402588e2055a00ec5710619004e58b858f00aa43cc1708490801f029c71280a1001e044c37382410bd9003e4288c5f053e0a24668400d84f231746ef40038002052400380031796040c4e18ba5001a003c044801322ce0a841ff8517123a0d5c0734013801a000c5e580130292001c00189c30002003400785831f0206ac0338413179602245d28103216e43cc0e38b1700fa19b448e8011807604c2007c00d02920004007800300222f2c10390b7015e040c793913517d900460018007138600040a4838f21fe3502007c001001a06c41eb80070006270c5e58149034e014402185ed0ffe032c12c831f0ba242dc1c8400d8022000e001800f001a0d34067400d8122000c0a48043081200344c7887501fe0264035813f0376007401283fd03b242e41ca8cd4804b030c00780af001a000c0a480430812263c048864f077e01ac04b8001004a2fe45958f790bb5009604c8091001a000c0a480430812263c00781bb018608f40128337015e193c1df8273003a01ac04282a515c2026419b809103760074057809700020fc4016818912960f042e282e91012009a016c001015e0fc404c833701860efc04881bb003a03941f482e9047e009e3978190804b193c05780011b3a28741568f26801f05241618002801b05240eb8bcb002e000c021840707ee1024443834d14a1002e3f98c6480070004691800303da024404b800300ba0004005800d1cf2003c0098abd21e62c5c0a48399004a02244ff402580023b42009c1b9040d003e001805d0002002c0068e79016e089c2b284611d41002e444800b001e02642d580010086398456a800300c2263c18a80130236094c443831b029d004e00785ab0002002c0218e6100c2263c18a8099110e1204129400f931e000400582411a81002e0008e490016000c02e800d0292000402e8bed01120a4c0f5400da1723fa43c2400b8002000c0a4800b001a003c7f48ed0801f0004001805d0292010c4c7800f029617442a1400f808600040a48e7906b222dc000821d0086018404c80650d56094c4448887069620344c8400d8002000c02e814921fe00342f28144801b29a45f6400b8732039c22740038002000c60180011cf23cbc29d809906ca04fc691400386ae002c02180350186005c05e8365013202440078003036e07ec01283bf0109000e1ab87ed001e003404881bb0002005c00e80b7011a081416781691a4e32d45308cc91a52000c0f0400f801a000404c8017003a003c4d083170409003e006809906ca00040db813f1341003604881bb01320d9400b8035003a000405385bf0482163418982d50ea233e41c786588017300c000c001006e00fc01683f500160034009800f0d0602641ea847b0046294c49a88f710562962007c0c500161c5c0008707002617543cd803f004e002c3838013018a1c5c00085d50f36003c0228069007e286407c82a702910116062800b0e2e000438380130baa02c2007c0c500161c5c0008707002617543cd800e8027002c38b870f018a004c09987848027002c0628057008a004c0478057018a002c022801303ee263c01686250ca20fd416e8991124a3c7c40a891f033e263202bc099006d011600580c5008a00b456a8057007e15cc0058651000203141fa82ed05ba175c4c78991110e2c540a5400d800200dc02b802d018a02fc063809904e600340318073041a07dc16e898f1322010c4c98c5f0a1a44842e880810c5a118c7134073801a16ac0068063017e031c1df8037018a2de410181d312c9018e006800b0c321c5c3878001018a1e6c1768fe7026500360058707018a003434286870af100360058037017e031c1df800d0cc21864232809904e600fc06286610cc61c3c383813705fa1a0c7ea400d8016031c05f8663006e026413982e50019011633187f50d2d004e38b870f0d0a04cc176400b806e02fc063809904e6018c039800b001b0b4404a400b80e6004c2a280c7017e018c5ea8001006e0264016800b066e08f42a486b3068625940528045099203141068177000200dc04c800b066e08f405f80c7002615142a486b3068625940528379001a1a24333407380e6018e00080370132002c19b823d017e031c00985450a921acc1a18965014a024404b88af0b360be40318e86814b000419b802d018a13fc2ec81410aea2f540688f70802700dc005823d0002026419b80bf018e09cc01f802d002613fc28185d9028220fc2cd80c904be2f52009c037001608f40008099066e01140094073807e03143fa82e5015a0a5c1034063800200dc04c800b066e02fc06382730122025c01f80c5115e1ef42cd80cd0e86365455e81c704ce00fc23f82f3116d011601b8141107e0afc2cd80c90955004e7b7800d80ae00fc055400b806e02640008057007e00b4005800d00c60b6c00984ff0089004e01b809900020e1c06380bf002605048b9859b056e4342031c043007e00dc04c80bf018e09cc632800d018a018c0568a7d1c1d018e0058057007e031403187b51eee))) (q (q (ReplayFast.packedGroup 6 0xb2c0c08b210fb640e2008c011015d005e06f9073053a308a008c001014e02840248203019e012400b80270142168405383dd14c6031c2b38b2121c22c740258107076202cc02c90f30cc20044087404b809242dc87f804a8093016c013c0a1014e038a00bc0a70426012405380170ada15bc0fb80cf00020c9c0a482d717da07ac0e38027190d005e024814900ce01e400b800117ed01e605380670292012410281c700020e3c07f8bf680cf052402480a700ce08140e48a0b162e415424382e112da178c39a4067802e000487f8bec8093029c29c81eb17d2016c7f4804880cb2d1c19040578c261acc02b40498002145a018c19d18bd00be06b8268805700ac00e8fad09e201bc031873110962a3c25d801d1e8d00ae7d680450006439405686db0d9e3eb404a87c50ce900a6018802b0051000e00186ab015a00740538051022a03c404a806f00c600d412180a1040e00dc1878ee90316012410a86db0e6200bc07e4049840e079c3a287911e6d000e00e80a70092014404a806f1f62000c5a38243205a297411288090a7a0b9c0e88b10800701240288095015a007405380030e62039c5a38243040e40b452e82148007007402880bd0006014400e80f10092014404a80ad003a029c03384631e6e0192033c04900a201bc7d8801d014e090c77480cf00020552032c0e7168e090c3a3820680930144031402f80023c9a00ec0a1005e05640b6800502c6019c383804900f202bc047832b0136024c03282e90cfa044404c8587015a01f400e890880fb032c59b83e305e901e6017806700a2012439a816d02c6149a024c067005e01440b68005062a0b3c39982e3015e0cac067804880cf00bc028816d000a0c5416780af0656019c171807907ea01260218113017e023c04f86a1022204141318099214e034404684d5045e3dfc157804880f3019c171802f0086001c028815902da00140b18fdf017e023426a803d00f202b42b140799fbe19c4103849b043e08444b14067805e010c028816d062a0b3c0338625017e02140478bf11f160232033c02f015e0cac0338f3502da001423c80f280cf00bc028816d000a3e2c021808d017e021426a812880cb026c03382e8807b03d40444037961e1e5a017c063005e0cb405080bd00de011401b803d04ea09ec1718ad6807b02b46a140378292018c017832d007a028405e8095040e00dc1c7877d07363d841468482806f081c0a480010e621e5c7cb86d1107a0854858807a805f0c5403c802f006a00f405080bd014a0c5419b8037040e02b4032808f01c202fc431808480cb081c05682e3011e02fc8148d430132097c62e403783fa00dc1718296806f0b3c08482bf011e042c07080bf010a03a412e814f2362297a017c03d014202f403180a500de0254032807f01060cdc03e802f03f607f402180a7006e023c07086b5087603a40b785c71a3a0a3c2808ca708c63cdc14b402f8086029c0178207011e038405f80ad205203a404c8d1d194e10bc316828f010a05bc1718c5c805f010c05382cf005e347404780e901c101f618a8079859e024408580e10172023a01ecfe9021a01fc01e80a90086028405e8063014a01bc04a80a701c201e4171808f013e03a4082842b00fa044404c80e50216424c40c40e580c6089c05382cf185e32a4017860309362e240f98c8280fb039418a82cf09722bfc0a791471fc61d643a7811d00ba081c01b86e3042901e605e8085023e01e405f80e10c5a329c074808e80f301e408f80a100f602f4031806f065a1b8c0904079823e0214050807b01c2043403c80a9008602f403180a500de04ac0918001011a01f426b8a4f1d9d04ae02181d7044e029c05f810b0706154c19b862d05de329c77d8d3b1b4e0d8410b8f9b02e504a6316855a82470cb439881218976350a08fc0e1021a01fc0548043017a029c8728571220e119c258830d16961ddc59c83c70996322c0748918806f0cdc09e823115b5000e00180368237000c0ae404d809a054a08bc04d02fd0456001846e8227000c12a4111800609da087c00304a1043600191a88217000c0cc4107809a05f2081c04d036903fe00191a481fb000c0b040fb8006045a04ec04d013903de001829481e7000c14340f180060ca2077c0030a1d03ae026883281cf000c41240e5800605c2071c00305e1022e001808a81c3000c29840dd809a1dca06dc04d05d5036600189fa8083000c02040d3809a3ca2068c0030349033600189de8197000c18540c9809a374a063c04d0505031600186c48187000c4ac40bf800622ea05ec0031cc902de02682fe8167013405940b5809a18c2058c003200d02be0018748815701342f740a98006456a052c0032145028e001871e8143000c41c409f800606ba04cc0030d81025e0018414812b000c3fe4091800622d2047c0030d35023600184368113000c32b40858006364a040c04d150901d600189dc80e7000c7a0406f80062b92035c00319dd019e02688ae80cb000c04f40638006028a030c0030359015e026854e80ab000c210404d80060532025c517029101261cf8a00807f000c01a806f0092012c03a803f03f600940a682e9008a01447c581a9049a1c1c29b84a0808b000c57b403f83d6009401dc0030ebd009601a80248073000c20f402580061ccc7a0806f009e012401c852306e6) (ReplayFast.packedGroup 6 0x7aa003c0a10012001c7f48033041a081c01785ff221a028c88680150036001c15a90db014e090c182874503aa202403d8d208013001c7f48033003a0832003c0a10062007c00384470012467c0198207015a111c7ee823901e500262238b71056a154400c800b01ae417c0048036803316b400c8942800f00c40178031003e001c05685fe800f00cc014800703ae00c4053801f040e2dcc7b081bd0f021d9c52a873b00720a7c0cb8c6f18fa0c9463d403980662f8472b8e37064a38a2018c0a10062007c01982030072035c37b80ae8063028400f8033041a003c10185850062185c3c780f9180e00e403280ae8063007c00782c7015e2d1c058401f803a007c018880b0066028417e815f003e00c478c853f00662ef410140318142007c017801f0062057c01980f9001e080c60382c1015e0c843f5834e80633abc00fc0a1003e00c40568033040e1db408480ad0066081c8868015056a1a2c38c40318142007c02f8617006608347f380ab0d121a0c3338d81088e080c2c281d7000e003c3c781c7006229542a3803d1bd20a642e3403d8c2e017c6c08fe702da118c19b871508a20bec53c8523008e01aa019c0ef006500ee0f58293050236e2019c03b20a200ca01dc033007600f40a480ad007e15f201ec149006602b401e829f024a00fe0278088807700f401cc2bd03d500ce077803d0bfd00c61d381ea803f007400f402b85c63f92011c01d0bfd008601d81ea803f037c0f5400b9a3615040054003800600e4291802100721cc4015801f00221b3c02a401f808200cc01f8c5f006200ac7f4873100461a5401c800f09ce007c7d6806300de212c13e843e808300c401c802b1fd2139c00f87311f5a1c3c38b805300c2008a01fc031007200ac7f484e7003e1cc40568023007e1c5c3438c990e5100fe01c84e7003e000c0158fe9006202b4011800f0a461cc400e8fe90dde2a3c35282f7031a08d41f18860806300c400e80310056003c019801f015a3eb45ba8a2318c900c6019801f18be1c6c0f780110e6d00ae01c800f0056012c01f8c5f076600fc62f804b0062007c7d68be90e36077c47f9017075100c601f8c5f0072012c00f803121ca2fa438d88e922a100fe025801f1f5a010c2458677018216540f5871b06b2405c7454039803e254403380988067007c7d69120803f00fc0f5801f09e20104057800f048e24243988529030200fc31d8643000600e4040801114322fa4019873d17560b2458b813b207a00f43c04041803e190c797403f803e02b431d8643000600e4040801109e21cc401f82ed05d203ac103401f89e21cc40078fad1036003c27887310dda1a9435391191f8e204c2948181008242ac00f806c80833eb427880490e6214a40c181810dda1a94353824722323f1c409804104ca014403880d3092215cc79a84691a8501067d684f100921cc429481810dda1a941238fc71026011424984a706fa13c4398852900063eb40398041021a13d2039c2e900e603da038cb1707e60ee40c390f908f1014629980d50b1e0db40c383f2809300e4001404580de02f44394003a10a000c8838043210a0114024871b03d600747d680770bfd0126022908500063eb403b916f001e01445478071009200740f5407180de3ce42214051a10a1cc47d6916f00a2018603784c680a342147d68077008a01240f5804505d242147d6807722ae17fc6a182b90c5d012608d8270808b000c00c801d00f1000e7d680630006006400e80710095000e7d6800f210a455c001804300ee00ac1998ee7023607aa001c00322ad00ce2fc80c9058a045c2789058806300c4651402780a202fa001c0490dca000c278846d0086033c1a340038292018401980110db61b3c02a9107071e13a47d68095070a000c022802717a100ce88386b90dca1ba4024801100650186872801100921ba437286b9019e00ca02ac569090900ce73c8ebd1c92348c7698347006608ec2d887990abe075c2d582d68093012402890e501860154411404980ea13ac00886db0d9e0124029405580fa0144030807d00aa0f6c02888530dd21b940438075075a036c05780f101ce19d203ac6e90dca01d203ec6e50dd2139c03acaef0742090c03a89c280f7061408640799fd2012a036c01106a501662c1859d0205012e0088696803f02ac172801f1fd2072a00fc019065a1cbc05b804b1b410066008801f014e00640508623222d007e0508011001e007a008c01100b218fc028807700cf0444047401180221ba431f805100ee3194028863f2241004631b863d00ce014431f8077011e016407680810072004464840678d9e1cbc4cb865f1012285437486370c7a18fc02880af027201dc036912104fe314202cc63f0131012e2b4817a800b001405e404980f60282023c5690139009e8a88417012d00460458d390291003e0078027014e07ac0938260801f02bc013800f0092178c2b680a707ba037400883410072009c37286d90a5206045d5804b1432011a025c6cd0db215b41f080b502850126539856d0bce16ec58e811900221ccc02480a7026e0282024c0a700222c74539811912e9009e0088027009209e4053861b1cd642ac05382128093029c0628015004e03da01dcf0901be30b2013c011014e009c4ba80a7007607aa013c0a7004e198c1544027814e2b4c05d859d0b0a)) (q (ReplayFast.packedGroup 4 0x80a004c009001a0714011802080130524004800f0016004410390b917ee3d846a1401180120524018802d0015003e106800b20a20082005c00900220522004c00f01c6004c85c8001202e0074078801b004e13cc004800a8027052401e81491e7a00e2008c019002a0e5400f400d81420524009800500260b8c0088fe904021a3c05680370066350c0068f63045a0f62008c011000e004441480128023005c00982e3059e0174062802d00560044047809f017e00540188029004a312c046402b9a8609e429b8f2e802f00e401f803c802707ac009800f0486038c5a3805b0b461684101801700d243cc15589ff0099004e00980e301b2168c2d08663180e00d4271801700d2070c155872b0056040402b8046806b168c01a82388027038c0208203002e004c87940179fd200ca009c2ab01c6010410181c7160a01a433185a31eaa005c080801300561acc02340179fd2005c15d83970002416a020c5a303fe036401ac0350c3d00ee000803a800f001c772403d800e3e9a01dc007114d00e60038fb2806f001c12b4033800e4622018c0071a3100a60039138803f001c684401b800e33ea00cc0071a4500560038d328017001c1bd8d3e8013001c35e86be800f001c00580cd0012001e002801d000e3302005c007007500260038dc902d6) (q (ReplayFast.packedGroup 2 0x5240028fe9000e000c004812f000200da004c7f1000e003400282650015001e0038009001a00140ba87f1005e396a002c00901de0024002820c800f003c00880090292004c07d8006802700347f49191006500460078149001200440fe81671d5e1d42008c00901f600f42348a0a801f0074005c00901f6) (ReplayFast.packedGroup 0 0x15e02840a48005000200345a88059000e3fa4001803a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30136 : (runProg 6 (evenMask 217) (s30136,get4 s30136 0) p30136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z1016,Z1016⟩,⟨Z2037,Z6861,Z2037,Z2037⟩,⟨Z2871,(R (R Z7662 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4554 u100 100) u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1290 26),(R Z5773 u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2189,(R (R Z7140 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3097 u44 44),Z7753,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z512,(R (R (R Z5011 u32 32) u76 76) u96 96),Z512,Z512⟩,⟨Z1483,(R (R Z6330 u44 44) u108 108),Z1483,Z1483⟩,⟨(R Z2399 u102 102),(R Z7248 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z6738,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),Z7441,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u87 87),(R (R (R Z5654 u32 32) u96 96) u102 102),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7042 u82 82),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z7683,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4796 u120 120),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u26 Z1306 26),(R Z5807 u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2327,(R (R Z7163 u44 44) u108 108),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z7777 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5063 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,(R (R Z6474 u44 44) u108 108),Z1510,Z1510⟩,⟨(R Z2479 u44 44),(R Z7271 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z763 15),Z5308,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1843 u44 44),(R Z6761 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2682,(R (R Z7480 u44 44) u108 108),Z2682,Z2682⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z4278 u102 102),Z88,Z88⟩,⟨(R u70 Z1122 70),(R (R (R Z5718 u32 32) u96 96) u102 102),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2133,Z7080,Z2133,Z2133⟩,⟨Z3005,Z7705,Z3005,Z3005⟩⟩,⟨⟨Z386,(R (R Z4865 u100 100) u120 120),Z386,Z386⟩,⟨Z1381,Z5970,Z1381,Z1381⟩,⟨Z2352,(R Z7191 u82 82),Z2352,Z2352⟩,⟨Z3198,Z7801,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5147 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6561,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z7298,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3326⟩,⟨⟨Z938,(R (R Z5369 u32 32) u96 96),Z938,Z938⟩,⟨Z1927,Z6792,Z1927,Z1927⟩,⟨(R u113 Z2738 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩⟩,⟨⟨⟨Z159,(R (R (R Z4519 u32 32) u96 96) u102 102),Z159,Z159⟩,⟨Z1235,(R (R Z5746 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2167,Z7117,Z2167,Z2167⟩,⟨(R u127 Z3050 127),Z7730,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4927 u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R Z6190 u82 82),Z1414,Z1414⟩,⟨Z2368,(R Z7224 u82 82),Z2368,Z2368⟩,⟨Z3218,Z7832,Z3218,Z3218⟩⟩,⟨⟨Z710,Z5177,Z710,Z710⟩,⟨Z1733,Z6648,Z1733,Z1733⟩,⟨(R u49 Z2549 49),Z7380,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3462⟩,⟨⟨(R u24 Z975 24),(R Z5394 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2009,(R (R Z6834 u44 44) u108 108),Z2009,Z2009⟩,⟨Z2779,(R (R Z7638 u44 44) u108 108),Z2779,Z2779⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1020 u82 82),(R (R Z5503 u87 87) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2042,Z6867,Z2042,Z2042⟩,⟨Z2880,Z7666,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4610 u102 102) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1294 26),(R Z5785 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2230,Z7145,Z2230,Z2230⟩,⟨Z3108,(R (R Z7759 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,Z6410,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z747 79),(R (R Z5262 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1819,Z6744,Z1819,Z1819⟩,⟨(R u113 Z2633 113),Z7445,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1077 24),(R (R Z5661 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,(R Z7046 u82 82),Z2084,Z2084⟩,⟨(R u26 Z2972 26),Z7688,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1314 26),(R (R Z5811 u102 102) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2331,Z7168,Z2331,Z2331⟩,⟨(R u127 Z3153 127),Z7781,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z5077 u32 32) u96 96),Z618,Z618⟩,⟨Z1520,(R (R Z6514 u44 44) u108 108),Z1520,Z1520⟩,⟨(R Z2503 u108 108),(R Z7276 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z788 79),Z5312,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,Z6769,Z1894,Z1894⟩,⟨(R (R Z2696 u100 100) u120 120),Z7486,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4302 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1155,Z1155⟩,⟨Z2141,Z7097,Z2141,Z2141⟩,⟨(R Z3014 u90 90),(R (R Z7713 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z397,Z4879,Z397,Z397⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨Z2356,(R Z7195 u82 82),Z2356,Z2356⟩,⟨Z3202,Z7815,Z3202,Z3202⟩⟩,⟨⟨(R Z693 u6 6),(R Z5157 u102 102),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z7327 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3395⟩,⟨⟨Z952,(R (R Z5373 u100 100) u102 102),Z952,Z952⟩,⟨Z1935,Z6815,Z1935,Z1935⟩,⟨(R u113 Z2745 113),Z7604,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩⟩,⟨⟨⟨Z165,(R (R Z4528 u32 32) u96 96),Z165,Z165⟩,⟨Z1251,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1251,Z1251⟩,⟨Z2171,Z7125,Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4945 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6210 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2378,(R Z7231 u82 82),Z2378,Z2378⟩,⟨Z3222,(R (R Z7836 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u70 Z715 70),(R Z5184 u120 120),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6674 u44 44) u108 108),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),Z7395,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3491⟩,⟨⟨Z980,(R Z5412 u120 120),Z980,Z980⟩,⟨Z2016,Z6840,Z2016,Z2016⟩,⟨(R Z2801 u120 120),Z7644,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z5601 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2046,(R (R Z6875 u44 44) u108 108),Z2046,Z2046⟩,⟨(R u113 Z2940 113),Z7671,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z276 70),(R Z4710 u120 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u26 Z1298 26),(R Z5791 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2238 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),Z7764,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R (R Z6430 u44 44) u108 108),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7256 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z5266 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,(R Z6749 u82 82),Z1825,Z1825⟩,⟨Z2645,Z7451,Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1083,Z1083⟩,⟨Z2113,(R Z7050 u82 82),Z2113,Z2113⟩,⟨(R u26 Z2981 26),(R (R Z7692 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4853 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5832 u120 120),Z1364,Z1364⟩,⟨Z2343,(R Z7177 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,Z6533,Z1546,Z1546⟩,⟨(R u49 Z2524 49),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5341 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z6777,Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z7574,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4426 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1188 24),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2145,(R (R Z7102 u44 44) u108 108),Z2145,Z2145⟩,⟨Z3018,Z7717,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),(R Z6102 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2360,(R Z7215 u82 82),Z2360,Z2360⟩,⟨Z3210,(R (R Z7824 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R Z697 u6 6),(R Z5161 u102 102),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6595,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z7350,Z2541,Z2541⟩,Z3437⟩,⟨⟨(R Z966 u87 87),(R Z5378 u100 100),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1946 u6 6),Z6822,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2767,Z7617,Z2767,Z2767⟩,Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4538 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1277,(R (R Z5754 u100 100) u102 102),Z1277,Z1277⟩,⟨Z2181,Z7129,Z2181,Z2181⟩,⟨Z3071,Z7741,Z3071,Z3071⟩⟩,⟨⟨Z492,(R (R (R Z4991 u32 32) u76 76) u96 96),Z492,Z492⟩,⟨Z1469,(R Z6222 u82 82),Z1469,Z1469⟩,⟨Z2386,(R Z7236 u82 82),Z2386,Z2386⟩,⟨Z3226,(R (R Z7845 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z726 15),Z5192,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R Z6684 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z7421,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨Z984,(R (R Z5440 u87 87) u120 120),Z984,Z984⟩,⟨Z2028,Z6846,Z2028,Z2028⟩,⟨(R (R Z2805 u102 102) u120 120),Z7649,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,(R (R Z5606 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2050,Z6881,Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4773 u32 32) u96 96),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u26 Z1302 26),(R Z5798 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,Z7157,Z2300,Z2300⟩,⟨(R Z3122 u108 108),Z7768,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z573,(R (R Z5048 u76 76) u120 120),Z573,Z573⟩,⟨(R u26 Z1506 26),Z6442,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2475 u44 44),(R Z7264 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3259 127)⟩,⟨⟨Z758,(R Z5276 u100 100),Z758,Z758⟩,⟨Z1834,(R Z6754 u82 82),Z1834,Z1834⟩,⟨Z2666,Z7467,Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4212 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1091 24),(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2125,Z7061,Z2125,Z2125⟩,⟨Z2994,Z7696,Z2994,Z2994⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4857 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1371,(R Z5851 u120 120),Z1371,Z1371⟩,⟨Z2348,(R Z7185 u82 82),Z2348,Z2348⟩,⟨Z3177,Z7795,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5143 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1550 u96 96),Z6544,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2528 113),(R Z7288 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5365 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z6786,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1198 24),(R (R Z5737 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2155,Z7107,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R (R Z7725 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4918 u76 76) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R (R Z6152 u44 44) u108 108),Z1404,Z1404⟩,⟨Z2364,(R Z7219 u82 82),Z2364,Z2364⟩,⟨Z3214,Z7828,Z3214,Z3214⟩⟩,⟨⟨(R u70 Z705 70),Z5173,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1723,(R (R Z6612 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u49 Z2545 49),Z7360,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3454⟩,⟨⟨(R u24 Z971 24),(R Z5386 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2002,Z6828,Z2002,Z2002⟩,⟨Z2775,(R (R Z7626 u44 44) u108 108),Z2775,Z2775⟩,Z3764⟩⟩,⟨⟨⟨Z194,(R (R Z4546 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1285 u90 90),(R Z5764 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2185 u108 108),Z7133,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3093,(R (R Z7749 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5007 u32 32) u76 76) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,Z6298,Z1479,Z1479⟩,⟨(R Z2395 u102 102),(R Z7241 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3232 63),Z7849,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,Z6711,Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z7432,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R u24 Z989 24),(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2032,Z6853,Z2032,Z2032⟩,⟨(R u63 Z2826 63),(R (R Z7655 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5462 u32 32) u87 87) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2038,(R (R Z6864 u44 44) u108 108),Z2038,Z2038⟩,⟨(R u24 Z2872 24),Z7663,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4574 u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1291 26),(R Z5777 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2212 u44 44),Z7141,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3099,(R (R Z7754 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,(R (R Z6332 u44 44) u108 108),Z1490,Z1490⟩,⟨(R Z2400 u102 102),(R Z7249 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z6739,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),Z7442,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,(R (R Z5656 u32 32) u96 96),Z1074,Z1074⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7043 u82 82),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2961,Z7684,Z2961,Z2961⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R (R Z4802 u32 32) u87 87) u96 96),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R u26 Z1307 26),(R (R Z5808 u102 102) u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2328,(R (R Z7164 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z7778,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z589 u44 44),Z5069,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1517 26),(R (R Z6476 u44 44) u108 108),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2495,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2495,Z2495⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z765 15),Z5309,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1844 u44 44),(R Z6762 u82 82),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2688,(R (R Z7481 u44 44) u108 108),Z2688,Z2688⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4282,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5719 u32 32) u96 96) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2134,Z7081,Z2134,Z2134⟩,⟨Z3008,(R (R Z7707 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u70 Z390 70),(R Z4868 u102 102),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1382,Z5978,Z1382,Z1382⟩,⟨Z2353,(R Z7192 u82 82),Z2353,Z2353⟩,⟨Z3199,(R (R Z7808 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z669,(R Z5150 u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6562,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z7300,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3352⟩,⟨⟨Z940,(R (R (R Z5370 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨Z1929,Z6808,Z1929,Z1929⟩,⟨(R u113 Z2739 113),Z7594,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩⟩,⟨⟨⟨Z161,(R (R (R Z4520 u32 32) u96 96) u102 102),Z161,Z161⟩,⟨(R u26 Z1236 26),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2168,Z7121,Z2168,Z2168⟩,⟨(R u127 Z3051 127),Z7732,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4933 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,(R Z6194 u82 82),Z1429,Z1429⟩,⟨Z2373,(R Z7225 u82 82),Z2373,Z2373⟩,⟨Z3219,(R (R Z7833 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u70 Z711 70),Z5178,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1735,Z6650,Z1735,Z1735⟩,⟨(R u49 Z2550 49),Z7381,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3463⟩,⟨⟨(R u24 Z976 24),Z5398,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2010,Z6835,Z2010,Z2010⟩,⟨Z2788,Z7639,Z2788,Z2788⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1021 u88 88),(R Z5589 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2043,Z6868,Z2043,Z2043⟩,⟨Z2912,(R (R Z7668 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z4664 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1295 26),(R (R Z5786 u100 100) u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2235,(R (R Z7147 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3110,(R (R Z7760 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5019 u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,Z6414,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7253 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z748 79),(R (R Z5263 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z6745,Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z7446,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1078 24),(R (R Z5662 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2108,(R Z7047 u82 82),Z2108,Z2108⟩,⟨Z2977,Z7689,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z5812 u102 102),Z1343,Z1343⟩,⟨Z2339,Z7169,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R Z7787 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5081,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1534,(R (R Z6516 u44 44) u108 108),Z1534,Z1534⟩,⟨Z2504,(R Z7277 u82 82),Z2504,Z2504⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z793 79),(R Z5314 u87 87),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,Z6771,Z1897,Z1897⟩,⟨(R (R Z2698 u100 100) u120 120),Z7567,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4304 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1183 24),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2142,Z7098,Z2142,Z2142⟩,⟨(R Z3015 u90 90),Z7714,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4898 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1392,Z5998,Z1392,Z1392⟩,⟨Z2357,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2357,Z2357⟩,⟨Z3203,(R (R Z7818 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z694,(R Z5158 u102 102),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6574,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z7336,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3432⟩,⟨⟨Z963,(R Z5375 u100 100),Z963,Z963⟩,⟨Z1936,Z6817,Z1936,Z1936⟩,⟨Z2750,(R (R Z7613 u44 44) u108 108),Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨Z173,(R (R Z4532 u32 32) u96 96),Z173,Z173⟩,⟨Z1254,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1254,Z1254⟩,⟨Z2172,Z7126,Z2172,Z2172⟩,⟨(R u127 Z3062 127),Z7738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96),Z472,Z472⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z6214 u44 44) u82 82) u108 108),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2380,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2380,Z2380⟩,⟨Z3223,Z7839,Z3223,Z3223⟩⟩,⟨⟨Z716,Z5186,Z716,Z716⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6676 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),Z7412,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3495⟩,⟨⟨(R u24 Z981 24),(R Z5415 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2024,Z6841,Z2024,Z2024⟩,⟨(R (R Z2802 u102 102) u120 120),Z7645,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1045,(R (R Z5602 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2047,(R (R Z6876 u44 44) u108 108),Z2047,Z2047⟩,⟨(R u113 Z2943 113),Z7672,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z281 70),(R Z4728 u120 120),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u26 Z1299 26),(R Z5792 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2240 u108 108),Z7154,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3119,Z7765,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R Z5038 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R (R Z6432 u44 44) u108 108),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7257 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z752 79),(R (R Z5267 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z6751 u82 82),Z1828,Z1828⟩,⟨Z2647,Z7453,Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4146 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1085,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1085,Z1085⟩,⟨Z2116,(R Z7051 u82 82),Z2116,Z2116⟩,⟨(R u26 Z2984 26),Z7693,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4854 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z5843,Z1366,Z1366⟩,⟨Z2344,(R Z7178 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7792,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6535,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5352 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),Z6782,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),Z7577,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4428 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1189 24),(R (R Z5734 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2146,Z7104,Z2146,Z2146⟩,⟨(R u63 Z3019 63),Z7722,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4911 u76 76) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1397 26),Z6110,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2361,(R Z7216 u82 82),Z2361,Z2361⟩,⟨Z3211,(R (R Z7825 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z5162 u102 102) u120 120),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z7352,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3439⟩,⟨⟨Z967,(R (R Z5379 u100 100) u120 120),Z967,Z967⟩,⟨(R Z1950 u6 6),(R (R Z6824 u44 44) u108 108),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2768,(R (R Z7623 u44 44) u108 108),Z2768,Z2768⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4540 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1280,(R (R Z5757 u100 100) u102 102),Z1280,Z1280⟩,⟨Z2182,Z7130,Z2182,Z2182⟩,⟨Z3075,(R (R Z7743 u44 44) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z503,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z503,Z503⟩,⟨Z1470,(R Z6226 u82 82),Z1470,Z1470⟩,⟨Z2387,(R Z7237 u82 82),Z2387,Z2387⟩,⟨Z3227,(R (R Z7846 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5197 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R (R Z6686 u44 44) u108 108),Z1770,Z1770⟩,⟨(R Z2593 u82 82),Z7422,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3517⟩,⟨⟨Z986,(R (R (R Z5443 u32 32) u87 87) u96 96),Z986,Z986⟩,⟨Z2029,Z6847,Z2029,Z2029⟩,⟨Z2806,Z7650,Z2806,Z2806⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R (R Z5608 u100 100) u102 102),Z1058,Z1058⟩,⟨Z2065,(R Z7038 u82 82),Z2065,Z2065⟩,⟨(R u113 Z2953 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z290 70),(R (R Z4788 u32 32) u96 96),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u26 Z1303 26),(R (R Z5799 u102 102) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2318,(R (R Z7158 u44 44) u108 108),Z2318,Z2318⟩,⟨(R Z3123 u108 108),(R (R Z7771 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z579,(R Z5053 u76 76),Z579,Z579⟩,⟨(R u26 Z1507 26),Z6446,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2476 u44 44),(R Z7265 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z759 15),(R Z5289 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1837,(R Z6756 u82 82),Z1837,Z1837⟩,⟨Z2667,(R (R Z7469 u44 44) u108 108),Z2667,Z2667⟩,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4270 u32 32) u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1094,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1094,Z1094⟩,⟨Z2128,(R (R Z7063 u44 44) u108 108),Z2128,Z2128⟩,⟨Z2997,Z7698,Z2997,Z2997⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4858 u32 32) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1375,Z5865,Z1375,Z1375⟩,⟨Z2349,(R Z7186 u82 82),Z2349,Z2349⟩,⟨Z3194,Z7796,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5144 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6550 u44 44) u108 108),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z7289 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5366 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z6788 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z7585,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3716⟩⟩,⟨⟨⟨Z139,(R (R (R Z4516 u32 32) u96 96) u100 100),Z139,Z139⟩,⟨(R u24 Z1201 24),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2156,Z7108,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R Z7726 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4919 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1408 26),(R Z6174 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2365,(R Z7220 u82 82),Z2365,Z2365⟩,⟨Z3215,Z7829,Z3215,Z3215⟩⟩,⟨⟨(R u70 Z706 70),Z5174,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1724,Z6624,Z1724,Z1724⟩,⟨(R u49 Z2546 49),Z7362,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨Z972,(R (R Z5387 u102 102) u120 120),Z972,Z972⟩,⟨Z2004,Z6829,Z2004,Z2004⟩,⟨Z2776,Z7629,Z2776,Z2776⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4548 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),(R (R Z5765 u100 100) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2186 u108 108),Z7134,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3094 u44 44),Z7750,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5008 u32 32) u76 76) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,Z6302,Z1480,Z1480⟩,⟨(R Z2396 u102 102),(R (R (R Z7243 u44 44) u82 82) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3233 63),Z7851,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5214 u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R Z6731 u82 82),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z7434,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3545⟩,⟨⟨Z1004,(R (R (R Z5457 u32 32) u87 87) u96 96),Z1004,Z1004⟩,⟨Z2033,Z6854,Z2033,Z2033⟩,⟨(R u127 Z2846 127),Z7657,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5463 u32 32) u87 87) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2040,Z6865,Z2040,Z2040⟩,⟨(R u24 Z2875 24),Z7664,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4578 u100 100) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1292 26),(R Z5779 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2214 u44 44),Z7142,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,Z7755,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5014 u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z6402,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7250 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z745 79),(R (R Z5260 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),Z6741,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),Z7443,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u87 87),(R (R Z5657 u32 32) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z7044 u82 82),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2965,Z7685,Z2965,Z2965⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R Z4827 u32 32) u96 96),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R u26 Z1308 26),(R Z5809 u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2329,(R (R Z7165 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z7779,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),Z5071,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1518 26),Z6494,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2501 u108 108),(R Z7274 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z767 15),(R Z5310 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z6763 u82 82),Z1871,Z1871⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7482 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4294,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1130 24),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2135,Z7095,Z2135,Z2135⟩,⟨Z3012,Z7708,Z3012,Z3012⟩⟩,⟨⟨(R u70 Z392 70),(R Z4872 u102 102),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1388,Z5986,Z1388,Z1388⟩,⟨Z2354,(R Z7193 u82 82),Z2354,Z2354⟩,⟨Z3200,(R (R Z7809 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z671,(R Z5153 u100 100),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6563,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z7321,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩,⟨⟨Z941,(R (R Z5371 u32 32) u96 96),Z941,Z941⟩,⟨Z1930,Z6811,Z1930,Z1930⟩,⟨(R u113 Z2743 113),Z7596,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3738⟩⟩,⟨⟨⟨Z162,(R (R Z4524 u32 32) u96 96),Z162,Z162⟩,⟨(R u26 Z1239 26),(R (R Z5748 u32 32) u96 96),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2169,(R (R Z7123 u44 44) u108 108),Z2169,Z2169⟩,⟨(R u127 Z3056 127),Z7733,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R Z4936 u76 76),Z455,Z455⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6198 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2375,(R Z7226 u82 82),Z2375,Z2375⟩,⟨Z3220,(R (R Z7834 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u70 Z712 70),Z5179,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1736,(R (R Z6656 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u49 Z2551 49),(R (R Z7389 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3488⟩,⟨⟨(R u24 Z977 24),(R Z5400 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2013,Z6836,Z2013,Z2013⟩,⟨Z2797,Z7642,Z2797,Z2797⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5598 u32 32) u96 96) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2044,(R (R Z6869 u44 44) u108 108),Z2044,Z2044⟩,⟨(R u49 Z2917 49),Z7669,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4684 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1296 26),(R (R Z5787 u100 100) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2236 u108 108),Z7148,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3112,(R (R Z7761 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5020 u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,Z6422,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7254 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z749 79),(R (R Z5264 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,Z6747,Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4008 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1080 24),Z5688,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2110,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2110,Z2110⟩,⟨(R u26 Z2978 26),Z7690,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4851 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R (R Z5814 u102 102) u120 120),Z1355,Z1355⟩,⟨Z2340,Z7170,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z7788 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1535,Z6518,Z1535,Z1535⟩,⟨(R Z2505 u108 108),(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5316 u32 32) u87 87) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1911,(R (R Z6774 u44 44) u108 108),Z1911,Z1911⟩,⟨(R (R Z2699 u100 100) u120 120),Z7571,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1185 24),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2143,Z7099,Z2143,Z2143⟩,⟨(R Z3016 u90 90),Z7715,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z406,(R Z4904 u76 76),Z406,Z406⟩,⟨Z1393,Z6006,Z1393,Z1393⟩,⟨Z2358,(R Z7199 u82 82),Z2358,Z2358⟩,⟨Z3208,Z7820,Z3208,Z3208⟩⟩,⟨⟨(R Z695 u6 6),(R Z5159 u102 102),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6582 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3433⟩,⟨⟨(R Z964 u87 87),(R Z5376 u100 100),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1938,Z6819,Z1938,Z1938⟩,⟨Z2753,Z7615,Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨Z179,(R (R Z4534 u32 32) u96 96),Z179,Z179⟩,⟨Z1273,(R (R Z5752 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2179,Z7127,Z2179,Z2179⟩,⟨(R u127 Z3063 127),Z7739,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z6216 u44 44) u82 82) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2381,(R Z7234 u82 82),Z2381,Z2381⟩,⟨Z3224,(R (R Z7843 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u70 Z717 70),Z5188,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6678 u44 44) u108 108),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),Z7416,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3496⟩,⟨⟨(R u24 Z982 24),(R Z5416 u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2025,(R (R Z6843 u44 44) u108 108),Z2025,Z2025⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7647 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5604 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2048,(R (R Z6877 u44 44) u108 108),Z2048,Z2048⟩,⟨(R u113 Z2946 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z284 70),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 Z1300 26),(R (R Z5793 u102 102) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,Z7155,Z2241,Z2241⟩,⟨(R Z3120 u108 108),Z7766,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5039 u76 76) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1500,Z6434,Z1500,Z1500⟩,⟨Z2454,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2454,Z2454⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z754 79),(R Z5270 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1830,(R Z6752 u82 82),Z1830,Z1830⟩,⟨Z2664,Z7459,Z2664,Z2664⟩,Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4148 u32 32) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z1087 24),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2119,(R Z7052 u82 82),Z2119,Z2119⟩,⟨Z2986,Z7694,Z2986,Z2986⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4855 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1369,Z5846,Z1369,Z1369⟩,⟨Z2345,(R Z7181 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z7793,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5141 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6541,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6783,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2718 49),Z7578,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4470 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1192 24),(R (R (R Z5735 u32 32) u96 96) u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2153,Z7105,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4912 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),Z6130,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2362,(R Z7217 u82 82),Z2362,Z2362⟩,⟨Z3212,(R (R Z7826 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z703,(R Z5163 u102 102),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z7355,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3451⟩,⟨⟨(R Z969 u87 87),(R Z5380 u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,Z6826,Z1977,Z1977⟩,⟨Z2769,(R (R Z7624 u44 44) u108 108),Z2769,Z2769⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4542 u32 32) u96 96) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1282 u90 90),(R (R (R Z5758 u100 100) u102 102) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),Z7131,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3086,Z7744,Z3086,Z3086⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R Z6230 u82 82),Z1471,Z1471⟩,⟨Z2390,(R Z7238 u82 82),Z2390,Z2390⟩,⟨Z3228,(R (R Z7847 u44 44) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),(R Z5209 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1771,(R (R Z6688 u44 44) u108 108),Z1771,Z1771⟩,⟨Z2594,Z7427,Z2594,Z2594⟩,Z3519⟩,⟨⟨(R u24 Z987 24),(R (R Z5451 u87 87) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2030,Z6849,Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z7651,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u87 87),(R Z5650 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z7040 u82 82),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4790 u102 102),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u26 Z1304 26),(R Z5801 u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2319,Z7159,Z2319,Z2319⟩,⟨Z3124,Z7772,Z3124,Z3124⟩⟩,⟨⟨Z586,(R (R Z5054 u76 76) u120 120),Z586,Z586⟩,⟨Z1508,Z6454,Z1508,Z1508⟩,⟨(R Z2477 u44 44),(R Z7268 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z760 15),Z5297,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1839 u44 44),(R Z6757 u82 82),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2670,Z7471,Z2670,Z2670⟩,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4271 u32 32) u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1110 70),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2130,Z7069,Z2130,Z2130⟩,⟨Z3002,(R (R Z7700 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4859 u100 100) u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1376,Z5871,Z1376,Z1376⟩,⟨Z2350,(R Z7189 u82 82),Z2350,Z2350⟩,⟨Z3195,(R (R Z7798 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6552 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z7290 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3322⟩,⟨⟨Z887,(R (R Z5367 u32 32) u96 96),Z887,Z887⟩,⟨Z1925,Z6790,Z1925,Z1925⟩,⟨(R u113 Z2732 113),Z7587,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R (R (R Z4517 u32 32) u96 96) u102 102),Z141,Z141⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5743 u32 32) u96 96),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R Z2159 u44 44),Z7111,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),Z7728,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4925 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1409 26),(R Z6182 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2366,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2366,Z2366⟩,⟨Z3216,Z7830,Z3216,Z3216⟩⟩,⟨⟨(R u70 Z708 70),(R Z5175 u120 120),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1725,Z6645,Z1725,Z1725⟩,⟨(R u49 Z2547 49),Z7368,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨Z973,(R Z5388 u102 102),Z973,Z973⟩,⟨Z2006,Z6830,Z2006,Z2006⟩,⟨Z2777,Z7632,Z2777,Z2777⟩,Z3767⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4550 u32 32) u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1287,(R Z5769 u100 100),Z1287,Z1287⟩,⟨Z2187,Z7135,Z2187,Z2187⟩,⟨(R Z3095 u44 44),Z7751,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1481,Z6306,Z1481,Z1481⟩,⟨Z2397,(R Z7245 u82 82),Z2397,Z2397⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z741 15),(R (R Z5236 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,Z6735,Z1809,Z1809⟩,⟨Z2619,Z7437,Z2619,Z2619⟩,Z3547⟩,⟨⟨Z1005,(R (R (R Z5458 u32 32) u87 87) u96 96),Z1005,Z1005⟩,⟨Z2035,(R (R Z6858 u44 44) u108 108),Z2035,Z2035⟩,⟨(R u127 Z2849 127),Z7658,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5489 u87 87),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2041,Z6866,Z2041,Z2041⟩,⟨(R u24 Z2878 24),Z7665,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4606 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1293 26),(R (R Z5783 u100 100) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2229,Z7144,Z2229,Z2229⟩,⟨Z3106,Z7758,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5017 u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,Z6406,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7251 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z746 79),(R (R Z5261 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z6743 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z7444,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1076,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨Z2083,(R Z7045 u82 82),Z2083,Z2083⟩,⟨(R u26 Z2969 26),Z7687,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R (R Z4838 u32 32) u96 96),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨(R u26 Z1312 26),(R Z5810 u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2330,(R (R Z7166 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3152 127),Z7780,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u44 44),Z5072,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1519 26),Z6506,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2502 u108 108),(R Z7275 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z786 79),(R Z5311 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,Z6768,Z1873,Z1873⟩,⟨(R Z2695 u120 120),Z7485,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4298,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1135 24),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2136,Z7096,Z2136,Z2136⟩,⟨(R Z3013 u90 90),Z7710,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4873 u102 102) u120 120),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1389,Z5990,Z1389,Z1389⟩,⟨Z2355,(R Z7194 u82 82),Z2355,Z2355⟩,⟨Z3201,(R (R Z7810 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5154 u100 100) u120 120),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z7325,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3359⟩,⟨⟨Z951,(R (R Z5372 u32 32) u96 96),Z951,Z951⟩,⟨Z1932,(R (R Z6813 u44 44) u108 108),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩⟩,⟨⟨⟨Z164,(R (R Z4526 u32 32) u96 96),Z164,Z164⟩,⟨(R u26 Z1242 26),(R (R Z5749 u32 32) u96 96),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2170,Z7124,Z2170,Z2170⟩,⟨(R u127 Z3057 127),Z7734,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R (R (R Z4941 u32 32) u76 76) u96 96),Z459,Z459⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6202 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2377,(R Z7227 u82 82),Z2377,Z2377⟩,⟨Z3221,(R (R Z7835 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u70 Z714 70),Z5183,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1737,Z6666,Z1737,Z1737⟩,⟨(R u113 Z2568 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3489⟩,⟨⟨Z978,(R Z5409 u120 120),Z978,Z978⟩,⟨Z2015,Z6839,Z2015,Z2015⟩,⟨(R (R Z2800 u102 102) u120 120),Z7643,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1023,Z1023⟩,⟨Z2045,(R (R Z6874 u44 44) u108 108),Z2045,Z2045⟩,⟨(R u49 Z2932 49),Z7670,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4700 u120 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u26 Z1297 26),(R Z5788 u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2237 u108 108),Z7150,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R (R Z7762 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5024 u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,Z6426,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7255 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,(R Z6748 u82 82),Z1824,Z1824⟩,⟨(R u113 Z2636 113),Z7450,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1081,(R (R (R (R Z5708 u32 32) u96 96) u100 100) u102 102),Z1081,Z1081⟩,⟨Z2112,(R Z7049 u82 82),Z2112,Z2112⟩,⟨(R u26 Z2980 26),Z7691,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4852 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,(R (R Z5815 u102 102) u120 120),Z1362,Z1362⟩,⟨Z2342,Z7172,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5127 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,Z6522,Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R Z7279 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5323 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6776,Z1912,Z1912⟩,⟨Z2700,(R (R Z7573 u44 44) u108 108),Z2700,Z2700⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1186 24),(R (R Z5728 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2144,Z7100,Z2144,Z2144⟩,⟨(R Z3017 u90 90),Z7716,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4905 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z6014,Z1394,Z1394⟩,⟨Z2359,(R Z7201 u82 82),Z2359,Z2359⟩,⟨Z3209,(R (R Z7823 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z696 u6 6),(R Z5160 u102 102),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z7341,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3434⟩,⟨⟨(R Z965 u87 87),(R Z5377 u100 100),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1941,Z6820,Z1941,Z1941⟩,⟨Z2756,Z7616,Z2756,Z2756⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4536 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1274,(R (R Z5753 u100 100) u102 102),Z1274,Z1274⟩,⟨Z2180,Z7128,Z2180,Z2180⟩,⟨Z3068,Z7740,Z3068,Z3068⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4988 u76 76) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1447,(R Z6218 u82 82),Z1447,Z1447⟩,⟨Z2384,(R Z7235 u82 82),Z2384,Z2384⟩,⟨Z3225,(R (R Z7844 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z720,Z5189,Z720,Z720⟩,⟨(R Z1763 u102 102),(R (R Z6682 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),(R (R Z7418 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3498⟩,⟨⟨(R u24 Z983 24),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2027,Z6845,Z2027,Z2027⟩,⟨(R Z2804 u102 102),Z7648,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1048,Z1048⟩,⟨Z2049,Z6880,Z2049,Z2049⟩,⟨(R u113 Z2947 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4757 u32 32) u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u26 Z1301 26),(R Z5797 u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2295,Z7156,Z2295,Z2295⟩,⟨(R Z3121 u108 108),Z7767,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z568,(R Z5040 u76 76),Z568,Z568⟩,⟨(R u26 Z1505 26),Z6438,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2468,(R Z7263 u82 82),Z2468,Z2468⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z757 79),(R Z5273 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1831,(R Z6753 u82 82),Z1831,Z1831⟩,⟨Z2665,Z7460,Z2665,Z2665⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4210 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1089 24),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2122,Z7057,Z2122,Z2122⟩,⟨Z2992,Z7695,Z2992,Z2992⟩⟩,⟨⟨Z353,(R (R (R Z4856 u32 32) u96 96) u120 120),Z353,Z353⟩,⟨Z1370,Z5849,Z1370,Z1370⟩,⟨Z2347,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2347,Z2347⟩,⟨Z3175,Z7794,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5142 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6543,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z6785,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z7581,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4472 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1195 24),(R (R Z5736 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2154,Z7106,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R (R Z7724 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4917 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R (R Z6150 u44 44) u108 108),Z1402,Z1402⟩,⟨Z2363,(R Z7218 u82 82),Z2363,Z2363⟩,⟨Z3213,Z7827,Z3213,Z3213⟩⟩,⟨⟨Z704,(R Z5164 u102 102),Z704,Z704⟩,⟨Z1712,(R (R Z6610 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨Z970,(R Z5382 u102 102),Z970,Z970⟩,⟨Z2001,Z6827,Z2001,Z2001⟩,⟨Z2773,(R (R Z7625 u44 44) u108 108),Z2773,Z2773⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4544 u32 32) u96 96) u120 120),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1283 u90 90),(R (R Z5759 u100 100) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u108 108),(R (R Z7132 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3092 u44 44),Z7746,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5005 u32 32) u76 76) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1478,(R (R Z6274 u44 44) u108 108),Z1478,Z1478⟩,⟨Z2393,(R Z7240 u82 82),Z2393,Z2393⟩,⟨Z3229,(R (R Z7848 u44 44) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),(R Z5210 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,Z6706,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R (R Z7429 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R u24 Z988 24),(R (R (R (R Z5454 u32 32) u87 87) u96 96) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2031,(R (R Z6851 u44 44) u108 108),Z2031,Z2031⟩,⟨(R u63 Z2815 63),Z7653,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1071 u87 87),(R (R (R Z5653 u32 32) u96 96) u100 100),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z7041 u82 82),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z7682,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4795,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R u26 Z1305 26),(R Z5802 u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2326,Z7162,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7774,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5062 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1509,Z6466,Z1509,Z1509⟩,⟨Z2478,(R Z7270 u82 82),Z2478,Z2478⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z762 15),Z5305,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1840 u44 44),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2671,Z7472,Z2671,Z2671⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4272 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1112 70),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2131,(R (R Z7077 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3003,Z7702,Z3003,Z3003⟩⟩,⟨⟨(R u70 Z383 70),(R Z4864 u100 100),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1377,(R Z5962 u82 82),Z1377,Z1377⟩,⟨Z2351,(R Z7190 u82 82),Z2351,Z2351⟩,⟨Z3197,Z7799,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5146 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6558,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z7292 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨Z917,(R (R Z5368 u32 32) u96 96),Z917,Z917⟩,⟨Z1926,Z6791,Z1926,Z1926⟩,⟨(R u113 Z2733 113),Z7590,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3722⟩⟩,⟨⟨⟨Z150,(R (R (R Z4518 u32 32) u96 96) u102 102),Z150,Z150⟩,⟨(R u24 Z1205 24),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2162 u44 44),(R (R Z7113 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3049 127),Z7729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1410 26),(R Z6186 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2367,(R Z7223 u82 82),Z2367,Z2367⟩,⟨Z3217,Z7831,Z3217,Z3217⟩⟩,⟨⟨Z709,Z5176,Z709,Z709⟩,⟨Z1727,Z6647,Z1727,Z1727⟩,⟨(R u49 Z2548 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨Z974,Z5393,Z974,Z974⟩,⟨Z2007,Z6832,Z2007,Z2007⟩,⟨Z2778,Z7636,Z2778,Z2778⟩,Z3769⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4552 u32 32) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1289 26),(R Z5772 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2188 u108 108),Z7136,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3096 u44 44),Z7752,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5010 u32 32) u76 76) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,Z6310,Z1482,Z1482⟩,⟨(R Z2398 u102 102),(R Z7247 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z5247 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z6736,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨Z1006,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1006,Z1006⟩,⟨Z2036,Z6859,Z2036,Z2036⟩,⟨(R (R Z2855 u87 87) u120 120),Z7660,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30136 ok30136)
