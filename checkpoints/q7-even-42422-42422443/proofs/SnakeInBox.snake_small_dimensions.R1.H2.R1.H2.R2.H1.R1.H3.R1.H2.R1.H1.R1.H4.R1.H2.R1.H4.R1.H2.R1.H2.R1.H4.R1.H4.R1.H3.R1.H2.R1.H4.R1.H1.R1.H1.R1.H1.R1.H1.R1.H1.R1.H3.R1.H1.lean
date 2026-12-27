import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 7748542341442337062972) (lf 57349)) (node (lf 86441664369572614215221262) (lf 981863889644093456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8412634141899923931268) (lf 1008906378532012076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1004413779926663224) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361715851) (lf 963853888912719896) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139655) (lf 1080962874132135988) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 828737105475076104) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 109964250251288) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 963856087935975452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 113263389507662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 107763280150566) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210772) (lf 981891933365026870) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 1008905279020367912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1564692) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 120959567364166) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3522881) (lf 9002920943954426413126) (lf 1204363)) (node (lf 1318945) (lf 900819990696345616) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 138546787123244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 1044943972181205062) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3260781) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 9297969744653746339864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 8855401024664405458996) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 9395896332) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 112160655564828) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 1080983770759037018) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792886373586534460) (lf 11409162282) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959644179) (lf 138551552344128) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810909) (lf 119852807749672) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589668512) (lf 14966734898) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 16375513168) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (node (lf 15100813457) (lf 9298086833846011674640) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1080977167783411756) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 1044950569250971730) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997286160605188) (lf 3219847) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1966224) (lf 963880281621315608) (lf 1966224) (lf 1966224)) (node (lf 16309248211) (lf 927843783054721082) (lf 16309248211) (lf 16309248211)) (node (lf 2023655) (lf 11945787412) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 123151745089571) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542185) (lf 927853683893977116) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057755) (lf 1135026966556016730) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 107764488110136) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569883) (lf 123158994116704) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564859) (lf 138552156323880) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 1826896) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326229) (lf 909818390100131878) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 109961363652632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478226456770) (lf 1135017068938100782) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323209296) (lf 91268592222216) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 878297594512916496) (lf 5301739535) (lf 5301739535)) (node (lf 837769598330101906) (lf 85766202261532) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761367) (lf 117661166649408) (lf 1761367) (lf 1761367)) (node (lf 1153056760913526968) (lf 101160438923284) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14429642887) (lf 112163273687086) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 113254932512808) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305037) (lf 122604673466376) (lf 15101305037) (lf 15101305037)) (node (lf 2023615) (lf 120958896275516) (lf 2023615) (lf 2023615))) (node (node (lf 121508719763613) (lf 900803498021683216) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 1008901980485435436) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 16376389748) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 945857082321141816) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 90119) (lf 3473719) (lf 990895278289190972) (lf 90119)) (node (lf 1564833) (lf 810727101253910544) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 112162668757036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145161) (lf 122607895248952) (lf 16175145161) (lf 16175145161))) (node (node (lf 900803497552822404) (lf 3514795) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128654538793098) (lf 1134990677302935576) (lf 128654538793098) (lf 128654538793098)) (node (lf 100949364644900102929465358) (lf 963880283500363828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 1098953083654373384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 981891931351760920) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460787) (lf 1134992876326191132) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798001593970114710) (lf 131955087179888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 115459861659686) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 107214866481210) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860085) (lf 109963377033256) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 14965932052) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 13556645962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3227973) (lf 990902974870650954) (lf 1089541)) (node (lf 6509830173) (lf 1008885487811166224) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 119860189937708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 122609103208522) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 16040452267) (lf 8264961083723387158552) (lf 16040452267) (lf 16040452267)) (node (lf 1513271052884099088) (lf 837769590544482358) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2072821) (lf 9396125708) (lf 2072821) (lf 2072821))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 112160655540252) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 1135039060915486832) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 134151828045866) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361555) (lf 119860190797914) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 13691846696) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 12819333180) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 14764703832) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79187223900077411688054791) (lf 3539279) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 702645107706527768) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 1135024762163740716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 120952655151192) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031319406406334308386) (lf 1135017067461705752) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605361344659) (lf 112163609329722) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 13288128532) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 138551552344104) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974297) (lf 1080976071224852508) (lf 101717107974297) (lf 101717107974297)) (node (lf 1567320846489067610) (lf 8265105228598277226574) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 115457138689183988937637950) (lf 115461069619256) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 1008919579315667022) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1080977167783411752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 1564760) (lf 7047258181) (lf 7047258181)) (node (lf 3244315) (lf 846770193803214890) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541129293829) (lf 3178841) (lf 22541129293829) (lf 22541129293829)) (node (lf 57728185999369) (lf 981868287690604568) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 8264961099116549947444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 103363220307976) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 109964250185744) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 981870486713860124) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426915254343) (lf 138551887888448) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753864818872) (lf 945859281344233492) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 13745439023113) (lf 109964250480692) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 131948911886376) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890863261) (lf 122604674023432) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105473) (lf 108864805060676) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224602) (lf 702640709660016656) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459221259480481796) (lf 109963242799148) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 122606687289382) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 101162318233656) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 103361341489212) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 112159850070032) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 1135009369000722476) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1004413780731969604) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3342691) (lf 1812045835) (lf 1812045835)) (node (lf 59927477723179) (lf 810731500105793560) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 1135017069340753972) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407238955417700) (lf 91268860657676) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9731956877) (lf 107212853018652) (lf 9731956877) (lf 9731956877)) (node (lf 134152768102578) (lf 900818891990007836) (lf 134152768102578) (lf 134152768102578)) (node (lf 189121973370904) (lf 1008919579651211342) (lf 189121973370904) (lf 189121973370904)) (node (lf 68727329366077) (lf 11140956198) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101165808427158) (lf 1080971125435793466) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738221977645) (lf 109963645501480) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010280529) (lf 134155384815636) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293443) (lf 127556905664586) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 120952453791824) (lf 1409392645)) (node (lf 4362346513) (lf 981894679593959440) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 113263388508204) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 122609640030288) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 109961363849240) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026183699) (lf 112163609296950) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007221) (lf 7748479264659274694668) (lf 2007221) (lf 2007221))) (node (node (lf 14161436819) (lf 13086588968) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1134992876326354972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 1080977173957705806) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 108863597101106) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 131954818023459) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429913244) (lf 123158724870184) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990885) (lf 13154115652) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 127558113624156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 918820096091324440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455051) (lf 1080987063388209196) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 134155384815704) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3383707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619602099) (lf 1008918476918358040) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443400389) (lf 1080973874214862906) (lf 16443400389) (lf 16443400389)) (node (lf 16577896681) (lf 720916) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838921751) (lf 13691805740) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857240) (lf 9298167905236374257692) (lf 101717040857240) (lf 101717040857240)) (node (lf 139103322218715) (lf 9298167932724164952142) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 12348915768) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1135024766928781398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1008926169741606952) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 14967079004) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 828760193877082162) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061028098481635332) (lf 3342681) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 783709901133545496) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 8264979113515059462196) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 9127460872) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 783712100156801052) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151174) (lf 131955086458944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255332443) (lf 5906235412) (lf 8255332443) (lf 8255332443))) (node (node (lf 48930482233365) (lf 1008913530995081268) (lf 48930482233365) (lf 48930482233365)) (node (lf 7010609527555859234970) (lf 819754091852234792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 9396019212) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 13154058308) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 8264843985735028801552) (lf 270363) (lf 270363)) (node (lf 125907840344261) (lf 981883680853491756) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 122606955724842) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 882808886426894396) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 107758045757508) (lf 1597573)) (node (lf 1826967) (lf 1080943082922672144) (lf 1826967) (lf 1826967)) (node (lf 127007083520135) (lf 117653516058668) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846250187) (lf 1004413780866187334) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865949226) (lf 7896017195049270280216) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1071978770998018190) (lf 1008918478797406260) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675407238955302964) (lf 103363488743436) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 10805715085) (lf 878301993364799516) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 837755296893321244) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 1008923977697722454) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419772) (lf 103365502009386) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 117660831105088) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 13422297128) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668572) (lf 11409285162) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178761) (lf 720976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 127550597431376) (lf 13221568645)) (node (lf 10805813393) (lf 927853683088670736) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 131955086458924) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 134155384815696) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1966254) (lf 1080947480969347096) (lf 1966254) (lf 1966254)) (node (lf 12470512453668770955282) (lf 1080976072969682998) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547829) (lf 1044912086343942156) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 13423370280) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 981894680399265820) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 1080981572004216918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 11946098738) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698373275) (lf 117661435977814) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 117661435084840) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 13556768842) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 16375513196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13355901063) (lf 13355901063)) (node (lf 100067236438150) (lf 83565836828696) (lf 100067236438150) (lf 100067236438150)) (node (lf 129207314800843) (lf 900818893197967406) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 6789032397843495747592) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 918820095354028164) (lf 107214463729699) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213615283) (lf 9298140881439586730008) (lf 133603213615283) (lf 133603213615283)) (node (lf 16376365266) (lf 8855419042361449857082) (lf 16376365266) (lf 16376365266)) (node (lf 17248985273) (lf 16375513108) (lf 17248985273) (lf 17248985273))) (node (node (lf 14429659287) (lf 878300895061114926) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 102258474057768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 8855446081551400173658) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 111063291478076) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 1135030259721961512) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 884831) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 882806687403638840) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499207) (lf 3539291) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884532266470469812234) (lf 83567179038744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960038027404) (lf 927840484519837748) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846332147) (lf 9127690248) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 878300893584719896) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 85766202294300) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 1008926169741606976) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 93469628776486) (lf 16980599003) (lf 16980599003))) (node (node (lf 48930482233353) (lf 109964250497078) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 112162266054696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004413776973873164) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 111063962566726) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 109960826781712) (lf 221207) (lf 221207)) (node (lf 15369609413) (lf 100059853537324) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040680) (lf 1004418177570586674) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440943) (lf 7453376421863937851452) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 8117477222917199183932) (lf 90117)) (node (lf 1319067) (lf 1008885487810969616) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1080963973643681836) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 101161445752888) (lf 16175145189) (lf 16175145189))) (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167022219) (lf 981868287690637336) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139599) (lf 1135006070465888308) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846315731) (lf 846751502105542664) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 112163273506840) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136852) (lf 981870486713892892) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 999917328870719638) (lf 117661436018774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 108862791794726) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252196339615170568) (lf 1008913531129298998) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 1080962874132037672) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 778260) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3547567) (lf 945864780647383110) (lf 1597579)) (node (lf 2214830105) (lf 900822189719633936) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 13691846700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722662957) (lf 1099000917913403462) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 819738699360550936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 8265123228703135580212) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576181) (lf 115458116829196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570207763) (lf 112163273539612) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 8855274910680699322396) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1135026966287581274) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 11409227818) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107127827) (lf 13691846851) (lf 6107127827) (lf 6107127827)) (node (lf 68723570745373) (lf 123151745286184) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 12348547128) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 14093582418) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 9298167898639304491024) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 981902372551442476) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 122609640243282) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3375485) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 981894680130830360) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1008908577555349562) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 12348489748) (lf 2023639) (lf 2023639))) (node (node (lf 10182836931262867980292) (lf 123151745310760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542169) (lf 963882480913006620) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555816989) (lf 1080987069562355808) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 108863999754296) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 131955087138928) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 963883575726948392) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 14094426194) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 909818391442309158) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541129293831) (lf 3424599) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174537) (lf 112160386908184) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043708269824413548682) (lf 6863008549512073887796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132188991568) (lf 93467615510536) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301723147) (lf 878300893047848976) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620331187) (lf 109961632088092) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 48934106587207) (lf 119860189937728) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753999134904) (lf 101162317971476) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 117653515894824) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 12818907144) (lf 16980386013) (lf 16980386013)) (node (lf 1958111) (lf 127555966140476) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 918817896531165200) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 819754091852234796) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 101160975990840) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 103361341423676) (lf 155655)) (node (lf 1826977) (lf 837748699420786704) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 927843783054671916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080992019110461640) (lf 990896933999181884) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803498022609030) (lf 3539297) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128655344099466) (lf 900815593186639896) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929432590) (lf 981894682009878580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 74774039166984) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728588) (lf 1008913529116033048) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134702859493557) (lf 918829991964557340) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348761) (lf 138552156946556) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926889558125) (lf 11140792358) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715631349897) (lf 109964250529850) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064438813) (lf 112162400288808) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555800657) (lf 14965997588) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227907) (lf 115462277578826) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3260741) (lf 111057922883658) (lf 872488965)) (node (lf 2214797329) (lf 112163608985616) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147973) (lf 123158724870188) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314407980) (lf 990902975072010314) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 11745419407) (lf 900822190256504856) (lf 11745419407) (lf 11745419407)) (node (lf 1513271053890756624) (lf 109963377115190) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549813) (lf 134149814779916) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 927827290380304412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 963883583645859918) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 101167015591986) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361547) (lf 123158724870179) (lf 10537361547) (lf 10537361547)) (node (lf 139100905971869) (lf 113263120072744) (lf 139100905971869) (lf 139100905971869)) (node (lf 106994141370981130044981282) (lf 12617244732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 15570108504) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 6641530511643681980440) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 1008926169741606956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 122610311200856) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 927853683625541656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 927851486883987514) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 13556596756) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 107214061027372) (lf 5838675991) (lf 5838675991)) (node (lf 12416639157) (lf 1135019266753396764) (lf 12416639157) (lf 12416639157)) (node (lf 12839492374438441861148) (lf 8855401038958056620110) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 12348751928) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 981902379597906006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 1135020364117164072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1826904) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 846770195682263082) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3211609) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333122668064743462) (lf 1008889885857480728) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 121509793849541) (lf 837768491032854580) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990771) (lf 107761266884616) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 112163273441296) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 1008892084880736284) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 113263388508224) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 1044938474622779412) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346069) (lf 112163273736244) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260109995) (lf 138546786959400) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 1004423672310235144) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 111063828348996) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939724) (lf 702640711002193936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 112162266054700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 1044926379995160614) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 1044936275868319800) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 990895279363031100) (lf 1106053)) (node (lf 1826971) (lf 927820693310373904) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 13422297132) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 122608700489796) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 900818891721572376) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 927853685504589876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407238955417652) (lf 93467883945996) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 9731956873) (lf 85764860043292) (lf 9731956873) (lf 9731956873)) (node (lf 134153036538034) (lf 918833290499489820) (lf 134153036538034) (lf 134153036538034)) (node (lf 189122443157528) (lf 1080977173689270350) (lf 189122443157528) (lf 189122443157528)) (node (lf 68727329235005) (lf 134151559610406) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165338640520) (lf 13423370304) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 1008908577555300392) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 12819152934) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 13556875338) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 134148203937872) (lf 4630618117)) (node (lf 6509830161) (lf 1008916277358231568) (lf 6509830161) (lf 6509830161)) (node (lf 127556839325892) (lf 117661435084844) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584211051) (lf 14965997648) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559941) (lf 3178869) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 112160387104792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 963880283634581558) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 846753703007846412) (lf 16980549861) (lf 16980549861))) (node (node (lf 945853788618670227) (lf 107214061027368) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515577) (lf 112163609083932) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 1135020369486250062) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 111062620389426) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 131954818703472) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 131954818023464) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 14966882372) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 134155183489116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 8043483061248158040088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 1135030259721961516) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856946257) (lf 122610311331932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617462112403) (lf 1080976070956417048) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482309) (lf 1135017069743407162) (lf 16443482309) (lf 16443482309)) (node (lf 16577896633) (lf 14764703764) (lf 16577896633) (lf 16577896633))) (node (node (lf 10268893331) (lf 113262784528428) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 95660598984744) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 9298239990318203011150) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 134152767569976) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663780156267462668) (lf 1008926176385433690) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 1080983764853276712) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 15570108511) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8117396152626348228658) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098951421958) (lf 3359067) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32438747504683) (lf 810731499300421656) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960038027460) (lf 9297996781644673400884) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 9127526408) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 107212584583192) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 810733698323677212) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 138552156323904) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255135803) (lf 120952453726228) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 1080971125033140276) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 837768490630152232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053652125) (lf 14966423564) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 127556503011396) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 79167790317584) (lf 270359) (lf 270359)) (node (lf 112713432342661) (lf 1008905279020367916) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1099000916034355242) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 7748515319844572790844) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 107759387934788) (lf 1138823)) (node (lf 1564815) (lf 1134986279256424464) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 119852807749676) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 122608834707526) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 8043591147639215128600) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8781650092016033906830) (lf 1080976072835465268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 107761535320076) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715081) (lf 107212853215260) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 900822190524940316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 1080981571735781462) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 107763548586026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 119859854393408) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 13690732584) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 14966669354) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211529) (lf 14764703824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 134148204101712) (lf 13221601413)) (node (lf 15100813469) (lf 963882480107700240) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325832) (lf 138552156323884) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 115455096979538) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16107552912) (lf 1134990677303099416) (lf 16107552912) (lf 16107552912)) (node (lf 14698602707) (lf 8265105215404137693238) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 990868891083964428) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 113262784528424) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558569) (lf 1008916278163537948) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 1135024767532761174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 11946262578) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 119860459233370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 119860458373160) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 14966931530) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 828753596807315494) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (node (lf 126456052433063) (lf 810731499300388888) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410416439435) (lf 112163609231406) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 9126969352) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095555379332) (lf 878285499884830736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133602810945683) (lf 8855446045267516456984) (lf 133602810945683) (lf 133602810945683)) (node (lf 16376283332) (lf 9298167921729048674362) (lf 16376283332) (lf 16376283332)) (node (lf 16443580601) (lf 828760191729549332) (lf 16443580601) (lf 16443580601))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 4295327784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 9298240000213807661152) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056383) (lf 12617121852) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 1135039060579942512) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 1135039055815114792) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1826924) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 882806689282687032) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187370119) (lf 3277149) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532267569981440010) (lf 109961363685400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 963869282075672628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 134149546344456) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 878301993096364056) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 109961632120860) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 1080987063388209216) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 97867675353126) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092911641) (lf 112163273752630) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548349) (lf 927840484519739432) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 122604942393356) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 13288210502) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 112159850037264) (lf 221199) (lf 221199)) (node (lf 13758931077) (lf 109963377033260) (lf 13758931077) (lf 13758931077)) (node (lf 1621353597059760168) (lf 122607492595762) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522863) (lf 7748524327043827548220) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 909830486070214716) (lf 155653)) (node (lf 1319063) (lf 1080943082922639376) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 102258876825644) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388489) (lf 1004418177973239864) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 684626317392527492) (lf 3473761) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102266259726474) (lf 1008889885857513496) (lf 102266259726474) (lf 102266259726474)) (node (lf 61028331806791) (lf 112163609280564) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315699) (lf 74772696924168) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 927848735823216664) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447603) (lf 1008892084880769052) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108007568553951382) (lf 119860459274330) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 111061815083046) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210760) (lf 1080971125167358006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064504365) (lf 1135006070465789992) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 1826836) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 13288439878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3178821) (lf 990900775847395398) (lf 1597587)) (node (lf 2214830097) (lf 109960826978320) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 113263120072748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 122609103142986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 900819991233216536) (lf 11745452199) (lf 11745452199)) (node (lf 1513271053890756686) (lf 8855446060660679245876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662517) (lf 9395961868) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570224147) (lf 963877533110681628) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 1080987069293920352) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 127554758180906) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 113263121031246) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665309) (lf 131948912050216) (lf 103916399665309) (lf 103916399665309)) (node (lf 942181) (lf 12819300408) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 14093746258) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 4764852231) (lf 4764852231)) (node (lf 352291) (lf 9298239956233342550032) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 1008923970718318636) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284441139) (lf 1008916277895102488) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309182611) (lf 1080966172667019322) (lf 16309182611) (lf 16309182611)) (node (lf 2023607) (lf 12616957972) (lf 2023607) (lf 2023607))) (node (node (lf 10182836931263069331460) (lf 123158389325864) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638497305) (lf 981896879422521372) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 1135030265090900064) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 111063023042616) (lf 1007711) (lf 1007711))) (node (node (lf 51129237020685) (lf 138552156905596) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 981897974504865832) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 14093639762) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 91265371340838) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666164743) (lf 3490135) (lf 22541666164743) (lf 22541666164743)) (node (lf 57728185999399) (lf 927825091356852248) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 819754092523339828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194345) (lf 97865662087176) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239495) (lf 878301992559493136) (lf 3154239495) (lf 3154239495)) (node (lf 1089971177462849682) (lf 112160655343644) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254355) (lf 123158724870208) (lf 65426915254355) (lf 65426915254355)) (node (lf 135256306679992) (lf 891816085010481172) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393259) (lf 119852807585832) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 14966390792) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 12617351228) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228684) (lf 8264825971336519286800) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 178127595151426) (lf 837768490630152236) (lf 178127595151426) (lf 178127595151426)) (node (lf 15638257863) (lf 1004413778718703654) (lf 15638257863) (lf 15638257863)) (node (lf 3506473) (lf 990893079265935416) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 1098981670956695612) (lf 286727)) (node (lf 1269911) (lf 79169132527632) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 1008908577555300396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 105015977803836) (lf 1925227) (lf 1925227))) (node (node (lf 900803498022609028) (lf 3162467) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053944579064422538) (lf 918829991696121880) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 1008916279774150708) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329415221) (lf 9395404812) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10035389081661512728584) (lf 1080971123154092056) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1098981675520925874) (lf 6862999529118679597084) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 189122443157590) (lf 963883583377424462) (lf 189122443157590) (lf 189122443157590)) (node (lf 70926889492573) (lf 120957419880486) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 828750302635278472) (lf 112163273785402) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860077) (lf 1080963973643681832) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313297) (lf 127550328922132) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260675) (lf 13556711498) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1098989367538319434) (lf 1409359877)) (node (lf 4362346521) (lf 927851484065415184) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 131954818023468) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590572) (lf 1004423676739420234) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 918836588765986840) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 112162400370742) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7305757406889440149516) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 2953117731) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1008892084880932892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 981897982155374670) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 103366038880306) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 123158724870211) (lf 12550643867) (lf 12550643867)) (node (lf 103916332548252) (lf 117661166649384) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892581) (lf 14966816828) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 884824) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 702645109048705048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1080983764853276716) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 127550328922200) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 92487031319405306755432466) (lf 963882480644571160) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787653) (lf 981894682412531770) (lf 14832787653) (lf 14832787653)) (node (lf 16577781943) (lf 655380) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 13086752812) (lf 3691175955) (lf 3691175955)) (node (lf 12416639129) (lf 8265069172313467502620) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 8265123242996786741326) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 120958627840056) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 1008923977362178134) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 1080981565829988392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 14765514844) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 990885382684606506) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9739988966106397196292) (lf 3277145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920940896786378440712) (lf 1080947480969150488) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 112713566560397) (lf 900822192135553076) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 1080949679992406044) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254295) (lf 117661435084864) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615707) (lf 1044946171204288532) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346057) (lf 963877534721294388) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001260109979) (lf 112161863352360) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353229) (lf 1044909887320743944) (lf 16980353229) (lf 16980353229)) (node (lf 8658067553) (lf 13153992772) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282651873420) (lf 900805697044971536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1459221259480481796) (lf 927840484519739436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1099000915765919782) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 1098979471933669432) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 9003056046445689634876) (lf 1138821)) (node (lf 1237135) (lf 981863889644126224) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 13690732588) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 107758515585092) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 918833290231054360) (lf 59927477723149) (lf 59927477723149)) (node (lf 999912930287337614) (lf 963882482523619380) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675403390463279156) (lf 97865930522636) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 88520417976457) (lf 85766403620892) (lf 88520417976457) (lf 88520417976457)) (node (lf 134153036562613) (lf 9297969746852769595420) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794139) (lf 1135020369217814606) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 97867943788586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302635278472) (lf 13691805760) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 1080966172666970152) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 14966636582) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 134153975529546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 120953527566416) (lf 4630683653)) (node (lf 6510092321) (lf 1080973871396290576) (lf 6510092321) (lf 6510092321)) (node (lf 110514207752328) (lf 119860458373164) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211047) (lf 122610311200848) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740957921293) (lf 3195253) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174669969) (lf 963853888912883736) (lf 16174669969) (lf 16174669969)) (node (lf 12470404365078690807826) (lf 1008916279908368438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 990868890010124300) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496403) (lf 107214463729704) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558581) (lf 927851484870721564) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 981902380201885782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 11946033202) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627467) (lf 138551888470140) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429913244) (lf 138551887888424) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925351) (lf 13288333382) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 15570141288) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 8264843990133075312664) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 1135039055815114796) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722695761) (lf 134155384815724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 1135019266484961304) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259268) (lf 1008918479200059450) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577798329) (lf 15570108436) (lf 16577798329) (lf 16577798329))) (node (node (lf 10268893319) (lf 123158389325868) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 98959536521256) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853197) (lf 8265123247394833252438) (lf 14832853197) (lf 14832853197)) (node (lf 2056439) (lf 107764756545596) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 1135026965952036954) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 1135026961187029032) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 15571083368) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8560136024794692288562) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061028098951421956) (lf 3391835) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 32438613270539) (lf 819738698689380376) (lf 32438613270539) (lf 32438613270539)) (node (lf 990904631520952460) (lf 109963242897460) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 120955406614536) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 107212584615960) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 819740897712635932) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 981897974504865856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 7248412692) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945329673) (lf 1135014320561684532) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 98960341893160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 860288693293219852) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8657838145) (lf 13154222148) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 810727101253877776) (lf 270351) (lf 270351)) (node (lf 15369576645) (lf 1080962874132037676) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 1004410480989077554) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 8560172059089269456956) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1098986069003206724) (lf 1204359)) (node (lf 1826959) (lf 900818891184701456) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 123151745286188) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1004418178912763974) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3195245) (lf 10403029131) (lf 10403029131)) (node (lf 1351139265865949196) (lf 8264952076524132401176) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 62128917192783) (lf 1135019268364009524) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007283) (lf 108861046964236) (lf 2007283) (lf 2007283))) (node (node (lf 720655664502898824) (lf 109964250284060) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 918836589034422300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 1135024767264325718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 108863060230186) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 123158389325888) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 113254932676648) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 12819251250) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 15570108496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107761535877253) (lf 3195211) (lf 1098993765584666706) (lf 107761535877253)) (node (lf 10805780625) (lf 1008918476381487120) (lf 10805780625) (lf 10805780625)) (node (lf 127556839309448) (lf 963883575726948396) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175194347) (lf 122609640079442) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997286160605194) (lf 3449251) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16107552912) (lf 112163609051160) (lf 16107552912) (lf 16107552912)) (node (lf 16309215443) (lf 109963645550650) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 11140382740) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 117660831105064) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 1080973872201596956) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1008926176989413466) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 134152364916786) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 123158993305635) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 123158993305640) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1564752) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 846767996659007526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126455515504774) (lf 819738698689347608) (lf 126455515504774) (lf 126455515504774)) (node (lf 129206509461643) (lf 1008916279371497518) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577312605488510992464) (lf 74772159561736) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 107212047712272) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9298167903037351002136) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184259268) (lf 13691846720) (lf 134155184259268) (lf 134155184259268)) (node (lf 17248886969) (lf 891810587452260372) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429642899) (lf 107214061174830) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 13422133288) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733389981) (lf 122609640030271) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 115461338054716) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638221) (lf 684626310882066448) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 95661806960684) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 16376127604) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 9002893914660080746552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649227) (lf 112160386940952) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960037978252) (lf 981883680853590068) (lf 120960037978252) (lf 120960037978252)) (node (lf 16443662515) (lf 7231952413996934955016) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 107212584779800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 112160655376412) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1135030259721961536) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 101166210285606) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846089) (lf 927848737836482614) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026805) (lf 963869282075574312) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 122604942458892) (lf 778327) (lf 778327)) (node (lf 2105585) (lf 115462009143366) (lf 2105585) (lf 2105585))) (node (node (lf 778267) (lf 927820693310341136) (lf 778267) (lf 778267)) (node (lf 125907840311429) (lf 112162400288812) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175145191) (lf 1099000916571226162) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 8117459208518689669180) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 945859281344397372) (lf 548869)) (node (lf 1319055) (lf 1134986279256391696) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 109963645501484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241481) (lf 105015709204536) (lf 15638241481) (lf 15638241481))) (node (node (lf 900799099506311300) (lf 3490145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128655344124075) (lf 1080947480969183256) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535523106831) (lf 927851486481334324) (lf 44535523106831) (lf 44535523106831)) (node (lf 16309182643) (lf 74774039101448) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 963877532842246168) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 1080949679992438812) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 123158994157664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 11140726822) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107194376) (lf 1135014320695902262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064504349) (lf 100059853537320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 122608700391444) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 134153707094086) (lf 3195139) (lf 3195139)))) (node (node (node (lf 873778601320824964) (lf 3195205) (lf 945866979670638666) (lf 873778601320824964)) (node (lf 4362346525) (lf 112159850233872) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 117661166649388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 11745452175) (lf 918834389742698520) (lf 11745452175) (lf 11745452175)) (node (lf 1513262256791076880) (lf 9298167918430513791028) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 109961632284700) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1135030264822464608) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 11409391658) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85232590957988797898440714) (lf 117661167542358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021045) (lf 138546787123240) (lf 139100906021045) (lf 139100906021045)) (node (lf 942183) (lf 14966784056) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 134154512400466) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 702645107438092312) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 1080981565829988396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 30240126951443) (lf 1080973871933161496) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410953375891) (lf 1135009369000771642) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 13153894420) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 131954482479144) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1008918477186793500) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 1135039061183922288) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 12348686392) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1008919572671741992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 14966997074) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 990883183661350950) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3539287) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 963853888912687128) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 918834391621746740) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248952553) (lf 101164197019656) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723143) (lf 107212047908880) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376486105234) (lf 927827290380107804) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 48934106587159) (lf 131954818023488) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753999036600) (lf 103359462211604) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1253401) (lf 107214463828020) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 123151745122344) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 1004413776705437704) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445859000902036996286) (lf 134153036005436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084556) (lf 702640709391581200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 178125514752004) (lf 98960341893164) (lf 178125514752004) (lf 178125514752004)) (node (lf 15638257831) (lf 1004418176765280294) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 101162318168120) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 945859283089244220) (lf 155659)) (node (lf 1269903) (lf 109960826814480) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 1080966172666970156) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 1098983325056270396) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 6715425574329711493144) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 1080973873812209716) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329300533) (lf 76971182817292) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10035389081661512712200) (lf 1135014318682636312) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1098981675520925874) (lf 810733699129049116) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054346977304) (lf 981897981886939214) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329366109) (lf 127554489745446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971199107208) (lf 963877535123947578) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860061) (lf 102258876825640) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 14966161428) (lf 53332555735073) (lf 53332555735073)) (node (lf 3285391) (lf 120959835799626) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 115455969345616) (lf 4630585349)) (node (lf 6509830169) (lf 963880281084444688) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 138551887888428) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314358828) (lf 1099000918181838922) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 8264979098121896673304) (lf 16040452239) (lf 16040452239)) (node (lf 50033618214931) (lf 1008906378532094006) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 846753701128798220) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 4496654376) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1080949679992602652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 1008919579919646798) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 107764085456946) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 123158725681248) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198964) (lf 119860189937704) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925349) (lf 13154902084) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 16375513176) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 900805697581842456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1135026961187029036) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 14966161496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 92487031319406406267060242) (lf 981896879154085912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482323) (lf 1008916280176803898) (lf 16443482323) (lf 16443482323)) (node (lf 16577650871) (lf 14093533204) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175943) (lf 13423370284) (lf 3691175943) (lf 3691175943)) (node (lf 12416622745) (lf 8855446047466539712540) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977997) (lf 8855446074954330406990) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105583) (lf 127555697705016) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 1080981571400237142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 1135024762163740712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 14764728412) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 828760193340211250) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3293529) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333122668064743432) (lf 1134990677302902808) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 121509793849485) (lf 918836590645035060) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255348851) (lf 111059801817096) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 1134992876326158364) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 123158993305664) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 111057922768916) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 981891933230809140) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260044443) (lf 1008901980485435432) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738461) (lf 12818939916) (lf 14832738461) (lf 14832738461)) (node (lf 8658067521) (lf 115461874925636) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282853224588) (lf 918820095554453520) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13758963909) (lf 963869282075574316) (lf 13758963909) (lf 13758963909)) (node (lf 16577781927) (lf 860288695306485802) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 7305793462074738245692) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1098981670956924988) (lf 1204357)) (node (lf 1564823) (lf 1008885487811002384) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 113254932676652) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 122608700555332) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3260777) (lf 2885902347) (lf 2885902347)) (node (lf 1351112876580225036) (lf 7600869289869380583448) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998050958) (lf 981896881033134132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798452) (lf 101164465455116) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 878300893853155356) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 918834390011133980) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 981902379933450326) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 101166478721066) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165808427144) (lf 113262784528448) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738221912093) (lf 1135009369000722472) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471083827036192) (lf 12819185706) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490055) (lf 14093533264) (lf 3490055) (lf 3490055)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 1098999263142838352) (lf 9463472261)) (node (lf 10805813401) (lf 1135017066924834832) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 123158993305644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 14966161488) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1425552) (lf 1008889885857677336) (lf 1425552) (lf 1425552)) (node (lf 12470512451469747699730) (lf 1135017069474971702) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 945832894810177548) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496389) (lf 107214597963816) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772813353) (lf 963880281889751068) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 1008923977966157910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 115460666966066) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111115) (lf 113263389466702) (lf 14698111115) (lf 14698111115)) (node (lf 138551150149788) (lf 113263388508200) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990887) (lf 14966898758) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 134155988795496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 9297861658262689251352) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243915) (lf 6862999539014284247086) (lf 129206375243915) (lf 129206375243915)) (node (lf 70926084186193) (lf 76974940848136) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 918820095555379338) (lf 3539327) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816485367955) (lf 8265123213309972791320) (lf 102816485367955) (lf 102816485367955)) (node (lf 14765670596) (lf 1135019268766662714) (lf 14765670596) (lf 14765670596)) (node (lf 17248985321) (lf 884756) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282175639) (lf 131954482479148) (lf 12282175639) (lf 12282175639)) (node (lf 33539064422427) (lf 100059182366760) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353243) (lf 9298239994716249522262) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 108864268189756) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 1080987068958376032) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 1080987063388209192) (lf 614467) (lf 614467)) (node (lf 134155989721284) (lf 1564780) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473695) (lf 846777890921480248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 837753097467297816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 112162266153012) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 837755296490553372) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 1008919572671742016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 7248478228) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846101) (lf 107214598045750) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 109963242799144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1004410478438940684) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 134153572876356) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 79169132494864) (lf 778273) (lf 778273)) (node (lf 13490495621) (lf 1135006070465789996) (lf 13490495621) (lf 13490495621)) (node (lf 1621357445551800420) (lf 1004413779524010034) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408175) (lf 882808888305942588) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 909835983628353606) (lf 1597575)) (node (lf 8191210140627507527822) (lf 918833289694183440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 131948912050220) (lf 127007486173319) (lf 127007486173319)) (node (lf 1126030764498567338) (lf 122608834773062) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 8855247886883911794712) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 8265105214304626065460) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662517) (lf 111060070252556) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 112160655302684) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 7600896313666168111132) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1008926176720978010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 111062083518506) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107144219) (lf 131954482479168) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810925) (lf 117653516058664) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564941984) (lf 11946156082) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260681) (lf 884816) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 15100813465) (lf 1080976070419546128) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1008919572671741996) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1004423677276291154) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16107552912) (lf 927851484602286104) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 112162668806202) (lf 14430134419) (lf 14430134419)) (node (lf 2023667) (lf 11408850964) (lf 2023667) (lf 2023667))) (node (node (lf 10182836931263069331474) (lf 119859854393384) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772715033) (lf 1135017067730141212) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1080983771027472474) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 103366441533496) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069845) (lf 123158993305667) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 131955086458920) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 778320) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 891803991590617126) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 126456052375686) (lf 83567179005976) (lf 126456052375686) (lf 126456052375686)) (node (lf 129207314768011) (lf 1080973873409556526) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242064) (lf 74774038609928) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 107212047745040) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 85764860084252) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376365252) (lf 113263120072768) (lf 16376365252) (lf 16376365252)) (node (lf 140753999134952) (lf 945853783786012692) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12282159239) (lf 109964250431534) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 13690568744) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 14965997631) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 12617187388) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682637) (lf 684626312492679184) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 109962840096812) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 16375513183) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 891813886658396216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167055019) (lf 927825091356885016) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 1008905279020466228) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 828737103596027912) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 109961363611672) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 927827290380140572) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116066455) (lf 1135039055815114816) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 103365233573926) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 963877534855512118) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 981883680853491752) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1099000914021089292) (lf 778319) (lf 778319)) (node (lf 2105569) (lf 13288276038) (lf 2105569) (lf 2105569))) (node (node (lf 188431) (lf 963849490866176016) (lf 188431) (lf 188431)) (node (lf 15369543813) (lf 963870381587218476) (lf 15369543813) (lf 15369543813)) (node (lf 132506789404873) (lf 1004411580903374904) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195187) (lf 891816087560699964) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p37362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c23345018b0a1402281c5850a054686320904e8a7b160c29e45398b0614e229bc5830a6d14ee2c1853aa0930f7c824459b8b02166a2ccc5810b31167e2c0859ea3030f748c0517d869a45f2845c585211542461e19090a33f220c3e2c8bd0f8946762c58f46a1e317c487847d58faa08028cdc03507d946660a19197a2420fb28cac12307d51ff63fe88bf232722cc34a47e1917a1f828b5c15922d6063a432c88910c9201e45e8806a323014c10f518f8d2a46361f6918b905a22e28c4c12107d5461e3df88b8a30b014c07b825ca307013c02d8438a303016c2f884288deb1bec37a82e881ef03dc0798026a2ff16e400f825ca2fb0f0c3628157065945ee2bc87750b2516762b1859ca2f345cc334514fa2f2453c530833d1711453e1a3914e8e671be42af8732a2f32ac4655833f173145de0db80eb043d1f4641187d0a2cf08d48b3517584fe0dca2cbc5790b2d45ce31f863d0b8145c61568665057145be3a687550e5d0fae1e98035028244841f5516d87c20f6c26d516b8b0a41448ab86cb0a0d45a63bc90bf22aa17028b3c5790eea164c866904ca2cb0f7c30e85c0a2c716e400f825e86eb0f041ba5161847e16728afc019003e02128aed15522ad456e00e8084a2b31d3c39a5157809e097a8aac5ef0bd61d9a165c2470595454e11b818ca2a31bec1ba50bf8ef242fa8a7caa506762ac28a6c5db0086452e2fd914980e21e8644c887d0f41065611e8194a28f24ec4828347132d4516197815702be02228a1c5e704b5450606f82a286ef0f041bb513f87821bec1bb513d8c3a02ac145513b8b9217ea89cc64b0c8e170289bc4e30a2144d6122809304f116863c085a0a26728ac59980b518451e161498784a26341a43d2512f8eaa1d2c3734d3f9a7e351c2a08d42a25b1dac38d512b82b21412894c3c10cf219f41bc43e980660fa2893c203041a063a3c2c5cd0c220f4c122809300661e12416c87d10594496101820d03291efe43e87bea247199c3328766a24320bc3e0c8150f81447e2da85b70e0d41462f89050a23b18e41df80df054122a646288c711510f363b683b9046a0e641e6511b8ede0f2a88cc5790ee2128c2ca511787a60fa62e683e8a22b024c85151138b961c4431651118ce604840a082cb22061ee2887c0db0eee1d9a886c3dd0b0e1614214510b8daa1b743b3510982ea0502883c2b3014a03ec2325105813209da881c8bf0ff9440661b86251a8943fe11e90fd81e2047287dcf4104c63c0280ecf750b963dda0cbc1972036173c81d41978b96173480e4193832608140cb50f98262132a18dc3bd063543de01783e900da43d63cd8826a1930ee486450f3805e0fa2878c05b21df0ab412e50ed863e4142875c0a108c543a60d781ab08c5439e2c29057004e06a410f4a398946127451c50e5902e1fd646887f4a1c7082410d811ca1c3220486fc8c70f9543763b885790c6e122c33088a7914e210a06dc6f70dea170206bc0d7002a036a86dc0a108c943660fd810aa1af067c28f50d58c72198224bc58701f6125a869c0a108cd434637e84c10a71433e2bc823521921654866c81f110f222444350cb877a0cec864c235079d431e1de824b0c720a8c0ff831ca18b08f40c750c38de606941ac50c187821c0c85fc63d0ecd42f62c085650b3942ee2c183c10e0a1d9a85cc6010dbd42de354873283df1a1c09882e483db07b410181eea14316ac850862ca16b0bdc0908142a1670d1c19f8caca163177c023840ca15f029c2dc85b5051a06c4013479b91821e6a856c29f0dd303fc15d46e58dd21d3437250ab83c60362854c7790e5d429e37c872e90c3218446887c2a14b1c3c31650a38056041405d43e587a60f92850c89b117e223284fc70f0d2d42763078628a13700dc08b80d487db0f4c1f650998c220a4c3145097846e064284ac3e90c5a424e414889f9176227a08ac1dd022a03423f3c7110d2d1e3e3c788b70d2d1e1613c87e70f0a20941f650918d9e058c196508f8b9e00d41f6508d8246050a845c6cf02c61412844c2290402164c3e988d110fd1ef645287bca10f080443a88c70fa920ee41d88bf0f49421636886d70ecd420e01d8400a1030714060507f8df214e2046c09f01a1022e0468013011541f62c085a0a0eb0f7c83a507b8bce41e6192862f80ae097a315c62f0b4618aa83bc60f0c5941d630e80ab08c941b638183728fbb17ec83687dc892f193424b50738b0e193424d47399e3e0a447ac47378e6e1d2c39c506580b2009a003c00700064192838c587092d20e643e8838908321043f348a791a2229a837c8bf107520c63c28830a0db22fc449506b8c22183c78f5069917e1f9a833c833107922560ac821e90b71e3c42d47898f122252419c789106541963078448a0c71e4c3f650619076210645f889a8fbf23043ef47938f26210282fc8bf0fb91fa645d87e8a0bb17742fd505b910a1ece45687b2a0b308e406481e6a0af05740b08026a0ab057c0ad8026a0a705540a98026a0a3016c12f504f8b06113424b504d87720f32825c157032941260d581af08cd411e00f85b904c10bc6176904905e23d9a176d04705f60bb479e42f185e23cb2824cf3f208f3d4c17a8f2aa08b341c2518a2aa087014c02b821e87cf0f4c1f35041a082410c0158e8ca087396c820c02d0062395a81fc2350795) (ReplayFast.packedGroup 6 0x1db42ca50d5910a22943d9887f0fea037c31c90d5118a099c086523d873648f292fc19d24bb1bbc1ad525b8f02167a44ac585112949663b79257a09a495638e925391222062928c27306b5493e1f7843ca49b468422680f901ea14dc261802689ef218c27b51cb8ef6472a3d3c7890f4d1f5e3d687d6a4971be48fcc1af23f1476e11a91daa39b473432f519f8b2e467c0c25249819e079a923d05b0b2d49163fa87aea4870f2c8e48184a4834154197523f8a8e477291ec2270a8e48ca91dc7050a7948e6124831ca3bb08a425180b52232477444281fb0f66042a91bc4bb0a7948d635e815109ed48ce25191daa463055c196522fa09a478c085522da3a2197a915c7d1119948a60d286f306b51a86350872ea44f0fbc21a5225834a147a8f2c56f23c9488e1f78476a443081c10a818ea43f055c197521d8bce486290dc44d08e54866027825ca42f0a241bc51b3a366165286cd0d903a148563218668a427179c12e521182960612907c76f209948360d7853aa4170fbc26f52098be2109a903c569240b08ec2cd5203841e0472900c19f0a8a47fe376851ea3fb08ec2b2859aa3f7205446551f9889a14ea8fbc08321fd159e2b38598a3bb08a48ee51f5846e079a8f9c44d092d47c622691ef83721c1429d51ed881e1252331c40f09321d74283465d8cc61cf432e51eb844e47a63b9904ca3cf090483e51e587de11f28f1c7b5103d472e2b591ca853b413414e91e18fe620728efc7752099477688c90e1a1c207428edc775209a47668668594a3af229433051d5833a07428e9c0a101b1474641088b0a39f09042cf51cda382165a8e5c23b0b3d47263e3881ea38f078c2cf51c5a31e021a8e1c5952383221c45751bf90861eba8dec63b054546ee2f39156a37304343dbc7b70cc146de376851ca36b194416051b38e3a46c64488880a35f44648d6d05b021946ae11f907ca353055c0c8518f8096013410f51778f221f4a8bac10b0cbe1ede3db88b0a28b190424c51418036021288dc6251ea144562e7918ea22308dc0c75109818e009a883c6410cd144162078506a1ef1bb445b50f381c2043286ec1630d9e422c25e833102620b9a86bc76d0a8e164a409c8131115433e4068358a19704c434382e6a17f1c6c2e5871ca11315e4844509587a6425285cc3c3228942de1239110a16b0f4c87b50a587be441a84fc02d221142060189080a07f172c84f48d78b96429246ac3b9219d234e24e90dc8b3b16042ce48d18b0645da467c3c522e9231e37b90be918b0efc8a048c18772446a45fc3d321e522f6309910491770a4c88a48b78af6435a456c7752195045601b8114915700d485a48898d8242e243ec777216d0f3e1dc83ce85430efc1504279848a09e213dc24504f509de12282768b2b15e42ca440787aa101a206c3d508190c761de831c84a3090c128424f8486093a126c2430499094e121825285470efc151444987ae1122167c247059d0b3612382cc8593091c1644877877240fa1e5c3b907950f261dc83c8878f0ee41e34823806a0f9a25bc3d9096d10261ea840888170f5420544b387b212ca25ac3d90969146e2bd851a8a3f15ec28f44898afe12223cbc8230f2d208641188209027208c40947fb90461fea3dbc8230f6d080644482008093222402447cf91121f3a423c889108d205644488768f6b22243da47c791121f1a008c81500211eb640a87ac8f4720543d1479190fa1e42437c87d10dd214e43e88528f5721f43d5485d90fa2172452c8ad1155211645688448fe722b43f947e3915a1f8a400c8bd1001218e45e88629123231c4624875918e21d2407c8c7101d1fc646387f08fb323443ec479591a21e52439c8d110e5210e4688842901b2344406480391a2200a447c8a5116d21ee452887a90db229443641a79176069a427c8bb109d20fe45d883e90d72304435484d918221322d5c8bf0b551e0e45f878290af22fc42b474991ae1d22446c8d30e911f6e46a87488fb3233c3a445ab911a16aa3ebc8910b551f4e44785aa84031f6410047c98fae08023cbc7db04011e563e98200834f1f240d340498f2e0122008c79500211e463c880108f1b1e34008478b8f1600423c3c78700211e0e3c180108f9708a42bc85951102231c3e5819d039e2314377871b10fe234440682f706b1469e23e846686b30eec1ac435b87760d6a290c57b0a4114762bd851c89e315f427844f58afa13d227cc57d09f113ce2be84f289ef15f427b448b8afe122a223c3d7088d112e1eb844a888b0f5c22244b987b212e22c9c5790b2545ee11a917aa0ff160c83f45a18b0216828b0c58122c145663ab9158a2571614895515187824542876c5f121d944661199118a34b1dd486450e987be43a2875c3df21d543e634390f8a1a70f7c869508f87a6423a8d1c23b2179430e1dd90c2a1b70f7c86d50b187aa42c2841c3db210543462c190d0a0db0f0483642b3878a0aca24dc587093510061ed84008a6b160c29a446987be11a2231c3df08c511861ef8460892b161c24a44938b0e124a24cc58709310cae1e1832a865f0f0c197433187860cc21bcc3c106f10dce1e0837286e30f041b844cb87c2132a213c3dd084d14262c285088a0f161428345058b0a1412196c3c3065910a61ee8428884b0f74212442187ba1082211c3dd084511961ef846488cf)) (q (ReplayFast.packedGroup 6 0x370e9e38daf1ade4ea41758dc31bba0c246c08e451b0236a49bc8d971bae1844148803507820fb441788290f82227c0a1862d038e0e6c1c793451b99370e6eb93811b8619c49e38d6f27520bac6d78d8107824f2434b87090fce40fc6d493851b994ea69c083c107860b84171811f0cfa4ea41e083ad03c613729d4cddd1b8636bc6c08da927964ea46eb53cb8eb61d4c39853a9806a0f0417f87110fce31cc64188b907024ea29e4c8b9105a423a9e3cdaf278b17346eb53c3802e008406a4e45823e39129e0c017004203629dfc04127614ef644786948fcf19c43f353638c22235a6c9c7650ea6364c9b153bb80de1e842fc53b98ca20ae29dbc5db0bf1419e8338448a76b048c0a04e4582460f041e1938105d219f472253b38ce21a529d8c02f07da43d403753af82ce0faa41cc8390fa544ee413878922754d861e282b696e34d845b853ad812602ea146c3c1078a1874055828ca72718442d54d93a726364a9d5c01308014ea63df8142a74f184c22453a582420bdc9d29187213d4e962e382f726c94e8e20685a7096d4e8625b939f90b620da9cdc75307861d849cd539d8afe03a4100539b86a24e6635886dea72f1d6c10884d109a614e29cac5f100b609829c9c3c3078a450a9c8c6090dbd4e3e94381cea71b05f4038538b8a46434a9c4c051084d4e1e04c861308954e160f183b2a7070e3c6025363878a4d8a9c0c3c107864dfe098868705d14df6218937b807210029bcc3c1078a4dba9bbc14126eb461c34a5373870231ca9b8cb0f161a0e0c58a536f813e0a129b6c5db26d7010c20653698cea049c25b536782ee050254dca9d1536150455053658ce61a529b1c66905714d869b0833b067e2a429b0ca5b067a2dd29afc7530ec21b7a9aec2170412063a9adc34f03214d661e183c5009e09629abc6390cbd4d561ca88c0a6a70eec37787d8a6a30e0c0a886bd058a0cd418d88c11006205a917c231245d4d3e9a793511a221284519535189461274516534f946a344c24f8d24a6972c44648838f18d949b6342926c8e3b1bbc38e53478baa420a8e7c781239d4d169a28b19269631ac35b9346a69b083429e534ba68a2c641ce8c04a69305640c75347998e0e8c60253458ade32fa96cc5410dda1db4114926307424b629a1c0a5013611da972c23301c24b942cb41eb819a08e40f55341a1ea0f9a832c21f2636419299fc1b90e0a14e299ec7770d521b8a96dc76d25b54cee07580ed004d4ce60d581a9266f01f403b8026a3c7478c1e74359833a1bbc1ac53358eda15042ca53338efe41f2942c233093e4a12998c6bd02a20c7292fc3a304e6497a997c54703a120464038810a65b127453f532b9d0205d47715329893a2cf2870c229033e150c8708592a20344046a14c4fa652313c2a18b08a65315042a38b02a64f1894390532582c614228cfc22f233d4c8e2a08a56a3671bb48d95321845e061298fc22f24212ffe0a4814b17fd4c762da828aa63704bc095821ea63312ec280531795aa151c5284cd98dde1bb466c5315835a0e940f25313845a0e543b7834307954c461e081ad043d4c3e0d68376a61b06bc229853aa61715bc06783fb08f9442611b9109031d4c262b7924925c6009a983c7710c4a1bb42a0871c89ef054435e84f710354aa614486452551462e32680fb09311a468c58690a5a70544969530586b64bfc8265303846a477e139837f0de606948ef930186b64bfe4078818a56b4ad41f651e1a3c20a6a3f7c63906fe09cc14d87ef0fe61fd440e82a103ea47a297ed0e5054144fe1d4913ea5f708d48ef52f98de60694406835aa497156c92552f7835a454286cc2250f6a1f3c86c52f581c2089424f926320b7416c08547c98f92042a979c03701a14bc625d8504a5cf4b9c0d982e084a3010412852ef8986135a973c1ef25ce0b8a976c61b05154bae09c8223039d4ba6376871ca5cf1a1429c52e5891221164228884a5c706a40f350c3858a430a970c80d21854b7e0b18506a5bb056428352db8b264b668d8871aa3671db48d952d789761d5429c52d587c20f7c29b51098ade08340aa815323ea492488452d38d7a0c6a968c44d25994b3e0d9821ea37f46fc08652cd8e961d3c965c53b2593083c83852c7a4560742962c2690cc11f2e2a387caa587056488252c1841e14ea95fc4bb21154af601983ed257702ec95cc7ad105d4ade3a1871ca56b17ec959c789104d496e11d925aa4df0f0493752b1a31e0212957d1b10b254ab61cb9288a5571f1440d83cea553187483852a78bda109a952c2410b414a8e25684daa5431e042cc529f889a166c2cc82030e9614ea94ec3ef08e94a6e40a819f0dda0804273851ca533414421d52978482167294ac2410b354a4e285814b0b2e13cc4318882a5231de439a528f881e10ca946d13d08e54a2e43a8880a17b08ec3c090bca51341340e892878f9e207a942c0e102154a0e2b6847c9dcf07147735281847201f401381a903c949fe12a82dd004d49f60d681e8a4f70324873525d833a497293cc1a90356009a92ec38f24b949de10f832905651f263d987c8a27f06b489f52758806122a939c62d24e31eb4451526f8dfe0dd4936c6810ecd49ae31d82a0a4d31c0c1bb5267897614e43aa85048b3b1dec2ce517581be18e48ba5265833a0e040e8520f8736483a931c54724c3) (q (ReplayFast.packedGroup 6 0x19a42c085831c8638c432a858b1ab11f2600684d31c9651cc71484d11c7a145ca2b84031aba1f247194d5da8e638a41f794508f93160c2c384811a591bc60919380801b00346c244eb90ae12da220c4e326d100366d9800d1b9613ac2204307860e0b92275d4190b9200d41f6882b10da13aca2b451b893a3092275d1371b8d1106a2b8dcb001a36cc2e4803507da20ac436882510ae37046d081210882133c6e8858b0a2511066e384e3288510362c28583008b19ec265400d9b2a13aca2b84030b0a160c2fa8167001a19ec2658017009e4ff2006cdb30b9200d41f688270f120034a2c85f6801b003471986551c9d0036a2b84030b0217d4277800d0a16138c71f84332916341c2b78b3a801b13bc6ca84eb009e36cca2b84030b0216142fa800d08663462006c5c9006a0fb4413878902e220944189459080e103402284d7001a059c1ea85850b0617d42fb8637093a1dc42ca887f1102210c44884890a36022468b80370d621104644856f02722cda28dc4030865110634585810b0a082c1098583088216ac37886a91a7615d4896837b03c913be29f84d689d713ac6e581751ac913ae1058219031e515c20185f5087236cc2e4803507da20bc3d187c1104a36543a885810b0a1d7c2c1858715822b0c55f8ac511fe1014a498d6b09d6047c09181211bf219f437386b1275113ae20283d50aee04f4a1087830452067c22184eb1abe35a471e806d09de127c05887c889d715dc27584e31aba421c28d4d6b841608640c78581158a161c55f85831586161401a83ed105e1e8c3e0868b099e19ec2658d6b023e01b41f5813d0d52127c96c8ac8a92716142c1853f0a86135c09e867b023e132aa48cae7093a2baaa47c037009e51d2a14c7630ea216042c383ef28522ceaa46cb4107de2cd2a45c50b02721ac464654898042005c06854578b0a161ca2b53ed8ade079a9b3c12326cd183688182470b560b3430693eca90f00dc08b8086a90b132c26d5483863e0b9400e93c8a90300e4a26547f8d520edaa3ec79b0f7551ee414889f0c4d51662c2858728b151e604f8288a8a338cca288e1ea8ef16142c393f8a8eb045c04254738b06161c23690eaa8e3224c2fb546f8b0e390c7188e271c3a19542408d12a8db20c48585393848a17149c9546b868651a60c09467a3920f2aa32c82f0f5a4eb2a31c4812889518695983eca8bf50dc6db545d8bba0104133824ea8b717241f654598bba176ca2bcd95230236daa2acb5b28a708d43ba83cf219a45ea258c783096216aaa28c5830b0e1204687544f895e10143c15247893e03841199247021951360278088a2b7005c8ad544b8b021614a24cd19093a346aa23c46f21d5511602385df0815510e33a84b6a8831e2c41fc83f279550fe6a28571168d50f641283e4a877078c39854378b0a161ca1b478f8f1e20aaa1cc58b090234baa1bc051085a108a9b1c29326c550d62c285830b0e118c2308021286716ec2655431a64a20baa17c5830b0e50b6055861d08d150ae33e82e6a85319a4991542788d6136aa12c01b01a1508e24e8ad2a843038c0738782a83f1d443af86dea83b224438c541ba4a61c6254dc5810b062a6aa0ac6a9282950662c2858321f1505e2c285830b0e108421185b5003611a2a0ac7590ea21cbaa09c35d075950460a091870d2d2b6639a830b0e5d294e529941115ae151c56c54118a86151456e540f8d522a82935c0e924d550362c285831a6a150469d540b845250268e08594a5fb21ac41350c98eea4324074863b25f928ee2c28a3b0b0a161ca04849f1a5550262c085851a6d501e24e8d2aa80b475c1e754038ee2128c88c91c1a3821982a00c7730791475e8eb881ca6ab08d43ba86ed0a820e549aa93ffa4a61c6a9fec43301114fee18f8350a1f30f8487c53f980a2108a9fbc76d0e414fd604182c0a6531c140dc8376a4af1dbc3769256a413016c9045151874e4542991d3291669294e529932314a94fce3be86e6a7e34acc2fc52038406480a9f7c24126654fb61a9828aa7d7011c12753e98bce4f229f3c2a504b94f962f28424a7c71ef43d453e185ce16ec14553df86ba44f29eec7570a694f6e3be93d98dbe4f5e3ae8668a7ab0d7414553d38df214d29e8c61d08cd4f3e04a80baa79b06bc29e53cb812a183c224508d8bb6010c20547e785fe1f9c0e188b90f7e423289ac611052644d29e4c31f04bd4f1e2ee8250a78b176c2fd53a9863e0b92992c7c102814a2635a87309c8b1b3c9924dc38d620c4a6ced20f0f2a205a631c2272511315e0ba807096e70e0c5f343559b8636746d78d6f1c8a4ea46c08da905e6364c1e083c3078a4de46cb835518ae318c1258b72a7534ea46c048a1911e22829d4c2eb1b52367418993a9037a00d409081430f721ef4881882b26f2365c1aa82cd0b4a0fb29c5c46f27154ea66d493791b2e0d549d486b707824f14592839916314f161e083970746331a9d4c3c115ee301435b938587363042722cdc31b3a36bc7228da51b024e1401a812107820f0c1d693a9037a20bc3e0813d02ce0d429d4d1171bad4e161e082eb061636046ee8121006a19cc9d488b90f7e050c0de938507654ea62e7803507821a5c38483b3037a46629c2cddd0ce6173c01a82eb0e12463434b4e45a78a39129c0c517097139166c08d9d02420bbc1f581771b91) (ReplayFast.packedGroup 6 0x563e00c802301b151a61a19468ab1b0e8457c558b89825272ac4c1b9076551a611694688d4b1d5c3ae84bd0d4a1a22a34c139072651a2ac3c4bd2b0b141428081610849560e1f083dd0a0156061f086870b8123d647a85c092ab25542e0557f83b20362abec2d5065955ee0ab834d032955e617f8faeaaef0bdc79c55758e9e1d7434f834b0dc555ce34384daaae3415c283556f897a44aaab6c4bd0a0155ae25e908aaad308fc2d05567835e079a4f5c22913d555960518288aac714f41068508a4571bb40cf871b2456073a3eac80f0fa955862b7847caabf1db48cf555d87362c12aadc021003a03f2aacc2d1212152ae0b18330a7ef1624a5552afa55e4fda27ac15109e9555e3a7875d0dbd284e251849d142555567d08ecd05ee3cd2aa9c89127ed55460288494aa9f080c29c554d8472513aaa5c54707365382a9fc49d045e54faaa4c5610b31551e16891508f0f1e6c3c35545845247561c591d4a3b31dd48ec8876aa871dc42cb554182920602a6fc80706394ede02194df276d54fe3b886590b2d1ae61fa86b90bad54f6207864eaa771dbc9215467845a04e41c99467030554e6096821eaa6f14fc2395535824612daa99c163065d4fae2ef93eaaa63089ca97c39b118154b643a8818aa5712745b35289833e4b1c974417f827205fa0f9c35d0621074e0e981f103a9061e3ab874f2511060e0c381f3030554a60fc81ceaa4f048484f47cb8eda1f2aa92d2b307c9548e2b7847aaa430d741d9551f83c60eda4feca0513fa547624e8a02aa3729b45d2833d171954662708164a48708b4921551785ee3afaa8acf871d920bdc79854f1813a53c2a89d0cb066154460268508aa1f1894679550d8c4a342aa85c55b0e5d542669295078a16346aa82c1b906f1540e02d825caa0318945e054dd8eae1d3ca6e54ff86be0b9a3e6c8010f9953f62aa84bb09a953ee2678500a9f3005400d8088a9ef013c0268330a84b004ca1254f59036200418154f386862d6aa78c1d701a153be8499116a9db062428354eb813a075c06c53ada95244c49d654e986c60a2aa73c18103f2072aa72c1e301ad538e2b6857101ad53868bd90cd10ed537e3d0806ea9bb158c39740c1a636132a05ecb6714b2142c5b140038182000c05e54db885e01449f254d9893e3102a6bc1ad06e9535623790daa9a7307424e8c168cb3221445286589823534c1ca837d1821534e6028389184153465ad8b6b07062d62a67c09f01a9533661d8c0907063052a65c23903c92e3e5d3838d171d532601a94c78ce64452a62c0510849530e5ed839917495306339812105994fc69f883eca97f2e9c1d18ae0a97b050c00780bea9772dac56f839b16b54cbe00d8288a56b172495a50958b9a42523f3c5cb0fcd46ce2a091b2a5cb127c97253278ed64c9a8e3c229265d08ee11d91c68f970e243e5515da6b2457285bc2f7216d42961e290a4a8df04b4a3754438452510a71ac5431c6952e608b92f2a33717248cd54b780660fb29cec3bf273949262b79248a47f0e8c91f5233846648caa54c29329514f1e13393c686b30e3c1ac54b58ac2166a986c55d2619483e113920ea4c708a493151f98aba47e2467c703119d0fa61e983e8917b091445e48778eea21daa59c0f1228952c61d794af876e06b41bc54ad8b9222fa8e9c03b08da474aa55cbb7093e2ef2a54c0930c2209daa53c5cf07d952962918466a5bf1b3c96f54a38bc2178c3b353e78bce4f9a9bec5d326f952862e99082a93f1564a4f48458aa6496a245c595108a122aa4fc4bb293928c668f8a31093e343aa4ec1af0a71526e106820503cd526630a8468a92f17a4212549580aa087aa49c4a31a11522e76882f31e7151ce11c80ed043d46468aa825f02aa4642a37c2130422514693682e6a89f161c078821ea89708b40c054438a86164a483c9070b8150e632285c0a53f153c94f54298eae41c2956c2290eea4ab246ac77511a95086312876b0cbd4ff607084a10c6e122a9c0c09f05154b663a787570e5d4b3e3bb86dea4cb08f446893371ca7160c9674e4f8472033487e4e4b8d621b9271fc637280538d60cf8df29c5b08a40e74e258466127c99a4df3845207426b5c22724c9357644588212349352e717942f1be528ee2c085831a3e2ce42a38d228f930bdc6d0400da8ae0f5410582130b06161c00684d10f9228ec6be8e3d1b0a00c426981e71c9607146a58d5d1ad638a4a1784631be2023c7278245052602fc5a28b41289e1e926b5c5171689352e6c28e4b038a17d4a148e32947700342698dd128ae1f2400685810b0a082c109853f1476138c6a581e71aba34dc2c285830a8634d26aec5851685352e271853f0b0a082c1098d5d03ce352a6aec4e30b0216142c183ef1a2e150c68c4d4b87de2cda51dc00d09a2371a3e4c00d09a2515c2c085870bea51cc26987c91a964d1c6ae8a3b1c4e50e47184d678a822b5251dc4d109a64d1c6ae8d8528e616142c184e31ace28ec6b58e249acf08642c2820b031e38b46b38175159938b62c285831ad7145c69a4d5d9c7e138c201843b1c6a28ee08b8a3a9a9751cc3b187510b0a161c2fa86691aba38d471f8e2d1ca6195424084e31a9535766ae83ef0ec61d442fa8669080616142c3946f09c6145c686944b1c4935762c285831aba138c6afc3ef1a2d35763b187510bea)))) (q (q (ReplayFast.packedGroup 6 0x3c42939c293052a3c62898c2932ce9061e0c3870901fe1d5c3a786ab0e620ae4182829f05524104b44968d2262395c73d8e630b9649ca898c2eb2d1e59e4a5491310fda3b34a6e8f34ad075a0c72b56799e2a3afcb3c8f28ad1f0bac7468eab2cf23a52b46cea51f5e172c9398f22ad173c8c1498ea4ad131c241758fad1cf23b5c79d8fb92cf304843399678ad0f3a841498f20ad0b5a045df56838526398aa95d52b16c15a065de849d176d44c645d9131295159fe0a584f2ab8f571c73c4cc397562ec424e8bb296432c84661567da3a258f2b3dcb9916ba0e5c5715641ac8247a2ae5d5cb158d590eb218d08ac834744b2053a781324e9ab3cd09f230e1a4ab3bcb23183d45de0239176aceb3a9c1338e909f633ec41338f0c97732ee42858a62830f061c3b1c7650eae1d8c3ae91232c9f1adc3ae92ceab933e441338f04ab8f3c441338fb4a98f01040218f028baf00bca6341878eae1d3c0c385d70d4b1cc426987348baf1adc0c383db0bae1d5c3a7875d0e5e133437183052b92593a0c3c74f0eae571c35583ab0bae061c3a7875d0dc60c14aeb95d92b1e10d415c864d22721a94b064f0f9e1e39dc73082651ccd3c3eb3a826904c63c3ab3acefd04ce3d3ab38c5cd0b923ed2b27d139057157fe2f5825caa4f193415c50ef8bd643baa6ec7bf2a4d477e01791148baf061c1fa81870c0e175a545ce691ec6099c77f46b5958a29ec5588aab1516477c56146a3958a23545584187abae53740c383ab2b1e57fc35a86a2abff53743ab875d0eca1d8c89192ce830f268c0c351698eca1d5c3b1875d22fe45a20c3c7570e9e1cc40c386a38d4645caaa2c3812c9d5376a6e80af0eae1d3c318875d0572193435586e3069e4d4c398872f259e0ccc52a95ff06f614fc2fa85572ce2337461183c7103e1f3cb2493231c6a55146665673983e23546285671ace2341ca04c771281159c667388d51a4959beb358f46acdb33741a38abcacd739c41318f06acd319148699604accf598473856658d564b3ab31cf2504ce3be2b30cf9d04ce3c1ab2fc74f0eba58e2b2eced102e63d2ab2dc03324e5596601a9114acaf00c4939c6110526024c93980baacab173480e4cc399862cb2aebc7570e9e56c635b95b08baf1ad42eb4b1b96362c9c609838b1979295652a95d695b31d5c3a78ad8aca71dc48e051d78ee6475c8f556518fea49aa661ccc3071630720c6c23d2c56063258dcb1b072e0e046034b1b95f60dfc58d564f833a318aaffc7570e9e0e9cae355d7abfe575ab26c381072e3022b18c38b197d2c8eb188b0706fe2c8ab25c235045a2b12b24cb3b1ad6333a716c19f0a8638b266fcce519be339ab23c481134957263ab875d2b9159163b983ceac87127468056418ee6197a66fc49d19bd47363b891cc85371fc414d563f846a58be3ba8597219a4bea590d62f16420dfc582563d8ee6196ab1dc6ab0dc158e635586e2ac6f113424a56358ee6196cb19d1d123d158c61cb8381181d58be1cb8381181958b606280cb20a958ae1028215023958a61ee83db08692956aff822d044e2952b13c13109b55896376819f0a8a1472b09c7570362584c1bc4813a4c6204c92e560ba5e215d2ac8c1b32c1554f62f4953caadf55bcac8562385ca16fc8295621841a08540569052ac3f155c397561d893e337ab0dc38707122cc20eac13903a9586611a85968aa315443975617894633c2b0ac76d0915539e111813929cd57ee2aa9484ab371d74acd94389fc7104c02e4e859d0a57ec7f146a18eae1d3c35055638eae1d74ab155cbab962b12a7fc7650ec61d74198821f29fe584e3b28763025254e2b08c7730795583e1c18b1aac1b17a4214560b898614f2b04ced705ee3ceab03c67d05c958160788494ac0703b402e5601897e1412affc235045208bc52655fd8aea133429e55fb82e63bc2afcc5e9084157de076815f00b932ce0a58149196555c6ac19570abeb0df41c983951649575e55b8223165956ee33e95d683ab0e4cadd928703a933ae6788cef093a33aaaf9c5451a791ace35992d8a76317349d855f18c2a1192af7c993123a0e4c4b455ed813a026c10f53f7a7ee27eaaf5c03b01a157a602a8424abcf185c14455e5858a4b4aa76d4c529d9578e053821eabc3414c0c655df87464a228a8c2d122a2083419655dd8c2a436aaedc3e107b61352aecc01300360362aebd58109b557560b195810661574e1078378aba3155429a456b8ad6473aae7c01b0849325e2a08c96a113150c0cf9088ab9b01340b255cb893a2afaa6bc3a505b2535aac5c5592b1557263518688ab8f1adc39855c5a27e2d62ae1c24b266157061be8b58ab7f1d3c3ae9390ab7b178430555bb844e0e4c1e555b98466127c2cb55b78aae434257bcaf715e60e045f24af787260df457b55b5865a0cac0af825caa531db409c85472a5156ce4418592ab6315b439755a9ab520cc2ad7c4bd0a0956b6266912aa0ff083483f55ab8a02134421c55a9841a0de2ad3c40f0a015696260844d0a69568e1688374ab430334acfc56f03d9537635b94dcab3b185ca3c55298446164c44188810f8a437ca948180a6a71d5c3a783ab0e6122369a986ef071e230c38d487590ea2232acdc40f2ad950e63249438ab331a2c26d559785b20dd2acacb0707363152ac9c81b10020c02ac8d5830b81) (q (ReplayFast.packedGroup 6 0x5d044558dab03860a5417f94bc9157423c41787c1006a5cfc05a8293115636649ef8d9eae7f4254b9f86111b315d0632890690b5e1894b9f8d9929520a7c15d573f8af615f4055828908d230a4a1d8c42ae7b03fc2e1973b8afe15e42539739ae1a0f92259c6710af615f42595737809e4f9ab99c57b0af25ccab9ac0a1004d5cce3878548896b15f42bc81750a1e12d442b8868ae6321b441b572f8136028483844458afe15ec3078444a257025422344b58af615f409184b484f31b0c89541a19a1234046838781220d025e834809704f206843c1572d8cea0b2ab95c07703295ca6015806eae4f1dc42ca51d9846a4762b92ca2b1a0e127c68057238d361a9ca1c572187861b143b353d181564f42b8dc05b2e355c7e11f859aae3b0eac39b50438c0617f42e04261a0860982b8dc5f108495c663658506ae2f0f8425f80f6a5db0d949765715a4da0b8a33fc6830cfe1d9ab89c5e704bd5c4655e8a2b00d62ea2b87c4ab2e1b213c41446798cf219dc3b355a58dfa5692b85c6fb06f15c261189707873241328dec0e9237938261cd8e2c9c0f3824703821eae0b1b0435f85c0ae071d0c38c51c9868e472232fc6370942197a18dc231063546e611880e10ee618dc25091b8a43f0d3490f57018ac61662b7fc6c30dbd5bf63bb86a90c1256fc33456fb8d865be620791052def085424c56f58c124fca41dd3cf10764f2ab79c23100d60c6e8f1810c858f0b1c18d51c980d64c848e491a4adb31934b6c8496ade34724b2256e98c025ba2b77c7550541165e3b88596add3181c06d56e78eee1cbaa1dc40f2315165e11984a30b2d36be3bc8641296603c483896ef28760144b738daf0ae6113c334847d0bca00e42e9938901121b0cab7565b9d1a0bdc74a5517aa2e3c526d7c6410ef219a407896e7296650ecb7783dd0c8241c42c3877901fe17949c48daf2cb61744361910eacb708e4b78965b03ce5ba439756f1a9961cc4b74c6f72091596e39381db0ece13fc10f4dafa6fa1c241468d9706aa36bc6eb85cd2cb55b9e08b943badde03c4320907104720474727943b0b0e1904b7487790cd25284b73543b8eaa1de433486d128761cbab77c6412ddb1de4b75c6090cd15ba63bc88c70ece1be486956e7815e0d52b72c69b259d132627e8059084d01d6361850680e7132429e400180ea000403956e3874a4c3aa33c34328cd5b863bf8598adbf1084afc96dd8bda1d9ab6dd12703cd5b6689e82b2808b137c02284d6adaf015421156d584624132b69d3ff20995b468f1810aad9f0f7c1ed8472ad9b2f9424956cb85660af2b64cbe918260e5461756c7ad8e31d41cc8c90ad8f0e441cf8ce8ad8b0f8426b494f929e009ab61c0870096014424c56c185223d8ab11c15302ae588a5f2c42700aa41c25b9cbe516e62fdab5fc051010d5af611283a3016a4a22b5dc3950ede4ffc98956b98c321182b5bc6a92a2715c439b53058eae1d2c33451e98bfe181406d480f82c64b7c84595032a251fde35b873685431aa496742738c0617f406d41f186fe09cc3b9863903e20a840fa81fb260907c63fb87f5101e205c1ad81f123d100360068dd4ad6b08fc999522d8ee648b41e44145847a064209fc145000a04fab59c5e5085e182aa05c77128155ac61a3833b155133fe3b8876d19fd5a265ec854515d55a1e8299264acf308f499c81e4ace705640c847e780621f9aad7c6c72b5d55f6364957caadb1b1cab65665805e529aac5c6fd2b15535e37f94d6aa671b3ca9955038be2540a986c70126194bde1d492f689630f64258506587ba419294dc57b253549de1e29276a50301dc940524da5aa4932a88c0512a21597e32686410571594e1a38c14abaf594caa155279a4a34842a18b3ca8cb3eac1328f0a830f061cb2f50938c4e424c1f25353a8ca0fb23b1c4610159061e3b18186a3af005c00e80889de359347b24187aa4e1adc0c34ad98bc2174c3054187869e1d5c3a78731030e3bc41bd935315b214fc199805f0eba479c52a96650bea575c8eb564fad0e3e7a8ebccdd2d5e5a2277ac52703753bc6a93875d030e3bc421896649de31d3c8f3818701062b6429f833300be1c2417587570c621d74b2785f50db610bc398935306f6181c08b82b92cf25ac477a8ef12d0e59cc8eb894d183a29e428591392ada30628ebc8d523ae2c12b58c7570e9e1cc49a98a5506f6575c67596852d5f0f1c40d87e104dd5ab674d82931e355aae6188c37093a30e2b54c26d2d4f1f8440d564dad525a9a8c6c61508c1406e60a964d15f93bd681d901b231a3bd2b54c29505223a4ab53d2731d315a9632a8f62abab5754845549780a2525a819c189043d193e2f0864ea033103c96f4ef19de240648c69032ad470614b50d1c9078d5a7e02795fead3b083429c569b815214bc0dd546da8da2092a95d52b16d15a6601a8ecca31b173c01a918d0d315a2eb458facad235a447a841878eba061c3329664ad2f3374a298d06ad2b090487e4fb19f6239d22f5c5eb04b559f6b3e964499db2acc2858ceca3871dc48e1865e8cb31dc432c8594ad2719cc0199114ad233c5c1498e96ad1f5a3428dcc2d0a3630aab44cbab17662ec424e9688a2635a0c8989662ad1b304c46a8c2aad132e6446a8bb09717298c5cd833d171559e615482b8a9bb3d44a6e8e78830f061cb2f54dd84c6) (ReplayFast.packedGroup 6 0x12d469b4d358aaa4b4233bc5612e3d166e10d859b0af615f42bc877f1aa9166e25a821b0e9e15ec2bc96fb1a3d12d63bf821a8967158494a449196762b1409c8c8c891f52f424c421b83423934259821b0cf619dc2479563081e52d4a148504843712d424884b31c9a06842bc821b0baa174494785778aaa341a247c4b5092212cc7268523089a166c69a421b896612d424785770435123e1f083df07ba44aa10dd4391ada5ce472485c108b241c410d848f0ecd12d624884b31c9a06842bd8579099e12d469a4491896639342bd8579092212d425981a11b8a19ec69a4dc59c9a12442bd85791a3e15ec72685790922274c2598dc528725cca6e2c1a10af615e42ea85d10866347a25ac40f1a3d1246259849109764b22248c4b31c9a11346e2820f09224b5c25a4dc5889a12cc7268dc50eae166c24c4dc5889a12cc7268579097614e41068dc50932103c683510589a210ca259c4b31c9a15e42be857b1aaa0684882844d2592134423951059c9a15f42bc8d36896739342bc857d0af612cc6aa4e4d8b3239342a6973e9c9b166483e8205040e198c2a6973c9c8306e438283749c432334410904c87974ffc1e541d58686075270ac5e5271137ae36191049bbf1744334448f8eaa13ec24744b5843608542bb8767096a166e20796f6896b14242968492888b19546a144078c92106c24c41a1888a101c25a81a1080e11143a6854d25e208142cd4db98e9e1d34b7c4d6d8b6e106cb9c4d2b8a9a166a0d0c407088a15fc2be81a10a9a34349058d2a834335b42038445034215f494f854d2bb616642cd92cd0406081c22c90d1093217042088d029adb101c222874f096b15342cc4407896a101c26d44b5880e35b422281a107c212d426094390926366629184de896b0f846b68e15088a06842be8579081e104472484c12872170422c9071041e14ec259c5551a6d101e6b68e15088a06841ed84070966104c26184c107ee009ca1c845b01ea41c2259c3db098613041fb84cd28724b0424c845b1b71101e2be85791ada38546cc8ddf080e12d42158d3507de34da203c57f0afa10b4218918b1c42390425988591066101c85885d9243237aa6c6c40f25861d742494d6dae825cec2bf8579139215f46a48e15088a36640d084bb07ee574421584b59c9a35b472084b51b195d160d98026ae835d042225743869e064aba0c5790afe15f4ba08d48ae7715fc2bc857d1a92385422281a12e765d0625d84daae7715fc2bc89c90afa352421680392ba312ecab693190a061d54365820d20ae170422f853c9c2b15fc2bc8e151a214d3622995d09c2b11149a684bb1c295ce6a1c84930932116410a97190b815afe32095bca69b15f42bc934d1a3150a61068215285214f29a6c4451a6a5afc3ae8757091a4d3428256bfad7e111410a9071089a5bde2bc8d06ad7f34d420d83dd088a068428287550d8e123c83884590b81123e107848f0a7934d62818501042a1d7424c44458af215ec69a857f1a9a15f46aa89d32d7e0684b9c84452b365bdc28157399a6a52d62bd85791a3d357e11c90fc9a6b15f42bd94b52d7e34d42b08d5f09a934d62be857b1a6952d62bf857b2e7252d4b9d8d2ca4ab49541e5573bae7252d4b5f85010af65ceaa5ad6bf0a0a0814a5a5739ad7e1d3483e82050a0616642bd85612e725cee2078d04ae7315fc2bd8d2cad7f5afcb9c877f2e755cfe2be857b0ac234d2b9dc57b0afa552469a57018ef65c02b5fc57f2d7e5ce4b9f840f0af65cec696573fa66615fc2bd8205040e141c3a6875d2a921264696573b8ac2482ab5fd73903425cfcb9d85610b32166c3a6874f040a0f842bf857b0afa345c68784bd0a0e41c420d96beae7f081c2cd973d8ac25cee2bd8d04ae7315ec2bc8d1f0af215ec2bf8d4d0afa35541f081a1088a566cb99c499042a34f4b8c91050eba1b1c24996bf889e1702ab1c493092a1d74a5ec2150a114b0624984950eae4b02964c5350a6e1d5c964523b837248ea895d5630925392637e87010b8138ee32090709c5703c424c4e158afa15e468c4dc58eba12342844db18bc61b1c2e04d9f854a540a6cccd991bb219546ef857f0af2367c71d84b310b221342524d9f9bbe36c44348857096637126cccdd90caa15fc2bc94bd1bbe37646cc8e151c56377c6cf8dd89c5713347244d998b8e36626dcc0f9004d22ae2bf857d0af25b846a4454b909e20d2222c57f0af615f42bc8d55081e35320d0c8ab0b5e377c89581a11bb2195471584450a9636e48698559088a5afa6e7c1e323a5152e2a58dce888b15fc2bc8445094a20f6426883c8a9719542bf857b0af21c3c252884b10a241bc43d84450a9606f4b5fd1d31b7138ae32a857f0af211c423684a510962144837887b088a5ccc71554bd894a21444368db0a87b1df43344d838efa5bfa6b8c051085a02220d0c5d30afe15e46ec8d710caa1294425885120de21ec6c18db907ea068423597331b9d06862bf857903414f7e01c842d2d7d4e2e24795e8a25722ac2e98dd29b6315f42bc850c915722ac6d84dab814203526cfc57f0af21954252885110f65cca6ccd7390afe15e432a84a49b0715fc2bd912a9157377c2e1943d10ae12cc6ec906f088a5cf42d785c30afe15e46dc8dc51b06423c01a973b105e20ac41387c10f5a21ec42684a52e66373c291938b1ae2))) (q (ReplayFast.packedGroup 6 0x23f2bcdd5232f32268448d83a312995e0e15a9782a38712748e15799932a0f6c1ef856d08e5548ea919782af2f15bc4ca5523932a0f6c1ef80cd2a455e560668994af270f6c1ef847b13295e463128950af1f142cac189c6af1b142c8cf578b87be0f844c5923b13511c76312871caf13571c7d8871515155e1e8af9628ad8b0f6cb6257858a1623c2bc1c99507be0f6cbc18472aefb5df44cd57838ade008c1ed801907be034423b55838d86560abc0c64d07ba0f7c07d849aaeff1904249577d835e4b52839c0fb20e55dee11b81e8aef30b4490257778c12360abbac34d23515da6bb48bbcaee707cc18a5771846e4c42bb7c39b26e14dce9b895f526e5204e5938ce9102632f297fd2ff2a6155661a59558aedb09e4865917caed75dac76c82f51d815dae17982ff1e795c36b8684a8aecf5d9c197576995ca552c5e057678bda1b3c9c45765893a2eaab43c07d2d0d5d8e2f686c32711554e29684dc970f1904a4b433986860ce45c3552f8a8e54bc1cd95531031575636795d4ac37586c9a257618d8a4cf2bafc7770dcd5d7624b92baa9b32864a6c8c50aeb72f2424f8bd6aeb344ecbabc131211558063619600aeab1d743a786e688bb03d422e5671ace23dd42e28f72aea71a6c35385c0aea30f1407980a9043d21860a5850b030a2184279574f885216d4234574d8aea148c26d5591ab2215d2ab5c3dd082a55ac2e047a581e203ac23245a38b9217749f845678ef6159a22ec45d20e109de019809301761e943d69069105e09dc2d183ecae974fbcb5a8084ae931904b0657478d861b9a940c0f11c7544163618504a1ef441412b808315220ad464083c512ce4fbc3628c7f250243dc15a8c8101062a4488293ef18fe3e64940c22f0ee21b142858c7b02c6141496f92bf1bd612b4201842f18fa31e4150849d0c6e320c99a85410dda21fc245922590e607ec28e50f7893a31dc63c8587092e462c87b9225085e4b3a882c08315222dd402f82b5190231948ab905123760d4419f81490bde192c9f78c7f0ee244148cf849d1c5631e2882d3ef18fe020c548850b0dca31ec8828500a44b5c8c353910ea3ff13e4b7f50f78b0e320c4b3843f089a114463e86ed0a824a0443f887321ee47fc9128b0f033231ac11c8e4f019a0f048c79308a503113463e84511906150407885870eda259ca218593161e08841178e4f019a2a4499b928102a64c441d748a99152196aba2c1570c5d465e8cb813ea9572d74507806b14f544ee36794aaa18744eca564811881e38aa1c4c389058a430c40892d2a71b01049c652bba57646029c6c26327195d063d085faae7f18642948466ae7b180cb82573b81561874144401187b2010c271801110be12dab9cc6c5243d5cd60ce838f03a15cce2a29288ae5b1aa4397570389a607a29b8d3712bea586c58c53bd8ce64ef441556f9801a19e2b7bd26d05d1529626f94a509b54dde338812326ed5b4e0d984c30a6d578e155825cabb713fc21455d186be0ba2acbc23903d1043e0788663081e58ac21a846d2c09042608481f5021d558e1de81490f2d54e65689423a8462b2a980c76f033e151463151bf846203848df93fc8a3f1654945851ea3d70e048f5819d260152f637f9596a65f096c12c85b5265d491614280a32bc5202612580df0c722314922810c8fc71f8c40454b58d8a1b9a8e0c6390ee2165c25191c0a7c716d42dd82e72b694b5e4ca80269207240c013418383064aae11692aaa59b049cb964cad956632b419c8c76a5734ae405c4cd799ae30ec964c3831811335e1cc837f19ad4b1e15982b8a577422c82852afa5be540ca99528f878a1e043218766a45b0f0c0ad9539240b1b141965177a4f20792895d6ad1ee92796116823113c918b6308862ca19b091404987829c9b02d485a4dd9a7c605026e9c24322ed37162c28587085607da6dac5e707de182a61fc4a1187d35b62518bc69aab12042718d0c9a9f4aec45f4d4d89c64db26a4c76f0c4a5c0c9164d2d8eda4aba695c0351d812d36236803b01a522ae0d981328b3729b45768139170515de2cb90cd2c89154e361850089f31ab434e85c084371434289814b09f107de2f284208343068410d857f0af607dc2a985611a59154eb7081a083ef06840fb84bb0342086c2a688aa896b154c90241f79a56080c2a685390e9616620d0c1f7043615fc2bd85791a9a27242be8d490b3612d420a8e49082e068425d857709a60fdc29c8745836e5d1239fc0372e69166e2bf8579043634442bc821b0afe07dc4e4857d1a9215ec6a6857707ee57422bbc21b0afe15ec2bc8d4d0afa352425d84d70aaa34ba263c159222107f625d853683ef37640d085d103ee19546e941f783fa086c2bf857b0af235340d085d503ee34bc22a847d096a27242be8d491a9e129442588310aee033c2cd949d098e009c01f8417081236d22cdc74b0eae377a2bbc5790afe17442ea8d2f08fa52e421e41f78342086c2bf857b0af23534345874503ee1cfc29f8d2f0aba156c5a68d5119ee0e6cb6941fd8342175410d857f0af615e46a6868b0e8a07f40fb873f1a5e11cc23b855d0a7e156c0578b4d1aa215dc1d18c3e8aef4b1c38d44b5843615fc2bc8d108437086c6aa8db9096a166c2bc8577089a341a2bbc4b5043635546dc85790b3615dc9664d558b36086c69a857d0af2) (q (ReplayFast.packedGroup 6 0xbac8b685bf0e5a1a2c199837b0a7e00941ef83e105ca0b9c1a6923b09da183418081e10ade1594257850b13a6139c4ec43018f0a24ac48789d50272067c18087cd25d51e163c286ed124e242409c95932a611e163b796bb0e3623c446688212a6118362df85b30b7a16e448389cb13a2139e37696ba8797012417585bf004a0f2c27382e52ec20eda273c3d103450f2e1e5804905d616fc2d985bd0b7207842b785650ab215c48b6868b095e0f444e88907139a272cbba897f09da0cd49aa44af8b7e009400f802300320b94bba890287a30f741f08f3709c63cc21e5c0490a7e45b4345872d0796142c25791fd0ab2274c1e889d8895f142c257860d0272139c2b089288c1b0f741f08edf09c63b72273c139124512be175916d0b7e1cb4345853f004a0f7c1f082e7247612bc09c892707a224aa257c3e107be16fc175802505ce48ec8b6872d05ca1b14345837b0a7e12bc49489d313b226bc111922b2dea1dac4eb44afa2da1cb43458561138a0dec27693130686564a1e5c04905d614fc2df802507be0f841e582e505ce5d8491d89d113960f4637696bb09d90f2e02483cb124a15bc4dc43cb82723b6c1a2893c83470f6c1ef847713710126024916c81cb02d4631404986f614fc2df802507be0f84345872d0ffa25d430682e505ce48ec1ae896f0dda0124199834d11f213b43b7822d079501264ba83e107be48ec4b786ed06a6560c4b688d906f614fc1e883dd0346138c27384af0fbe3d0c74e8ec91ef23c740198177012a1e14309936711f21c7c3dc81932e72232c834878300be092402480e504f50fae0bb83ea8fbf0f6c1ee8f6883470f841ef923b12de0dec1ed8f6f12ea1bb4362853f07c225a4b7a8973225a232c7a48ea31d9e20540bb803307ce147441781a3264918363ef860c8ffb0c2c184860c8fbf0f84185958312da1f7c2718f368fbf0f74798460d87b63cbc3068d2b1d823cac9b38695a2420f9a306c3e11e6d0a26109876684a75b1414482470606008c1e883db0b720f741ef83e104a61f7c7b88f8d1f463dfc7d781270b9e1ff434a83171166455c78585df0b5618343098f228fbf19d4339903c84a71f7c1298f4a8fbf255c76887ff0fbd255e1ed8f710b9a3eb23ffc3db006a3dc23efc2891da2048429f87df06161cb41bd84ed076e459c8fe89708fbf0f6c7b88f5f0fbe3a940e191988fbf0c0c08b93af22bd0a261f08fa30cea094c7a5824705123ebc17b8ed085130f747bf83df1f1a0f6c7b883d11da21b6c7d585c90bb6466c41285ab0c1e3eb2129c25305de3b42129c25311be008c2de828906060adc08b968a84a7255c4cd82c307ba0f8414f9781129a0cec4cf897d13423e8c7bf92cd008e177c3ff87df04a526861ee83df1f823efc2408fc4933f0ccc4a9499ba2fe0a9400f85b904be0b0c46f830322fa266a4abc2c311be0c0c4ab8f0b22c645fc8be82a51337523cb4547fd8b9e19cc3fe92cc92af0ccc1618249063224dc4a9c6c50655253e15a917e92975dbc9b948df8b7e16cc2de85b907ba0f7c4a785f51f1a3dfc7cc848112a65e044739005092612544a588df12ae1d3c10391c120fa25524a7c023004a007c00c894f07b60f74219499987b60f7c23b4303860658a44cd897922c639cc4cf85b32c5216e43058e73127226641a7890100d623a415a895f04963c2a4cfcfab127226761338f0a933739cc181834b133358a47a589390b6616e41ee83df04d23e347bf8fab0c163e648029646932f136c39684d6860758a44b485bf004a0f7c1f08f8d1f460c0c4bc82e51e720b14bc585171f52265ca458f5f09da514c4d785630aca0eda4cbc335063225348238f0a860758a47398969060613b4400c34112710c0e1f083db2b320f847d183df1f1a25a418184ed06fa200428b978a900325a41ca94532bde26d48e589ae86073d2c1f0896907b613b418184d70a7e53844d791fd069a247409c890086070c0c49c8801132e206c47492fb280226bc95289b2932f01ac1a68900932b173445f49938c7218dc4c4c9612f0226da4b3c7550e961b8a4aec7772c71246e3aa873091cf0f741ef960489db13b4bcc89a08ad308cc08544ed91ce25742b4899d09da246c29f85412ef9239e2b4899d07b60f7c4b388e7131211dc4ca49678946127c4cf9005132d2576276891b2f2e15a44ce876d129a2574bc980af1312259c473498989da5e5448d49778c1210ca4b3c0df11fb08cc82d85948ad313b448d89950ad25b3a276c989129a25741df9289133a15e43b682290a8e560c4cc89671336067c37688fd2536264c4578977132e18ec272c7db09ca13b4843851c92ef0f6c1ee83df2c0a10cc24988e70bea1824318899f0946198247ed583133225344ae83bf2112052c0a888fd12ee1b148bf921e931325344ae83dd07be037c0748df311cd259e944899d132a0f6c1ee83df07c248ec2aa853525aa1d5c107849b132e259c35884d492cf26241c78547037a1c241ee83df12ce0ec43e58ffd0902400a944c9950ac25b12802c3dd07be5dfa6f9d605132d2536bcc9523134237ccbcd9783133e5e044cb83dd07be25341d986251ffe4014240900a9be75e6cbcc952313425e0c4cf876b1236009400f802307b600641ef83e12476266c0cf854525ae253431292e911961f3c23b80af1be64a244ce82232d6a) (ReplayFast.packedGroup 6 0x1242df85b30b7a16e4479890b120a24341a08775046a127431b88f92a8658bc44288a50cc217d446e890f073223d2011c72d02ce007c00c80890e2e045c1ed83dd27de25dc18680230b7a0a2c1ee871707be58141ed83df08ee25444e089c3136e1274b2748dd8eee58ea46cc0e1093e46b4adc48cb8bbe048c6e9460d8efa0af2186c4ed067a0d1c49b84ed06860d1c49a860d119613b41a3822d06660b44bbc81470d8a45441f083b907be48ec024893f11ba25243b786ed27de2514844854112220e94498830d07321a2c96d460d82ce012407f860c919b0ee40cf8d9c919713b41a18347067a232cbc088cd01c224ea466c4ed067a0d1c49b816709da0cf41a3834311965e0419988cd228e237415a86c522a2252472589470c6e01242fa93ef128a54fc3128930919b13b41a383431269232e19988cb119a037401185bd07ba0f7c06f80e112b2258cbbc82d111c9233646580dd0666008c2de83dd07be236447088e32ef20b4446688e5841a126c3ab921691b3239c49988cd81d224ea465c3dd07be256c06f80e911ca58144be48c38d8a0cba38bc1670e2d22363b685928f0f1e1c0384805845a5912400c76d073245ec8d892e88fff04e471647df9aba58623e6d6831cf11e160a5944a8e5b0124181471b8a8e459a38bc0490c1b457c181457d874a49f21acc04900be0c0a069c3372b850126b6280d306b226bc1ac804909da1ffc05782350eea15f41e7881f0f9e268c2b78555123a57bc71a89a88afb20044b4435986b2012446480230032035401180190ade03421acc4b92b060d64306850b121a034cbc388e70afa18dc24e853f07b60f7438d84330bea502a306c0d30972275c069890b2b060d6402480af0a7e16fc2d985bd0b721c6c4e082230ada15544ec87cd12aa1dac31295de8afb2724bc7890489730f6c1ee897681a715942b08049004600649f780d2888f0e6c980435989da0d6422384b90a7e1ffc2ac916d12da1a2c30644b98ae2111e22389d1009215b4ac74447924a16f42dc85b30b7e0d64483822d009202bc29f83db07c21dbc0ea844712d90d66b5a89cd0ffe25b4024853f0b7e009425c84e505ca25fc1ac837d0726263c97b892489cb0d34bb044b9939a25b4057853f13a20e541ac897f09ca249425c89a689cb077cbba435986b2269a25cc39b119658a44e3808325ea23b2257c23703ca112e10681908347144c97e83e68093266422581a30afa01241618025003e008c1ed801907c227042858903134645f44bd86bd0e5a0f6c1ee84af12ee270a257c9c1138a1db4161917d12f60ef429f8993095e26ec37687d922da230c34597910e2d12be29f83db07be0f8491d8559131a248cacc888c889726642258563034612e425789992ad2271446488eb1386264c3b5854d13761bb43c2857d0a7e15944918225033e4a6c272478581c2037c4c444b98f0a12be2b089a288970ee41df894d12c1068eac181a287a3127431b865886b3232c4e39629010623b449e849f0676476205cc39b25d64a1c9894049ab060d6402489250ae20f6c1f084db0ffe25b42ac89d10a7e1a2c05c860d09d902e634587ff12da15644e582372eea13b44bf8395089501261ac8049017215bc2b889c48173248c2b6892a80930d6402484af0e3602e425c804906b212bc38d80b90e12059c2b7916d0d620f444b5471b804a007c01180190e3615bc4e0850b12051c6ebc289288173233440280330fbe025429f871b1252248c2aa83e7124e209441786ed09da41bc3d682350172476c92c849f27951c6e29f82370ade15644e089bb22da07943b686ed0d1606b438d898d25c2230a1e8c7ff0b7e00941e882e509da0e5448782372ee9202603588088fff1ac48b64785a7de5e1a25cc3db07c213b41ca8917088f1ac426d4359ab060d6422385611371111e22383590ac2158c276839b1389111e1ac95830092009400f8023003215842b1854d138a26ec8b6868b0d6225ac2238139120608fc276977512f6112e19a87fe888f0f741f08ee509c63ba21acd5830a7e0f7c1f08785088e27344e5923b0aae263c4e886ef06b21db41c7880d118645b4345871a888f1e14024844707c2112c2718ea288970f7474e4447888e070c1ee844b09c63b22225c1c307c23b3a223c3dd07c21f7c04a88cd00660f9c412906f10ae112c22385a909723fec24090068973138c25c81231dc923361ed83dd07c23fcc2718fee91970f741ef88cb2c0a23b2465d233200a273a464c0832c5120161ee83e11d5a138c75847fda71e5b523c2c9990a2a06f43c285748fbf0f741ef83e11ff2138c800478587b60f84396c6a909b512be2b0856512450126ac1804887971dbc1e44301844e067c0e7404987960ccc02482eb22da1a2c39684af06021f7c1bd84ed0f0a272c4ea898125a6200c40b88772a62274c2b289268fbf01241e5916d0d161cb4257830106660dec27687fd0ffe27443ef92d28fff14fc9aa84e711922334403882125a654c44e6856512491ff629f898726aa139c4c188cd0aca2084a9889188fbf14fc40288031122205c43b84e713b215944958227078d139e376876f0e350c0619982eb06f614fc8be84ed0f0a183418085650f9a139c487850b13b11f36484850b13a51e161ef83e1247615641d844e78a7e14549aa86ed06025aec2b2890a895f))))) (q (q (q (ReplayFast.packedGroup 6 0x4cf27e2c19f236e54b4a984fc185421aa496c910a9f7f540c24b971a8a3f067c114851e9f53128c11991ae9edf1284a8e4f398ba600ec236842b08011b1e28092df0d8e0b9279bc46d21d6028401d91d301aa43a42ac9596907320e42054ee98c0616cc71a81ba9dcf0d9c1d84ee58df21cc276fc75d0e9e1b8276ec54d0b3e08149784edb8bce228a62bc02d18ad3b062f496dc9d6315bc0d7894d089a033c23a401980325a1a756c0192ea5392600c973c9c8b00648ff44f9803213e239fc0190e7d38d600c8e489b6300646d8474580321d12701c01922ed37ce00c927a9ba7006493c4dbf80325ba2139c01904e5367600c97049abb00649204d2b80325c8a67fc01923d12d3600c904293cb0064b1649db803258824ecc0192b35275e00c95e093ab0064a1c49d3803249924e8c019266d273e00c9338939b006499d49cb803244224e4c0192611271e00c9138938b006493f49c3803246124e0c01922e526ee00c910e9373006487340db8032036a4dbc01920a926d600c90529367006482b40278032009a2e0c0190b8126beb2d8eaa91af052c3ba978c8a4b1a0c29284ca91470064842861b09f11ea6840870f0f521eb444788a30d2e16a446b49a989a214024d3c44d1269269636189a38d621b8a4d0c031107523c63be88f0931b3a444c68f10933f173485a499b8ef2266633489938eba0a824c8d37b09bd263e748898d85263be24c5c54325592626b318e62930f08b4b51498581064dea4c1c6b109bd260608b847c926f24dc23b497f80660f9a4bece4b075d25ee30486c327e525e67538f2505263ed2144c211051125deb159110929f16c44a748ef873623ba38ec38d0e390f2e1cc83ca92eb12848df49739b265be24b8c6f92c3d15de11a8576858f053416349458d7e25124b7c77f2a910b760d882dc92db0d2cbbc496b8bda576a4b4c12d2ba125960aa972a92c708d44f2496181422d320d9c581251d01ce0d9807292bf1afcb72495b8eea33fa4acc5552b49255e04f92ec88bb191422e41a18342380a4aac1a11b7d03de00c80f692a357ec26f494f8b6e56ea4a6c555249925263219168928f59a471541d5845a07524a2c5b72b0d24fe1d09528927b18dca9f493b81f23f8a49cd62b031d24de23e855d08d124d6078907080471dc401142a3a5f6439415148b78a8622da454c76b115121e63c095488ff71fec43c48a991524ba2499c2631e1524c63588d829257056403a49298d521b923dbc7710c6e1edc942492781fe0b02492c2911e41248e321943c923b190c4874919ae160eb248bc76f2e1124463bc8668921f1df4b75431b81c20c6a486c3ef0865242e79a8f4705de3b32484c0cd04721574ab34907ac7a4744a004905846a470a481c2312c892406b3a8e5691f70d1cb7948f98ada1aa490548f78ade11e247ac56f241523ce31b82352c8123c6304910691df151427348ed8ed6189438c471d8ed61c7239dc56109b11c8632382b28e3f1c8439d871e91d70064139912291d31aa42b8971c85bb0b741bc48e78032045cb3c48e58c9a57c2471c0190d521d54b7492ce91c30dd41b8861b28f1237e11a849d0c6e012246dc0190efa18248bc48d98032020c8fb843d218a028401d90528f0b142c3c248c9854a0ae2456ca9f0c4a2a82401cd271676151468f47f9894628423efc6c10be51cb664688d518e91c5e01c80868b7f1dbc9ff83c88b7b1dd418d45b98aea01122d9c0190dfe1c0c82144ed876e0dc225cc5df1ba50f7e23784d487bb4d14b0d838f19050f6e7578ee720110d661148227044a28a2181c0fb01e20ada024c7732809009611696f1289500660248303003219441ed83df004a5e044a682c10236045c9998477138226dc24e84ec804b4ee400c40238466128c8ba401986b212e41ac80190b66009401183dd12f223a4a5982b5134a257c074863b04960a8c3fc88072662560c4d34359936600644778025130a16cc1ac80230092560c46493ef139e24344eb86bd02a24c843e187c51006206c2dc831c803303fc00c84b9058116e61258965115a253200fc7b307c1006600c801f01fe021c39645b3927212e44a344ed80460124129430d8efa4e42012c0190b66012400f802506190f8640e83c6804b12e401242538eea1f7a012c02509da0d2c2d983dd07c239140118049121a273c4b9822d02960c0c46f805f07225a8a012c4ed0b6616e448683dd07c239144e7814b00920c0c02f802304a63f4446f86c50b7e009411681850f8a16f440d899105ce0dfc4ae88c113b516f62d985b9121a0f741f08e45139e052c024830300be008c1298fd111be1b141688973267a0e44a9d89da8b73012418186c5003e0064b7a80888b671b14024801f00320d34b9c85b306065bd44a780868b671cb49fa89b2861b022418140238092007c00c80232e960c0a011c30d0092007c00c8023010e0c0a011c4b90092008c9fa83028047008c02488f31216236c4868597094608cc3b8888521aa229447b9781120a236431b92c4861b008c18685b9119223cc2d988fa8b730c3449c89790b670cec276430da7de13b43628023066601242d985b9061a240449c89af22fa5ce41a0823522fe25a4bc082d1134a262c15a89b30c16127446e962f070626d2186c0230666239c46488f3061a0d043048e4b11f10c3636280230666) (ReplayFast.packedGroup 6 0x8642c2820b03222ad2202cdc709c6515a177c9a305de01146e884cf066608642c2820b1b0a06446e58dc728ae05dc2718a6685df0ccc3af821904920cbc0228dd11346133c1758dcb1b8e36140bb82ef1b4219f4172801d080a084c34a8db6880b0ccc20249a39bc20bf46c24695a11e5cc489b44ef98fa31fc2a08c82881b0bdc8c44045881a0114202c7510ebe1b9a18ccdc7276a3612109c5850b0e2a6a022ca3b080a084c1f7840d0a7e08642c2820b0ebe160c2779419065a0644022801d0d2a35846c38df502ee0bbc4d183192e26378a6b0c4ef2832368451d8d6105de36126b0c6950b0a101410983ef0a7e160c022811f147635846c249a393462a3a6b0c17710eb00d4a1888228d2b1614202821307de14fc2c18045003a047c00b840d041608640c884ef283228ec70b8dfb1b160bbc01a869507ce07144178d7d0f820504a3a88749a3b0fbca9b44ef880a084c1f784ee953717942144a3b881a369a109c40d0426369a378c4e3211e4e7c9b442139b96103429f82190416084c3af8191267a1bc40bb817d1ac2022c08b81e714751bc63af840d0ea216142c0820b0432064437186b1267a46bc202853f0426160c5298a9b03ce36dc6c282ef1b4243e426b846d0de1268e20687510ebe268a4dec9bd068a0d0455849bd94c20d0c5cc4875843a0864105821310e91f2606691e48f7f179c30547599a4e26f456446f19a3a3702206c6f121421f242068dcb0eb2361429f84d9283236840908de110ba10141fd83ef0432082c6ed903f26b622e4a2687bf213e35923acc40507de16043ac8dc08de3103412486f10a7e13642568d90a143103412486f18db6003233dd43308d110366ca91130cf651dc6db85df0de210146e590c31b6642846ea85c907ca209441388310f12423c6e3840d002e007435485f71476194481e82c0a187444c33d94771b6e1bc42688dc709c616042c291c31a3119ee6ca86f10432160410585831aca01046e590c31b6613446c2818f1b8e048c01681750d521b6c529867b037a01c4a3e813ca18735946ca86f123a2516427490c2a3d30864105818ea3a31b6c6ea51af8b0a161c0fb4ae98a822ba28cbc035232d444e20283ef0a7e11cc850840507de14fc2c285830b0e11f421e843301420144ba74695806a1a540a150a18db61bc2847c4e3216142266ca8ddb1b6e36cc6b98dc71b960fa4271946c947716042c188031476150c2a08b3e9d6304146a74e0797e22fcc2a08bf69b23160c2c291ad21f2371a68ec5810b0e36ec6e584810b1634423acc58b19191bc637887590f9314fc26f47599b1e1d443ac853f0e5e36443878d8b080a16048a3858b1b111bc6a0f84051bc236546ed85cb04861c3c6b4885d0de236eca178d9b0f9236dc1ea85df0fa642844168293211e35cc2368db28f93101429f920b282d1bc66f0885d0486376c21f87c90de1217633886731a3a371a3e4c4050a7e177c6db8dc508e51bc61eb8d691bc2172c3e985ab10ba22cc378903f0f92371a6b4c60f0c2236eca178d9a9a6f1a5c2d491129a3b50646d049bf9d622cfa4dec50b1a3921d67038d6902e6362a33dcdd509d2003231dc27f075913a61338d64890b08b484442a381d218ec151442389c61204274848510ea1482202d1d10b02101464c91af0d6247a2202c5830b0a101487c858123fd10168d6858123a2160c69e89bf137a161c69785851a6e46bc33d9217286a1034268811f003a16142c38ddb1b6636146dd8035222e110c4128783080a36dc21184290b5a236a90bc5810b0647fe8e88d3d186e485c6b991ff285e376c1498d9aa42f16042c191d11a7a161c87591fe8cf716042c191d11a7a161c2dd84610cf647fe6dd85171b8d47de0cf81a5168e0ea466a51e98b021d7c1868d068fab0eec07487d524a147466e591c38b1637028e0cbc10a822eea8dfc01b010d359e6b38acea36346c46a28d3d0a8a2d1a8d8cd41169615045a251af8a7e1604a0a91af2202376a8d7d1af1b951f26a0c87c8a35f160c29f94151a8246bca0685811a7e162c28591b104322d2c6858ad527ea44426a0c5430a8e350264bcc97193946c63128e36a35f30d42a08c3aa35b36143e4c7c91bc1466e10c85810416161c0ba818f2a714666020804328ad21a60218868a30b171c6f0516f8ada1aa48b7517f8a52554a8bcc75d0e9e192432291778d5e1b8a8bac3fb2b5a0222758d60f164d13d635e84f4929b06bc4a683fb1d61429e3558777214d40ce00a801b014e02140c59032a2e700dc958516d81065d0a357c6af0d3e17028b4d5d522c7540c96f5151a2a218248afcd0d0a162afa8a8c6091a21451e1f78d2690d3138c0ba81230a1e21a44188857274544e617482e506124ca2363c6c702ba140a896c46f29c944860dc870526520dd4b9d81ef2475325e64b8c98a21f12ec21351098df2542a873c6c30dc53cee78a82931e7543161498fb8a113052ca355087846e112c8fa5081835e01127e2c5451f8941fe89d8428a0b726d40c7505780b2525282ac6070c021702829c5452d79411e35490438eee25c281ec239019a15bc803cdd303cd40163a587570b6619a2801cf6705ee3cb2800c0f9004d3ff6471887c9ff715b439b4ff98192532a7f9c237041a07947f7c0c3019226d27f1c559035e5dea7e8c4bb25e2155c83f4fc19f82)) (q (ReplayFast.packedGroup 6 0x34bb84d65801a49126a5c00d2ded31f6006922c956b0034a284a3b801a57b233fc00d0cfd19e6006867893770034b6f4261801a09824d1c00d2389231e006972090bb00348c8485b801a51ca42bc00d294520fe0069122906f00349364835801a41923ddc00d26211e6e006931a8ecf003493b475f801a49ba3a8c00d231d1a5600688c68b0f00348aa4583801a4572220c00d2215103600689ba8817003484243eb801a4302186c00d0ecd087e006821e8183003433f80c0859736743714247806e51d210ec4972551082e0069057084902ee00686171145003e0078005017504ae006973b01de44f4146861d0156047410f82a90072463c4da8027011204ac216933f1c5611a2022c00d227a5cec30e80ab007611b486991d3299e41d43d2933f037208e4832918a801b361410e8045006a00341f3882520d20c34a1784ad0b0e082c2c194db07c6366c8448ddb1ae652a414f921c801b091c2c3820b0b06536c0068e2f1c460fac728400d843a01142c3820b0b06536c01a800d07ce2094417883110ae1f041658e291c324d9c84784411c02379455a8df68597003410e8035008a0f9c41787c10b0e082c2c194db05964d9c1f586db1bfd0fae10e8045006a0f9c412885720de20c46e084e30902102ca9a42cb843a00d41f3882520de20c42c185870416536c6e08e1f0902518c9d38de92e6e37c2022c2470b0e082c2c194db043a00d46e0800d008a37443a885cd222e2094418906f0f360b2c2678e1d1c4e1204a31860f081611246f3875f001e46ec6fc831f081a0fac70242cb8f36087401a8751222e20941238e2f1c8e0b2c34a479b843a00d43a891171052227c41787ad104a41a42e68247087e0c343cd8d4b1afe024c84c82932952194485680ba8f3701146e884cf1b8d1d4612380451ba239542678e42859704846e082470b0e082c2c194db1c4612040068831220641bca31840b1bda1d44165440b8b52169c205475f8242161c105858329b638746e0800d1062440ca3182cb1bce1d4618b91ba88171124004840a8b0b195484c4583843a00d46ea945b104e1e242e494590bee37046b48dd489d70c2c1db440d808a374472884cf1c79091e006821d10ba596210ecdcb041610343a88db309d601146e88431043a11ac123875f0dc6160c6be84811b75160ea2f820a881b091ca0f421d9b66091c71c8e371c66172c10e840d1c6108761238db31c7219c410594371c36138c6c48123043a12da275cdb30416091c3a8875f26fa1b7a202c5b70b62182a18cccb504963172123cc7d1b65084ea318481107e20d2105cd851aca372c0228dd10b06082c2679419048e3782105cd650416372c0be85831b6600b40068dc70632048c8ca82130f72169420284ea8b0735940168dcb041605f4006840d1b8e4d9c3dd879b10d64e3451d458197ce53845f9430d808a37442c18587288d082e6e5820b1ac90876338800d10ae464a105cda704160872123cda11b0a36cc0ba82468417082c42e830c8417082c2c086db1bc116063a8875f27310c363af868b061a16146e085811b09161600691df1b65082e2c28609041516061f7919a843305d49bb420b9b0a003410c85810416161c0ba818f152e2a7454f849d1b8116163a8875f0dbe36140ba80451ba2133c6ea800d09a636cc6e38d850b92465210ec00d04321d44105875f043a1b7c358818f10b62a4a10ecda7043a082c41b80af1346047400685810b0a3234519834f158a01ac5d84585801a01142c288d518ea0d3c517cce10a162ac24d1c0af001a08742c085850416041408e8a33145e2874285834f13c120de6d38d7d106e01146e8821d0b02082c2c389a31af612046c38d771af2047423597249af701146e88d7b1536384a6c3c0451ba2160c2c38a9b288e38426bec00d0b0216142c38c871a220d3c8af4a9b88e252824d1cda70db600340178de110ba445242dc00d0b021614644850b191920de8d78db689d311c4841440d808a13346e842478b9e1032109c00d271a1e7c3d187bd105e4d9c1f685cd1b1d00364d18d7d1536372c0068213007e36dc6b294571b0a00b40ba82471baa51648c282672295091e6e284da842700346e58a9b1afa36dc6b294571b0a443410985d91baa4614133974109d100366e589a31afa378442e8dc709c6003441b885b1b1500366e589a31b8e00346d08d87048e0bac84793fb1b29362ea9a8d849b0f2a6c8f44d61890220e254dc9a31afa361c26d8a9b05d601146e8937d0ada35826c3d41f1afb091c6c28c7d0db63754a2c8db3006a17241f688270f1237042fb8d698caa376a274c4e91aca466462b4d618ade0eda63ec04509a6374254dcddb153631f46ea80451ba2134c6d985c91b0a00d41f68dc11052227c6d68d690caa189c1cf862898fb2a6c36d82469537378454d8dac956b013c9f44a9b85fe3612533c711212928ee89b9456934701146e884ad099e364234ad4191bf90bbe010828a848f0bbc6d3400d85de369c6c282c3048e01146e886951baa46b4267800d1b96371c33a86f113463594274804118ae1e8c41794ad09a636ca4d1c0451ba2133c6e383d928b2517c6d980350b920fb441285ab1ad2376a34ac2c30db646b2177cdcb008a37444d184cf0d2a0bbc202858704ca098c6ea8dc71aca138ca6d8db68d2b0bbc1a083450666) (q (ReplayFast.packedGroup 6 0xdd49a58f588423174c2188019009e08243a8811b0116062cb9c94db009a04ac03a937d08d615bc23884cd1bfe134c4d0804b003a0b0415b86670566289410888cf18b320dc17248cf876e0bc44b383752696233c7ae8e2709723d5a467d00f1aaa3ffa108c3b71f42084437186bf1b3a0b94467934b1eb528961888315106e27361ae82e888a73e7c71384b91ef508461758f4705f60edc7ad420982564df42b78dff08623162095c2090236006410887510ea61d6c1e0811708624df422984790e5e04ac38b81eb16361d6c3a9872f1c1e382c7068ef10e1e30ba38bc1e70765114e00c8209023608443a8811708621ac435481e71c21084610481170032174c21889a100364df4108845308161a7438b84790c322d3238bc60b0b6a1c5c23c4531803a006c2fe8ee888a7082408b85d30862268400c804d003a536c9be853100ea1afc6ce847909b2114c26549a18cca56f2298c209022e0064026801d29b610c49be85d30a62199c30580750b6e1364265852f08f114c61088209022e006400d937d061a14c423c88cb8c3211a2298c211061a14cc23c42098032013402594db0862022c16086670cca08240c580751196136436a89a1042214c406049a18862022c104818b00721f5a298c5310511232e36d82089073288c665849f199d1f5e9b089a28e2f14cc2344209858210c40458019009e0134025801b26fa174c0c88209046e1c5c15b47b9a2de103238bc5fd0cca199c15992f3114611e46f186e28bc75aa41e745ab8676092c6f4445fac3a289222aca371a2a127c8a343b59c6a14ea1c4ce35018104ee1e085b30619011e1d782f080330e242f1803908620224a6d813b25ba011c9be871718da16dc08b80ff08f200646ee8d6f1b9a375c1468d971b021c3c2e596568033044c044823d0f36006422a413b808e31b426c404780724df4218871701120e2481e8c6d08be178c2f385d902ce03fca6d8dff099a11c423591751c4e38bc1eb813b008e3e1c70e8e9d1f0a3df478186710b9600c43f3860f0246090c2d58f570f720ed40a0835d2a29011e02384b91f5a35547cf44b982460f5c30787d71aaa3e8475084b91e0d1f5e307812307ae3c2c7528faf0973025401886710b9612e2023c3d71f2e3e9c7d28f090902172c3078243008e20e4643868d1a2904ee3eb813b11963e5c75189cd1f49232e4658fad09c63222465c12307ae183c4658eab1d223a8433885cb0486011c6b048cb806237649e747d787ae3e1c74e8f851efa3c0c33885cb00624f3c30782430fad04ee1eb813b1f423a847cf8f971e0e19c42e580950062183c465413b89022684a468d0d0276138c751883b1f4938be7c68f8b1f2a3c147bc8e2989c6048c33893a1211d268675289a11f59389e7668ecb1da23b3c6aa8ec8939b00c4240883a88ab273401384cb018a1d1422a80ac98db0e242f384310e2e00e4044823d26fa174c26985fd0db6064410b815318da26d2711cf9b038a3a8270fc4550a6d31b606285b708f200646364e1d9d3a3e141498f1c9c33323c643849d1919381658d8ef088bf1ac4218871700724df41c48089207a178c2f385b7047a174c22f834f26b64cf40a98ded06220ecc1ae8c6d9b8a0ae222fc4310e2e00e4044845f0712178ca6d92dd03124df481e85e1047a31b47028e189c371c447d74b398a8e150459c4e198bc608f4089883f043e274c88f8e17836a384e0d880269c0b4df43bc8dff2212136408980c098db10c43a9875b18b237fc3974c5987820ecc702445f88621c5c01c83890112178c2f385b7047a42e422f819089830f043ad872f0765117e10b8153107e0c4418a836105d10e2621885d30c16199401c843101121c5c2e9860b26fa536c11e8113071211ac22f86db0da2064410b883f0c3213e222fc23d12561df422f84d918b213042298b4c98b3136406083c1207a0eb4702445f8d620d3c9ad831109b21b8c87c8d9d08be26d21c4c039086202242e9860b0e2e08f43be937d056a4874b9c811729b625bc23c84d31bfe15542b78389042e06240a989670dc61afc62c83111a9636744da828313b531660a9820d076e0b941ba82f117d231d46458c5918da4c0c646438992564d6c0c883b706661b54708883f200a359458d8ef1184e2fa46178bfb18520e246034e1187820edc702cb1b1b5138062e984312d7e00e46f34dff8ada4df227fc4ff254d37f60ad81329bf70f0c0ab821e9bf352bc1b94df784721eea6fac23d01de087a6f8d0031d8937b635883149bd309b4b5391a49bcf38acb6140198236044c055942d003202243a881b9227937965d989f9176238acbb24de38c3a36726f0cdb12ae1376e1a491529bab459423b4dd189764d326e5c4bb0aaa4cfa6e3c19f0ed60e8c2a292e923f646da6e2c9c71b8303dc1594dbb854a5cea6dbc05700a6087a6d9c20f21d241243228498826304c434393a89b5b00bc7584da78b8e41726d0c11b043d366e1b4821e86330f141e183191b25365619a88769b23029c10f417f844e0d0c0bf4d8f984654346844d8b8d9e058c4079759004e27340da821e9b0f361c6c4cd8902fa05d47614d899cce05dc72d4d87acba39ca006c00d20ad361600691729aff003476d4d7d801a3b026bdc00d206535e60068fc09147003445148eb801a23aa6bbc00d2e2935ce00697509ad3) (ReplayFast.packedGroup 6 0x49e493f834f1c0a365c4e7904b299549fea7c8d811b2e0c3293cd68b243a11dc93c8d072e724b7c93ecabd0a16340a918c0190c12082430182b5243a046c2fe86670cca5a44143831900fa5ad4864cd97243a18242fe86032d220c64b9c9279211b2db422b8e49169a19e43714b6d936a064218cd14f118e1864364428788ee2cc45d44209856a1994333973b250209c430185fd0c1217d484683330daa4a9484482870c36231c18690e30412017c23b8b6d0632316c8648cdca11b0ad433286672e764a0491686030bfa1824918962b254a065403a927d229e3d2c8469150a4fb231c30d86c8a45b17f4304922d08421b0c09d523180325cec23b86090bfa531490e8d0117524234598ccdd2cda0cecb9c8cb0964b48c45928b19071a2cc293dc02f268201b28b4c6cf22d20fac407498fad221f34131898f29b9365e1aa8dd70526365a93cc05f0bea2ea462d8cdd1a0e43262d58cb08d930f0c2e086c9106e56d2003cf6b000e3da249cc23d1271001e24084a91096215483787a3000e01b25dbc6731f412db65cd8bbd176e43245b6527789024f2c41e84a8a4df3a5c14a8f3ea4db029c013526584d225e2928cea705263c925d6cbb114c2142c5d648cf87820d7420588ce86cf0d9c39783b69c0b0eb4702524d9f5609a473952459a960c42920ca8b2b8e0a544804dff9a0e476c66e4cf3a4624dc2292c52509b5335e2a08dfe964b0dfc1cc8b24997f335c65f838d19e548c61cb83a30716331a916c287050a16d4ae7521fa43e33a41c68cbca4571de4398521f87320dfc66952178cf220dc189520b87220e741cf8b30a3ff341462d8d0719ba4c0c66451fb842a081c0c8504b8c061df42fe86d5069e103409d83ae95af029ca744261a24a412c1304aaf95ae48a45575147876e451c1d951e990ae182a8e8c4bf0a052e7e52f850b173d471611c81d70192216c76d51c38e061bfc82a51af87de136a8d6c3ef29f933d67a48f451e9a423428b8cf4a337179c6db8edaa33317f409d840d076546562e796551f71464e1bc86ff1d1509862f38260a32319e433f84daa31f0b441d9438987120c32075c0eb1391462685c959d2c25371e3128dc6a30b1d743a786e2a2eb5d5c84851738bca5c62844c3c1061a0fac844515d8ec2085c28351558dfe0de28a5cd9d0dbd451e1828378a26f1e6c2654df3818637ca89ac12918b1448e3829504a22719cc74a4d85806e53c46c24a3b94760362886c63d09f256fa80fc01b203d442e2289070a1eb04e45a550e9801a109a861c23903cd415e3939056a1830ebc16f8df8a1730ecc0c383ac88f70d8c89e83b303b611ea856d5572eaa1abc1a850a1ab22009a84cc777118d42561a49230a11f161c12f4327864e0c32846cf471e8612047a246c783de1b1a844c6ff0b8120062a08800a10b3b44abb8faea0cb13f410f49df845e277a745c7030b8105ce0b98e5f02ee3a2a82ec5232859415e395830c8d9b0d8c0eb83b28d931b3436485c0a0930f1413e8363136a087a81dc64b0c8e40ce27c9556a05f1864186502d89a61b92813c27f0b8107ce30e913d0d5e07ca811c6d30db20c3280fc02102c928be5178ce4a01f1a14383500387462aea7ffc0db1ddd331632389c729ae0a2a27fc05909fd2cbe597838b19893f0e11b81e49f8300bc2e493b69f4f3bbc7d1c75511b93bde0d695a282e705f40b98ef69f2b0274abf4f098492364c10f89b704c13bbe3558ee98eee1cc270dce1b2e36176c7ab4edb84be374c4db821e9d9f2ddc1cf8bb49d83374cacb4eb78eea0752758c5cd1d475c3445f4e55841e081c0f44e278eaa1d2c37048239046389c593482387320e5c59f41df83be076410f400182ea208c87a800098db31b47664e51967a0e5c6734e47a97e0e5c1cc8aee9c87120471ed08d0a97152c2544e3982ca087a44ac237112938de6ce840c9c6726d46b44e318cf21702717cf5909023d5a713c3a319d1386e2e493f09c23062c0c48a3a9c1f062c0c4821e9c1b01042ee93ba85fb0bf47b34e0b947603523a0cdd3043d147608c8111043d13c6441887f10c621cc27884f30e8214726ffc6ed111a220c43f886310e613cc28ec1f90a39012e0259550944b0fbc5124de9819a37626f1c239035a079a6eec75b0c3d3766358947e9b9b02ec27c4d819c6a232a6b7c9b5212d28b65168a0e9ac30edca9083109aab061c2064ccb82520592636c2fd1f411c4e38a8713207528b6612849f185528964b7934e8fcf26cc28144b9818a009a229c7610ea61b8a108c6c32b0900c627c82ca803310c4a6d8019007e013c09584d3099a4df4238856108d6013403a82110aaa007400d856f0376289401884b908a63bbc7e1902d1c52407a229cf851aaa114a25cd4db0862409c81790231d6e1204a468d11184a02d48af8077145900c67138e2f00623c247cb8ea304263df2018c3d706a6048c25c8f871e063a743f38243006202547ab878b06c61fa489a8f1c944b3eb47688f7f1f1a12e47d148cf88820c42108c209003204ac9be856f0ac237fc26985d308622684027804b003a1d4408d808b03165ce410882c1056e199c1598a25076e3e6422a8fad1c363d7a108c5d30862006402782090ea2046c045818b02564df4235856f1bfe134c025801d0422022cb9c89a105820adc33382b3144a0edc62c82f112ce)))) (q (q (ReplayFast.packedGroup 6 0x19a4089811b0c7e1d943ae8165041600e470e84ffabce13fc373420b82ca001c15a877d0cd25a7c32896711d3a3e0c7818f690bba34020b2d2a51bba001c15a877d0cd25a7c089811b0eca1d5c3ae865104161b9c6f4964d24a217142ed85f71126225c418888f02ca38341d78df9076e584c1af8e910f761d44858818906425462706c5db2c9a0f5418583051d264e4c8898eaa82cb1d7437387650eae0a4c77c90b109c238341d78df9076e584c1af87bb0ea2062419081649c1b1b9c175830b060a3ca49b28f149bd300e415a8113023618fc3b295e709ff13fc88694f88417001c328820b2ce25ab492885db0711082e00382b50efa19a46ee863f296609c4b9d8477221a082a680c5f7256652da105cd07041634026eec0071335375e3ae8ead0dbd36f61cc829c99eb33d473147399e6e360439c8d65251d360673182911cd135feb608f249acb20f42408e3d1e490f867ce8f4707c23db267ac83d1cdd294e0eb835f0765275e1338e0c932b1fcc4a2802b0bbd25167ce92771f211fce73792771ce11f56ae48e6e8bbf17149db45319de23aa4295c28f1e4d13fe03b8189043e35940538e12898301dc4e784b19c2e0eca1f0c2691f810e26a9285f68417316c66e8d0b24d643941e6416fae76593a052c4690a5611f2003c665056a001ca8186030bfa18243be80a5015e045c0b78f3906aa082c6ee87550c3238d4802827321a6487c06691991ec9082e05280af000e05bc79c8355056a5cec050877d0c12045c30185fd0ca203fc10583890eaa18646c08e35200a09cc869847f243e03348cc928f1d623d521c4c5fd0c121df432880ff118e20fc22086c309fe0654210914f08fe3d047588f46841702bc79c8355022e180c2fe877d1cc60a44734820b0eaa186471a9199019a434a105c6090efa231c41f844109fe06548a78e6682df1df430480a50232001c15a85fd25024f94210922d0036007402c86c3027625143be8609000e17f494084210d8604ec9f2803f056a48b40528119022e255430180af0ca203fc1aa820b107e10340cc85310dd6487c06681d71cd23d547b2928f1d8a3ac44cf816f02d2316c3ea8cc8800f180c2fe86090efa0294a5980071bae045c33283890142360446384411ea2064c8a74389814a001c7cf8f85022e39e408c8665022252cc15a86090ca203fc7c983891eea00eca508a9b019a03148e7883d07c23c9a1c4c4811bae3a8c41e854b0b9e3c9c7888d7f1f71001e33280a5015e1824003929b06aa0ad405094b30c0617f43be80ff022e360446384412286064c8a78f411cce531c6c3899e800f1994a5982b50c0618243be80a50ca203fc08b81110232001c01d94a11536033406291cf1e1208ec1c483e1212649fc6f484c125510f863be86090c0617f4057827126f251e49b787b90c3604ec8f78823118e1104361829713ae03043f9914f14aa0f8467a43898c0617f4304877d1b7a3e6c3dc88231eb646641d987551c921b548f7861f13ae4ac4529423b81fe39c47368e6f0a964222003c77d0c12029408c8111022e0ad430185fd015e194407f83551cc20e2400387551c6a4014139921f25124664066823b23fd001e46384412286531c0038167229e3d147a1854b1df90e2605783550c0617f43be8f6d1ef63e242e6802f132a010c3078825133e4ec483792b1251e3c841228099270e0e248a192131b6e231c0eb8530871320c4783966f0bbe42c436a84b109c20e247cb52b1a8f2186c7cc844102fa3d1a730c1190222045ca5982b50c12194407f8e711cd639b473784810a964a9c6808e61005203340628f089bbb18243be88c7107e110436184ff29ba06549528bad229e3fa24a2d4a1019a4bc44a281bb169a3774105522d8c124f9400d877d2bce48b2784c5fd0efa450c9098f090a62231a954d1990eaa187c72452a7ae1a445a94dc46d294120f624084a9107a4e9a947cf2105223d6a003c99f000d4a267348f551c5e3ac293fc2910d6a49e67ac82091ead424e8498ef8a46300ec1f780d8859f001416750939e3e152c78e5089822e3982833c02d1d8d25ae20b80268a97518c240854a8c27046428e800d12d508263098208a0970edc1d98d97860a448a35acef905223bfa18cc5cd0e1e424a104c0990902419ca3140a58c12365cb1582090c0617f43338665056a1ad418c86b524f2365c87182090c0617f433280a48d6b182430192792462082470e8d970f9a593c871962b0bfa199c33282b5254a5a2c03a927f0daa1104844904b1c6a08e40c79151145e1204b2586b502ea3b2a93fd2792462365cb15807504125a2c9528e1d0f9a593c30486030bfa199c33282b52d2206540be914f22a22b0436288c72b6a12042718e3521f23e2a93cc6091b2e438c1048d5f21fe412c36286d5229e5a42918c6091b2e480c871962b041217f49f2842110b61b0c82540a58daa11048258d810472029408e4319ad22065418c50c98c321c1a825c6030bfa199c332908911d64664702cb251de1365e30185fd0c123814a6d9763271201449408d9700724dec044844f2add365e8258e0529b64a0410486650cce365c220861923222d32825ce0529b618242fe938927de4a0410486030236199c33282b52d220c6403e90e704f213448644e058c12180c10485fd0cce199415a94b3003248c436a92a52112) (q (ReplayFast.packedGroup 6 0x1c6114f03861a19fc8bf90c89e03458c89d4ef994fa30cc2858c369de329f4619814b1d613bae05480269d6329f44c38c149d531df43048ea38cd23a7e31f910c9d3b1dbc38c925326253a4e61b916718292ce616c82df06a127161ba827d1389200e4018b39167e150c6914e61adfe13448824e43976a2ec42a38ae29c7b090408e4b15841a02b44db497f80664ae44bf4b0fa4162c3c1cc8b149c7302a44c94e1d87162c3a706c37f072e2c726fcc2d106e137a6b9784289bbb2ed41cc8b989baf0db409682e8961b0dfc1cb8b0c871317741c44d7f878626dc013821f025a0cc2147cf5f1d4a0a3c7914d71a54a15d242dc0cd2c56454a3fdcd010ff503ae066823921c658ac901811d10b603aa6b2c0cd1977480c8614aa98b9251842fb47fb95521fec65d4d018292261a67ac083087933b68d98ba0973f33b467749e5973e2e8a4ddcbcf14de142c5ec48538152214c013499589be136c0ed85270ae9264e3a88e3892930edc1d982d1212925164f2962a871317241c44899807235c244bc15d23a1214e6e981b1076520f60568dd3036a0eca3fdc14b130d0a8e12582a28fe7190cb4f47d5aed22e6a39ccd9d02751ad61e0821e8d4b3fd480a8fd529923baa33acead0e61189e1d785df8dbe0c2cbaa452b8d525b9a1f0c7790cd21d5c35243d5822e064a1b3d10713750c663a987650cd10b3e0c7805902b210a2164c63f0c7a0ad4a81811b00a22e1cb06807f2eee1d943578d8b215908ee3a693d6824f1e6c26d400784761d3c3ab87650c7a18fc320910d024e001c72289ba8477001ca1e420b8b6a10a20b2c3b3076e0b441bc4127824e3e140038165024e1df433482b52b3a18f4a59865101fe082c27f8f271f3e20f47c9420b800e059408b81270ca203fcb388e7900863ed47cf8f75295a42d44128827106221349b684ab0a163eb2093c0070efa19a415a81652b3a046408881170c7e1d94a59865101fe082c7368f830b8a08ec12485eb2bfe0c5c0af8013007e006c6db81991ef63c74122861105223d5c8e294eb21720d4c1af81b91e6252647bc83d701320c642388f8107aa177c88182cf06be3cc41a991030f060b2409382eb1efa13441b343d58cd619cc4e085d51f0d0c667bc809907ae18441228f7b0b8a3da4239802f1d6252b429f8825105241a48378783113e09ec9c381270c4e46f43fd91b68477001c0b2820b1f06171408b8e6d0ca203fc78189d7005a3b22105c00702ca045c3be8669056a567408c81110c7e18f43b294b30ca203fc10585eb2bfe057c009801b003a36dc11d85c506320f8439c84ff238a53ac85c906b08e20d7c0dc852b1c863c7c7c78f3307aa177e425889b0956189c1f78b3887ab176c1ea883127264db4335867509c2132c7c5452b8bb60f547908f350a56176c2e2947087c303fc328800702ca045c3be8669056a567411d94b30c7e044431e820b2bfe17ac0af801b0eca04646db85c50bb60c6400e843707c21ad486d9499019a06e485c8b1b0bbe3d5235ace430bb617147b585dfa95a209c2a5c7890bed0f8607f85db0b8a0f543b2928f1eda3c841f091c5005e0c7c85c83ed1e6a448c412852b90624e4c9b6866b0cea13842658f9686331d9407f8d811ce2471485c81b9293233d211dc651000e0ad4a59877d0cd218f40b2811704161d9408c95ff1b6e006c2f5815f2b3a044431f8e771f3a1d9407f8d7f0a564714a4c81b92171082e07f820b0b8a0c6427f823b0a96275c0168ecd1c863b2a2a5cf071c863c1218cc20b0b8a567408c811101fe0c642a5826713ae3f04833454b81fe17147838f010d6a3be47218fc1117e18447828f0f1052028486d9499113e0334313870920950c66ace87571cd6360411d8e630142535486d94990c2239d406680cb0632462485c80271cf606e41bc95f7225244e2105d59d01fe39dc7ce820b09fe14ae6b28f9089ff11b486d420bab3a39dc0218f9d0232044407f8f25107a35fc7b98f912762267c05090db29323c3c0b380cd0196412c8c48027030e57dc1a8416584163e1400381650416480cb15877d0cd21d943ab82b50ca203fc27f85eb2bfe006c42d95e70f9a3ed4754802b0a563bc485c8379063e0b4416f8f51076e252493285c3276d13fe1ea95c709fe3ed42a587cd00863aa47888f2700565ca44eb87990b8e43347dc84d11f4a048c76b454bae76214c7cf44ff9f6a39e47e08f7484170594003877d0cd20ad432880ff09fe3874af3801b2bfe3e0c74e85c51cda082c78144ff8ca2001c15a877d0cd20594901962b0eca1d5c07f84ff0bd657fc00d885b2bce1f34b26925121720de418f9691208249942ef44ff8ca2001c15a816501fe13fcb9d87cd24a244c482085de89ff13fc7488ea10a963a7a27fc995128a1fccb338e430fa9082e01589d682cb001c15a877d0cd218f40b2820b2d3e18fc27f8ea90eba1b9c2958ef1112e0c2c36f48978eba1b9c089811b0eae225c1a88993075e43046fc832129fd225e3ae86e70072044c08d87650312375c260821e89ff001c15a877d0cd21d9410580390226046c31f875d09fd214e788854b1f25082e0b28f8502ca001c328967104163ed489585db0bee226441694b71d511206b8794b68417001cb388165056a194407f973b1f3e3ed42ed85f71132214c25484811f25059600382b50efa) (ReplayFast.packedGroup 6 0xf5421d950302560dec16496fd2f12314a260c3c31b26092c60043d580fe01e408b811b000e4fbc60e812b06f65bf4629839b1c062c12151c2b5054610eca8196670b163ec4164c43d09a64f6a151c77d000e0a8c53c850b18325bfc16486c307a90a8e15183df8d86360c16483d5913226a2164c77d0866103c1648668854701fc03c8117023604ac1bd80072dfa09842858c490736380c580426186f62a241cd8e03149104ae13080070f723da4095800704c21ee2095c2a306660d3c1a6800704c22d741308007254a2d9c3be8cf502562d8c0ac8e608257001c1308b5b16aa2d5c6ca881b100e205c3ba85790efa0ad45a983bf0256579435e8b592dfa44845b58b650dda1f6431886688547001c1308b5d02563d7c003826127de1df415180bd0876105488686688547001c13083df0546045c003826116b604ac15a8a590efa13042d58665243a180c30485fd29f23f5c19e8b570d8a231c3648d5d0c3200e423b83d48b57001c1308b5b14b20a8c3be84c10b560d0c76f8b548b57017c68094b516ad0a8e003826107be3e0c003826105460f7e0418b5c854709840038b5d04c2001c5ad833314b208b41e388170fea246440d87c50236017c15a93ef00f201fc2d582a306960f7a2d5cb6714b22d8c05e931e854729641998b5b06a22d5c680893101790986151812b056a2e1c2d58da9047a0a0c7b982611f0b39a41318efe9ee70a8c0958f3e8b57001c15a805f170e17d43048da9254a4874b9c85aa9b532e1c30482a30256001c6098a7b068e3cfa5c3c2a302562e1c6c5cf3f1ec609a47344b8785461df409582b5170e486436086e6970f3cfc77f82651ec5108601d84711f290f7e1e18d8a85470f7c952834d0256001c15a8b871ee6199430482a30bfa182411e8da9269210826d4cda921fe4a04304929b0bfa1b6c30184410c323e145a6846f0d0613527b9c12b056a001c7b98a8b2a060a8a5c3c3df254a0d3400382b500be020c5c385f50b552e1e15a8083254a001c5c382a3a9660a8a5c3c0830efa2e1a31fc1b113a10f7e3be8333000e0ad431f86650c06182436a85fd254a0f7c1a891690786231c4758e35185630bc6148f870a823c221efc63f254a182415a800706960f7c151cc1317be2fec61582a318490f7e003863f250204ac7c192a50c1219941ef929b21c658ac2208619169a1a0c8828f871ebd0f7e00394b3250217f4301812b1f064a9436d86090cca36a422086191f0a2d3434183df1ebe58ac8828f8794f630ac2858c269f0b38d430c85c108ce434c341801b2c5644142134f83800e17f430486030cca1df415a811729f23e0c1a89169118e385471a94b31196006423b8c229f070ad4003860900be4a942fa834b0b553e065f38bf72a962bca7bec76f28cd3de653d8c2f185624fc57d4f738876540c545463f8efa3cdc36286df0cd218f431f84f89e6f1df4782c6691ac718f431f90ac8c4f332c189412b800e04ac31387b91ed1130600387b90981246600382b51e6e2d4a3dcc60916b9130600392a527e61b0c05e418d92320eda095c62702560634141cd931b4a098c6b1418d9ee617f430186651e0a1ee40c68f7302563c1407583b682573dcc0c68627025613047bc85fd0c0619943dc828289833dcc313818d025613047bcc76107824cf41d744c1a6fa01f408d85fd0c0619943be828304e638dc206840b0b761b0c5b6802112e25212141c2b5243a5ce403e81130236180c332877d09820ebc10f85b30e722db489a8283296104ae2fe86090c0619943be82b523ae04ac36286c902764f8a095c1171e0a3de41e083af075a15cc6d7812b08f93de630491d70226046c2fe86030cca1ee43be83b7075e06b409d86c313253dce3138f698efa3ce6baa86689e6f0924a8191bd29662d8273ed0fb1cf9216e44b956d004e115c2e044b19ba612c20c6c627056a1df479b86650bfa063446386c52b6a0c244b343d580be4864b9c953316be305453e83471de1063642d8f370c4e1aac1d386090cca1df44ae84530d863ce41ea818d047a01f45b6802124893ce695282b522863da242dd2a51e6e17f430486271e723de47b98965084e52cc42d83b30782064c00c823d0cca1df408b807d1ef9216e11e86650efa033442d819100fa006410b8f7da11a11da7bcc77d13493dce15a8f37228618243138f69800e3da27b5cb5b14b20cf45ab4f6996ba2f7c6158bfb184e29ec8a7824b0a163eea2d5cc1316ba2f7c61585ab17f53ce679b8f058c123c1279bc6271e3b1df476fc6690c7a18fc3578ede93331acc4cc45879b26161a2c0cbf317e22bcc2a1858093331a844e046279e3a189c79b8779069e0eb478a899892bf257c9ed86a711b53c7631380071e3a0d440c3830b2dda244413996e70ada308a79bc62707563c741a882391e62045c4e7857103cd3c761e186c511d64b3c4af87250d4e270484c46278c4e3c741a783b69e67075c28e4f1d8c4e0d3c1d78f1d1e6344447f7962a9e3b08f408981890f75189e3138f1c9e13304ca298c2a8c4f3c2431380ea9e4f30bc6098afb088e30a2792cde3075d189e7548f250072226404494b3009a00643be811302363c74334823b0f76189a792cf09022e11f42b78f1c9e3f19a488394989e3b1df41db83b306164f6478ac77d0cca1b5409d4b87970e19a2784cea91e0b))) (q (ReplayFast.packedGroup 6 0x11614680448b0b17142c2451f8a86147a3dbc49d0f6d15ee113857a91c310bc4704af7961a2bda130d20b04c12c361c88b0c9f77085c89a4fab8ab24bba4a7c5bb129d0d5e34283569c3f08a486b4dd18e023742700ce0100310c1e33e8306836f06dc70f4df5878a37d26ebc6851bad38562178e1482bb0574b0040738dfa01ca2c3c2490b0d1ff611287fc9a9f57d4b0d48cd805e353a2bdc57b119935261cc8d48812f091404b49058c6e2412072c39701c9218611788609f4f08a4a974fa5846e5b6a0b2d58902c93e5624b9502984b309466a4f93a7ee2ef27c8cfcd204a3f1c818820920513e3e84882572b013e2e00a91408ad742142b54f83a65243e27c0cf790b7625426bdc31126fe136a4a5c0a31af50f764a583dd26e13df626d84df0ab2132a636cc6d1e8d029605284769ef311dc2348f738aaa11f279bc015237d3c2618883b09ae342cc6b84f05868a31fa55dc341068a2aea780cf0106860d045354f01953a0d1c5c04ef7868e2a4a76fc53d099a14ea744cab102722c9a730c9bd16ed37de2ba852709b537b669e92f919a90ed629e84cd0769376e33f85049b5f38dc75684529b5304b410f4d95a79e49c484e4d838bfa1df472491769ae32acc19d8aa699eb1df43704cd38a8e342a648cb3906e5309e6938ac519ca2cec7be8c8c984b1bbc5efc76f24a92e1e6938b3b19ca4bfc5c34bdd8ede506c4604b87967649746674b7386d60c4a5acc9b30a092c6e1c08cd2935308bc559499d84e648aa292c52509bd257e5888c7507363242498c6c32ebd24661ca8b6a91c34874a998e148f8709cc220474197ee1f0c5f345eb98222dca130c2612b1a30822b5cf8117e5118e57d8c2f1856552c609437d8e8230721b3c6430bd50d8618883a705d10d5e1b082e2863302a423142d18c0a170215ac7111d11070606180c9004d060e0c18a7882570edc6fb83ae81d30d1c19d8a74800f001c095837b01d22d6c1b382b512622dac4d483c306f6070418c8b55035a570215ac00701d22d6c095837b14b20b445b589a901d2001c1688b6b16b60ad45a9812b0ad636bc5b38b6106ae2d541be834316b2469489f899d102d0d5e00380e916b60b445b5856b16ce1dd41168367078604ac1bd8357079e0ccc7d386c511d50d5e074800705a22dac5ad822d06ce207c40b87f512320d5c0a58b63069654ca168c367000e03a45ad82b502560dec1ca839b07062d5456f8b59047206b416888e103c90d9e074800702562d6c4af893116d60dec4d4812b06ce257a498c23d06f60e541cd838316aa2b7c5ac83c1035a3fcc49849a995be0e045ac86fb072626a45aa4357800e0ad40748b53025636bc5b0926b273a09c41ab95c492bf001c0748b5d0efa182478240e9a54a03a2473c227079d0c660ab851d1f8507060ab88e71bb503a6003831901d204ac1bd873517ce304c003812b0c12070457c83a112be30824d4c6b72455267613896509263147498a480f87024e120e0c1c101d10c66095837b0632203c13986a92455203e074812b000e24c4130880f06f61cd2498c0e906ce04aa18cc12b06f60c6435482a10eaa48aa18cc0e90256001c18c83670545203e5fb87c387362bca39ac34f1bd90d9e1bd88e71fe6444218cc0e902560dec15a8007010610ecabd95031e1e1304b33834f03821d044a5858b22423ec49278d708383020c79840e9a54a001c0748367182503a6074866702560d9c0e0831906f617f4139922b0cea1b441f58b1a86330704074866702560dec1b3800704e61cd42b98c2283830d9c0958007054603a4095837b000e07041a3834106761f0c5398a750b663bda0e0c36701d2001c61586670cca04ac00381c11f0e1b0c617813b06311f663618f8686cf182407441c186f6514c29f8c2306ce0702074c0e91ed11f0e544838314ed1d06aae8c528d930e0c606436784720dec08b836728a614fc0f6436786ce314a31ec239022601e403f87408b57480c0f244c19ce60f7e4ce8faa87ab013c3ef4367872a0e6c1c18bf3160a4c5460643198706301a0c1ca8907362922074c18301d2001c9528c2a8307001c074818318250b2611c80cd023907060f580cd2405060e0c1833328a614fc0e086c30b1203a43be812b06f6001c15a8d830d521ab4358869d06a2203c4e08f01118e4afc1b68e072b2e3de2151cc2f07362bea0e0c589030603a4199812b06f60ad400382a3296630947848c1317be29ec613853f234a08d40a5881f273a06640e0959715f50a8e07481831b921df4982836684c30e541c98b088307001c07492a51f0e1df418c818325be3c120c1c007254a3e1c3be93050cd235f431e8e4481d31df400382b527de03a45f084c103065ddc1ef82a283070f5415a818281d31df415a80e904c25ddc151c43b059210f2130c0e905460ad46e48183887610f4a81877d260a08ec883866927b635f4214863d1ac617542e080590cfa0cc2074c3df0226046c02f857905460ccc095837b056a001c6e482612966060c53c8bdd1832305c11783bf029603a499087c30fea1e548de926b03320d5c1258271043e30145fc832106e1098603c877d2e9219a20c1c07f00f2045c08d805f02560dec0038775234a08d4a29881b0a7e1f140f696fd04c206140c1814b038e2c02164c4150baa3cdc1a5916885470a8c00393ef056a) (q (ReplayFast.packedGroup 6 0xd2c9f7843324a2181c30086d51aa906c603f80790236044c0d8856b06a21b148df8bf1043e26dc055856b06a201fc08d811300f206c436291bf11ae2fc61068331054a42bc90c48d780f206c4089811b00fe15ac1a891bf1be21a9424a93ef022e001c199805f043e058c91188d6976f30ec60a92c91de1218614a8f5e8ec71b7c33f90548c4f3e7c75082951eb516065db8f348ad7046c08981b100fe01e43528007248a009c053821f0696189c2a982b904fa4dfc18941b180fe01e408d81171c0606c2298d64d0a6106c63b183510d8a06c43bb87311b7e4b3a0d8c76327de044c08d8351000e045c15c807f00f21a9419992df0362009c5f8856b066602a46b983211be20dc4430456b962a02b446881b50aea381426c90f91be215aa0d8d3ef00fe01e40108da90f36056c8bb8df11bfa394c87b81b115ee3814586858097e30d4496f833307de409429283731be22186702856b961a15aa3b1c76311c63bba3b1c6a5022e044c08d807900fe218400382b906962ffc922802723162fc43618075263208343b14bff8b6a455c3904bf18d4a045c089811b00f201fc9f7886106964914013833300be264c0da8e0514fa2ffc80d8ef91d6121861f7843308ee181c300885b10c128fe871840c90c30d2c9228e39004d1c8e8cc82c08d4b1c8c35286d9085e218490a82c090c31b6475182be8e471a9436c86d3085e22640288007022e044c08d807f27de2fc41a88723081e058c845821f0f3618f401390ff014e02a40da8a3f21e242d423b86f71dce3814b5587ca8e472fc41a8807f0236044c08b86a5085e014439188611c0e47fc811863d136e4304192922aa0ff1c1c811486180fe380a391cbf106a201fc08d81130d4a014470391ff10c20acc8bb827d075a1c8a430c6d90da617c48c08497184e13e2391c6a500a2381c8ff902302262fc408d835127de01fc08b8007085e2264201833300be41fc1599177082202ac13e847711ae1c8c26b84ad2dde21841308f631eb6353e32a8f648e471bac003868b0a7e1c8c6a78f5b19d654e42df90f51d89381e00382b897e31ac4352c42f27b60b042178fd52aae48b41a8909900a2045c089811b00fe1a9431e8325136e48ac70146a5885e3f54aab922d06a242649ed82b900fe046c089811721262264028833300be0edc52a9255064a0c7c464821f06e637c470287451c0e43dc5fa8bf117e62fdc57b88d524ae19543525255866641fc1599177082a10448df80ab1be211dc46b435f86420d7c10f48d79926235a916c42f27b60b041a59051085e22649ed811302360ae4217955700a201fc159812724da48b2928c021132602a423b9188a48b36a418950ff804243fc10f507fa2ee0acc05591bf092e41fa6f8d76b1be12aa67b18aa91ea948b610f812709b62cbc4c9522b800e0ae41d7812b04fa058c8e782b2a41709f44db51ff8c9a58328e8d3d1092d473eb2f960ca38b415c26f51bf864236a4936821e9e3f3c7c23b51bd800e466690a82b6a31f113c2e041db83c2076c10f452789be149c26d518989be136c4ca857522ff12ec4c951778d8a35fa8b4c1dd03ae087a8b1c6b111e9354ebae9502948b29146ad849f1aa5454e0138da9825236a2597c4fd08652c8e5918b2f2ced1d4e3b087530dcd45063bf94b4a273297419a8a5ea26b06bc8895131aa2e3ca2894c35f03b60ec2890d09509f1444e2ac90c286730d1419c510d8a16311a650cca5153e142c65050e384ae1f7a64dcc9b21c543fe19881b5285532266468a930a163222872cbe714e60d1c5aa50e3952a0d1c63b40b98a7e15bc2aa88d5191a349c59d8ac51a3e067c05c46b589b6137ca52852328650b8eb03867d025b04b409486b505c5149e29384caa067309c233502f868a0d0453c4ff5868a0d0419b8aa28c2b185430c84408dc31ddc3704d318dca46147fa4c9b868a0d045594c278c2a40ba51ec6150c9240ca51cca39147928fe03a84151c8924fe613945318ea33a4558893f164d28e651c8a3f093e34c2649cc931936127464c50dba9e6296286bc2f51e693bde5c08b7b093a2e0a730c8991c0126f673089bd1dee31d2866d3f92712192449a50c9a1320d42860c7251fa91c8e3918fd4a16b231c84750b39fae3e1a858c3a3072e320a856d27d1a0d2ee65dc8bbca14353dc1a850958c36185c8115093aaae1dfc3728fd5118e0d42846d39b2045419e4f18ad309462b42430cd4315a6218469c4a1f9936287c2518c989fe73fccb9d45df8eba1d3c2ef4ef39b3a2572151c2a318253ad68048eb503863bca831c7450a7602b48504f6b94fa594c5af40e981d23daa82ec34716d140c62da85af0b763752814c5b50b5e182a812d57312a14056abe90549feb10bc7154ff3a31641d2074c0e917f20cfc53c4d2f862a463c1884b738c364bb45b9828a947b28f469784a11a853fc63ab8187228d3f5e1f78ef89fab1d543a586de8ff330e43fc8c369f9b590c6834fc988ee417423e4fc78a4a11027e0d323167532f61cd8cbc971735c45c54f6f9e8e35b62c58f4c87ab02141ea85c093fb27f4bad89fd1ede35b2757c9d5093109de7f88eaf04ee3f2264acb49168212745a34c0989be136c2a684ca97df22f4831938691af31dc64a8c9911ae2a52586cbf317de142c53947cb987630dc5f58afd0f96302209dc77d0275) (ReplayFast.packedGroup 6 0xd2c36280730116001c15c811b0226045c23188610052058c882821f0172222415986db0db217c47df8c271c8902e6464913b06d2432a014c07308c60144044802910c222640458007057203dc1a586c527de044c08b91d729f20ccc70a9389241243342da85b70bb20acc89e847b0db2423485d836f08ce469c7fc83d51f0e208c05c447b92a21ad2231c0730116001c15c80f706961b149f7811b0226045c8eb94f908c6380401c903b004e51343a894f705660da49f04463a5be462c46b8c230a5211dc7b98f812932408a07bc0730116046c08991d729f20d4435880f70eee23a40c38463074e25c40dd87511326022436180392389118e03991d70116044c08d8007057203dc1a881870b06370a07bc3510d6201cc04593ef000e0ae408d8113022e475c07b86a51132414443084db0566118c23d89948d4b0d4407b86b100e6022c9f780070572046c089811723ae53e48c588f70d8601d42809571041a00e437a86a50a523f248a348f780e6022c00382b9231603dc08d8113022e475c4c989371c0200e481d944d05662b5c1b185af0c3a0ecc47b937a926f01cc045811301ee046c8eb83510d624fbc08b94f90dea3e048c440f786a21ac4039808b000e0ae408d811323ae03dc44c905110c20acc18984db26fe0da4231d065132503de039808b27de001c15c811723ae53e4199918b01ee380401c8027009a01d423185f30c4e337cae58fcd2b3e3f041cb8f652d4a5422231c08b0236044c08b805f1f0e118cacf87bb176d03de03983510116001c15c918b0d624fbc08d8113022e475ca7c80f70d8601d42809571041a3fe43528f791f922ffa07bc0f71325235e8c586270a623f348188f788a5311f423b8529119522261a882b321da0c9409585311be22fa2430d65f292d214e37d90988deb0d2c039808b000e0ae408d8113022e4c5442990512db253e4a62931d0de9214e039808b000e0ae408b918b0dea44f423b8fcd1b1e3e7a37ac08b0226045c00394f917fe24dc6118fcd2c9d160e3bb86f51a96160c18682b30d860da44c940b9945e3d8c05c8f650caa2aa23fdc39507262cfa1eac05f07a91a9626d89830aea37dc8bf4527ab9604e47e043d5900624fa07bc313129e149a039c6a500e60f5400380f7056d17ce7d688611d490f561ea82b88ad73c6493c8efe87ab01cc35286db0866175436c86d307aa425415488c90be638c21eac0730db60b0408983d520760aca1eac0730db61b4c36c86a50866175416093ef00f2044c08b833300be0924877897307aa0d4496f8325063e095c51f85c1025641b4298890d1fae2eda1eac6b100e503de36d86d3086600e42ea808501ee1a7c33e90a081ef0214027915b01ee1b6c4e390230566186c1ea455f9efa0eca2aec27f2ba61c82291c1db0765119633491072be101ce7548072836303dc390407380e60b020b8ca4502e2290c2508d5082e312742518a4080e71a940038113023601e403f81b100e611941a8856b0a460ae48c58171043e0c9419082b30e4215743ab918d075e0eb42af96e68abb448c16e84610eae38aa291c0070226046c03c807f036201cc23283510ad61b1408b85230aba4b3c21892828ad702ac46491768a470d7c291455d822e47941d845238aba0b761bc82dd1dd511960d8807300fe01e408d8113022e001c352834b0572462c23286c30aa601d4ab8820d01562ffc31e856b200e148c8f284608c7b1b0c0c3877711c60c322b5c3b3228e15768e18fd488cb001c15c918b069601fc03c811b0226045c23287fb074a18f4803855d227a407c2b54465a0ea05c45ff821f203e11923fdc00705720d2c03f80790236044c3fd83a7030e1ddc89e82b30b0646ec86047fba3160d2c42983b3043e264c80f879b284e4cfca16856b97fe11a218cc8891a8505c63a2831880e706c403f8113022e001c0398351057205c4362807f00f2044c08b92cf0862181c6df8441055243bc4e38b15129e0cc20b8c12b075e482c58a407382261a9403f80790236045c0038073057218f46e9900702e21b0c2a989b9015a0a0415487630dba1334597417180fe01cc0d88079022e046c00390070a7e18f40a383ab074a06f41a593ef02261a9424a837b0666407cae6879b11ae09c45b993cd130e15ac7cc87fb1d9a05c45688235156515ae02f856a930f045c8f248d7a00e06f424a805f23ca14fc2b5964f1df23a4a2b5c53f19d654e44c38889045a50fc8808c2480e706c403f80070d4a15ac15c82a900e61b0c2a9957104fa0a041d987770ec501ce2b58007036209c49f7834b02261a9424a807f00f2046c08b83332446235c10f8993203e1e6c5b9853d0f36136452a837b0a7e01cc1d387fa91af09c452a837b06660d8c56b874509621bdcb73853f0ff7017c3fd8f99173e0f1c46a8ded102d1fee6759539078e1fec40b880d111233549148d3c9113142ca038d388ff70f1ca2988170ff62034557456b822601fc08b856b041a02b44d9856b041a0d2c0d8811300f2046c08b89930f36488c26c93ef000e01cc39581870e4e0ae485a82b280e715d4ac880730e961c0409383f5111217022b5c6a500ea046c089821f069606c403f80790ad6455c2588777111115ae3528007022601e403f811b0ad6009c46b81268ad71a940038117022606c408d856b11af3804aab92c68ad7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46941ca88df0592207c61e8b010f9e47cc3ff8c42868b05b430482c1050605b430386010d8a4614206860904d60d1446194dd128a44021a2cc1d18a64c4c40d87e10d4a17d4124826d02ea03dc35280ef1dc6440416483b70ff509ae0b6857304d613bcbaa912f1e1e0b0407b88c905560d146c48a9106762a3c84c8aa10732362c194d4b1065204aa1a2c26b09de0b04787912f2eaa0d0419b834515462ae484c8abb073e18942c144ef84d605b42fa828309de1a2c2c38679153a2a7c5488773046a1aa455088ad07320f34b1a88190e86507233cc347067e31fc632850b0e3e31ea2c3c4ef050605b41358341068a2ae43548abb073e1894a6e8f6522e21c641d744ef8bea09ac0b68967230a19e42778a9d153e2a4419d8235151e426455088ad07320f342c3963489df0d1c19f817b18fe3204632850b213231ec6419019257e189463c84ef07a119e68c2826b06820d1419b89671546426455d839f157218941608967230a537484c85839eca03dc46483b7075e52c40778239035a1d9a135c16d0ae619e42c1868b04d6361c54f8a91281e1d4e8d2881911220e646a4858b264d1c7e3039533255e42448ba908b1f1e50ac3238719a386102a33cc58304d605b454e8c7f0d52329c1e5881b1032201c4488679194a25ecb7a8609193e1aec3628f0f029648e463446e7938e03da33cc7730d16329c31283990e3e1c6429f87430dda1bbc4838ca318e217d499f863b89a210f22c3c587103917be828862f00e9161e4528743130e162c92c458384d605b43728609230a161c37186c31942181c6ce86bb12ce231c2fa82c101ee03bc6c48a9d15222a3c54c88df02a22a5c2c18249092e187415945878c121ddc6c488ad1ea109ae0b6826b0ae75bd430486c525323c3a135c2c104d6399c1418d8902da03fc2b99755225e3c3c7a78ec3005a161c46390b520a200fc8c18f4300da13443cc8f49106235322c3cf0f119244bc3bb80f701de3c5c7878f510522362c21d812b29620ca4828457384d60a0c0b680f70c02181c34e86a909f2271c05d840b1ea23c5c8e18291075e3cfa135c2c10dca3d4c0b686010c0e114c8c289671b1203dc077826b233a3d342b98777213215c42b68ec305fe0bdc79f8f2b18b2504c9e096908ae73b0c17f8f3f0256547cb15426b8dca17d48c28967156e2b6c1c894011e7e206c3f0826b04920acc88d8add15a236bcb7385730c75160e13587e3063905e607780f682db05b45ae816d17d205e40b683eb8d4a3d2a0bcc16d1f0e05e453d834507d6001c2c143eb868a30ac11786c3267a14fc61683eb230a304cb6496112466207cb478a0f0f9e24d4611844d01d630a43ff8afa87d71ab426783eb0aa623dc7874503a7e60b02231c39122cd0f4e1f5920882db26f40b68f4a84eb001c50e416d82f214fc13a8bad14c22ec4361822f267a2ed4767816d0dca1b8c2fa877d17320b145d9416d84ea2eb4361933d176a05e42678553220a085410b816107a605b488d8bb287a71ab436b85e513424f940188c2720e10b16312967d0e862f7a13ac2750dca114c4b381791cce362456282c5000e17f4301883f13c21afc3618e491e8e127c0828abd157e3a5c2b7844f08c6509421342c5958e446c564856d157909d60bc853f04ea3c3c0b6868b1b0e0b14563877715625b1c564964b2c22494c993427582f226e400385fd0da217441418e67134204ec7a884d3099e228c7a08f491b0e3b0c78b83d3005e445c47f89e11556048c13a882500c61e0a1f5d08b20a2140428185ef0c5d05e60bc8d8714f505e64de893307d605e47a5816da7e61b0c35d912f2eaa1df44638007175a32247878249145e399c162896307220f1c035816d1036537c5104179937a3d2c1f5912f137a24cc3458179175a2ddc5d88bb30d865d7c5da8b990c4a4d547d38baf293e2b8a0bcc3eb12663c3c4de868b1e9a05e45628ac70b160b143bb8ab1159246949298d48858b2a4c3a9912f2eaa1b9c33c88c7216a161c3618aa504b6414400e8ac1054a3d0cb0384e31e563d2416284cb22462aaa0bcc933137a399c345817902ea24fc6928c8d19ca0e443b994f5079d24fe4de8f6e87d726f449986d70da23d2c4dc85fd127e2eb45bb8bb109f205741f5942b172242445c482c51fa6162c7e7493f800e24fa4dccf4b139226e46c48ac70c4a1aa456449c997661aa488d8bb49373174430585e729b925ce1cf89732841261e312865c92e71d0c476493f9cce3d347a3858b158a01ac5194933937a24cc7a5493791121b8a499c9bd12ce5b9c7a98f4d1ea21c3c8ce8d2691ef179430548e9926639ca46bca6f14da29ac5328a5f0c4a08d431b963491131df416048619ebe0bec7d747fb84c23cfa37acda905cd1a96872902f21b51766a808bbe8b0752ac733446393aa124a1b9c46306e511ee48782c088c70dd413e8e1287ab15d489b84dc86df366426d43698ff633a41d08b26805300a415bc3c501ef381c15b40b98db219e483f4073a27a125a014c0730116001c15c811723ae53e407b86c500521aa43bb92cf205210144b880b925be2264a6d9283294a125a05cce150996380426d402981ee0d2c039808b27de001c15c811b0226045ca7c802906f60edc095820d02be0c944db89c920b2444c29f80b9092e19349e882b281733f346ff402981ee) (ReplayFast.packedGroup 6 0x40445cd8b9d0582393c1db44ef808e0ca419c8031017605b43048967230a42642774339867244e2277c86106f60edc2778a6b14da297cb1f84a314c6157607589dc89df0d0c5d28ba70c4a3eb21e8cbd717b20d163128172865300c47a54217813e059615495e6806302ec0b68609008e05940188b8114b62dc4285817d16fa406477b8e708063180430486070bea085c36b834514d629b452f839125f6207445280310d521a745378329130d0d1619c834307861c7c4f242178c1217d44b39185042e29ac5368a5f066a0e4497d8a5d10324264463889114de235c9838a631a6a29a210bc609067205f41a189e5174a2e8c80c8b9d093a39c20b2c0bb02da18240238165042e296c5c186a907a22e1210bc1650d520d140b2868b017605b43048047042e0a3e5368a5f0ea629ba10bc34502ca1b5c368868b02da18043048607008e142c1478ba517b62f3427c935517a638d4978820d042e309c91b428f868a059434580bb0bea011c0b684ef07a22e9c46f8bcb045e181c4ec828e89df27943a989ba87a31894995434582ca1a2c05d816d0c1217d40238a6b17ae2e8c1a286a917b10d1611683910c4a3a743a1967c8653128c24e89dd14c62994227858282cb114c8c280bb02da180430486070bea011c0b28a5b14d629b452f8775072208d410d8a6f081a45bc5314165a30a05b430485f5008e05945c08b8316ea142c46f8b7d2df62dea0b2c04702ca1ddc37182838d8645bc5dc4165a30a02ec0b68609008e0594117850b06522e94a618bdb179a469440f88870f9e0a0c1a29335177e46b45e9434593fa5a1407583ef0b362bb4a7e8e2d17a50a0e3048282865346144b385f5051e27945d3839f0c4a5bec5ce849d07a246cc2a38ba1293e2b82147c60912b617d41c888df043626ec5e5828390220b0210dd1a5103a229440c88910c4a261cb3e858b256d05962fa894112862e8c5eb8bd9072208b4b22862510362064b3e886311221d1c3a186370c6a18cc31c88ed17be2f1c5b7868f0d1a14fc8c587d3080610ac43784d5095a086a05dc6a51e96011c52c816d16aa02f45ad86c3267a2dac5b3822f0c121804989881f110e2d7c05d868b09f24d546e88b6481772d9c361933d16d62d7c1f7918529fa2d9499a96fb2a55011e0b6804701763d2c78786a501a61b9489797550d8a426407b96f504aa0a9415582c106520a3c08c8c7d087610f40e084d123a6354a05dc0471e9602ec069cff501a62a4419d8a8e81a70d1c19f8c6481771b1402380bb02da3d2c47486010c12181c6e480d3058223248b88165081a102c8e18fad075e09ae79182911ebd05968c28967213223a407b88c904aa0aac1948861051e046463e81c11b0e2a445508a4b07321c6a069cf011e0a2ada05dc3eb008f05b40238f0f2532011c372826b02da02ec31d908a8177493c77c4047850605b430086090c0e17d413586a5008e1b4436b80d301762fcc5fa8be70d3a13e446f8c2717da160c16040d385060bc205dc0d3008e1a2c13586a5050605b430086090c0e17d405d8a8714f22a249aa88df150629fc71a965f081502ee069804702ca09ac352816d0c02182430382830d3a0d142f782c101ee13e405d84bd81de1c821a2c50b0d1617d42c38c4918324d5446f8c430b7e30f2069c0470da20a0c0b686010c0e034c178c69b0dce1032069c26b02da1a945428165008e314c3048c1d045a3004628860109f215cc270935101a6470c606404784d61a940b686090bea46140238b0d17e62fd45f388df058220445f64047a30a059413586a5050605b430086090c0e17d40238a85150e29e453a82352c8a237c40d881714fe201c3fa82f11b5e103435d86c3218e2a0453895e5266203ec53b824904fe0aca178c609150e1a9453c8a85046a591440d88070bea237c53f8a7514fa5bec54082c101d64b4c1db82c305e1011e13580470eee1b8c361916f1df1034e60e8c01188a08b4b22881b100e5794069933125a630345f0824905861572023c16504d61a940b686090bea0b040238587068a142c27740478c1218044b382c1230a181c36185ef02ba03dc07782b3008e170425e956d0d1210ac4a743458c120d1462840478b7609fc1728046868b18043048c1d180208b4b22881b100e15cc1a282c08ae7314c622850d0bde21b4a6e882b0c4244041f283ef1cf90d16069933125a62f8412482c301de5374178910105920eda0b2c26b0d4a0a0c0b686010c12181c2fa86c50ae60d1434586d70e3e1a7435480310176309c0b28a85150e29e4544935511be2a0c53f85bf9c6a275420541658582161c2c181648b0f4434628416582ca142c60c88df1879160e4ea893482cb314c60e822d072a160c37587430dda1bbcb3e8c4b181a0594880458397ba16fc68e91008ae72c345f98bf517ce406446f8bec868b0a0c0b686070c021b148c2840d04d61a9430485f5068a2a145438a79151208d4b2288df103e29fc40a8a7d058203ac49a8a49087e11349008a8282cb4ca49868164868b0a0c0b686070c021b148c2840d04d61a9430482c1068a31442858c470ae64aba1a2c16d0c1209ac16083450a16160a277c4ef01ed160e35280f70506181c30086c5230a10342fa857309df13bc624457381de259c303816321224b7c845812b2ad6432c13f930f0ff513be0778c191866)) (q (ReplayFast.packedGroup 6 0x4614319c0f70582044415942db80621ac416d42b98572078c0ee81d705820aac82c80c323350b6e2f382db0b4a0adc018831112ce4614310863b0c661014311801d00b6015caec807512a118ee15c81dd03ae0b041558da91b6e0702319d18512ce00c418886330c76253c82a463b8c3e11bc26f4633abb2188e69797128c43257484c82c10d7e18bc4b4851c85b716942e98001027e00c416d82c909a6078c23884211b9e259c31095fc85b716942e982b70062179c30586230d62179c01d85d30622259c8c286210c3e415416a82d905b618bc4e191690765188e2e985e70c1610ac01d91d308da02846d982b903ba0aac8cd4621a30a259c1d58ef323a6187a2d2cd89000200c417596911192537474b8e671d863bf402085a51cfa173472691968b4b41046c482b700621694355869f0aba176682a85bf8c2e186c20545a58ba63b0c175831112ce4614bb98f53227a172c9bb8f4926fe4264a9988c30aba43e410686010769164696f85ee8b0f392c0184583a4de3d422aecac70c4a2b22286d50f19e1118e6d482e886c30c4484c8361058204646d440d9813e0362164cd6d2cdd05ce1f980cb007904fe0188e4b08c60b240b98add15b61894000851310e21f0401886b105d614340de813f1dad143655b8d2f2d61118e164817315ba2b6c31280310d622b14289886d1056118c1f78ad0868b03ac16042c9806225740b987550d565b9c2b68ad082e70004018817305920d141a38cfb068a0d1c67e817702fa160a1a2cd2526560ca63128d2685931ac44b3895d2ec21b0430585d31dde0e9c6bd417380620004164832902e60d141a38cfa868b458c5a783ef1ab61ac44c184db0aaa12b46ac8fc519f50ca616480310652350a164c00105925d841a28347067e32ba1a2c0310d62259c303860105920ca41a2932a89df1a642d28692868b1ddc38486b12dce3ffc4b8853f287e0dec1d38d3d19aa33bc8fb86f323d61dcc1498c6285930b240b9d10102e6440499542c980621ac48c285f500020fbc8b182c909c253f4286886d10d620ac45a96fb068a0d1c67e8cf7165a33e4312863707461514454434587de00c4175834508c73a047f696651fb50d1631286230d320f947ee42c980620fbc35884db03ea1a1c188421b9f2a46020fac9512c4e0c42023c65f114e4ff2000c0311c9600c4000821b03ea011c53080310002086c0fa8047175a1b0c4ae8283868a2ed20faca6d0a162f34361895d17b6546c5d294c32ab24afc84883cd172a33645e982c3102e069486740478062011c141895c808f011ca80800108c6298a023c5f5043600c402384ef14de0fbc31284350aba100c53288d3093a18dc06e81f50cb20b242a38a4689df011c10d8001045e142c0be817700620fbc72e858b09de043c5e785838c4a397a023c21b000200c4023858314de48fc8b18a468b07128c2b9c17d02ee397210dc21b1779118e0bb817d1cbd0f46312876b20a5086e0008bd70062086c5ec8329a2de257210dc62502e629aa000c0311c9600c42fa8001065229841178bad17661b0c3b8895d176a2e641cc821a865300045d8404788c6280a000c92706520004023842b13f600c45df8bb90d86154c1f5895d26321334b4091c11fc9011e0008031086a2efc5dc86c307a225742ec400186520fbc0188463008e29b42ae8a65093a39fc7ec80011dc115767278a470d62260c2b6855509b629bc53484ad1b8d011e0188463008e05d473340478a1608bc0188ee10b16164402386b111ea114c2778bcd15da18f4a7e8bdb17a60e8c7168ba5250e0f22277c6b108a623d424e8bc315ce18f4a7e8bcb178a18941d192571739011e0878bcd130615b40238bce88c728144ee822f0a1627fc36186b111ea0fbc4ae94fd13ce281c50083a30a8e189492b89f687d745e471543d1881e5a047f343299b0e29aa178ce7f02ea3b820bdc56d09bd05b62a093351f5221fc0fd8873236d02ee1f79282808f1894771403182f60fac0b680312eaa243c0bd80310dca1a2c8979755008e02ec5c08a5b170608bc7a58b7516e242644638b850c4a0e644008d2d2c7e2dfc29f8b7925a23bda05dc0bb0062011c0b682f10686493c5cd42f1a49e298a05dc17b00621b94023816d0d5202ec7f4417b80621b94023816d0d5205ec5c28b551702296c2858b7d12f61b0c5c195ab0c4a2dd420783991dee23cc5bd417b82da011c01886e50d521a2c0bd8b6b16ce1a9405e86c32b562d6c20a935509f22d946e88b5e851f09fc07b417b82f605b40189755121d05ee0b6804700621b94354868b051e05ec5358a6d14be29bc1c883cd1032207444888a5264e162c4b9417b867205ec1a189e5174a2e8c5d39019073e18945ce849d257e33b2147c0310dca1a2c02382f1051e29aa178c031008e05b499580bba49e1762018c04702da17d430386090c0202ec0188dc906520bc45c08a5b170608bc1e886d108c610343188d2b1dee575a231c5f50c0e18241e88b8314b637243008b850c4a24f45bd8b752cbe20042058e3516fd0f465c18a5b12ce46145b88b752132231c5c286250732200449e916716fe2dec29f92d116f10bc619480311b9202ec0b686010c12181c2fa804706721b1427782f107a229ac5368a5f14de0e44231963f0a8e128c531855d148d0f461a183d1174a2e9c1cf8625127a) (q (ReplayFast.packedGroup 6 0xc68c285d12b79003e14082b2800300c47258057001e00047a58a7b16ba0d1c60940578c120004007803100ae10ac14183eb0342003c7cc80310506015c215800107d618240078285050e534c1a38f4a850f00041f78c38850b2a149968a868507003c7cc80010c12015c21582bb23160fbcb5541418a2e2fba02bc1410c12015c000800f006210d47a591812a06414424b82c11ed6251422790148283000400782830c12181c1608b5f00022d9c5b4877100620d147cc8adf2a5645e449a843f089e11347798b6516d6510c945920080e3462c07b4057801e0a1401880570c1201c40a042858062000402b8609050610d420781a1aa563e620cdc49901f2484a094c0cb0971003e0008031001e174c0948f8713421b0c358895d0dc61df4814860b0bce1794b8c85d70aa608341028287099a0c54bb987168253003c000803100ae42ca074c6090581015e215855325be18042c886090d6255b482a831126fe03dc13f84bc801f00c4000800f0d623e1c361805712ba40a407485e70bde18ec61140e98062000435880f7058203bc8c282b318461ac414384772ee644f2007c057025210d40078057000200c43589185033603a430089531186057c16a821508524154838861d0bad066ea9980e8801f181c3008057000200c421a819b001e02f4207952b1e8d066e02b812982520506018843520a21b144ae95030556016c35882c1023a08e431141298062015c038c43520a21b144ae95030556016c15b86b10582046409381c10c45003e0d082eb29ba59bc73e85cd1cce3bf445f8041104a20bc88187ad00e23a5c6d681051176003c04a8f171e8a44f48b283530cd60b641668f2a80e302bc2e682eb1cce22fc414889f1056223c41787c1005e368c3588f53222a13bc2d4866f0cda1c2c388870f0c523cfc7a6865303c61d247618d8914921f440a0899f044a066c0e84057800200c43338609134a3e1a000c0311c9604a40008dc9006201c4164826b00ae5a2a038c0710ba604a4000803105061ac48c282850c16179416080ff1bca3e62142c031000201c4141812908563e6429183eb0509148e15d918b13f90a0e4748f4a80e3000401880711e961b9435581290cb210f45308283176501c603882c900025a2c000803100e20b240948dc904d6015e358805680e300047a58e731ee23eb478580410b9a00bc47488bf105e1e8c6c38070850b0fbcb4241f58c9a18ca094c0311c9607d43be80011b9200c430486031b06199432f85872d1617cc2df861b118e233c1888d4b26fe005c010812908020a14ad884d9054e148a32fc2c92d15161e0188d830c0617f430481f5000216ec7a5968b11d237545d441f58b0e1df401886091b0619943588967118e07d232cd24d1e9509ae1358fac8c770d84697463381f60aca310d2690b81117626d84df09f6582a1b0c56f09bd0b4e2c58ac485930a9407b42b9892e03da143d7732701000601886b1000107d618a8007062207d430f835d26fe35ec54d84d883eb44b494d84de8003000437286090efa46144b388c7229e00c435881f484b7096c15c827f2dc507d600086e50c121df437186c3175a00c414383150efa1b8c36186bf230a259c46380310dca360c2fe860908a60c4400382d32e26109c07b966f23165c940fa83fb05920e942b7937f09b10b261d982d705910b4e009801d05920e9417442c987660ae407b81b184fe06c215cc007211e096ca12827f2d210a1e3be86e30d861b94304916f2159000601886b10001098e6c08e7883e70a94997413f8036007477a800c80031b9401886b100620c540f982c9027e000401886b1056e259c8c28057056e18cc07b88cf054e4e0432f85bb03c60d841d94057862246144b385e70c420ae43118057284a294c28e41f380020b240f98531119253747c282951cae098c748400b801621d20f9c0310d62000416482d30c7600c4464865903e611741ae913d050d07ce169863b0062196430081f308ed196601886b10ba600c432c835d07de40a4779828b002a006c160903d0765196618880308c770b4c31d82c900621ac489587cd02fa0bac34496651056477c436866b0a2213840fa463b8002174c6da898e8baf03dc16080ef05650b4e000803105a646142f085d106121a7c2eb86170b81175e2f0875d131e0ab4ada914285a7000416482d30bae232459845d78f9a05f455e42d38062000409f82c90cf20adc30082d30bae102c30d86ae8baf259c46494dd1b0e2b4c3128ad5213235c222ec2eb1192196413190fb1df6175c78942d38c0e18043e6898f02fa1ac43e6912b05d61a24b3291df105619ac43685c10c761444270803d086a414402d918105a61174013463b8d1244ac8ef86731e7618ea344ceab218a3ca233cc5d30cf240a430586b10802179c188801527aa263a33cc42b0cf23fcc24988c92cd63624a1146798f9a593c0be94231c56462c15d465facd6162c73a82631e1919667358e571cf65a4c732463b9d563a6c2eb8e948b4b17242e68fea85930b24358803085930b2418a8030897b03dc25e82c085930b246c4813f0062169431d8f51087a2b1c31286b7159118ee2698f6e8b4b0b2437242db95a6189456a42c9827e000401885a505b6027c0b282b71192255c467840b27024dbc2dd82a706c20ecc0f182c885b7169401882db0d62) (ReplayFast.packedGroup 6 0x5c7c0db81891bb222ac40188d885e73cd41798f5a91b30da47b048ab89a6134499f92e7115518fe0da863e836f13b42ea823d244206dc841811c836f1ac4269971f09a21b6436d86a909da0fec0db425990063d820dbc23d20b606dc1db88031ec2096432c48ab89a24e5c11e88d11156274227fcfa5019a4d1a276c4d3047a020c893818f02a6055450984d32e3e1aa4276823d0106449c1fb83ef09a2287499f85390a6e1c0427f830b20b602840558a2089ff1b6c1d888d909fe41d4510ce05186d2876269971f0d5213b41f7800723622874185910106fa404a50ec6a907de134cb8f91b109da020c1fb86db0db209645de44ed847a020c0c7815502a6449c2698a130106449c91083f709a6134411e84ed0a6e416c050811c89db1aa42c4808307ee0fbc19984d30d1646c48b686db0db209645bc8bbb17364d545e04259a44208f48938dfb031e054c183815526ba3ec482d974510ba096488f827d09d9284e0e091f494031d5c2eb49df92c6277a115c963140208ac5144a0796ea476c5c042cf859e10d2492c9251eb517b62f68428940b18249ed400f801e03da501cc3b15fa30547e28c34924b24947cf4a0192c6277c55b49ff86fe0e645cb49fd8b26538443f8873183630849008af893f73f146254989ab8e26241488a8a897f008425f8b588d8f4b7c36349f9a1622c3a4efc23313bd27de1cc9258927b24f462c49eb85b201d2083c23123c6041a4f3cc7723b232624eec2651f3914ee3ab853a92b73d1c73882691f39230e2088eae8d3f1a7c46147398c061ce241ecd4112b50e7e1cf8c10882b1b2c20a465f8ab2197a079c76f2e0d003e079800e8563185c158457f803620f2211c57f08450046338801088ab1154b9243b59c6a0ed237fc6ff19211ce63be8738938b27141bb49c9998a579a2adc55b214d184e3b086128ceb1ddc33a49c3867a34024dfc64d126626f6209893e91af53645098c3f142d0b66106821511ad0b5e16c82d693770e7457b8385163126e65fb8af30a8e2fca4d2c16506190e7e1c88385073e331a1edc3db1d691cc6398901a865b1a7c196498f95f22c14583857713d1261e177830c870747440fa42ffac2e289a17ecaf718d638745f342b18562559217dcc9d18ee0e0c63742f985fe0be417e8ec485f30bec17c8ed885ff3cfc7a982ff1d85260e03d802692f73d1c7d082fb1eb525ce8c384ee92d308cc4f5495f9b520b824aecf5f2af23b42280d53d0a01256eaf98d44882b10542804953882219242494951a0e212543248426928b2cec59b850b149d04ce01081330986119a191c4972a060c8a48cc0f513aa41c21edc91907b5250eb8d849706d92506b139024927f03d424c493d87820b82499c02701ea442a342c2e10d0a0dda493d1c306e924660e381c91d1d22a601780351cb50db6904908b27290c8e24a849301f257fa190c32106460db4144821e871f26fc4548cbd06a60e3c4df48ff99ce34a41cd8b3c85e70bcc76647db9a52349c24e8d148c7318e43ed40f581ea400247ad0451a1123ce7c190ca91d333741c98b3291bf276c0c7480984562022348d4a70b9e1a423f1c7e31eb5235e05689b286db087c1b686f4916b26dc19848ad9d3204147ad48a9963633a2453c811168121c60d7853685af0b5c6e2486b85ca054c0c7412f825e5a6a430ce7b1f6e099c7894823869e00a23fdc4db03de37c23f1d0d71f4104b609682e48fa7462c82881f48fa33d6c7d082ff1d990bbe30d836b05de352a398ce0d2c622ca22b2cb3b093e2cd21d1c0410bba15921bec37d0e6233f41d18b2c8e630e641cb8b5081b7036c398462ba9de18aa3e0c0a31b2118863af86208eff033c06389b48e2f1dfc38b8a4c8eff0e5c8014753a43e304c6038383185d1d266ee8b5c8547208c15147478efa46f238fccf30bd5196632c8b5512322d6a38dcc5319fa0dfc66d47199a2a28dc24f8d268e2f0e6452b463386d618ca385cb0513d2127c57f47078efa04ec55a46938d262d9a1b4c36912bd117e22f8ce48dcf116c013469f842a2c5234cc20703cd1a4e24f8b608cb319645d3839117091a3e61b8c31093e2842337cccb1b3519b665f94cc8cbf130ca4e4659873e0e645ba45f98a8e2ba22cec5cd28f6445a2b2d1490bf1117626d84fd08b90d164a980d2867345cc2e08db11bb5015621381f700aa113c83840d381a60ce45b8425b97ca07da000c25b068a19bc00044bda0a2095c0b18de9136d096e25e8659058203dc12d8001048216742c89295015e15342b28f268cb30d1421e44bd800212f41a2c0010efe197c336800104b61964003956923fa3dac06b83448d1b45943af913c8cf3001c3c091a32a92035a337c66f0dc90d1689983448cdf134cb70425b80021dfc12d865fa3ce0b0212dc0010efe3ce400096b500024fbc9998207040a47f4337865f0efe5c0416085fd01ee0adc1db83b31b0616cc4b6827f0e42453c12d466f800219b407b93ef266647f410280d70a62160c15288c3171519b64b780008cbf00043bf865927de1c8a32cc6090002194e9f782c08c7741241d746338c361c1a314cbb30c4a2ed2311c0f70b2303bc71e45879b520b92291d0bd058112f607b84b98f0248521f5d2a105810d16b888e58850f41241d64283a39e175a0d0c9f91756127c5d840018326000202bc5e521d1)))) (q (q (ReplayFast.packedGroup 6 0x2b040a88aa486ef4424465872e866f18ec07b42899afa109a0d8c0a903620a22193c8e9190909deb48897904ca2632039c0730fa505160a28276859f465480e428380b6009a130d6031afd09660c68370847b0a5473441b18a66119a0abcc1715fe0e04605408386820cdc5fc407d81822fcc4dc916717cd01de15683268023098408b8011050644d4843856f0ae208f40c88261022601dc03e8e032ce6020c00389b502ae054c07b84ff04b218fc1d7904903620ed2141c2610312004411e8113056e273c10f42619e62004205cc41d25bd004605c811700220002060c2610d09004605c8111047a004406082b7087a10d42f286db024e4d240c782cf050603dcb2f84972e5e1ad21b4c14515f609de1c98c1281830d3c008823d2692063c05c80c10506054c003867b04ed0d563548ffa8507031406589b484ef0da46c78f64832b18a45ae414587220e7459340c18172045c00080b9022202e408b80b90182027c04e8021015e004411e934906aa051418584df0a4a0ddc26d41458172030404e8011047a027c2c3818c81830d3c11e9127002202e4057934906aa161c1db818d1bb21ddc4cb8165018102e605c8145042a044c0ca4145817208f48d480b9047a59cc0a28735017208f44b2893900fa05145b68283010603dc27f801103225ad43a080212c0e308c106829f000e03fc941847d08ee3dcca16837107ba146c13b4741800e189c29880ab08ee4fbc7e64283817208f4b3980b9028a0c5449c80830172259407b823d00fa051415b8b6d09fe0044093800703221fec26d8525041a07bc14193ef1c323d6a342c9f90e810a1e99e86a90eee265c3ae80c192e203020a2c939010601f403b81450172004411e800702260adc6fd821f02a60a1c31fc6b1230a1b942029713062227342eb44ff92a202ac3e942879bf60edc14381ef132d130e0038684828b02e4106814481730adc49c80b90312004400380830db6136c26186d5069a101411e811309fe049c2f0965f29da132a05cc34d056e217449c8761031208f408980f7043e274c81d863f017242545ff485d927206249af955709ff004426d84c3047a001c08984ff024e087c8b588ab13a11d860c4801105421aa43ae87610d86234426d4387980a0e1c57c47a991c63ba23c7d16f0541135627c84d48e57482415981f52bf11c062e7878e8d0b43f47e6467b8d5214947744587831e055c4a7886a89db1b6c7e34377a28e3fc439585570181017602e84b086e726ec17e41b7815214bc33d4011800e0dcc04184ed002206dc372437380220002143c0f7050e0632008c37700fa01dc0c480111ba60dca2bfc2b7043d0dde0088377047a3fbc0c74461856e45a21dac46113b50dde4bb801084b326d4ba288c90b6a11842bf4243856e28ea0bcd33f227a0a2c380853482ab05e408e40db8b961ea2008c011047a09640c781532442449c6fd81b7048600ec8e9905b018a027c0aa94a1069e1a146f883710ba606dc9f786010dba0bf41da80db236208262ba8f6082ab00440db823d04b2449c9108dfb031e090c01d905b013e0ddc0aa93490412161a342c68510d5161e11e803b20b6027c062818f2442449c6fd935d080216b42d897450b0e37c45f4898916ed0dde11e803b20b6027c062818f2442449c9a4831302aa08f46fd83770412420a1bbc153000e16b42d8974505d228041bb479f852a3a9a141cdf106ea0bf20f9c53103e64902121c259127100461a780108413001c21d9051050500460db825911b20fbc1fb837b047a063c0aa9221224e37ec9a4935d0666059c00393ef01ee0edc1d6829f20921ddc1a986fb2e162174435962303de3eec0fa95b7011e473c8c688df048600440038ceb015e03fc47b94c70f3e01b40168ebd1d963afc1048ec88f3f1e643cf9069106221b44c285131f1a3dfca318f0a930b1dd411a8877053a206483587f104f60a5a47bd0891cc639bc1048e6c84875aac008cf991e0e39c41218f971f423b347bd8123005a004246cc23d04b2063c0aa9221224e37ec9ae81b7000e0edc1d687770df6423c46c85d323d1236607b9557259e175c824827f07fe367233ac3b7075a15b437d96e684b30d3c46c8007010613b412c81b711ee15b49bd85ad0b5e3f5433a48f7836e001c04184ed26be096446c818906660d34aab88f70226274c9f7857491ef001c041853f036e08f4235856108e224d4089821f0c7e257c6f88e190c4e5a3246cc34f000e020c46c84ed8ba613b246cc34d04b201f403b81b7047a001c9af95571faa0edc395908f075a044c07b90490bad234626184ff80fa01dc11e811301ee1e6c10f89d10996029c2db825f1b8109661a7825886e737d407b4259836e13640c4834d2e3e096427f85d307f21cdc9af8fd5098646c41b948ab814e175a27fc1b709b20d340c482592e3e020c00384ed26be3f5443e84c30106200c1b9c1ef00fa01dc1b9871f1ec10dce1b980f6898708f426188d113a109660db84ff0ba6096227fc1b70106001c27682599faa5b9c1db41b78baa134c0db8193130a0964066908684b3001c2ea81b70326020c2768985096608f40c8815702a6083426984d10d621aa489796070a720edc1ba871f04b113b647b8e00836f134c27681b709fe06dc27684d30baa08f49bd807700fa033480341b78d5213b426986b1069a) (q (ReplayFast.packedGroup 6 0x2bf4324864507de13e4aab8607001e41544ec922712b22c04201817b0a162c0c1178b092546335a05fc007160e1dc411786310eba02fc580814b0a16550c44288a50cc217d4150975516120cccaaf8afd00be493a05fc0ff02ba2bf41f780bf00fe01e408b80271d42023c4bf8f6c817f001c5838afd0c620004199924f0bea012457c4067845e1dc431889151226128c2cb91cd10fe221444587f510861ecc45286610b8a09b404b8af10c9a2bfc92392e527fa4a140338095278a1e9c05f40978b8a128c1178579077e037c462911d0ad2043402085dd0c2200ac04985fb1126417c3c1809704a205343cb426d910a1ecc03590d521e62bc43268afe83571d5c3a7853f2e5a313a095cb0515fa06ac2268b03089e09b40958b070ee2128c4f480111c562044524840308222c04117850b0b2613c425684f909b509b61f78afc83572c1449a89e909462c1c095c0070e1623c457d40d1adf62c0205dc64101fe5cbc97980d107e6182421e40a78a7e1904053844d08ea4b2c4a983f11c69029e05d8c4e806302ac298400f802200a40188011001e10bca6d8e15000e5acc2e885e51cc2044c08b90e70eee03dc828801103ea01ccbb980d3014e132426d40a782560be42c18be880630044007842f29b6385420e80072d66174481494f91cc2046c08b83c311c254cc0b1849727ce513c018847d2122439c2b787771a5e44a417c853117d100c6233852f2209003e08d80110062003c99980a725be00a40d590ad1e9506ae008802900f201fc05386c525be0f0c018811b2666003c0088e610226045c2fa805f000e31f40d58f47050e259c8c28d310dc6426464996850ed224e467583cf10361f8413682491e960cac16a84df062a3df41ea974d0502418a143c0310236044c00781ab1e8e181c99980070d3a1ac47578c92835701e403f80a70236044c63e80270c021b141e1811705d606ac36b84f90b7e309c34f80ad065a487415681b528dd06ae0078f4b00f2029c96f811b2666003c0188117002206ac9f384688357029c362832b02364ccc00880a725be00c48c289672132044c63e807900fe398408b84df05f2136c4a78f7d2e9a0a0483190f8814f00c408d9333001e00447308113022e029c22b895105da42b403f80790a4a114c0938993004e06ac3a285b9050e0be2292d333002242b430084f91b4a00442df8469ad223be2176c951014e0bac018811b2666044c00386c705da174434e8eaf08d23f3448544698dae1b0c8ae90550b7e1b42176c0a705d61b1c008800f12a200c408d93330bea017c00391851e8e0bb4715855f2d09115e007801100523d2a053c03102364ccc00780110226045c0038029014e3214303845708d214946984457ad223fcc24a8c931e8d029e00880a70052003c08984571e8e003c018837b02364ccc02f80072d0a17d4008855f92725abc6754469800e11a2053c03102364ccc0078113022e001c05388230b06115c234d6ab1e8d115e8bc8498814f003c0188117002200a42c18bea801f0044089811b0062178438f855f266642b403c8e610666114c093807f004e003c5dc91851c56029c008803102364ccc08b964f1df1029e008800708ad003e199918508a64f9c053846913261d34195804d05aa003c82a471fa5be2e2a140d3e708a6046c99980310022398408990ad00fe1804303828709b6049c013899508d2264c3a6832b01ee0a04ac0455f866617848c28967023600c40088e610226045c0038b8b1ed6013496f8c7d0d8a4264b4585f311920cac1ae82d50abd178601880110bc11b4608b807f20aa309c4f545e18d620132292c69d1d5d11a68c2896708a6439c463899288af54e41a38cea836f4bb44d240a98b06308a026cc9b1736298c1a18b7880630044730811708ee25942f082b7006250b423480a9009a180422b81b6861f36fc77441b78022398408d8113022e02ec26d8941024e14940db837500520c3c38f85310d4a3cfa22bc4f90da21b5c61340a990b600c44b28469285a17840088e610c0e18044658457015213e40bd8941232600a478448cb823600c44b2846900f201fc15b80111cc2044ca4c88cb004e102c093485b8062259402684698022001c234404d80ea013403f86070c02216a4b2c555002239844c045e18022398408b956088d353e481484688063044c24c85e10c8a00c44a884f91a61254600880288063004401481130932001c0184939927233bc1168ad0927308d44d448f799de2b441a18c9891d30cf41a18c6691bf36e4b7d864913b2191446cc6071c89234604580008b3f153425d8edd0b3e1d54aa748ab85ee5302450cc2d141e128c615486b802e0074043485da32230223fdc41b0a0d1e9616484c08ec31c3c27788a120ed1d06630824b196d1ad61fb803c8d0b346465a95e5199d19ee03787a1278918fea248d0c82af2c8c0ab8b20800704e4001463b8ba61002293c011000e149a319c4710e6d16ae1cb8cea882f33941cb8b3a8417105c1054587847216aa299ce7702ea3b5227fcc4f13f90f766738b3d1a42111c694438b8caa275a16dc011000e0b6a1c3c6c3259d0dceaca8c1e82af12740ab8373163e0dfc595437387160e5c660420b9366580a076c0ed01e2082c3d242fd95ee0dcc1c382fc850b00440038284876b20dc319830c873b4e0c61043819966) (ReplayFast.packedGroup 6 0x4411b81891ad206b41e080370136268c15782b106f21d5c23d42af835a09b41b8428d851a16ec2d8867d22961df4053428d82a6004411b9775069e0b9443581891ad203dc157943d27e909b615380f682a748841a78237078200440a9955704da222403f4153846e5dd48888153060e09b697b911102a6131c910834f035a08dc053877d04da3f5436f837906ea1b0435f8f7d01ee0cdc13f83ff0b8109b63be83c10d5a1a7436989c1200a0c3210fc2e306f106d6154864e825b0adc33f411b8b9e1a5a056c00100f3254403c40ab87b6019a03fc83704d901e60da8f510022087c44c80ad025a06d408b811b022601e403f800f1e563a5c7a38f4301563bf47a786550b8a0a342c240ab9dfa03fc7a78da51e963c5c17480ab004e1e6c3788f48851b17742a5889c843f06d408b8e97036a003c10f828c85b33d3c32a8f46851b003c0da812d1e82169401983ed104e1e247a78efd0bba17da10fcf4709623d3a056c1b50022045c08d811300f201fc00780ff068a2264056828d2d22087c04780271b5235d40498dee843f59c474b92bd1e8102b61a281b5025a01e403f82d905720044089811b056e36a40138899022e11dc007821f085208342db80ad065e1bd47a382dd0b060c2437242dd85ba3d4216cc07f00f20044089811b036a0adc1a28899022e11dc0969533081e087c16c84c909aa0d742c144d5856e046c089894f08c513260078f5105ba3d1a197c27d01ed087e10f8e17099254cc2f6832e8993118c9bf85b70d0214142144345868a06d403c807f001e3d3c7a3811302360a3408b80ff05d10a3614680ab22a50d160da83451e8d12c632a8f50868b06d408b9691001e3d4448682dd800e30e432a8f4e825b03dc1a282dd00fe01e408d90ef26b2044c00782a51c9644bc096434585ba01fc03c811b21de4d64089800f0b6e16ec2d8921904be38dc15284b10ece464c4be42e99ea23a5c7a18f450caa49da16ec00f1c96003c03c811b022e06d403f89291c06030479f412da16a1ddc25894b10ece04b20dac3330022046c0898079001e001c15b81b50eee13c4ba380d311ba061c35f852309aa175c6d4866f05d106d600880f7056e0ccc08d811300f201fc00781b505ba0aa472586e50d3a034c1a2917708d21bd216ec1b50666003c00397550bad06d60088333001e132400388c90666003c0da8e4b0022045c28041b580fe01e408d8113066631f401380f704ae001c464811721de003c0da8767015a0b748c986ad1c4d148e199877709e242d47d180d28a031a941d7853089f727fca6844f18d8a5d7a26ac6ab0621132672580d2897300442914489a25e5d5485a44698042005413e8dc088af070c0334453a0f6147418f91431bae0ab422044338bca10ac30543f3801e0b021f8c6c50dc1021e043801101110e2e082838a8017002c93d43df9c223e2a1ead3df1c010f160898da0867f11b48414115806e53c479b811513450cb625f896a8657258c1e743218e9a246a18ecdbf1ddd0bb600b801d2786401a16ac5d30f7d0aee713872e85634bb4158830c850f0fbc320840f0866124cab686050bfe463a140c3930722019a136c321025909462d885ad2905092e0f7933f25cd015633385d30856179433f85c1184e13ec2138055275504ae36a87c302760eba068d6a50caa1e7a05fc73725da5b9a05dc38f170e476440940a780220b02033c0671492004405d82c080cf2bec05f8b05014e2b7c57c834715fa019c095825311aa142c29f8c4f160212ec6e883ef082a1352033c0bf160a08bc05d8b07014e2c2456f876d15f206ac40f87b5068e2bec03389e9131e128c03590f30a16034457f412b95f602ec58380a7017e2c14033849d15fe04ac078904f189d02ee57d8067121d029e57d80bb15be02fc58280670eee238c4638dc915ea0c340a4833f0d761b0c580824b10160c7412482510c12110458380010ee2017c00780a7233d0946033877701762b7c4638af5067e052435480bf160a5b9c29f825111061f141ef932084a302ec05f8b0522f62be2125c14910ca1f1c91a93210806017c00086d5087502ee56f80bf160a019c2858b0115f61ddc47186c3118e0c3457a83c51b26092c57840a793d202fc582806715f6128c3858afd160e04ac05d80a683570d1c1e740bf817e03da0a6c53f2dc102fe57d93ef236a2c1c30484b8812f0ccc468406795f6019c74f8b0680cf19445838067029a2c1c3a7801113d2094457f84a12356025a033c0bf1492019c3a7954915f9053652480670356053457f41ab94922b7c03393ef13d201ac2fa91b915f1025e0338a49002227a40708b05160e1dc431880970a7e02fc2fa86610f6e22bc0578847091210fc94e8afc817f004481d82ba812f019c5248adf160a1dc400889e9046618c4b93940321aa17d481d8af080cf2c141408b07012e27a42518066812f02fc57d4067960e18c457d80bf13d2019c5808afd07de025c3258647207613e42fa94fd0356500a04bcb0715f602fc4f4806716022bf43b287570eba2bc404b91190a7e35e46278dd10976140204bc771045e18c448a891310fe2214445826d0fea1ecc4528661012e4d5a140ce9f15f50946320864d029a2c1437489e9002202fc52440678a16019a0a6c74f029a479c4f4414d8c82193437440bf800e2c1c05f849d15fe))) (q (ReplayFast.packedGroup 6 0xadc6db4699856e3b6a28ec2b70a39003615b800c8d2f0adc4a54695856e23aa347c2b71aed19f615b8d4a8c430adc41f45d9856e20da2e8c2b7106916fe15b879a88830adc220440d856e1032186c2b70619140e0cf898a89cb0adc3bc86f910ad102e97884bb2d390146028948686130adc2ec42e7a346019a16fcc2d016a2cf211fc4e5056e1a3c184973922fa0d343628011047e0b7cbb686210cfa50ac00b80210a06179c2e886d70b8235bc0c985bf184e522490e8e1505ce41cc29896f52446235c3e542e7856e21ac1738ab50fe6101216fc2df069a1b14008840b19ea0b02205d7390d8a00448b8869485bf45f416f868f2e720d3435685030bce102c2e089c70c2e49a490e91248a070d3436280110a05102e15b85e71d16102a34ac13b05811a3e1a686c50d1e026c99e89488d1f0c2427283ae8d13026c1d7430986121cd21cecb2507390c268be83090c431b141a68011126d08fe11f9774873b019c407839c8ae715cc7424307856e0c1a302c6430ebe18142ff90270c411a167e680072e491a0611195408cff0adc33287068cf708bc1118b468cdf584443b8d428c9f2a5419a8aa68c9323a4656463f8c9a191c82a8fcc8c731b0c978460d82961dd42859468822b0adc08a452580721492305cdd32e05066e320918b033517ee2368daa838f00bc0e344338ba610ca2afc2b70abd0da61b48be918ea0e5c58845f79d563d9c14a8fb88bdb190412d977e87a32b3c5698a5113c60f4456a45dd934e11349ee43bf877e18e20c8c5dd032117ae955944a812b0f5c04a94408903138c24044b1800e0004304808a89034e849b540a5822e3d047a38e970bd6172401980ff1ea212c4953848108fe162405245eb801e3d3a2f0c77311cd173e36388f285233b5c1488ebe8a47148c7ba45bba69e0fbc51c45b18082315c3d085b08b73001c0088a6c8b63099c6d345a38e1e351a1f4d3bd07d1154e01a8552899305d401684c8820b19540828d94838f099c2d141c38b62071c0e18eba8b633acc0e290128ad30a542b440bb900602ea2d2d05101ee0a343e995e88b0b01cc07b45798b961d822b4c7110b9634da2afd09b022e0f7a042c079010915764a882c08aa71c04a534551808619ea2a5c4cd0e6d14be082802b0f461eb403680092145149e9e88e4122791496028842d010d148e78d82911ea91426766802d1ce1141e47186a91dd114068988689135e0a4cb04423d9cae08f473c43c387861b3c34a44f1ad56001c34744d5813e42aa264c1210ce650420dac617036906ae11681aa897f005c25f42ef8e960bba263c079244d12be03c924e821f01e408743798ef60de2029c0532bc5126e36587fa845708ac2c489de88f7003c0454429846a162452a801112d10f061e0866e82db128c0b6436586ca233a212c2391be50f5600989bc84b7179412d42ef8eae0bba0c1c71703050f1652c801113e50ea60d78559249647e4226929f129a34a43ab875b10e25b4c69283c50eda269c25684bb075228d468d849b0466100c1ea823725262b1a1ead249106a031c9f643c5835e15641cf934f23f211343ab96d3209e0ea6103924901e90e7e075811302fe413c3ab91f8870b0e14914438d8df615c41d4887c86ff10fc90043798df2154213acc8d190e386424f827486eb00441a8435d9a161504682417f802200a4052c17f011201e4008800f022e0adc05294f9000e3f3423e81610d861b94a7d84250b6a3de2052c117011205fc00380791f9a0f14361800f00f20044a7c835d0a12544421285b501490d7623e84cf0dc9022603c817f00720044044817f06ba004444c850686bb1b0c0bf408982c202220bfc079000e337c003807902fe0044ae58347198505fe008802902fd06162938e1882ff045c03c8011000e572c66f822d0c7e052c7e6800f00be05fc7e082391c9638641ae881b0f8a201c0c2850b0dca15bc6f1949b0d3a4b8c17392050d0905fe03c8011000e337c007805f2b9618fc0a5817f1c9638621aec805234a34920bfc22d07265a840bf43458d5a181c37243378a7e11e48d8432f8ade3952134c9b32a0d05f6134817d22990c1e220800085d3003c1ea42e58836154a171c73f00010b761078698856307b403342afa41207d4b6b872a851f1df4371428d858203dc32182b28323099c3ee93c6831f0044003855d14f5054e11b81910326054c25740fd846e020403d818903b6401a051c39f014603f204ec23703d207b4893809d035200dc4c140fd99062fdc1bf8c7281471c242f5838d073231aa04dc23700220f040d6809b0146063c6b481910ea21b540538609027619043218f3701f9028e04d80a303263c5405340a3851a026c10a80a3046e5dd40d68011031246ec4b39185051e0de4159860d1f750a3e0518189230a026c00882c1051e1ce2146c0a3074a0d3c18a40a3813606b41e0823700221b6c0c8819301464c5401b877f299e5b8c8e189a28147026c11b86db03225dd410a82e3013606b400880a3043f17f416040a38ba20f046e69192813708dcbba809b03221b9489782150146029c9f986c1051e13e20a9c011006e1dfca6740a3835a5b8c10f409b835a054c0c48d69051a026c7ea826d06f1026e1468153031235a40d683c10da61b6404d8fc301460de43ab943d014d028e05182b081371b643698153051a) (q (ReplayFast.packedGroup 6 0xfc62e989a085a70ba400083f11db23e842e9908315363ecc4b7834f1f5e05d41694415ad7e124a1f8c2e91cf50d161de83b9077632a21a0c6a909b10c8636983350d361a9c4e3431b806600bc72b405b8be2016c34c40ed88da00ec050805b0be2474c06a8795023203b434c42c7a06a1c4481b42c3a5da0c1a15dd64f04cf52ac7384097800e182404b416d86661aa4069800702d909764ce83210dc1034e19982c12d6e034c0d5c00f0001034e1d586a906660fc4069416d8ae21ddc39782bb04e60b020acc1d90192030c4db851c82a31bc40ad81c0827b1ddc354809191c61cba034c54d2541011e0d5804716921dc40348a5115ca0244458882102b1024616181ab0b12011c048813d00d229442858b43166605b403c826704ba1b0c1998b490ee219842fa82a102a2235459442c382da06ac09e806914a22ccc2858b43008e2d243188637114d099e36186070d5a0fd4150845d0871097646f8c9482db2b9402389ef00d22944048833300d605b418d8b2882db01a4528806b0356011c5a484a3027a142c5a186c31666162433d90192b4e2c5c25684bb10122d14585816d0c9a1e245a5413d827a27bc12e801114a10976572813d13de024419981ab008e2ca459980790b12094c64a82670db21b6c21d84130822130412e9051064613e430c807684cf06ac2c4804701220ccc5948253192a2ccca29813d13de099c5a186c320325bec6dc86df06ea061c303815084cf04f44f781ab0b12011c04883331652094c64a80f11692201440d88631666514c29f814b09b2137c25683f509e613d42018b171d5e0d2c3439085162509662d685af11b104f604883330356011c5a48577165102460238b49035601a45288091162e2ca419e8805103e221c12c859702790966594806914a2011c5a481ab01222c5c19e8805103e221c59985890cf61dc42858b430d860d1499e81510b2a32540d3c9d92df5054629f91b1081612ec20a8e348123011c5a481ab0122128c09ecb33015a27ba048cb29012201a452881ab04a60d1c5724091835616240348a510cf6011c5a4850b16862ccc96f908b257e4064bb08403095a2d145a08c95169646c43768637266a5854912887e80d3029c023c047168223c45994047800e27bc07081ab093e11fc5948775077208cc48f892115ca23ec5288b33008e18245a1834100be018c034848b234a23543cf881b103e201cba18b1303260d3458b81510d7a4cc496995e5058e080413382c3163a0664048878b0f1a069c3de82590a3204f483a8eec89170ccc19d96f50d8a2c5a1a0c0e10356127c2de83330682392c58941ab968e122c59996fd00ce06ac5a5448b8ca62d1a18dc9ef16921dcc5a084a10635112e31289f68357001c95089ef0a7e15345948b450732245c40c889109ce1a2c502415983562ca2023cb29002227bc023805f09162c5c96f86cf2032100c2178b41089625d419993f31691011e5948159008d122e00889ef00be0204572833b08962d04961840f0eba225c49f4159aad22d1c0c99221224e0ccc5948159091623520acc01113de056424f86631681122eab481590a7e499cb7e91b0808f2d24b5a892b080600444f78159168e011c5a08deb1665011e25182310ee6038431b93fd008e234c24588490bea208448196d506661c544988b4a889708c4070844b063643cc39e87af108649d4495444b88fe03fc250849f2ad22d1a101c203089512062ed84808b63099c2d8483f98a258fc60f4837842a41e439044fd8cfa0c4a26bc46109fa135a41ac1ed06161362411d0710bda12fc07a4505ab0a141410a8e3a9027488471d480f861a38d439f416f82de11e2405c09f25e51fee353869b138e42621c9c13907263b123fac51d2d151f7617480008faf4df400045658aca27b23e5c01d0cf91e5608884248e53045c000425786a2095c2eb43bf92aa0efa392c9552ac508064aa82008d4b25543ca43358e521c9418640838d4a1f2c11f808316b60cd45ab47cb96aa2f9c352833b047e2f8a3e3ca1700222a1228dca2d000e146a3a6c39908bd084603f8df083ef179410881f68b3f167c3a6874b0815118e18983150696118a3e1c011229d1f061f784f08f7f4404b1f850c8f6f2b241a38ce88f4f0ab422047a1a60a42a23cfc2312da10dc61b880a28f3700dc0ec87d68f2f12b4b1247898eee238c186417380f205ca113c2270e6d0a4e74682931d7d089e1d686fb0e5d08960338227044a28323b2c76525d91dfe09c8ec48ef73d1c4ee8f068ed33ed41328f10894327bc5a084a116910ade15b8e0e88c70adc2314767856e553207ec2b701f90f7e15b83de80ab0adc02a4765856e1f02229c2b708a5122615b848882570adc09541b7856e06da144c2b7051101fe15b807e86bf0adc1af4763856e21721dac2b707691d8615b912080ef0adc03b475f856e257a276c2b709d91d6e15b89868e0f0adc3834339856e0ce20efc2b703bd1d4615b8e0a85df0adc1774057856e015a09fc2b7027d1d1615b88a28e7f0adc8194127856e049a39ac2b71b51076e15b81da8c7b0adc31e4425856e109230ac2b70c291cae15b8d548e3f0adc6134717856e1d8a385c2b70f851c0615b92168deb0adc78146f1856e3cca374c2b720ad1b4615b91908d970adc87446c1856e361235fc2b720451aee15b88948d3f) (ReplayFast.packedGroup 6 0xbc4baa943d014e01347a342f188ce0c249be842b05e2064c188804d0d8e3d2c7ef8acd09c613447f044678fae1b92178d37d05e10c263ee83088623064c178890b15290c2637285d508cd031e0638d6e85f732b4324864e85f3185c30d844085a31a7418442798bfe0b42101c00f01163cdc43582e90c0617f410183330daa1b6c1a789a11e2a188434a867f2d6a0be46f882790a525c9417d42798daa1a5478a86db05d21df4038830d1c2a1bd413c42fb9c6a14a464b82fb13cd0be62fe8603001e080c36a862101160d3c43586951e2a26840c48f3705d21df41d882f9101e0c34a7684ec861b0c0c71d42f988fa14a418181da8407003c04591fb047e46ec146800f011608fc30189a110d61df4101893d2d6a0ba42fe8745061a0b2cbb1861d206213544858c848407180c4d0800f011608fc10191fb10d617f43be82f90e8a0d9433e831085f3003c2bb808a8407165c007808b04060ba430185fd0efa268407b87450d1a5ad424b82f9062a11dcb92862717d5165e007808b23f615de11f91bb051907de21581f68ae719c427184b686370c6c735802b1d3514e611383b689f738ac0bf44d79a4e514c674404583c6087c26b804509f5135e0f181dd03ae14e49c584d70d9514e610f8ff309f7028416080f702221bc4472862f0565087e0038115043e1d1c36d8000843f001c896821f09bd0c36186912f0e8a1b8a273c6c51ab9135647a977f2e4912ce32186412ab5115623884d488470bdca6443db983e001c506432f989a001c50a42b19872001c5084179914250ec46b40898ede3884273404b8a7e07141584019807214e42ea84d31d8a0cbc0f68019080212cc7af8f5b1ec2162c59d81c51d31006629c84d3065e07b41f7801907b6011a00cc0890a72134c21183ef00960cbc4a881ed09a200642dd930509e24a44298869702f202347b04423ae3e00a2197c1170a72134c26880890096006401c855f0a4a0f7c1f787e72bd6022c27d832f1fc638cc15b81990ae60f847ad8a3108aa3d947ab8f5f1ec21504376870d1a22346466783bb084515ce2ae80888a7302244a880890096006427d8f5b27b616ea044c04b00321b9426996e11eb602247b485ba896719dc259808a8097012c21680708a5b125451e8498809700e402582e90a4a28f46f3404b8072012c043451982fe4d3a1edc4d307b514467f985308a1b11b46d944fbad6a00a2265d7550fbd12862708510810b021404342f19d0a15cc178408180f6020470b449383ea57a2245c42906b22cb2233d37b000110e61c182a50fa510c60088abc882b5ad49a7438b805617141c543f188f600021e8c3d114f90e062a6859e86cf3c940f6429385263b5a1a2c4672e7e14b40bc90a4866f001c21941ef863e0c140f742ef876614c2161d2030a71090e06189b708c1084632096c283430bac10882f882cb1bc40ee875081b3391ca5d408da85a0cda024c08d01b247f416980c3022204641f781a1086210ac01d85d300920c4c18a951308a61cd40e095f702ca03dc16b866d0022001c7628f5b1eca3d7c278953902ea36020b2c16505de0c1a024c08d01b247f416980c3022204641f781a1086210ac01d837b08c20eac0f183a509b216fc1218311066603dc83d804905520b0a024c0c3002200ec2e985f51b821c8431887572bba3784906804909e242cc7cc40498022001c1a2836707020b6c880850d0b1608bc28580491f421c3c6ab43819f3e33ac2c589071a850d9e7d691010f7e34fc312849d1a650d167cd953919d65a1411683c710361f841378ed302ea3e42121c9b726fd0366046923107de00ec1698119048603640088007086210ac2e9800120f603dc2eb89c72ada55d480f42d381d202320d0c08d0856462c0d0821f2efe0afa10fc03b0bf50686046842b1c56174cb02846d128e2754ac591d282872ee43ea408d811a037694d803b0ba65afc06e8414811b0fc400c808d12ce0c1a046c5d3210625bc1f8808d043e050c00381a0843f174c841896f011a0b4c1f8844112ae2a6c10f800705aa175a10fc44112ae087c26c84410d060d3c1a585c101ee169441b8075175a3e62169c3f1011a174c84182d30286001c4b781a085a72a6c39b808d05a60d14804900b0e1e2ed21a2ca9b0e6e02343a4422b89f62e3ca684143886625bc51280ff1bc9047e805870f201103d624980dda0e2096c0ae80f4811b0ba4000836701ba08ac01d94f1011a0d1434f81dd2849023606e822b0076174c4d080f7023e52240468dc0823f0ba406e80f70ba626847cf850904560b4c54d803b05d606f421c8ecd1b823e6c08f870f12e6050a1b3c0dd04560b4c2e98a9b00761cdc1b3843912490d9e7cf8f5b0e2230ba1a2c34b2e2508ae17485d3210600ec0038011018a033416a8ad9205210ccb378d9d12de11042eb95711f324bb44a28a2f21660e5c7ad40dd8ba6420c3ee80dd000e031416a8ad908822dcc2eb40dd95361f7426c834f06961b7416985d321064a6c01d8439091617f406e85ef2e260d9c00e8441025a38d426540dd8bfa174c841896f04560ccc36a929b153600ec1f884410e16208c09d85a51c6a115422f8a2d068a03dc1468a3107960374b8b881f09420e047c882010e1e146481544a1910e0e048a88201034a288c7128cce89170ae45124439813e2dcc04689c90881))))) (q (q (q (ReplayFast.packedGroup 6 0x188a08fc11f2019095e21a8049087507764928b5482bf0a5422b40c783ba031c0af800084970c2c26e404b815e012a0d8c71f036105962d68164843300ec22a42038c12080a0dac6650369082e08b83de83ff00741ea41fd800e12ca0fccdd90ce9079e02c84bc839b00b410c40138026082a0dec7691ea105160de814482cb16dc461415f822e1b0208ac1170229056e2268322828f3b0c76a82651d7903e69a7844d258202e42d683f908ea034c3ab91f90a6a509488740d3889a413cb66820f03f902e622696d312b224641fd8472808b011400b853f017211349688959134e177496096d30eae12ec144801312320fe423940b9800e005c29f858902fe1f6c2a38d651f8101162ad8017808a005c06986f90862337405c8343067a321407c8cb08173005c00385890a7e011406980b91666337468484310df21a142c6858b0bc2206c4318147030e1adc715840309b212b425d967f1a05051e0038d090bc2207c3e7881b0f8a3214193946702721214a73805f1a0602bc08ec4bb058503e60c3909881a702e46698b32817316243428017017238ac29f8045035e1d5c32f800718461d9c07c815f293a12b4a4f80110b1632c468184f510ce20840698d0b079a3372069c0d3234a337205cc53f0b121a14022801701e204742c6858b017104768388757241902e60038d09047206bc00684030d0a1d9c22d8459091a02e407c92091a06197c0ad86eb19620d1491a86bd18b621941df40f98382430a05cc0f1084a430a00bc0450b121a1429f88f5002e1be432092cb2152116475684e505e1005e2c4868511ea01142c6858f0b1614fc6858547008e02e4681801701f2100c1998cdd079e206c3e28863246a32c41a6833300465c4490840f980e21a1200bc68511ea02e40d7864101f25b3408e8017093103e634288f5035e19040a3849909aa005e10380f903ce005c17141478b5a02e41769209083e00047d5805f035e43440a38037293607b48fa976706f6008c65889c319b9051e3738918802f081c10a8e55002e0594971411da712000205cc6410976527c3aa874b091e106c71a8ddf09b101161ae85890d0a16342c7858b0a7e34142a18047008a23d407b918b070610e490480b902c60ccc84b816c81733d2c5d48cdd023a28ac05c834d05fd02e61e7881b0f8a01ac8e4921103fe051c681810701720f0cad7849b015e401c75685c107fe137a08eca2b1a0a162410382371c7605b4011832b087e4f448e4881f227e07e40a4814b102a33246588d030de6422c2568520808b1a14078804520e212543a787570bd21914756872e808b4f4411c8011000e034c7a58029023a434c06485b5184609ac1218044810302048924181910622043e290df030207e40e641b98ac211e20a6c8871c3e498c40a87cf044638b40cf920102d6120c10040f381e201e420791ed0cc610d4048d1d32c55008e17f8ad301222b540a68ad1156624e40118047262e48f4907839b13c6206440e91db11222294a118abd00f229f4312871d08964c1c5318001155a1bac3a18acf2c7a06e42fa843d08763b7c20984112b8e03dc6dd825f07ee412c4e2402381222b5417f8ad305f62acc0488ad506120534568802304e22acc97d88190fe20a6453e4023829a2b440488023052e08e4079853f2ace359a079c2970472092c011814d15662b4417f8ad3120a2b2c07880f284970bfc569809105f62b52079c11d00f22af2011c2ff15a6024456a82fb029a24e455982ff15a6008c56595390c6e095cb204023815e053449c8ab315a2024456a82ff15a60b64546802313c608e406480c301e229f41cc87ef01e62ab440c87bb112226dc9838acf2652448c1d281e304950b6607d864d03ea0a5c11c80c90186016c715429785fe0b020a6d1fd008e4fbc04882ff13c605345698ad514fa0f4406b8625016a153475d425781220c2456a409181222af20d5c6c31fa102463548091155a1ea41d381aa83e32ce48aa4091812215c4471887d075606aa048c6a90f5202441a983ac8123410c56786f311c614ac29f80910f520dec56880470eee0bfc5698a7d156607c48ee91db23d62a344f1953904e2061c8c581f5118e4142048c7770d52158c04841ab83562a5453e82ff15660b0407b804d07223cfc9f783510d8a1ddc0148a7d152a2acc1c882ff04ae011c7ad82390d5254e40aa87330c9a125cb97873e84af2b4453e8a9515660e4417f8ad30ee601341e4881f102a3d6ca9c864d092e432421f86eb0df222dc56741ab86f60bfc5698ab30ee601341e488190fe20b0453e81ab015e0a5c138872901ee0b041a8877706421b1416c85d704ae1ba483c86f10a710b6608c80ef0eae0ab496c8159075a0d7cad441ab952a29f402681ab05b203dc190837b05fe2b4c55987730792207c44382c10622193496c853f27de2b4449c95392e4d0c461a885d7063e140216cc3510d8a1ddc1bd82ff15a62acc3b9804d0792205c40680f7152a29f413888c9055206dc86484690df22ab41c28ace83570bfc5698f51058206ac16c42ff957a3a7c3be82ff0cd10c261cc8a7c85ff182455e42fb8c4a29f2178c99912210bb63ee8e4b0fae0bc418486e52eaa50f40008079085a00e426996e11472287c296893f040e47ec83382fb09a63b0c09c82ed008d0bee17d9141143e23dc1a182fe85e3) (ReplayFast.packedGroup 6 0x7bc2df8f35004e048401f879080cb599c1528f211f3e3e742e28e71053e036c03280ed1f1222f43f690690f2621bc44d821b08e2033431693871f361514033421bacce09b47cc821b02ea1282076c0ed08760cfa032c011048a39c47cf8ea102aa52a404982390fd61fa4033815f111e388c7ad84cd1f2e0f6409193b30f163e84032830b14e5036e07f8f9f066616b42ea90791f420c24750859101b60fd4b4643098a3a10847cd85791f12474c076850c85ff248c16042fb863e1f2c9e44299800e012414c42f7862e0c7c85b8f3485eb256c03d8fa085e71f744ad42f19f323b342648f3484db10ec841418b8002054e304800708f6080c08a81531015062617b83e881fb02bcb2786271ce2157407b80290316062413680070c860adc3b2836315ae44f42d780fd08821c8a07ec1890ef20ecc1d780fd03b60c2c23c899085a31df409d910685170044011420f85f20a2a0efc2a90eb504e630e872080bb0834107805c801b07040098059001a077c84040d58036005404240ad8076035203dc6db015a01ec25840ad8db604e405682c0827301ec36d83f080f7004436d807b0272064c01b81eb810e3cdc6b7942482731b6c000820307e501ee36d819300f61b5c0f5823f027107ae36d86090c0247ec00882d103d613e2171c03b0c150a461488ec485c3251c87542d984ea1cb215fc01b0a51073e2f2800701ee124c14641b98dda1dbc116819f073615141148447057a06e40e742bd8452589428b9256854347bc90683ac815707b4055428185fa1bec060425987421dfa11ac2350581094e1018000846b15c4144420b86863adc2c594e683fb1e043048f1d0cd20d2c6b141eb8e420afa0dfc2f303b905e60bc868e821f0b040878ba4837304dc85f8d94834f1b0c196410f821e000403c8bb2821f2ecc0d38bcd06664fbc5eb91a5103e2efc0878bc927de2f5c0088029077216e41f780eb11f212bc5768bdb0db60e6ca7e814d17a5069e0df83330372206c3e28011005216e49f781a717ae142c3c294530b3614fc6b28bbe837f0ccc0dc881b0f8a205c2dc814b002200a411683b901fe4fbc5eb850b04a61e14a299211005a14fc021806f177e1e746b2884f15da12a40df84870d4906e62dc822d079e46943b78bd7252e2f6a0d3c3330b724fbc1a58bd7171a469428584f6834b19942d9830682f30b840fe875e82771b5409d416d84164bca0b1c5f3270209aa09cd1bb091104961ce8df90181046e27885ab1929040e33982f50e22046a040cc39183e058c62880a7150e020482e81248103040c1bd8081183e04e462380a7150e058c628850b029614fc0b68c4d035e07ac0bc416d8a7e02040b18c51183e04e462380a7150e142c2a08c5502da3ff412995a11141040e040816318a2307c3ba83b90272311c0538a870a1608bc0a5883f22ce413429f881f034e31342a08c55071a05b46079243034a017c1008d65020628620d3cc1f0272311c0538a8702c63144285883f0102052c1cf8179943247245b4408182c6314403380810a8e150c62a90471899020660f8139188e029c543850b22ce020409241638ace315490396e100ce0dcc60f854f189a1dbc0538a870446413440c8891103e205447796250d1612b439d413982f230b409c82c10f9230e209cc0670272315460f816318060cf40dc8c51034e08d20dcc5470249069e907881f102a111c2a29201015e049421f8c51037230e20b1c13918aa019c60f920f103e20540b18639034d08d61c08c4c834f422c3cb8c4c8273019c09c8c1f17ea1aac3bb81a718a206ac8738c4d0666150c09241a7a52e0b0209cd70118a2019c09c82eb183e0d0c14081250a8630e46268dcb075a3b12092d453024a311c2858179814e2a1a092cc2d046a1dd42c483cf11aa207c0bc87cf0c0e069c62088d709e2127c008828500f203ac092800100ce0a0417583510ffe4afc197417982f21fe446b840f121905e603c84af0876103c278412597ea30b42c482350eea0f3c46a881f02f23154092837b05b20dca0bcc6c311c61ddc99e863d0542110412c89d911ad04965fa86b1150e16241dc8179057a049427842bd80f203ac1f7810f00ce53f4620814d189905e62c4817905790b6635891630ff213c403c8587081e095a040cc1f05022fd45918373185a0204aa38c0306762da2040c333041a0b640408a8685b30cf44b68c02858709fc30f4299855a04ac16042979f3e3a847908f9b1f4252a44209362852b0c7c1ab87a6850f0fbc0a74229a41e54b4900414f8aaa486a085c10b0aaa2d7a092d65f1021042e085856d16bd042e5b2806716ce2dac2ba876d0dda04945ae810b029e147a085c06716d62d740928b670216053e251869311e22da2085c43f024a2d9c3b682290a7e165444287b3029e042c97a80df16c2125c5a9414f887e02bc9118b5c824b04945b18b67045214fc1e2850b052a2232092cb67045214fc09289f316ba001c5b48b6707de01e421e810f0bea2d84a9586372811049609280df01c22d4c5b0943b16b904965b38b5d024a498c88c8693050e2da2092c19f16ce08a4496892f10fe221444588730f66589490084ad087e422c5ab83bd0e4a1a9452c8125029e36345b0869308864bd487980b30f0d0a564458821241e2d6a144c6a9215209cc3d04265884208648a3425f80f2)) (q (ReplayFast.packedGroup 6 0x20e00a8747003e14fc04b806300f6308446a8333062a020a00ac01f0a7e018c1bd91db012e001c32880f718420f6c00a876d015e44b447e849701c2305a00fc7470cce01ec003801f00be028404b90a90df233fca5581931852150c61189cb00cd02860d2874700f62814617401f834a1d1c03d80a10666007c39b8747010e02bc0038a1b02121ecc40e8c21046246941e3822b18a5007e0508333010e02bc0d2800706f6031c50d8c21021208c400f40c78e8e021c03d90a919fe045473840a18e8e021c0d2807b000e031c0508c6d01ae30ec1d58bea818f1d1c0d2807b0e6e25ec18a8bf68143054c01f83e3000e11cc0508e71006e031c97941a58e8e01ec7cd8f9f0e1e3e8208fc6090229024e049811e832752ac8b08c2a82a71ee43a34097933603dc03d8015012e18240c9825c812f1c240318651066623545ad803f2d3218ac7cf4063800e018c3bc80f70e46005404b91cb0ace035a04bc6091855018e07b80151246018c0a9809716ce0d1c19d8a85047e300204bc007012e25bc06b415380c6248c3338015015e001c3288b5b07b630746108097284a019c112815302121ec486f9735180a55a40d240978972025a031c92300f600540318c1d039a42f46108093000e158406b41cd96b619441ed8667002a02bc05d90bd00ce43643f2826f02a701ac8d58a7880c7248c031815303071824b464153802a02bc00390bd00ce08941e3881f0f9e43646b58f471e2a282a031c06316ce42f406c406386f6248c03d8015030608ac629837d039a018c78a85b302a64c3a115c007217a5ad4a12839d034b091c0d241839246199c0038183142e286c1cd82e68307248c333806b0456468c8d5818284570dec491866700f60054629837d039a5a3404981d90c0902ee2fa8746814705d41d1408781ee005648e8643000e248c10185fd0efa180c05183e3034a0c1c01f82731c6a08ac1478333002a593c4f98b5b16d62d9411888c1103e221c99a8b6723560aea00ac28f0666248c05186030bfa190c101877d060e38d413981a500f609c417c820f169a0054096863b010e13642b780ba851f248c1018643060e1d5403d828e8577001c15d42678c4e2d7207ecea12c9e0b243bd966101f9028e03d820301ee190c0d2830704e600040038267047e0d2c05183af0c4e52ac74142678efa190c0038ea105ee0d3c13380fd2c9e44f423b971084cf001c13342f78d1e0ebc31387e317d1076e0ed83b285e70a94b2742d98592593a0fbc9092b164c341608b4d0e8d064e08a800081d3189440040218e321d34516401d803a0574213401b8042029c00d943c8043006c26995568037174c07489a103260ba491086dd069a0d3c0088441003624f4347801d06d64014b8996ca8037064c010870b032611042e980210bfa38d417480e92442449c36e91ab003607942ba84cd07f611ac07a81f683cb08dc35d80568037064c220802100360ba40749221224e2a6c36e91ab0db60d3c199853f07c6126416c823703ca416c1bd82f307f61a12179c03f2aaa281a010c19305d2174c07492210dba46ac36d85f5069e14fc1f18011080a10cc757841505e5006e0c984410ba603a436e91ab0db60ba41a6834f066614fc008801500360084200893d0ada272c49982c105b316cc1d88df105b103a600880e885e700fcaaa810f05e627d20c9d02d05d2064a179cb811c7e2dea178c19d04010b1e7b68f9f1eb63e848358a66832f0f8c0cb85cd0b9201ec81c42b580664d4a155c01722cd0a567448c7485030dec1408ee884f70eb4393824506be01dcad4426d86f60a043fd8ee883f307e41aa4251818206b4051424584fa06da10dd6330cb907be5b3862517b1079e1948c2a839b1c6c1cc86c882a31b7436a82f90e2d050628a96890bf2150c57740ed874e432206dd1010a1634ea05bc367076d0266167807b2ce1024e38982c6810f25bc31d40858b8a3e7a032c3752c560cc2031ce87056a3a0a01fc0f71eda00fc03182e90052248c053406380720ba43bd804f010a021c7b493f4807f3db417980f71eda00fc0318f97012602647388ecd1f3205d403d8fa10a12019421982c106ea133436e82f70a7257dc0a88cba813300fc0318f9701263e7c03d8fa11eb61c443e880b7013224942a58bf6816f0bf4a8980a2813339c401f8f9f00f63e847ad87110fa2172c17882a906d61102049c0631f2e00fc03d8ecd0092024c31384cd0155024e1758f9f00f63e842e58e71060a3cd42c081211f324dd484f4063807e01ec7d08e711d9a018c7cf85cb039a3e62031c03f00f63e8476682eb2aaa1f4414a806300cb190c09540639e0e10cc7cc8e291ef500fe7388509053e599c15282ad1e4200fc175806300ca3e5c049892505fe004404c80cd06a211c41db86c50eee0cd429c409385d602dc876825104da11c423680931f3502deaaa85d509a63e6c076809382823e22031cf21048a3e7c7668ea12c9e52a404987ed0f5601947cb83d902461e440318043016e3dec71190ed09a65552032c2eb02621344aaa403f9d9a142417f9667054a3c84155829f00ca2494b278119013211b401f8f88813300ec15694eb0a3a41e40f385ad04d900fe04c803b1f3e184423880cd018a3e6c01f87ed117209ec1a983ad060a0c2c2c0903f1f4100fe04c83d7048a1e4c9c385171f2e) (q (ReplayFast.packedGroup 6 0x42a026c0030c4500e6007811100220d44016800f0232044436d801101ee0d441db86c500671ddc13d8226801f0004001c951001e1b9401c8079022e1ac402680a900f2045c00180390d6203dc35480b7076e133c89a83d3070600ca026c011009900e608b803908fa11dc00786e5099e00cc227844d00f2000c1e9800f2ec65d7c01c93ef00be028c0de80a528ca051c0bb818e81470044003810f17622ed45ae8baf17322eb4074405f801e1b9417284f88067000c9f7817f2576003c02f877b0065000e0079755001e4fbc27d86e5007200447b6819707ca20bc3d681171d42017c019807901fe1ac40518ecd14f6000c5f440a3822e003c16c877a807300440898079022e4fbc00783e32902149481680390d5a1a74baa84cb26f6170427d8479027200fc0b78b5c8073003c3724033806639c403c89510072004406a94811e8e139c3e140339ce201e408b826701460dec03c8b5d022e001c01992830c5100ce036807917320044530822d1eda045c75080332c82086c31a92b4814701e45d4409d9eb6001c05180c7063e0274464825106e1031e051895b12f6001c46481dc8147599c32c809d80861cdc11c815902a901b600380810022043c01f83e300da0274492837b00523b3473880a300f61b7426f91e71f3214fc0ba8ab923b62b6a051c00700da00440148e711d9a043c01f83e31f3200440038175087a2b1a04ec06d000e043c01f80ff0aba0b247cf8e711e0e3b340208f9902ea267a036c007021e0204394964f05921dec007966e80971bdc38183b280870a04060402d8192090a015c02d005639a47b08f5b1ebe162c00c8f551eca17341f2882b104e21b4426804302ce144a021c47b1ec6195425580ff011500b60168167005639a403c8f611eb600647aa8f650b9a0f944128831008611f4a478eff07d6012c7b1842f00f63d5c7b38737288a1c3c23f860902e1012e32a838880873d7c7b096e11eb63d942c585071a8a1c3c7b3807b0d3a1ab47b188db088900b67b08f5b1ebe162c00c8f551eca17341f2882b10da144a015c01900be00ac21e807b09bd00ae7b08f5b1ebe162c01596e11a0d00ae7b080191eaa3d7c7ad802f07ce209c426858b005a3d940218f6300f63d9c39b896f0055010e00c8f55005e19540e384a509563bfc23f806b1c3500b67b080191eaa3d7c7ad802f0b16068a015c70f1a4d00667b2806d09a63d84015806d00f63d8c2e28ec50baa010c7ae8f5f003239a47ad86550b1621a47ab802d12860db419f82a500963a62016c0191cd200b47b18f5f1dfe2a2c051406d80563d7c00c8e6900da3d8c04e8a9b021222b4762817500360cdc4f0409d80861362036c0431eba17d47b386711ebe00647348ec500da048c2408f5680873b14063802b1ebe0064734817509a23d9c2668f610086027474c4043808601b2063c4d11eae031c7b18f5f0b8a00647348ec5005a05f479f8175099a3d840158f670e6e4e9438785b11e5a2b2477f97430261031e0158f5f003239a403d8f671d8a05d40218e99013a04247b0409d8a7e1c3c0e2873703da2cfa021c02b00f63d9c2e98f5f294213a47ad86331ec2162c3878d272e3e2b22015c019008610ec0218f63013a3a6400c8e691eb60e2c77f8655115a031c01585c5022a04147ac846b056104566cf9272818f027474c80431ec63d7c00c8e691ec23d6c21d88ad0caa0e2c2c58eff095621543d688bb1b3e3c6204ec043003210ec04e84d300d902760218f631eb619547af80191cd23d84063858b07de027400392951a85027600c83ef09a23b140ba80232e3e02748938d4312c2011c29b83e11079031e7ad8f6100863d8c32a8f670e6e0fbc9ed85a280db3d9c7b18f5f003239a476286e50b624e9477f90ed1e59010e7af80191cd210ac7ab8f5b0086031c7b084d3099a3b147b38f5d005a05d443486710246138c25b885f10b21e8c419806d093e1022084cf5b1eae3d7c00c8e691d3222b4084846b099a14447ae8ec5024601ec0ba8f670a5e217c2b9410980563d5c7ac8e2f24ee084c41d86511dfe232493940c79ebe3d6c2c5853f07de01ec7b387370e1e5b846a2404b8a62012a050c007014100de01b86091ed1028611a8688806f3da41018007006e07ac05040bb88f2133423b40ad8d0a005204bc015220e1a12034c0932ad201a443c81fd009901a643c8781237a55a403d8665012e536c07b800722b6168410390bd01ae01a4b8080ad0da21d8c26d827925be12b45ff8a031ac2160a056c2ed07de024a050c0070115025e3c09107085e168410391448127001cab4808a810f0be45a640839eda22fc738401f805639c200ac0bb1f3a021c00a800700f6020c492809f0fa2007c1f180ad009200fc238863301262e1200fc083003e142403d87d10ca23db47cf8fa11eb63b3438885530b52167200fc01501062494043801f000e0ba42af816d01ee00dc04f82a700520adc71981d92519020e041801f0cca021c03d80071eda0b4c0954083803e199403d8063060a04aa031cfa11d9a108c79a401f802a007c031818b1249018e04380bb1f3a047c000401f81763e7200ac0070e8e01ec00a8087015e007c050897b062a282200fc01f0a7e020c031823324c222143d9801502a6042402f809701430ccc00f853f0e8e018c2c48182812f3d6c17a87111f3d) (ReplayFast.packedGroup 6 0x8cc3ba904d103e1ed468982df2509013651a8ce7009a34a494b807e810b113429d89a6809b28d40088ac70012000c026823901d606bc2ac81e906f612d4041c23900222b1c00480031a4a1a1426182ab0ece0324061826880ff155c37c807f06f621f203fcce7010600246929167055601141cf8c8f00fe2cf2041c011158e349428581ab1a3501fe0088ac7045e1dd4826881f0f9e206c3e286f90aae0024001820b0c1a02bc08e8d1a80df03fca49855501f101b659e82230a8a067c3b7804d0736483c036881f146a1ed407087fd21e605a42bd4061809a01b451a822d0ede1c2447f904d103e1ed459e8815110e498c6928d0900fe0434030806f01661f3c4d8847f253e348490082bd0a8a0c0409a809480ff038406f8d1318be4a7c24b837f1a4101be026876f0e1223fc0368a351a1248bc03780e11a250136116876f0e1223fc826881f0f9e221c40d87c5167a01341ee807f1a4a387c2a391c70416142c0e9973503f6323c68d817702ea334435886390976136c083923b146a000c048407f809a1c241ee854d2dc10136026805f92de3422026c0af045a1dbc38488ff209a2064448881f110e2cf46928e1f0a16346c03f804d1a4218e4041805f11ea000cb1540838a3258ac9a7407f845a1dbc38488ff209a207c4438b3d1c3e142c68d80af077202d451a8d090006017cb158d130c720534690405f845a1dbc38488ff209a207c40a8887167a01bc057805f016a28d4001962b2d2a349470f850b1a3618e488287971a4101be116876f0e1223fc826881f0f9e2cf41ee929f1a4a151cb9a855523e2334202fc47f045a1dbc38488ff209a207c40a8b3d00be3494252929f10963484837920127960af202fc22d0ede1c2447f904d1032224440f8887167a387c2858d1b0d860134690844d25e212eca14404d910e387c40a87cf045a0ee40cf8e09037205ac0808200807f003c012c04d004a14c403f81b5007e0d2c00192032996097c07b86d50dba0c7417c830703be415437e91c300be0234037820880ff013401f802500060d2c004800703e6097c2579684809b00fc01285310696000c90180f102ca03dc0398497297a09fc8b290550d7100fe00180250a620d2c90194cb0012001c01f80f72cbe01cc13e804d060e01ec5b9404d83e6043cb3d80d11ec900fe0018025069600fc0f980090006001c0aa8241198500fe0018025047a0ccc90194cb00120044003807b0bee055402685f30442572c3428cdf1f8205d41cb83c7103e3d943e78ffb0fb61c3c3128f6106021554690402586960024001802500fe020c01f86230a35020e07b86d50dba077c3e9403f801200fc12f84f0807f01fc012807b069600fc0b991af26fe03dc36a86dd0c0e077c16b407f804a01ec189406fa27a488a02fc31d124e0e72012c03f0006480ca65805f009a009403180032b8e2a2c3588fd510c23bbc38882a3095e30ea031c00700120044a9580bd01e62d72012c067000e020419980030022018cae38a5902162d6c0a481c30049018e033800701020ccc00486550cae3d8c03183331d720524033822302be072434085eb0f8a56cc60e40638006004407f83c50f8e24040e4945314f1017e1a58bfd095e2fea01fc03f20a20d2c00740419a9e3d8a01fc00301ee164416480f723160024298851b098e13c201cc12f0ba100be004800308761a12016c5d109b1007e004800703090026007802d0db63e8400f8ea11f3e002401f8197000603dc0aa829f047200bc01c86271d9a062479a8305282500e600480f7053e00bc1548003003e055411c800f005a1b6c7d0803f07c63a847cf8e71032e03fc03386d50dba0c1c04188cd105620a4047888f113e06dc1078f5b238605142b4402f801200fc00f8ea1000639c40178f9f01fe593c9d68f20805b002401f801f000e3a84001819701fe599c46480fd056a3c8200fc00f003e00b436d93ef0006002401f83e31f32003c738833300223b3426f81750a7e1a8a016c01f1f3e000c738802d1f323b340ba86a9031d00b6004803f0006599c007802d00720c1403140398012003c0019667003e00b41a590511f42001c464803f07c639c40178f9f1eb624943888c2f058e1ddc39b8ee508de0b82016c00f000600441a8802d0139007e004803f07c6000c21e80090232044401f80031ce200bc00786db0dba181c7d080f72cca20ac447801f1eb6018c1828038803f3e7c38881030d2213bc79a866b05d6271c03f40098006142407b829f0012010400f8f068083000c738800f01fe0a940208f9d010a15447bd905121da0d2c01681be8083003c00180110db6179c2298f9927de01041a585ef20a2095c5d64041807206fa00fc0031ce2003c00380ff008201bc3cc905f28ba4fac127824d1f3a3dec2d383170db610cc1ba8fa11eda0bac8ef40098006055411c80031d42007c9018e71001e03fc07b80a90db63e7404285511ef6002405583e31e0e0a9482890ed2c9e0d2c0c6805e815303dc14f824104723e7c7d085cb01520a9478380ab800639c4020829f000e3a8400f80ff001201bc3cc905f28ba4fac7ce84331ef502a6b27810b052d00267508f9f000639c407f8f6d27624efc0048f0705e62332052c54923a901e6001843a805b0444007801101ee0d4401682ad076e214c1d6405f807e000c05585870c46)))) (q (q (ReplayFast.packedGroup 6 0x156c70c401f800e00240078cdf00221a14199800300be2cd4aa5915f02ba007cb1581610251007e8828639095a3f14687401d8012005c28d801700121a1400e805f003e07e400486850ada11e400192032c56004400395cb0fee0e9c89e87cd004b0a4c0ba87f4803f002400b8685003a15b4007805f082e001c7e0833319be0044ae5822d2c8a207c3e780af0196031401289b30a3a06640e5801f0fee0e9c823815d037500960048685018a02bc2b6800700be3f0438489ad135634443e78cdf0022572c1168d19029607e417586b70fee0e9c07b8ccf033a02240e58483090e038c0738137026a1e0c4598777017e13bc1bb82af2041007600b8d110c6e003c19980070012337c00895cb045a591440e88a5103e20543b981e70cb617d4003800919be1f6c1cc80112b9608b4342805f1f820af468f801d015e36f200ec0090d0a001c02f8fc119be0044ae5801d191a0edc1c9401d801e000c012904b011e0b24ae34017801e0ccc0018011003a480c6af8a55002e339459d9645103e205404a80451a4e079c15e8d1f010a341a022c01d002e011468380031abe07e204ac417185502162aa8084802f005c022c00f0006007401280f72316597c1bd8d5f0012001c1a5807320a21f4c1d38365008a19540c781950a661302022c01114aa000cae38ba91732390c5da91f324ae2eba00bc003003a357c0088045012a005c5938ab118ea09646744017800600746af8045001e0da400883510d8a03dc24b80952c56005c8f98803089e462cb2f80f10666514c0518407083a0574ad780a5126617041fe847c81471b140078003002248247c380a3055e1d6419883b50c4a1b74ae340a588d6000c20e815d007a24ca00bc0090022001c66e80170556363c809960b215902560088355004633740238393190901160018d5f001e00441db83ad0df6597c864401d801e0ccc0048011014a007406680c90186005cb4b80a9215900760528771008a33745938c13003a150c05b8ce2803b02ac0078cdd00222ac45938a55015e0ccc2c9888310fe06044318873052a00747159605012a061c21f8ce32402135a00ec00f018a032c20180b1003a3382058d235069632aa055ccdd018a032c00880b3145d01160528771015e003c1998009000600448d2881f0f9e01140118017008e5a5caa281d5215a332464286c30d62308c1cb850303a634140ba8705208e4c64734840b04ca1172022c00f066602948d2881f110e1dc400480ab00ce02c4a2994432a9614fc6148c2f008a11344d386f905424562058c0c5019600447c387d9016102ae00780c50196029405780f1066602ac04a844d134e1d5c05b9453016a4ab40cc853d0232174205bc9a70c8a002429f858b23e242e40b140ab801e0ccc05280ab016a514c29f8803016e38ac35986a113a902de05280b5018a032c05b40bd801e061c3fb824b23a624d205bc403001e0ccca29853f0022293c8d2881b10c6007459b814b09e612b41a0401d81e2101c20e801d004d02d606280cb002202cc4a240ab818a032c0078333234a207c3e7881b0f8a02bc0048011072e140c561820b191602aca29850b1a2e02ce36180b1897e55c420e8128815714fc40181870d6e24d423684de814b02bc0078333000600446838ac519ca393c062822d100a1dcc6158b3b082e207c40b87cf101a029468f8447033e349c0e58491030e24d435b846d02f5029623f800901fe129c428887b1856003c0018d071c9e2cec6728011158a08b40788515089a47cc10e8c5d015614fc8f88ccf24be0292055c1d52c9232346cb932881531e54361841d2ae1004e061800300261e52053c009000e055a04ec5d920a902560789636812305045ea85f917a1023e004800719850236066802e81170444064815904863b02044c3bb05e1020e3be846480ff000c045406f9516043a036c289000e538a035c56f0159018651b8007002a01acb5a8d0b0e32018418191a080c3348c03596b500da018459f406d9a1601b44e5406b802a1df45da8231000e2b243db806b1a1601bc38c8641220e17d430185e3049201fc98580f5089e11446ce8739169a44f42ec81f5116a1d0203fc77d1a160054003806f0e32441c2fe864100fe1554069407f80de2cfc691806190060182037c96f1a1501b600380152616084438c4061833e0394617405f800603aa026c2c119ce01b402f8d25009a34840088ac700de2cf4a9380611a52342461685031ca2459c28586a91a360e1c0578075800658ac03a843308f901be004800300be34940268d2101d608e434284c3128e03240618c2d00de06a40d6828319a20e0c9818c5e80df017c00180eb00da565c1bd808280db017c0268d2100da34a40378011000600245638ce700c215bc11c84c303b2020c1cc8c2c80df342402f8d25146a08cc0368d290eda14fc0268d210ade2cf40cf8ce707ba23fc07282290162495c04491db0c1e172c24f909d20c21122036c56d1a11018603680611a250136684896f19ce01340378d2907320202037c04d06f6155c37c887c809b0134692806f2c7e476c29f807f011a34a4684844d27a612ec68d850b014e2b1a046c07f009a34941198775209a207c443806f24c62cf41d48d0880ff013469282330eea413440f888700de01fc6949263167a07dc684407f809a03fc11a8d25009a) (q (ReplayFast.packedGroup 6 0x24003801d002e009c257811a803b000c00e402d800a003c1a580f7003e000c039802d005e0076545801920a20072017c00b0222046400786db00920c4c4a78462805b4fbc0534027801e0d2c07b8111023200440b280730fa6597ca1d827f03fe1abc1e08312800b003c1a5800520a20c2c005800304ae005a002c00b001e000c0038027007600b400285d70eae061c02e9146800b003c0058003000a007c01380f723a6125c9f7802d005e11c47d880c5061602fc1d9825723de200a016c00b004e00ec007830b0222046401a809f043202fc366802c806b001400385df0bad009e0228005801e0c2c1a5800b009200948288004804b000c21a8016800b00143038016800b003c005830b009200147bb8ed9006a0b3c1f6882522060c1479e81210bca1b5436e82eb01ee001c39583b306a6091416685d70cd6271a002c5e5001e002c18580490daa0c1417580f70006001479788a9002e4454303866b0e5641544e383b30096185416140058bca005c007800b0616012417582cf26ca22e441688b3220619cc36a86070e560ecc1a982cd115600141f68ec6803f007c0128ba9004e14fc09e8bc0804f4fbc00480251752001cb42800f066600445de8b9b28a603cc5dc4025a7de009401388f9011d009e005802501e20314065811901ee462c24b846f03f202f43fb83a7007100969f7800b003e001c08780af00122f645778b6b174e1274281801717960a1c5ea401f804a4fbc384801f012214fc003810f001e0ccc00480d9004e54aca48808f0c4a151c1f78ba3178e18dc48385f50089009e05c83f9029d009638480271751007e3848017003e00fc013401f800e043c004800f06664fbc00580af003e09c40088a550e12036401e849d002e1954312802528a900fe003810f0012003c19993ef001602bc00f82710022295438480d9007a127404f876b007e2b845ce9733022208742268ba0807f002c05793ef001e0ccc8d2945310320a6c031403d8e122e8c5b381ef23c2230200fc0170e12002c05793ef001e0ccc0088a55003e2e8c575839b1182207c3e78d6b03a22e4c0cc819f17a21c148a39328803f007c07b4027800e4fbc007833300120044b4280f30285007e0048007021e127400893ef14aa1dac384800b015e000c06c802700c6009431285f508760a7400f4027800e043c004849d0ed61c2400580af27de003c19987d528a62b845ce90e103ea056c5d040258e12036400893ef14aa001c087800f0666018c16289e501e62e7200fc9e5081e2e72005c003002e003c013801f2406002c01f8025001600fc013801f01ee017c1d9400b8016007c1db801f00060304734400b802e002c01e80f7004e0cdc00f93ef0012462c1db804d0a621f02026c00f0daa1b7400182a505f20aa404e8064807b003c01386d50dba007c01f803d01ee09141d9403d804e000c007803f002e007c90180248017005c0018435004e007c901800f001600f40128530807b009c303800f0daa000c07b85e5003e367c15482f9060e470c71a900f07660132005c017004e003c07b800b01321b6c01e82a900cd00f6013801f0006480c00780ff004a00fc0608ff71d660ad47e540258766470c8a3400b802e000c00780270db6007c901802500160b6c07b84770c2a136c36d86dd0daa415438b86830552451c298400b801e009c36d8003002e002c012803d27de002407b828b050a01bc81889bf09b6131482a406f801203dc0fa828480cf054426d40258016007c012803f01823b140ba8f5e804b009c07b801f07660edc012805f85520d92012c00f0006007c90180070bae1d5c8a3400b802e000c21a801127de295400780270db6007c1998009000e367c876800b004a0204033865700be421403e84db007e12b41bd904b140611dc21f84ff183a27ec629405f802e000c21a8d9f001641440ba8003003e480c02f81251d89017e007801f06960eda012c003240658ac012400b803e004407f802308ee10fc02f853122560edc175800b0525017e00f93ef001200441428a8914f2019c0ad82291505013601f8064804f007c007802709d6011400f803f01820062022c003008310f400b4027802e003c0208003007e007c1d980f724063f548a3827d04fe4fbc001843b001e00fc16485df060a480cb15924f0d6a069c02f893b126a04cc0134041808a01bc02680170012001c03c8d9f0a620104040406f803e0302026c01f01820114001800f001239a47b1806f0caa013418b837480df000c003806e809b405c7de85c7032101161db801f8d52007c3d48016803f007c00790b901ee0eb41858045227a0b2424b804d0dd21c9c9f784410d861e3c02fc0090006004400396852a721e94ae383190caa14ca026d3ef001211e434288e32dcd011600780f701de007c85c82b3075a0c2c1a59051002e000c21d800f000e1b5422086e91b7e0b5426f401f8006480c9f7800f0012004400386fb0d5203dc77480ed0eba0aa4325864703e2170496785d3250618fa00ec003086e005e003804d27de003c19980090022001c00b86852b96337c11687732c8a206c40f87c5110e1f3c00e849d003e1f6c02f8b35008a457ca2190471a1d01160048685000e007c3ed80450eee001c2b686a900ea5bfa022c0070012337c00895cb0d0a02bc066851b166a140c1cb820b1a1e) (ReplayFast.packedGroup 6 0x20d2009c00b00120054007870b027600740138275072a0ebc00c40118012000c177851a801b0034007c00304a500363be812d169a000c00286d50e3e02ea005c77d220e0034038800f07a6002a007c0050006007c05d400b80e2002c3be91071e2a1b542fe8641001e44f49c58016801f141412d400d8c8200341818498801b19043be8005220e000c23b844f169a04b40058f15227a0f4c0e7400b8efa0014883807b0c06439c165844f004500263c09549000b1df48de8035001200143338665007217f430186d5027610348fe96b50b3241f43988011040a081c0ed8e68800b1824002800d11e2002c611400d8016308c304800b002a4c1411d84f1036603da005c7470006003436d800f0a6219940058609015a004cb5c8440802721141bc904a8017000c007800d0a62199407b81f50fa60c9414980fb0cce23c48c582af0d9e06c42bf871f09c201dc00587cd0db65a2c8458339003e170c18d912b07da20ac43684df02ea1c9c0f0850f0b121172007c00d20ea009489e400d8002002e00182030006002447890750a62002c01480f72ad200ca005c00911e200540018069002609dc3f9943c8013003c00480030406020a004c093000b0ae4056400380063aa400794b900063aa403f800d006d000e3a386090002002c004887900160014001821f1f7d000e03680f70006000400580090e8e00142f3907b002a1b6c057819b00a60a64230801a8017001400a80f70cf2190c00087470db60b2401083131be2002c5f4402180021d1c2f386671e2a0bea005c0010e8e1b6c18980010e8e09ac13186db00da5b1c6f882911e5a09d40ba812101ba21d42914005800200140048879000a002c3a3800100da199409d83ae8017000400280090e8e1b6c024836100021d1c36d8005001201240368003002a02bc00d800b01ed006e00e84df0aaa00ac017400b843e125a002c06d007a0014001cce91a4e1dd4001400580021d1c0368015007a002c00d8021071e3d9436d8f67007600b4002870f1ec200fc0208cdc807f00043a386db066602bc1e3881f0f9e00fc023804188de0c3201fc4471ad633341b78812805b01b41c780010e8e1b6c0578027003a00bc0168f671eca1dbc387954480770e3c00c402180023c543a3400b80021d1c78a80010e8e1b542fe86030efa00f400a806d0cca188471a802106a200fc17c861521ba005400087470db601b405796cd04b6002c0568027003a09d4223895d1be225142e7803a807f38d436d900f2baa0cc41068205042a015c24c81a104e900863a386650efa00843808b4c8043000401e87470c2a0be41a5801500da073c2c280210ad500f600087470f0241f410292a11536468cab486651e2a00f41a5887900021d1c36d93c109f900f633286d50db60d4419896270e0d00ae223800a804b1904168402391e217b200fc66500a9006e00d8609000d006e003800d801a026c1a78025075d0036006801b0efa12e411b8023003e080c0078fc3012e06bc78f4023801a12e4035877d060619048838499224e0792006c34d00463954bbd81ed013612e411b877d069e00540bc800d0db637c4893827500a24512006c02303da01b425c800c80470d3c050400d801a08dc2be8349066607b4bbd8e55002a06643a991bd01ee1d3c03980ad0a360074013802d0796033c37788171ba620341ad82710566013c893400d801a0dec128977a801b02840154005801a10a40028022807715bc26c4039806e000201ac07b1409001611880048013001c07b80090067190c491891d025604ec056834b00e50026003800903c6496a001c00300c100be0018564805b000c41c402180060082013c0030e31009600182348047000c245401f80061e6a00ec00308bd005e001828c8027000c7c9401180065c42007c0031e6d003600183588017000c51840098006035a003c003058100164f88003800a47f400b80030f920012001c0050472000c0aa80090016001408880c3019200440118017001e0ccc0018007127233ac006843b0806004c1bd84610486007433789b3063234e427b8cb88027005c001800504720024005800d08760114278800f0022008c00982e32e06106435886a90ec20944131826b02ea3b12009c017000a08e4004800b001a0114001843b000e33ac27881110186032400880232a265a1402d80190026571c260839901b5003608880050186032411c800f00061b6c00f833700b6049c006401f800a003c00180f70db6044406180c90472095c1ba86c5011626dc12a8260803b002c00281110192003c0088243003a023401286db00920d4200ec00b000a032400480c30472044423089b303ae078c1bd80110046003c199880510322244278861300b21744b0684d90d7e1a2c19a86eb11da34cc24e8d448017005c0028239000643f4061800f019203c400880f72cbe125c8c581ff00b6070404581f50e6a0d4403983a50a4d0016005800f0022046408880f7000a0d44362801d076e0c84019401d801e03dc002801106a2007c001801d0032010200fc26d01810076007800b000a03dc08881190db6010c00b801f061e006400593ef0012001c01284df024e136c865813f1be204a4649974d092d00160058005005a007400b801f81ee003c00180110c0e470c18382170dfe271a00ec00f000a0d2c00f800b27de))) (q (ReplayFast.packedGroup 2 0xc101800b0012001400083070256005429484770062146a006c00b0012000c00a800f0026003400c85310a3500663be8701010d0036005800f0bfa180c2208e350e1604ec0068011800a03dc1d9856f000a000c23c82dd285a0aca006c00b002a003c009870b027600342fe800300a641ec164801103b6) (q (ReplayFast.packedGroup 1 0x3c22080010696002415f97128013002c006800f000211040028003001214a400c9343002d002600585fd001e180c2208e350e1604ec0084001801a) (ReplayFast.packedGroup 0 0x1c75487470cca002c0028003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37362 : (runProg 6 (evenMask 217) (s37362,get4 s37362 0) p37362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h81 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7706,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4779 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1761,(R Z5348 u86 86),Z1761,Z1761⟩,⟨(R u124 Z2681 124),Z6464,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨Z182,Z3759,Z182,Z182⟩,⟨Z1065,(R Z4946 u86 86),Z1065,Z1065⟩,⟨Z1978,(R Z5539 u96 96),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R Z6827 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z357,(R Z4084 u36 36),Z357,Z357⟩,⟨Z1311,(R Z5082 u86 86),Z1311,Z1311⟩,⟨(R Z2236 u108 108),(R (R Z5753 u36 36) u38 38),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z588,Z4452,Z588,Z588⟩,⟨Z1503,(R Z5231 u84 84),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,Z7775,(R u65 Z28 65)⟩,⟨Z758,(R Z4828 u36 36),Z758,Z758⟩,⟨Z1812,(R (R Z5372 u86 86) u96 96),Z1812,Z1812⟩,⟨Z2764,Z6591,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z3814,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),Z4978,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2040,Z5574,Z2040,Z2040⟩,⟨(R u106 Z2997 106),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4155 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨Z2321,(R Z5780 u36 36),Z2321,Z2321⟩,⟨Z3203,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z630 15),(R Z4552 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1519,(R (R Z5263 u84 84) u96 96),Z1519,Z1519⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6184 u18 18) u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3357,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4882,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,(R Z5394 u86 86),Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6663,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3868,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5015 u36 36),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),(R Z5655 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4237 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1405,(R Z5157 u38 38),Z1405,Z1405⟩,⟨Z2351,(R Z5810 u38 38),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z681,(R Z4608 u38 38),Z681,Z681⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5284 u38 38) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3420,(R Z7372 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z146,Z3716,Z146,Z146⟩,⟨(R Z969 u81 81),(R (R Z4927 u36 36) u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1918,(R Z5472 u36 36),Z1918,Z1918⟩,⟨(R Z2884 u24 24),(R (R Z6748 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3992,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u81 81),(R (R Z5062 u84 84) u96 96),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2189,(R (R Z5711 u36 36) u96 96),Z2189,Z2189⟩,⟨(R u124 Z3119 124),(R (R Z7111 u74 74) u104 104),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4336 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R (R Z5200 u84 84) u86 86),Z1480,Z1480⟩,⟨(R u106 Z2385 106),(R Z5960 u74 74),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3259 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z713,(R Z4741 u36 36),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,(R Z7667 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R Z7714 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R Z4785 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),(R (R Z5354 u38 38) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u124 Z2690 124),(R Z6476 u108 108),(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3763,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4951 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2001,(R Z5545 u36 36),Z2001,Z2001⟩,⟨Z2961,(R Z6868 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z376 u24 24),Z4104,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1321,(R Z5087 u86 86),Z1321,Z1321⟩,⟨Z2241,(R (R Z5758 u36 36) u38 38),Z2241,Z2241⟩,⟨Z3177,(R (R Z7182 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z599,(R Z4472 u96 96),Z599,Z599⟩,⟨Z1507,(R (R Z5237 u36 36) u84 84),Z1507,Z1507⟩,⟨Z2454,(R (R Z6144 u74 74) u104 104),Z2454,Z2454⟩,⟨Z3320,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7808 u108 108),Z35⟩,⟨(R u15 Z762 15),(R Z4855 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R (R Z5377 u36 36) u86 86),Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R Z6612 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3827,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),Z4987,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5587 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z5139 u38 38) u96 96),Z1381,Z1381⟩,⟨Z2329,(R Z5787 u36 36),Z2329,Z2329⟩,⟨Z3216,(R (R Z7201 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z645 79),(R Z4572 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R (R Z6190 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z113,Z3688,Z113,Z113⟩,⟨Z917,(R Z4905 u86 86),Z917,Z917⟩,⟨(R Z1894 u38 38),(R Z5407 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6675 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,⟨Z1257,(R Z5020 u36 36),Z1257,Z1257⟩,⟨Z2128,(R (R Z5663 u36 36) u38 38),Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R (R (R Z7044 u18 18) u74 74) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4252 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1423,(R Z5162 u38 38),Z1423,Z1423⟩,⟨(R (R Z2369 u38 38) u42 42),Z5824,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4636,Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z5289 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3445,(R Z7437 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z153,Z3725,Z153,Z153⟩,⟨Z990,(R Z4932 u84 84),Z990,Z990⟩,⟨Z1923,Z5517,Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6753 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),(R Z5068 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2197,(R (R Z5716 u36 36) u96 96),Z2197,Z2197⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z7122 u74 74),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z567,(R Z4384 u36 36),Z567,Z567⟩,⟨Z1490,(R (R Z5205 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2389,(R Z6012 u108 108),Z2389,Z2389⟩,⟨Z3264,(R (R Z7248 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u74 74),(R Z4752 u86 86),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5330 u36 36) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6276 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R (R Z7680 u108 108) u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z7725 u108 108) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4790 u38 38) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,(R Z5362 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6540,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3774,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1085,(R Z4968 u96 96),Z1085,Z1085⟩,⟨Z2019,(R Z5550 u36 36),Z2019,Z2019⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R Z6901 u18 18) u82 82),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4124 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5105 u36 36),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z5764 u36 36),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨Z3195,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4504,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1511,(R (R Z5248 u36 36) u84 84),Z1511,Z1511⟩,⟨Z2471,(R Z6168 u74 74),Z2471,Z2471⟩,⟨Z3325,(R (R Z7269 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7823 u104 104) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z4863 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,(R (R Z5382 u38 38) u86 86),Z1860,Z1860⟩,⟨Z2806,(R Z6632 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z249,Z3832,Z249,Z249⟩,⟨Z1171,(R (R Z5002 u36 36) u96 96),Z1171,Z1171⟩,⟨Z2102,(R (R Z5608 u36 36) u38 38),Z2102,Z2102⟩,⟨(R u124 (R u106 Z3007 106) 124),Z6986,(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4192 u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5147 u96 96),Z1393,Z1393⟩,⟨Z2340,(R Z5793 u38 38),Z2340,Z2340⟩,⟨(R Z3225 u118 118),(R (R Z7218 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4577 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1549 u96 96),(R (R Z5273 u36 36) u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R (R Z7287 u18 18) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z941,(R Z4912 u38 38),Z941,Z941⟩,⟨Z1901,(R Z5412 u86 86),Z1901,Z1901⟩,⟨Z2859,(R Z6688 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1262,(R Z5025 u38 38),Z1262,Z1262⟩,⟨(R u106 Z2170 106),(R Z5669 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3099 124),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4280 u38 38) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5189,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2377,Z5834,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4692,Z695,Z695⟩,⟨Z1659,(R Z5303 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7573 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3732,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1023,(R Z4937 u86 86),Z1023,Z1023⟩,⟨Z1968,Z5528,Z1968,Z1968⟩,⟨(R u49 Z2920 49),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,(R Z5073 u86 86),Z1292,Z1292⟩,⟨Z2210,(R (R Z5722 u38 38) u96 96),Z2210,Z2210⟩,⟨(R u63 Z3136 63),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z578,Z4408,Z578,Z578⟩,⟨Z1494,(R Z5222 u84 84),Z1494,Z1494⟩,⟨(R u106 Z2393 106),(R (R Z6035 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3272 63),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4764,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1750,(R Z5335 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2636 113),(R Z6332 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,(R Z7690 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R Z7749 u104 104) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4796 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1801,(R (R Z5367 u86 86) u96 96),Z1801,Z1801⟩,⟨(R u113 Z2743 113),Z6572,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4973,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),(R Z5555 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2991 u42 42) u60 60),(R (R Z6906 u18 18) u82 82),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u88 Z393 88),Z4140,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,(R Z5127 u96 96),Z1343,Z1343⟩,⟨Z2304,(R Z5775 u36 36),Z2304,Z2304⟩,⟨Z3199,(R (R Z7191 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4532 u96 96),Z618,Z618⟩,⟨Z1515,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1515,Z1515⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6175 u18 18) u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3351,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7830 u104 104) u118 118),(R u65 Z65 65)⟩,⟨(R u79 Z786 79),(R Z4868 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1868 u108 108),(R (R Z5387 u38 38) u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),(R Z6652 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3848,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5009 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2108 u42 42),(R Z5622 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3011 106),(R Z7028 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z471,(R (R Z4216 u36 36) u84 84),Z471,Z471⟩,⟨Z1397,(R Z5152 u36 36),Z1397,Z1397⟩,⟨Z2344,(R Z5804 u38 38),Z2344,Z2344⟩,⟨(R Z3229 u118 118),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4600 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5279 u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4921 u84 84) u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1911,(R Z5421 u36 36),Z1911,Z1911⟩,⟨Z2880,Z6719,Z2880,Z2880⟩⟩,⟨⟨(R Z298 u86 86),Z3918,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1268,Z5050,Z1268,Z1268⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5699,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u124 Z3110 124),(R (R (R Z7052 u18 18) u74 74) u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4316,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,(R (R Z5196 u84 84) u86 86),Z1470,Z1470⟩,⟨(R u106 Z2381 106),Z5863,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3255 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,Z4720,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2594,Z2594⟩,⟨Z3465,(R Z7645 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z174,Z3741,Z174,Z174⟩,⟨Z1048,(R (R Z4941 u86 86) u96 96),Z1048,Z1048⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5534 u96 96),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4068,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,(R (R Z5077 u86 86) u96 96),Z1300,Z1300⟩,⟨Z2215,(R Z5743 u96 96),Z2215,Z2215⟩,⟨(R u127 Z3153 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z583,(R Z4432 u36 36),Z583,Z583⟩,⟨Z1499,(R (R Z5226 u38 38) u84 84),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6072,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4774 u36 36) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1755 106),(R (R Z5341 u86 86) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2670 u36 36),Z6428,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3539,Z7697,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7708,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4780 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5349 u86 86),Z1765,Z1765⟩,⟨(R u124 Z2684 124),(R Z6467 u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z185,Z3760,Z185,Z185⟩,⟨Z1069,(R Z4947 u86 86),Z1069,Z1069⟩,⟨Z1981,(R Z5541 u96 96),Z1981,Z1981⟩,⟨(R u113 Z2955 113),(R Z6832 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z360,(R Z4088 u38 38),Z360,Z360⟩,⟨(R Z1314 u18 18),(R Z5083 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2237 u108 108),(R (R Z5755 u36 36) u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z589,Z4456,Z589,Z589⟩,⟨Z1504,(R Z5232 u84 84),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R (R Z7262 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7785 u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4839 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1813,Z1813⟩,⟨Z2766,Z6600,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z4980 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2050,Z5577,Z2050,Z2050⟩,⟨Z2998,(R (R Z6911 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z415 1),(R Z4156 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5135,Z1371,Z1371⟩,⟨Z2326,(R Z5782 u36 36),Z2326,Z2326⟩,⟨Z3209,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4556 u36 36) u38 38),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1520,(R (R Z5264 u84 84) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R (R Z6185 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4900,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,(R Z5403 u86 86),Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R Z6668 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3873,Z275,Z275⟩,⟨Z1235,(R Z5016 u36 36),Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R Z5659 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4239 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1406,(R Z5159 u38 38),Z1406,Z1406⟩,⟨Z2352,(R Z5811 u38 38),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,(R Z4612 u38 38),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5286 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R (R Z6210 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3432,(R Z7375 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z147,Z3719,Z147,Z147⟩,⟨Z978,(R (R Z4928 u38 38) u84 84),Z978,Z978⟩,⟨Z1919,Z5509,Z1919,Z1919⟩,⟨(R Z2885 u24 24),(R (R Z6749 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3996,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u81 81),(R (R Z5063 u36 36) u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2191,(R (R Z5712 u36 36) u96 96),Z2191,Z2191⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z7116 u74 74) u118 118),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,(R (R Z5202 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u106 Z2386 106),(R (R Z5962 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3260 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R Z4742 u38 38),Z717,Z717⟩,⟨Z1712,(R Z5327 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3512,(R (R Z7668 u104 104) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R (R Z7716 u104 104) u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z4787 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R Z5355 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2696 u84 84),Z6518,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z3764,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4956 u36 36),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2002,(R Z5546 u36 36),Z2002,Z2002⟩,⟨Z2965,(R (R Z6876 u108 108) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z377 u24 24),Z4108,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1327,(R Z5093 u38 38),Z1327,Z1327⟩,⟨Z2249,(R (R Z5760 u36 36) u38 38),Z2249,Z2249⟩,⟨Z3188,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z608,(R Z4476 u36 36),Z608,Z608⟩,⟨Z1508,(R (R Z5238 u38 38) u84 84),Z1508,Z1508⟩,⟨Z2465,(R (R Z6152 u74 74) u108 108),Z2465,Z2465⟩,⟨Z3321,(R (R Z7266 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R Z7810 u108 108) u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R Z4859 u36 36) u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1847,(R (R Z5378 u36 36) u86 86),Z1847,Z1847⟩,⟨(R Z2777 u38 38),Z6615,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R Z4992 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5598 u36 36) u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u124 Z3004 124),(R (R Z6916 u18 18) u82 82),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z5140 u96 96),Z1389,Z1389⟩,⟨Z2330,(R Z5790 u38 38),Z2330,Z2330⟩,⟨Z3219,(R (R Z7215 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z646 79),(R Z4573 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1545,(R (R Z5269 u36 36) u84 84),Z1545,Z1545⟩,⟨(R u49 Z2524 49),(R (R Z6191 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,Z4907,Z922,Z922⟩,⟨(R Z1896 u38 38),(R Z5408 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6676 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨Z1259,(R Z5021 u38 38),Z1259,Z1259⟩,⟨Z2135,(R Z5664 u36 36),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R (R Z7045 u18 18) u74 74) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4256 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 Z1424 124),(R Z5164 u38 38),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2372 u38 38),Z5825,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,Z4676,Z692,Z692⟩,⟨Z1629,(R Z5291 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R Z7442 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3726,Z158,Z158⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4933 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1955,(R Z5521 u96 96),Z1955,Z1955⟩,⟨Z2912,(R (R Z6754 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z4016 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R Z5069 u84 84),Z1288,Z1288⟩,⟨Z2198,(R (R Z5717 u38 38) u96 96),Z2198,Z2198⟩,⟨Z3124,(R Z7125 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z569,(R Z4388 u38 38),Z569,Z569⟩,⟨Z1491,(R (R Z5207 u84 84) u86 86),Z1491,Z1491⟩,⟨Z2390,Z6016,Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z721,(R Z4757 u96 96),Z721,Z721⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5331 u38 38) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2633 113),Z6283,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z7685 u118 118),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7728 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4791 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1798,Z1798⟩,⟨(R u49 Z2719 49),(R Z6544 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,(R Z4969 u36 36),Z1086,Z1086⟩,⟨(R Z2024 u104 104),(R Z5551 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z6902 u18 18) u82 82),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4125 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5106 u38 38),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z5765 u36 36),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨Z3196,(R (R Z7187 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4516 u36 36) u96 96),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1512,(R Z5254 u84 84),Z1512,Z1512⟩,⟨Z2477,(R (R Z6170 u18 18) u82 82),Z2477,Z2477⟩,⟨Z3326,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7826 u104 104) u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4864 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5384 u38 38) u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2808 63),(R (R Z6636 u104 104) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z258,Z3842,Z258,Z258⟩,⟨Z1181,(R (R Z5003 u38 38) u96 96),Z1181,Z1181⟩,⟨(R Z2104 u42 42),(R Z5611 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),(R Z6990 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4196 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1394,(R (R Z5148 u36 36) u38 38),Z1394,Z1394⟩,⟨Z2341,(R Z5795 u38 38),Z2341,Z2341⟩,⟨Z3226,(R (R Z7219 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),(R Z4580 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5274 u36 36) u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2528 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R (R Z7289 u18 18) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z943,Z4916,Z943,Z943⟩,⟨Z1905,(R Z5414 u86 86),Z1905,Z1905⟩,⟨Z2862,(R Z6696 u118 118),Z2862,Z2862⟩⟩,⟨⟨Z295,Z3882,Z295,Z295⟩,⟨Z1264,(R Z5026 u38 38),Z1264,Z1264⟩,⟨(R u106 Z2179 106),(R Z5671 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3101 124),(R (R (R Z7049 u18 18) u74 74) u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4284 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R (R Z5193 u84 84) u86 86),Z1447,Z1447⟩,⟨Z2378,Z5836,Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z696,Z4696,Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7574,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3733,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1025,(R Z4938 u86 86),Z1025,Z1025⟩,⟨(R (R Z1971 u104 104) u118 118),Z5531,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4056 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z5074 u86 86),Z1294,Z1294⟩,⟨Z2211,(R (R Z5724 u38 38) u96 96),Z2211,Z2211⟩,⟨(R u63 Z3140 63),(R (R Z7154 u74 74) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,Z4412,Z579,Z579⟩,⟨Z1495,(R Z5223 u84 84),Z1495,Z1495⟩,⟨Z2394,(R (R Z6036 u18 18) u82 82),Z2394,Z2394⟩,⟨(R u63 Z3273 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4768 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1751,(R Z5336 u86 86),Z1751,Z1751⟩,⟨Z2645,Z6348,Z2645,Z2645⟩,⟨Z3531,Z7691,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R (R Z7752 u104 104) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4798 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R (R Z5368 u86 86) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6576 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1100 u24 24),Z4974,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2029,(R Z5556 u38 38),Z2029,Z2029⟩,⟨(R u124 Z2992 124),(R (R Z6907 u18 18) u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4148 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1364,(R Z5128 u36 36),Z1364,Z1364⟩,⟨Z2317,(R Z5776 u36 36),Z2317,Z2317⟩,⟨Z3200,(R (R Z7192 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R Z4536 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1516,Z1516⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6176 u18 18) u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3352,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R (R Z7832 u104 104) u118 118),(R u65 Z68 65)⟩,⟨(R u79 Z788 79),(R Z4870 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5389 u38 38) u86 86),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R Z6655 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3854,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5011 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2110 106),Z5639,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z7032 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z476,(R Z4224 u84 84),Z476,Z476⟩,⟨Z1399,(R Z5153 u36 36),Z1399,Z1399⟩,⟨Z2345,(R Z5806 u38 38),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,(R Z4604 u38 38),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5280 u38 38) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,(R Z7338 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4923 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1912,(R (R Z5464 u36 36) u38 38),Z1912,Z1912⟩,⟨(R Z2881 u24 24),(R (R (R Z6731 u18 18) u74 74) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z299 u86 86),Z3976,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1271,Z5051,Z1271,Z1271⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5704,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u124 Z3112 124),(R Z7095 u74 74),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4320,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1471,Z1471⟩,⟨Z2382,Z5870,Z2382,Z2382⟩,⟨(R u127 Z3256 127),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,Z4728,Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R Z7650 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z176,Z3746,Z176,Z176⟩,⟨Z1049,(R (R Z4942 u36 36) u86 86),Z1049,Z1049⟩,⟨(R Z1975 u118 118),(R Z5536 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2946 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4072,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,(R (R Z5078 u36 36) u86 86),Z1301,Z1301⟩,⟨Z2229,(R Z5747 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z584,(R Z4436 u38 38),Z584,Z584⟩,⟨Z1500,(R Z5227 u84 84),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6076 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4775 u38 38) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1756 106),(R (R Z5342 u36 36) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6432 u108 108),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3543,Z7699,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z7710 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4781 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5352 u86 86) u96 96),Z1783,Z1783⟩,⟨Z2685,Z6472,Z2685,Z2685⟩⟩,⟨⟨(R Z188 u84 84),Z3761,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4948 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1983,(R (R Z5542 u36 36) u38 38),Z1983,Z1983⟩,⟨(R u113 Z2956 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,⟨Z1315,(R Z5084 u86 86),Z1315,Z1315⟩,⟨(R Z2238 u108 108),(R (R Z5756 u36 36) u38 38),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z590,Z4460,Z590,Z590⟩,⟨Z1505,(R Z5234 u84 84),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7787 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R (R Z4849 u36 36) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R (R Z5374 u36 36) u86 86),Z1814,Z1814⟩,⟨Z2768,(R Z6604 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R Z4981 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5581,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u106 Z3001 106),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4168,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2327,(R Z5783 u36 36),Z2327,Z2327⟩,⟨Z3210,(R (R Z7199 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R Z4560 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1532,(R (R Z5265 u84 84) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2511 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4902,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5404 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨Z1236,(R Z5017 u36 36),Z1236,Z1236⟩,⟨(R u106 Z2119 106),(R Z5660 u96 96),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z7042 u18 18) u74 74) u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4240 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1408,(R Z5160 u38 38),Z1408,Z1408⟩,⟨Z2358,(R Z5813 u38 38),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z689,(R Z4620 u38 38),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5287 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R Z7378 u104 104) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z149,Z3722,Z149,Z149⟩,⟨Z979,(R Z4929 u84 84),Z979,Z979⟩,⟨Z1920,(R Z5510 u96 96),Z1920,Z1920⟩,⟨(R u88 Z2892 88),(R (R Z6751 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z317 15),Z4000,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1285 u81 81),(R (R Z5064 u38 38) u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2192,(R (R Z5713 u36 36) u96 96),Z2192,Z2192⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7119 u74 74),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z562,Z4360,Z562,Z562⟩,⟨Z1482,(R (R Z5203 u84 84) u86 86),Z1482,Z1482⟩,⟨(R u106 Z2387 106),(R (R Z5964 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3261 127),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4747,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5328 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2623 113),Z6264,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3514,(R Z7669 u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R Z7717 u104 104),(R u1 Z10 1)⟩,⟨(R u79 Z747 79),(R (R Z4788 u86 86) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R Z5359 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z6526 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R Z193 u84 84),Z3765,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1075 u81 81),(R Z4957 u38 38),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2015,(R Z5547 u36 36),Z2015,Z2015⟩,⟨Z2972,(R (R (R Z6884 u18 18) u74 74) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R Z378 u24 24),Z4112,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1336 u82 82),Z5103,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z5762 u36 36),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨Z3191,(R (R Z7184 u18 18) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R Z612 u74 74),(R Z4480 u38 38),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1509,(R Z5244 u84 84),Z1509,Z1509⟩,⟨Z2468,(R Z6159 u74 74),Z2468,Z2468⟩,⟨Z3323,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7817 u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R Z4860 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R (R Z5379 u36 36) u86 86),Z1848,Z1848⟩,⟨(R Z2778 u38 38),Z6616,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨(R u88 Z1162 88),(R Z4993 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R (R Z5599 u38 38) u96 96),Z2083,Z2083⟩,⟨(R u124 (R u106 Z3005 106) 124),Z6983,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4189 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z5144 u96 96),Z1390,Z1390⟩,⟨Z2338,(R Z5791 u38 38),Z2338,Z2338⟩,⟨Z3222,(R (R Z7216 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),(R Z4575 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5271 u36 36) u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z938,(R Z4910 u96 96),Z938,Z938⟩,⟨Z1899,(R Z5409 u86 86),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R Z6679 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,⟨Z1260,(R Z5023 u38 38),Z1260,Z1260⟩,⟨(R u106 Z2167 106),(R Z5667 u36 36),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4272 u86 86) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u124 Z1430 124),Z5168,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u106 Z2375 106),Z5828,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3249 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,Z4680,Z693,Z693⟩,⟨(R Z1630 u24 24),(R Z5300 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z6218 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,(R Z7479 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3729,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z995 u24 24),(R Z4934 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1957,(R Z5522 u36 36),Z1957,Z1957⟩,⟨(R u49 Z2914 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R Z5070 u84 84),Z1289,Z1289⟩,⟨Z2199,(R (R Z5719 u38 38) u96 96),Z2199,Z2199⟩,⟨(R u63 Z3127 63),(R Z7149 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z574,Z4400,Z574,Z574⟩,⟨Z1492,(R (R Z5213 u38 38) u84 84),Z1492,Z1492⟩,⟨(R u106 Z2391 106),Z6019,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3267 63),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4758 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5332 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6292,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7687 u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7731,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4794 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z6551 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,(R Z4970 u38 38),Z1096,Z1096⟩,⟨(R Z2025 u104 104),(R Z5553 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2989 u42 42) u60 60),(R (R Z6904 u18 18) u82 82),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z390,(R Z4127 u86 86),Z390,Z390⟩,⟨(R (R Z1340 u74 74) u82 82),Z5114,(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2295,(R Z5767 u36 36),Z2295,Z2295⟩,⟨Z3197,(R (R Z7189 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4520 u38 38) u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,(R Z5255 u84 84),Z1513,Z1513⟩,⟨Z2478,(R (R Z6172 u18 18) u82 82),Z2478,Z2478⟩,⟨Z3327,(R (R Z7271 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7828 u104 104) u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z768 15),(R Z4865 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5385 u38 38) u86 86),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2811 63),(R Z6640 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z261,Z3843,Z261,Z261⟩,⟨(R u88 Z1218 88),(R Z5006 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2105 u42 42),(R Z5613 u36 36),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R Z7018 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z460,(R Z4200 u84 84),Z460,Z460⟩,⟨Z1395,(R Z5149 u36 36),Z1395,Z1395⟩,⟨Z2342,(R Z5802 u38 38),Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4588 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1551 u86 86),(R (R Z5276 u36 36) u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2530 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z4917,Z960,Z960⟩,⟨Z1906,(R Z5416 u86 86),Z1906,Z1906⟩,⟨Z2871,(R Z6712 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z296 u86 86),Z3885,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1265,(R Z5028 u38 38),Z1265,Z1265⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5676 u38 38),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u124 Z3106 124),(R (R (R Z7050 u18 18) u74 74) u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4300 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,(R (R Z5194 u84 84) u86 86),Z1452,Z1452⟩,⟨(R u106 Z2379 106),Z5853,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3253 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,Z4708,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,Z7585,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3735,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1031,(R Z4939 u86 86),Z1031,Z1031⟩,⟨(R Z1972 u104 104),(R (R Z5532 u36 36) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R Z5075 u86 86),Z1295,Z1295⟩,⟨Z2212,(R Z5727 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z580,Z4420,Z580,Z580⟩,⟨Z1496,(R (R Z5224 u84 84) u96 96),Z1496,Z1496⟩,⟨Z2398,Z6054,Z2398,Z2398⟩,⟨(R u63 Z3274 63),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4770 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1752 106),(R Z5337 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2647,Z6412,Z2647,Z2647⟩,⟨Z3536,Z7694,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7753 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4816 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,(R (R Z5369 u86 86) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z6580,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4975,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2038,(R Z5558 u38 38),Z2038,Z2038⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z6908 u18 18) u82 82),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4152 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R Z5129 u38 38),Z1366,Z1366⟩,⟨Z2318,(R Z5778 u36 36),Z2318,Z2318⟩,⟨Z3201,(R (R Z7193 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,(R (R Z5260 u84 84) u96 96),Z1517,Z1517⟩,⟨(R Z2503 u108 108),(R (R Z6182 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3353,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3663,(R Z7836 u108 108),(R (R Z87 u74 74) u82 82)⟩,⟨(R u79 Z789 79),(R Z4872 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5391 u86 86),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R Z6656 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3861,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5012 u36 36) u38 38),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2112 106),(R (R Z5653 u36 36) u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z7037 u18 18) u74 74) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4232 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1400,(R Z5154 u36 36),Z1400,Z1400⟩,⟨Z2347,(R Z5807 u38 38),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4605 u38 38),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5281 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7351 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3704,Z139,Z139⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4924 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1913,(R Z5469 u36 36),Z1913,Z1913⟩,⟨(R Z2882 u24 24),(R (R Z6741 u74 74) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z300,(R Z3984 u84 84),Z300,Z300⟩,⟨Z1273,Z5053,Z1273,Z1273⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u124 Z3115 124),(R Z7098 u74 74),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4328 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1478,Z1478⟩,⟨Z2383,Z5930,Z2383,Z2383⟩,⟨(R u127 Z3257 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z711,(R Z4734 u84 84),Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5316 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7651,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1063,(R (R Z4943 u38 38) u86 86),Z1063,Z1063⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5537 u96 96),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),Z6819,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R Z4080 u96 96),Z349,Z349⟩,⟨Z1304,(R (R Z5079 u38 38) u86 86),Z1304,Z1304⟩,⟨Z2230,(R Z5749 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z585,Z4440,Z585,Z585⟩,⟨Z1501,(R Z5229 u84 84),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7259 u18 18) u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4776 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1757,(R (R Z5343 u38 38) u86 86),Z1757,Z1757⟩,⟨(R u124 Z2678 124),Z6448,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3553,Z7701,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7712 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z4783 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R (R Z5353 u36 36) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u124 Z2687 124),(R Z6474 u108 108),(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4949 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1984,(R Z5543 u36 36),Z1984,Z1984⟩,⟨(R u113 Z2958 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4100,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R Z5085 u86 86),Z1318,Z1318⟩,⟨(R Z2240 u108 108),(R (R Z5757 u36 36) u38 38),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z591,Z4468,Z591,Z591⟩,⟨Z1506,(R (R Z5236 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6132 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R (R Z7264 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3633,(R Z7806 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z761 15),(R (R Z4850 u38 38) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,(R (R Z5376 u36 36) u86 86),Z1815,Z1815⟩,⟨(R Z2774 u38 38),Z6608,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R Z4982 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5583,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u124 Z3002 124),(R (R Z6914 u18 18) u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5138 u36 36) u96 96),Z1376,Z1376⟩,⟨Z2328,(R Z5785 u36 36),Z2328,Z2328⟩,⟨Z3213,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z643,(R Z4568 u36 36),Z643,Z643⟩,⟨Z1533,(R (R Z5267 u84 84) u96 96),Z1533,Z1533⟩,⟨(R u49 Z2515 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R (R Z7282 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4904 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5405 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1238,(R Z5018 u36 36),Z1238,Z1238⟩,⟨Z2122,(R Z5662 u96 96),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,(R Z4244 u84 84),Z512,Z512⟩,⟨Z1411,(R Z5161 u38 38),Z1411,Z1411⟩,⟨Z2364,(R Z5815 u38 38),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨(R Z1627 u24 24),(R Z5288 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7388 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3724,Z152,Z152⟩,⟨Z980,(R Z4931 u84 84),Z980,Z980⟩,⟨Z1922,(R Z5512 u38 38),Z1922,Z1922⟩,⟨(R u88 Z2903 88),(R (R Z6752 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1286 u81 81),(R Z5065 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2193,(R (R Z5714 u36 36) u96 96),Z2193,Z2193⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7121 u74 74) u104 104),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z565,(R Z4380 u96 96),Z565,Z565⟩,⟨Z1483,(R (R Z5204 u84 84) u86 86),Z1483,Z1483⟩,⟨Z2388,Z6000,Z2388,Z2388⟩,⟨(R u127 Z3263 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4751 u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5329 u86 86) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2624 113),Z6272,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R (R Z7671 u104 104) u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z7721 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R Z4789 u36 36) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R Z5360 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6530,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨Z1084,Z4966,Z1084,Z1084⟩,⟨Z2016,(R Z5548 u36 36),Z2016,Z2016⟩,⟨Z2983,(R (R Z6894 u74 74) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R Z379 u24 24),Z4120,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1337 u74 74),(R Z5104 u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5763 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3194,(R (R Z7185 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4492,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1510,(R (R Z5247 u84 84) u96 96),Z1510,Z1510⟩,⟨Z2469,(R (R Z6164 u74 74) u118 118),Z2469,Z2469⟩,⟨Z3324,(R (R Z7268 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7821 u104 104) u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),(R Z4862 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,(R (R Z5381 u36 36) u86 86),Z1854,Z1854⟩,⟨(R Z2779 u38 38),Z6628,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨(R u88 Z1165 88),Z4998,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2096,(R Z5604 u96 96),Z2096,Z2096⟩,⟨(R u124 Z3006 124),(R Z6985 u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4191 u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z5145 u96 96),Z1392,Z1392⟩,⟨Z2339,(R Z5792 u38 38),Z2339,Z2339⟩,⟨(R Z3224 u118 118),(R (R Z7217 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4576 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5272 u36 36) u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z940,(R Z4911 u36 36),Z940,Z940⟩,⟨Z1900,(R Z5411 u86 86),Z1900,Z1900⟩,⟨Z2855,(R (R Z6684 u108 108) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1261,(R Z5024 u38 38),Z1261,Z1261⟩,⟨(R u106 Z2168 106),(R Z5668 u36 36),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z7047 u18 18) u74 74) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4276 u36 36) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u124 Z1436 124),Z5187,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2376,Z5832,Z2376,Z2376⟩,⟨(R u127 Z3250 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4684,Z694,Z694⟩,⟨(R Z1631 u24 24),(R Z5302 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7571 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3730,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4936 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1959,(R Z5523 u38 38),Z1959,Z1959⟩,⟨(R u49 Z2917 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4040,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,(R Z5072 u84 84),Z1291,Z1291⟩,⟨Z2204,(R (R Z5721 u38 38) u96 96),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R (R Z7150 u74 74) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,Z4404,Z576,Z576⟩,⟨Z1493,(R Z5218 u84 84),Z1493,Z1493⟩,⟨(R u106 Z2392 106),(R (R Z6034 u18 18) u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3268 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4759 u38 38),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u106 Z1749 106),(R Z5334 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2635 113),Z6302,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3527,Z7688,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7732 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4795 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,(R (R Z5365 u86 86) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z6552 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3797,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4971,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),(R Z5554 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2990 u42 42),(R (R Z6905 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4136,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,(R Z5118 u38 38),Z1341,Z1341⟩,⟨Z2300,(R Z5774 u36 36),Z2300,Z2300⟩,⟨Z3198,(R (R Z7190 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4524 u96 96),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1514,(R Z5257 u84 84),Z1514,Z1514⟩,⟨Z2479,(R (R Z6174 u18 18) u82 82),Z2479,Z2479⟩,⟨Z3347,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7829 u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R Z4867 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1867 u104 104),(R (R Z5386 u38 38) u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6648 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z268,Z3847,Z268,Z268⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5008 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2107 u42 42),(R Z5616 u36 36),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),(R Z7025 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z470,(R Z4204 u84 84),Z470,Z470⟩,⟨Z1396,(R Z5151 u36 36),Z1396,Z1396⟩,⟨Z2343,(R Z5803 u38 38),Z2343,Z2343⟩,⟨(R Z3228 u118 118),(R (R Z7221 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4592 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5277 u38 38) u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R (R Z7291 u18 18) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,Z4920,Z961,Z961⟩,⟨Z1907,Z5419,Z1907,Z1907⟩,⟨Z2873,(R (R Z6714 u18 18) u82 82),Z2873,Z2873⟩⟩,⟨⟨(R Z297 u86 86),Z3886,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1267,Z5047,Z1267,Z1267⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5679 u38 38),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u124 Z3108 124),(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4304 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1455,(R (R Z5195 u84 84) u86 86),Z1455,Z1455⟩,⟨(R u106 Z2380 106),Z5861,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3254 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4712,Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6226 u18 18) u82 82) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3464,(R Z7638 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z172,Z3739,Z172,Z172⟩,⟨Z1046,(R Z4940 u86 86),Z1046,Z1046⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5533 u38 38) u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4064,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R Z5076 u86 86),Z1298,Z1298⟩,⟨Z2214,(R Z5728 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z581,(R Z4428 u96 96),Z581,Z581⟩,⟨Z1497,(R (R Z5225 u36 36) u84 84),Z1497,Z1497⟩,⟨Z2401,Z6064,Z2401,Z2401⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7256 u18 18) u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4773 u84 84) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1753 106),(R Z5339 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6420,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3538,(R Z7695 u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R Z7774 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R Z4817 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,(R (R Z5370 u86 86) u96 96),Z1810,Z1810⟩,⟨(R Z2750 u118 118),(R Z6584 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z4976,Z1129,Z1129⟩,⟨Z2039,Z5573,Z2039,Z2039⟩,⟨(R u124 Z2995 124),(R (R Z6909 u18 18) u82 82),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z406,(R Z4153 u38 38),Z406,Z406⟩,⟨Z1369,Z5130,Z1369,Z1369⟩,⟨Z2319,(R Z5779 u36 36),Z2319,Z2319⟩,⟨Z3202,(R (R Z7194 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z622 15),(R Z4544 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1518,(R (R Z5262 u84 84) u96 96),Z1518,Z1518⟩,⟨(R Z2504 u104 104),(R (R Z6183 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3355,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R u79 Z791 79),(R Z4873 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R Z5393 u86 86),Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z6660,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3866,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5013 u36 36),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2113 106),(R (R Z5654 u38 38) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4236 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1402,(R Z5156 u36 36),Z1402,Z1402⟩,⟨Z2348,(R Z5808 u38 38),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z678,(R Z4607 u38 38),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5282 u38 38) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7365 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4926 u84 84) u96 96),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1917,(R Z5470 u36 36),Z1917,Z1917⟩,⟨(R Z2883 u24 24),(R (R Z6746 u74 74) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3988 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R (R Z5057 u84 84) u86 86),Z1274,Z1274⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z5709 u36 36) u96 96),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z7101 u74 74),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4332 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1479,Z1479⟩,⟨Z2384,(R Z5934 u108 108),Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z712,(R Z4740 u96 96),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5317 u36 36) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7653 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z180,Z3758,Z180,Z180⟩,⟨Z1064,(R Z4944 u86 86),Z1064,Z1064⟩,⟨Z1977,(R Z5538 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6822 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R Z4081 u36 36),Z353,Z353⟩,⟨Z1307,(R Z5080 u86 86),Z1307,Z1307⟩,⟨Z2235,(R Z5751 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,Z4448,Z586,Z586⟩,⟨Z1502,(R Z5230 u84 84),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6100,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4778 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1758 106),(R Z5346 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2679,Z6460,Z2679,Z2679⟩,⟨Z3555,(R Z7703 u118 118),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37362 ok37362)
