import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 8560226100085774745656) (lf 57349)) (node (lf 2214830105) (lf 6863008536317934354460) (lf 2214830105) (lf 2214830105)) (node (lf 5436432397) (lf 14966489108) (lf 5436432397) (lf 5436432397)) (node (lf 1135037413930598572) (lf 8560181037701221892104) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 9150666016837537234984) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 13288333382) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 8707809035685718540300) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697059469) (lf 13087637548) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 927843783054721082) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 1062950674377728056) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 891803990382575654) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1134992876326060056) (lf 3959644179) (lf 3959644179)) (node (lf 11658900734477227884572) (lf 129755190755423) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577781927) (lf 1044950569250971730) (lf 16577781927) (lf 16577781927)) (node (lf 8658067569) (lf 115462009143366) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1062960569982206012) (lf 1597575)) (node (lf 1876101) (lf 113260167282716) (lf 1876101) (lf 1876101)) (node (lf 7315628045) (lf 1004417076045676564) (lf 7315628045) (lf 7315628045)) (node (lf 16040943791) (lf 6789149493632830849036) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 9150422824656682041388) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832803989) (lf 15570821224) (lf 14832803989) (lf 14832803989)) (node (lf 16712114405) (lf 9932668948) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 138550948364346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 134153237332028) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 828755794488393770) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477269) (lf 954857684640038936) (lf 33537319477269) (lf 33537319477269)) (node (lf 680003) (lf 105012487815176) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 6567671468958578475016) (lf 16712016103) (lf 16712016103)) (node (lf 3326211) (lf 127557442535506) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3227973) (lf 1062963868517138500) (lf 1220741)) (node (lf 1035927981531660455) (lf 94569274638376) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125297806) (lf 1004413778718703654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132188991568) (lf 129751768203276) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 138550008840236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 891817741525762098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 8707691946493453205524) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046451145187332) (lf 6715371526736136437776) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416639145) (lf 116562057658446) (lf 12416639145) (lf 12416639145)) (node (lf 1892547) (lf 129749620391999) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 120958225186866) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572181645) (lf 102258876825624) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503777927) (lf 1098953083654234120) (lf 15503777927) (lf 15503777927)) (node (lf 7315742795) (lf 93467615510536) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 7748524321546269409330) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 8560280156475442823248) (lf 13356032135)) (node (lf 12416524425) (lf 9297996775047603634216) (lf 12416524425) (lf 12416524425)) (node (lf 102157552558725185994768402) (lf 945860936517435434) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 945832893065166860) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 16308920467) (lf 954863182198341686) (lf 16308920467) (lf 16308920467)) (node (lf 138003407855819) (lf 122607895019576) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130793) (lf 9003001981259928535060) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 113259361976336) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 138552827412566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941733) (lf 1062972120894373958) (lf 1941733) (lf 1941733)) (node (lf 2105583) (lf 13556596796) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 16643981336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107553867) (lf 891817738975625228) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 7453286321284087955464) (lf 8389533805) (lf 8389533805)) (node (lf 3211559) (lf 1044936275599523896) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3326259) (lf 8707854095871248138296) (lf 90119)) (node (lf 4362346521) (lf 9150404801462079504412) (lf 4362346521) (lf 4362346521)) (node (lf 7315628107) (lf 828743701672427540) (lf 7315628107) (lf 7315628107)) (node (lf 7584211047) (lf 9002956938666584981512) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 3260771) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 95669054717996) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135158293) (lf 13556768842) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 9003074034455920082956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720655664502898824) (lf 13087719478) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 1116994970222854202) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 6375899196) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 1062940778772856870) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 837761893560287256) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 666607518017028104) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 1099000918718709842) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969217) (lf 114362765934666) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3309885) (lf 1099005860212703292) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9298113862040845713436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523106831) (lf 990873288258060308) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855513644349823500462) (lf 765688907030675468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957195) (lf 3506545) (lf 1140957195) (lf 1140957195)) (node (lf 130303739125901) (lf 11543248940) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834326425623) (lf 15838576735) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549845) (lf 115458653700116) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013723795) (lf 819734300642705424) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 1135020364117164096) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 122608834625604) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 909820588183814186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 1135001672419213336) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 1004411577682149384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 8117197971152999383048) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260681) (lf 129757136912476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1098993765584617540) (lf 2617319431)) (node (lf 1384489) (lf 783718698434543656) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 1062972118746890278) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856721) (lf 8560090967907697573900) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 102266258800686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040021) (lf 1004413779524010034) (lf 2040021) (lf 2040021)) (node (lf 16577650871) (lf 891794094777991188) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 7822194185559232315408) (lf 10537312389) (lf 10537312389)) (node (lf 136351858475176) (lf 131955220676686) (lf 136351858475176) (lf 136351858475176)) (node (lf 1089999768121016514) (lf 134155384815684) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1153060609204256988) (lf 12348522552) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489084556) (lf 116553870213144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712327) (lf 666609717040283660) (lf 1712327) (lf 1712327)) (node (lf 16846266603) (lf 97865662087176) (lf 16846266603) (lf 16846266603)) (node (lf 3490073) (lf 7748569357542543196210) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3342675) (lf 8707908158857985982556) (lf 13745036271621)) (node (lf 1400875) (lf 1116985074618204200) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 1098983323848310826) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 936825693676273676) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 107214597963800) (lf 11745222791) (lf 11745222791)) (node (lf 1515699) (lf 1135007169977516086) (lf 1515699) (lf 1515699)) (node (lf 8191345281055680184474) (lf 891817741928415288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114409) (lf 101166210285606) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 119856431841296) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026797) (lf 136355548954736) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986815079) (lf 1004418179181199434) (lf 7986815079) (lf 7986815079)) (node (lf 2056431) (lf 15570108476) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 1135043453861691416) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 990868890211549196) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 8707664918298619166728) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424553) (lf 936849882932084792) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 111055641018428) (lf 286739)) (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 7315529797) (lf 81370236354580) (lf 7315529797) (lf 7315529797)) (node (lf 7449927759) (lf 6789068428839538032652) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033517067) (lf 3211625) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578930204810) (lf 7822239236948668891180) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327135043605) (lf 13959422032) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 765693305077186580) (lf 16712114419) (lf 16712114419))) (node (node (lf 936836693155233928) (lf 136352529055808) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802102669479) (lf 9298086856935755857978) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944788) (lf 111057050353724) (lf 138553297944788) (lf 138553297944788)) (node (lf 16846119099) (lf 11409063978) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 1080956277062172696) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 12818907144) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820840) (lf 1099000919389798492) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304157634800) (lf 129755928952906) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 990900775847247940) (lf 1409392645)) (node (lf 127005338443943) (lf 136349911810076) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967755) (lf 1098983322371915796) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084186217) (lf 9395732492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3020038157) (lf 3228021) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 113261241024556) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577650899) (lf 16376389748) (lf 16577650899) (lf 16577650899)) (node (lf 8121147495) (lf 134150351650836) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 6198808649475800924176) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 14362001472) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 114355585286212) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 1062942977796112426) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 1116988373152940056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 945830694914506760) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 81372987424776) (lf 16712081641) (lf 16712081641)) (node (lf 3440913) (lf 134156257230956) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 1062977062656868420) (lf 4765048839)) (node (lf 57728185999369) (lf 819747495453573160) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 860288695306485802) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587536) (lf 7674674273965792755724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140973579) (lf 3506557) (lf 1140973579) (lf 1140973579)) (node (lf 11289920815357227327522) (lf 116559910174766) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626072694811) (lf 1004418177570586674) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926621122665) (lf 1044916484390289428) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 119860995244116) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258181) (lf 1004418178912763974) (lf 7047258181) (lf 7047258181)) (node (lf 1007727) (lf 114361557975096) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 138546787123224) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 9396019212) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 111059801817096) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 8707809056576439468082) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3490135) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 116559507521576) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 516156) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1062926485121695756) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 10469269532) (lf 1187857) (lf 1187857)) (node (lf 2007219) (lf 9298113876334496874550) (lf 2007219) (lf 2007219)) (node (lf 1810525) (lf 1004413779926663224) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 114360350015526) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598996) (lf 9298239956233342550032) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 122606687084582) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 1062960569982378058) (lf 6912794663) (lf 6912794663)) (node (lf 2023647) (lf 13556596804) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 1062972117002059788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 74771354583048) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260715) (lf 1062950674377506872) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 129749620391996) (lf 1204357)) (node (lf 1384581) (lf 10469507100) (lf 1384581) (lf 1384581)) (node (lf 7315529741) (lf 1004411578487455764) (lf 7315529741) (lf 7315529741)) (node (lf 16175194343) (lf 7748299120674179547148) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723179) (lf 837764092986343468) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206611) (lf 14966997074) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 8117333085738890510356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1812111379) (lf 981902379597906006) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418967) (lf 117660227125306) (lf 135801968418967) (lf 135801968418967)) (node (lf 1135028616763703452) (lf 120952655151164) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084797) (lf 120957688315946) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 819749693805658136) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 860288693024784392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028456) (lf 1099008064269221996) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3219847) (lf 127557308317776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1044946171204288580) (lf 10000343173)) (node (lf 100617059360903) (lf 9298275991627431346204) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 1004400584578973734) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 114358605185036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650839) (lf 122607492366386) (lf 16577650839) (lf 16577650839)) (node (lf 16712130803) (lf 828743699860488212) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182728842672787832836) (lf 85771570872336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 16912449600) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 120952655151172) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 11945934898) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 12214255640) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503843527) (lf 1044940126038065160) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 8707529810309797806088) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178773) (lf 990889780730953778) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 8707800062571324244042) (lf 13355786375)) (node (lf 11342766217) (lf 9297978760649094119464) (lf 11342766217) (lf 11342766217)) (node (lf 131955422773392) (lf 909832139498405930) (lf 131955422773392) (lf 131955422773392)) (node (lf 1990771) (lf 8707691942095406694412) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 3408255) (lf 5301723143) (lf 5301723143)) (node (lf 12282388627) (lf 837769590544482358) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139091) (lf 1062947375842844722) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 8117513229723985657876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159251) (lf 9664200720) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 9298239993616737894484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709733) (lf 1044943978019749958) (lf 15906709733) (lf 15906709733)) (node (lf 909407) (lf 129754720993336) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 1135023662652096536) (lf 778267) (lf 778267)) (node (lf 15638077577) (lf 1004403881369075724) (lf 15638077577) (lf 15638077577)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473695) (lf 909828284765143096) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454791) (lf 3440987) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 1564740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 8707773006888699510796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728588) (lf 11274838056) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2007189) (lf 136351656640566) (lf 2007189) (lf 2007189)) (node (lf 8389369947) (lf 990896933730746424) (lf 8389369947) (lf 8389369947)) (node (lf 8389615731) (lf 134151559610406) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 85766202163224) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 12818571324) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 1004418179583852624) (lf 15638257831) (lf 15638257831)) (node (lf 1827007) (lf 15570108484) (lf 1827007) (lf 1827007))) (node (node (lf 1564815) (lf 8855211860285916020764) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 860280997248581652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 945830694041976840) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 8117477220718175928376) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 8707800052675719594040) (lf 90117)) (node (lf 2214830097) (lf 819740898383806492) (lf 2214830097) (lf 2214830097)) (node (lf 6241738821) (lf 860285395295158292) (lf 6241738821) (lf 6241738821)) (node (lf 1135039063399366828) (lf 8117477194329896861704) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (node (lf 129204227498123) (lf 9298239969427482083368) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995624981) (lf 14966898758) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 9002956940865608237068) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 1135001672419401772) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 954865381221597242) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 1098983324787834936) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 1098969576328626214) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 774711497837576216) (lf 6107389979) (lf 6107389979)) (node (lf 11658900736126696652828) (lf 630578720997998600) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15503777959) (lf 1062964968028889170) (lf 15503777959) (lf 15503777959)) (node (lf 8658067521) (lf 120959567364166) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3178813) (lf 990906273405468732) (lf 1204363)) (node (lf 125355869667460) (lf 116558702215196) (lf 125355869667460) (lf 125355869667460)) (node (lf 12249124504285399777292) (lf 945860935041040404) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040911055) (lf 8560036924712169029644) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 1351139265865949196) (lf 9297996777246626889772) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16443416725) (lf 15570108511) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 108861583835156) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9298239979323086733370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 134155384815676) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 7748461266753439596586) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129505521685) (lf 11543085080) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630403) (lf 74773166587912) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 6789032397843495747592) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 129756465823826) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3260741) (lf 990907372917112900) (lf 1105927)) (node (lf 1035923583082487942) (lf 8855211866882985787432) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125265038) (lf 1004418176765280294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 9150666019036560490540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761493) (lf 1004411580500721714) (lf 1761493) (lf 1761493)) (node (lf 16577880247) (lf 9002839851673342902292) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 756683906530738192) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 117661569302606) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 129749620613188) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975708) (lf 127555295051826) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720662262378037388) (lf 954865381221548056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 1098983321566609416) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 765686708007419912) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 8117459203021131530290) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 9003002014245277368400) (lf 7305658333200028598407)) (node (lf 15637881001) (lf 954855485616947240) (lf 15637881001) (lf 15637881001)) (node (lf 102158438002440724053245970) (lf 1044940128319766570) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 990868890009960460) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 12214337590) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 105015709040696) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 9003056024455457079316) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870385950048390) (lf 116557896908816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 131956025983066) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2007269) (lf 1098987173548294214) (lf 2007269) (lf 2007269)) (node (lf 2105567) (lf 13959299132) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 16912449560) (lf 1319067) (lf 1319067)) (node (lf 7181295691) (lf 891789698409218060) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 7748434226463977652232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260711) (lf 1062950674377441336) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 9003002001051137835064) (lf 155655)) (node (lf 4362346513) (lf 837755296893321244) (lf 4362346513) (lf 4362346513)) (node (lf 6241738765) (lf 1004403881905946644) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 8707854069482969071624) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 837765199746654346) (lf 9150368781461153497132) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64327672045637) (lf 14966931530) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 91269397528596) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7674566190327676371080) (lf 1116999922186387510) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107957911) (lf 1135009369000771642) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 14965833788) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 7674737338654227218470) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 92363272028184) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1004384089891045384) (lf 516143) (lf 516143)) (node (lf 62129454243881) (lf 1044956066809110620) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249050873) (lf 115462277578826) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3326269) (lf 909835981346619460) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 1044940126843371540) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 8707628891700623392780) (lf 1974385) (lf 1974385))) (node (node (lf 1946263563) (lf 3539313) (lf 1946263563) (lf 1946263563)) (node (lf 15906218125) (lf 1080958476085624876) (lf 15906218125) (lf 15906218125)) (node (lf 12618104422856248672278) (lf 15839518828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 120956211920916) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 79169132363792) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 14227767360) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 111055641018431) (lf 843877) (lf 843877)) (node (lf 114852675792889672658288700) (lf 945849385739649066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 819750793317302296) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 909801897895477256) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8559919828922833928200) (lf 16712016101) (lf 16712016101)) (node (lf 3293449) (lf 134155183489116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1044956066809086020) (lf 4764803079)) (node (lf 31338833174537) (lf 95668786282536) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 1099000915765919782) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347153) (lf 828739301277106188) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 774704907479523466) (lf 3391869) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 16644751572) (lf 936846585403932722) (lf 16644751572) (lf 16644751572)) (node (lf 9150697582724241866934) (lf 909808493555908628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670533) (lf 94567664025616) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 136353267253326) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 1056887) (lf 12348588088) (lf 1056887) (lf 1056887))) (node (node (lf 990878240020267148) (lf 524312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638077639) (lf 1004384090159480844) (lf 15638077639) (lf 15638077639)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 8117504239017405317170) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666164741) (lf 3359063) (lf 9003056064037875679324) (lf 22541666164741)) (node (lf 32438747504683) (lf 1134999473396121640) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361361107) (lf 12819251250) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 945832893065232396) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 13086752792) (lf 13892706439) (lf 13892706439)) (node (lf 12416606357) (lf 113261912113206) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 1004411580903374904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114361) (lf 11140562982) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 990902975072010314) (lf 7047274567) (lf 7047274567)) (node (lf 2056415) (lf 15838576700) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 6715371533333206204444) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 1004423672578670604) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 9002812823478508863496) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457321) (lf 945857082321043512) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 114354578554940) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 5436383245) (lf 122605479165972) (lf 5436383245) (lf 5436383245)) (node (lf 7449731119) (lf 666609714691473420) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422538) (lf 100067101294636) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14832804051) (lf 14966980688) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 7305676346494193844244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155217544) (lf 13825064995) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669463) (lf 8043735281518988918842) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510666338460) (lf 122609103093820) (lf 121510666338460) (lf 121510666338460)) (node (lf 9298289549712696230074) (lf 111062083518506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 1116985074618007576) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 9127583752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040680) (lf 1062977068226936936) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162371) (lf 134153975529546) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 1062958370958917700) (lf 4630618117)) (node (lf 100616656707719) (lf 138548935098396) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300559) (lf 1099000914557960212) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 9395798028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020005381) (lf 3277173) (lf 3020005381) (lf 3020005381)) (node (lf 11142112669538808283150) (lf 9150512896649229615148) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134423) (lf 860288695843356722) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 801722102096216084) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 6862891436130552741904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 14630469696) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 122609505796164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 8707773023381373927466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 837769590141796376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 1004418174752014344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 666607515668217864) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457297) (lf 891810587452342322) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 1099005860212703300) (lf 9597689991)) (node (lf 1333096278779019272) (lf 7822239234749645635624) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14027448465) (lf 105014769451050) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731837136) (lf 7748461250260765179916) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3154255887) (lf 3539325) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 131953073193006) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 990889780932476978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122617) (lf 1062930883168206868) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691192343) (lf 837748699823554576) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 131955623329876) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852630117) (lf 990900782491205702) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 115461069619256) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 13825064984) (lf 778273) (lf 778273)) (node (lf 15637995657) (lf 14966423564) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 114358336749576) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 8707854092572713254962) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098481635332) (lf 3539287) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90068884532267570048622626) (lf 9150539916047970631720) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056162730178) (lf 1564732) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 1098955282677530636) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 13087506460) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443138197) (lf 117659958689846) (lf 16443138197) (lf 16443138197)) (node (lf 6241869909) (lf 1004417078461595704) (lf 6241869909) (lf 6241869909)) (node (lf 16712016057) (lf 115459861659686) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428896601853558792) (lf 774704900767711256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 105014769737770) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 1098989372571549770) (lf 16040927463) (lf 16040927463)) (node (lf 2023615) (lf 13959299140) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 9297915703657241051164) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 1098983321835044876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057823917) (lf 1062924286098374664) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326251) (lf 1098979471933341752) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 909835981346619452) (lf 1597573)) (node (lf 1876137) (lf 1080949679992602652) (lf 1876137) (lf 1876137)) (node (lf 7315628101) (lf 909832138022010900) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 8707529812508821061644) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 7822257251347178405932) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 14765514844) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 97866467393556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 119859250413626) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297895580) (lf 127556167467068) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889558125) (lf 127554758180906) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025429) (lf 837764092583575576) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 1004403881100640264) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 1099008066416705644) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260675) (lf 129756331606096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122437) (lf 3547567) (lf 1062960569982206020) (lf 1122437)) (node (lf 127005875364007) (lf 6715389554328785485864) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1004403883113906214) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 115458116829196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95118293049483) (lf 3375481) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 119858310889516) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 105015306387506) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 7674674278363839266836) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187346) (lf 8855139796094808195088) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279021593) (lf 1117024657037197376) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 122610311200836) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 108863597101106) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521223348365) (lf 1080963973643681816) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 1044909887320743944) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 9002677715489687502856) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 1044932977064706098) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 8707809069770579001418) (lf 11208351879)) (node (lf 15637749927) (lf 837761893963087912) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 909820589593149482) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 9002839847275296391180) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 3441023) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 102266795671606) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439131) (lf 1062972119552196658) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 8560235087493820203028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 1080943082922835984) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 119861129461846) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 1044943972181205062) (lf 16443580645) (lf 16443580645)) (node (lf 115457138689183988937637950) (lf 134152767569976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 14362001432) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 76970377863180) (lf 1908873) (lf 1908873)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 936849882932019256) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 9731907719) (lf 9731907719)) (node (lf 96218878664843) (lf 131952670539816) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 778308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 9002920912068589207564) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728584) (lf 13087604776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134152768077972) (lf 138550679928886) (lf 134152768077972) (lf 134152768077972)) (node (lf 6241869853) (lf 990893079467360312) (lf 6241869853) (lf 6241869853)) (node (lf 8389615707) (lf 801731997163995174) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 954848888546885656) (lf 1946378251) (lf 1946378251)) (node (lf 68723570745373) (lf 12818571332) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 990906273606893648) (lf 16040911047) (lf 16040911047)) (node (lf 9445859000902036996286) (lf 15838576708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826959) (lf 9150359765465805717532) (lf 1826959) (lf 1826959)) (node (lf 5436432453) (lf 765693306889125908) (lf 5436432453) (lf 5436432453)) (node (lf 9298240007368016167084) (lf 990866690986770440) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408175) (lf 8707773031077955321912) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 9002956965054864048184) (lf 155653)) (node (lf 4362346525) (lf 7822239228152575868956) (lf 4362346525) (lf 4362346525)) (node (lf 7315480645) (lf 801722103908155412) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 8707773004689676255240) (lf 1957999) (lf 1957999))) (node (node (lf 11342585993) (lf 3162467) (lf 11342585993) (lf 11342585993)) (node (lf 102816082649227) (lf 9298275998224501112872) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 13556596799) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 8560280119092047478796) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697043081) (lf 13087653934) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 12482773050) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1099000916973879352) (lf 8389369885) (lf 8389369885)) (node (lf 16980599003) (lf 936839987327434790) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 783718697226534936) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 1004379691844468744) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1062972121699680338) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034801) (lf 129755660517446) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3244349) (lf 1062963868517138492) (lf 1597579)) (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 945837291984273428) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 93467883945996) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 927836086473326636) (lf 11611234445) (lf 11611234445)) (node (lf 1098999269653364884) (lf 15571083368) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 111060607123476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9298276008120105762874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 108864469516356) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 9002839863767970807850) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 1080958476085461016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 122604673859592) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 630578719186059272) (lf 15638257833) (lf 15638257833)) (node (lf 3178761) (lf 134154512400466) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1044950569250865220) (lf 1006706695)) (node (lf 1035927981128999046) (lf 9150359772062875484200) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 1004423674323501094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 6789203536828359393292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260750) (lf 9298239971626505338924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711868629) (lf 909832140035276850) (lf 16711868629) (lf 16711868629)) (node (lf 16577781975) (lf 990873288056471572) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 92368640737296) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 8855401038958056620110) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925315) (lf 129757338239044) (lf 1925315) (lf 1925315)) (node (lf 1153060609606910172) (lf 129754318340146) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8117288054694580748428) (lf 12482723864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 1098953083654496264) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 8707628889501600137224) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 8707755013380910923826) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3277139) (lf 9003002015344788996178) (lf 1122313)) (node (lf 15637749897) (lf 11274813480) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020455122562727954) (lf 1062942977796333610) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 891789696731480076) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 13087408144) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 1080963973643763766) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407790235) (lf 101161445654584) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 93469628776486) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 9298113855443775946768) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 136354072559706) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 1099000917913403462) (lf 1892455) (lf 1892455)) (node (lf 2105535) (lf 14093533244) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 1117024657037197336) (lf 1319063) (lf 1319063)) (node (lf 58829174300683) (lf 945832893937762316) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194605) (lf 8117369107938839773192) (lf 7584194605) (lf 7584194605)) (node (lf 3309863) (lf 1098979471933276216) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 8707908139066776682552) (lf 155659)) (node (lf 10805813393) (lf 7822257242551085383708) (lf 10805813393) (lf 10805813393)) (node (lf 7315480589) (lf 105013293056020) (lf 7315480589) (lf 7315480589)) (node (lf 7584210991) (lf 9003074032256896827400) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064430763) (lf 6863008545114027376684) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132995510293) (lf 13959299135) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 747678906030800916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936828446616682632) (lf 13087752250) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669491) (lf 113262180548666) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 108864469516348) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 101166478721066) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 954855485616750616) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1004393985495842824) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 1062970465587028060) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050865) (lf 120959835799626) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 936857579513495620) (lf 1409359877)) (node (lf 100617059377319) (lf 119857237147676) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1062930883168428052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 97865930522636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 3178869) (lf 24740957921293) (lf 24740957921293)) (node (lf 129753983303820) (lf 1116987273641459756) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248573974) (lf 16376127604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040563618513108) (lf 127553281785876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 9663873040) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 1117009263874179136) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 111063492804676) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 990885382684442666) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 95661806960664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630687948871) (lf 1004413776705437704) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899561) (lf 8707493781512778776584) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 1062970465587003460) (lf 2617368583)) (node (lf 57728185999399) (lf 9150368779262130241576) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 12819185706) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014928) (lf 828739301813977100) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32439284424723) (lf 11677466670) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 1004417078058942514) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 945837291111743508) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 95667175669776) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487979) (lf 138552290541646) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 1004417079401119814) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 108863999754296) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489035404) (lf 131948912050200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14027382921) (lf 1004393985764278284) (lf 14027382921) (lf 14027382921)) (node (lf 15906726059) (lf 9127297032) (lf 15906726059) (lf 15906726059)) (node (lf 3440925) (lf 8707800049377184710706) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 9003074085033454960744) (lf 22541666230281)) (node (lf 25841543503883) (lf 113260972589096) (lf 25841543503883) (lf 25841543503883)) (node (lf 133605361377491) (lf 12819300408) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 990868890010025996) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 1597464) (lf 13892968591) (lf 13892968591)) (node (lf 16443187379) (lf 116560447045686) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029609626) (lf 909832140437930040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018089) (lf 11140628518) (lf 17249018089) (lf 17249018089))) (node (node (lf 31338296188937) (lf 136349106503696) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1004423676739420234) (lf 7047274535) (lf 7047274535)) (node (lf 2056383) (lf 16375513148) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 6862945485923151052828) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 1044912086343999500) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057873069) (lf 7674674271766769500168) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162411) (lf 990893079265837112) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 120952453627964) (lf 1106053)) (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 7315628113) (lf 891817739512496148) (lf 7315628113) (lf 7315628113)) (node (lf 110620845065368920025317422) (lf 666609715228344332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 16443416787) (lf 14094426194) (lf 16443416787) (lf 16443416787)) (node (lf 16980549875) (lf 7453250299084138692628) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 13826023502) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 114355585286204) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2072701) (lf 114360618450986) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1134999473395925016) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 14966390792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 1062977062656868447) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3187075) (lf 115462680232016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 936859778536783940) (lf 4630683653)) (node (lf 127005875314855) (lf 9150666010240467468316) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 12819152934) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084153425) (lf 108861046964236) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3020136461) (lf 3309941) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594852366) (lf 116559775957036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 97860763222066) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 7453286327881157722132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 702640711002193936) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 16107044928) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 115455096930372) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 101167015591986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86322065875085) (lf 100059853537304) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 990866691188293640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145129) (lf 666607516205088776) (lf 16175145129) (lf 16175145129)) (node (lf 3490065) (lf 1044932977064640562) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 1099008059235991620) (lf 10134560903)) (node (lf 1333122668064743462) (lf 100066832859176) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 132505178595473) (lf 105014769516586) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 8117396131735627300876) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 136351119769646) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 1004423675128807474) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 1098959680724041748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 102264245534736) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 136353669906516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 990900776048754758) (lf 7315693637) (lf 7315693637)) (node (lf 974959) (lf 120958627840056) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 14227767320) (lf 221207) (lf 221207)) (node (lf 1908945) (lf 1004400582834143244) (lf 1908945) (lf 1908945)) (node (lf 16846250155) (lf 120955406614536) (lf 16846250155) (lf 16846250155)) (node (lf 3408159) (lf 8707908135768241799218) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061028098951421958) (lf 3359067) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 9298113868637915480104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 778300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 7674755338759085572108) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 878304193193394216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515669) (lf 119858981978166) (lf 1515669) (lf 1515669)) (node (lf 68725718605909) (lf 945860937456959544) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 127554489745446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598984) (lf 819740897712504856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221912093) (lf 1826879) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577798375) (lf 1099000918181838922) (lf 16577798375) (lf 16577798375)) (node (lf 1958111) (lf 14093533252) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 7822194192156302082076) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 1099000914021089292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091565) (lf 1098953083654209544) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391789) (lf 8117459206319666413624) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 936859778536783932) (lf 1138823)) (node (lf 1417349) (lf 1116978477548437532) (lf 1417349) (lf 1417349)) (node (lf 6241689613) (lf 909808494965243924) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 9002677717688710758412) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 102266124582956) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319253) (lf 14764728412) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980582645) (lf 101165002326036) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 14631329882) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 131953878499386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 129749620613180) (lf 1826911) (lf 1826911)) (node (lf 70926889558077) (lf 129753781469226) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237069845) (lf 94562295316504) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 105012487749640) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 6124949611188743929864) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 134154378182736) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 1098989367538040900) (lf 10000375941)) (node (lf 127005875298439) (lf 6862963506918730334248) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297862) (lf 122606687125542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323242064) (lf 120955675049996) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 86321394720901) (lf 3424633) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 97862910771250) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 7748461254658811691028) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981044251920580612) (lf 9297861653864642740240) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511056563710617518104) (lf 1135039055815114816) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925351) (lf 127556167467076) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 114361155321906) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682645) (lf 1116992771199516696) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503909063) (lf 1062924286098661384) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 1062947375842623538) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 8707908148962381332554) (lf 13355835527)) (node (lf 101716168335497) (lf 7822257249148155150376) (lf 101716168335497) (lf 101716168335497)) (node (lf 63227757748243) (lf 936853737262678058) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255348851) (lf 76970377838604) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 3473791) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139083) (lf 1098983324385181746) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 9002956945263654748180) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159239) (lf 1116971880478670864) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 1908965) (lf 1062958376529264710) (lf 1908965) (lf 1908965)) (node (lf 2105595) (lf 557116) (lf 2105595) (lf 2105595))) (node (node (lf 778263) (lf 14630469656) (lf 778263) (lf 778263)) (node (lf 127557309087880) (lf 76972189843468) (lf 127557309087880) (lf 127557309087880)) (node (lf 7584194667) (lf 801715504489578504) (lf 7584194667) (lf 7584194667)) (node (lf 3522847) (lf 945857082320977976) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11342520455) (lf 3539291) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 1826884) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 8117504218126684389388) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512712200) (lf 1116999921246863400) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1004423675531460664) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 7674674288259443916838) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 10469212184) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696767532) (lf 122608834625599) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16040911015) (lf 1044949469739343952) (lf 16040911015) (lf 16040911015)) (node (lf 2105473) (lf 16375513156) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 7600842270470639566876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787979) (lf 12819005460) (lf 6241787979) (lf 6241787979)) (node (lf 1080994218402152620) (lf 1062924286098440200) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440943) (lf 7748569360841078079544) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 8560280143281303289912) (lf 286725)) (node (lf 2214797329) (lf 100066027552796) (lf 2214797329) (lf 2214797329)) (node (lf 5033730061) (lf 860288693830090772) (lf 5033730061) (lf 5033730061)) (node (lf 7584211051) (lf 9002920909869565952008) (lf 7584211051) (lf 7584211051))) (node (node (lf 756683911430455428) (lf 3195235) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 783720897457799212) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 13557555274) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 8707908114877520871436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 114909770817677) (lf 107214598045750) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730988573316399126) (lf 1080966172667019322) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492372788973043740) (lf 12818350140) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 945847186716393510) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 819747494782369816) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 860268901815189512) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1098993770618060882) (lf 1908841) (lf 1908841)) (node (lf 8658034753) (lf 134153707094086) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 873778601320824964) (lf 3277117) (lf 1062970465587003452) (lf 873778601320824964)) (node (lf 30239724216359) (lf 9150539909450900865052) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 990896931314827284) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 6789167508031340363788) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 954857684640202796) (lf 15906218155) (lf 15906218155)) (node (lf 1761367) (lf 15839256684) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 114359142055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 756683904919994384) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 13825065024) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 108858027065412) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 891806189405896746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 1116987273641295896) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 891787499385962504) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 7453115184498247565320) (lf 16175145189) (lf 16175145189)) (node (lf 3211529) (lf 127558113624156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1062964968028782660) (lf 1543577607)) (node (lf 1035927981531652230) (lf 9297933724652820332584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1044957720237375526) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 7305712370893166362636) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 9298276000423524368428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040023) (lf 909824987639660594) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 1044916484390223892) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 9150341744470226436112) (lf 14295408787) (lf 14295408787)) (node (lf 16711622825) (lf 119860592590926) (lf 16711622825) (lf 16711622825)) (node (lf 1990851) (lf 134153237332036) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 134152364916786) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084564) (lf 1135009369000722456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 1099000913752653832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 9002776794681489833992) (lf 16040960235) (lf 16040960235)) (node (lf 3473689) (lf 7674755359649806499890) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3293523) (lf 9003056058540317540434) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 1080956277062369320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222074355730) (lf 1062972119015325738) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 909804095509397516) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 107213658325016) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322962) (lf 1116992771199598646) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 122607895085112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018101) (lf 97867675353126) (lf 17249018101) (lf 17249018101))) (node (node (lf 31337759301641) (lf 117657408552976) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 138553095848026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 936859779543466058) (lf 7449944167) (lf 7449944167)) (node (lf 2056439) (lf 14764703804) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 1135039055815114776) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389500973) (lf 8560090965708674318344) (lf 8389500973) (lf 8389500973)) (node (lf 3326247) (lf 909828284765208632) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3506487) (lf 9003056044246666379320) (lf 548875)) (node (lf 10805805200) (lf 102265050841116) (lf 10805805200) (lf 10805805200)) (node (lf 6241787973) (lf 105013293121556) (lf 6241787973) (lf 6241787973)) (node (lf 7449960527) (lf 81373255860236) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 1053937981860438154) (lf 819749694476828716) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327672045589) (lf 13960208464) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 93468420816916) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936836693155233932) (lf 1597504) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107859607) (lf 9150512904345811009594) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053717661) (lf 122608834625596) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 11408998442) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 11274616856) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 860280996443275272) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 1098999268176199772) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018097) (lf 127556905664586) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 945864778902454340) (lf 4630585349)) (node (lf 96218610196615) (lf 131951865233436) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 1062972117538930708) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946257) (lf 101164465455116) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946296333) (lf 3195253) (lf 1946296333) (lf 1946296333)) (node (lf 1433647) (lf 1135001672419377196) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 16375513183) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 129752305074196) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1116971880478343184) (lf 14161240211) (lf 14161240211)) (node (lf 31339772715033) (lf 1135023662652096576) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 111057050353732) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 1044928579018194986) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 11677319192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 936823495659749384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241449) (lf 9002641686692668473352) (lf 15638241449) (lf 15638241449)) (node (lf 3375377) (lf 134155988795496) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1098999263142838340) (lf 4764852231)) (node (lf 57727112241161) (lf 6863008542915004121128) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 860285396771553322) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 7453313345080875483148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774704907479523460) (lf 3441021) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11289668611578869858322) (lf 113261375242286) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 945860937054306354) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393785) (lf 990873288056537108) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 954848892909928580) (lf 819734301314039824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487963) (lf 117661971955796) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852597349) (lf 945864779774967878) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 111063023042616) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 136347495432216) (lf 270359) (lf 270359)) (node (lf 1908935) (lf 12818939916) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 9127362568) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 8560235103986494619698) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827026571307) (lf 9150512894450206359592) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410953375891) (lf 14966784056) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 1044912086343778316) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 136352529055768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466517) (lf 9150539923744552026166) (lf 1466517) (lf 1466517)) (node (lf 9224371956382669815962) (lf 909828286174543928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 108862791794726) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84626873552489231146975240) (lf 138548129792016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 105012756471820) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986798663) (lf 1044946171204460618) (lf 7986798663) (lf 7986798663)) (node (lf 2023663) (lf 13288128580) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 756690503600504860) (lf 1269903) (lf 1269903)) (node (lf 129207314768011) (lf 1062926485121916940) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104127639725) (lf 8117396129536604045320) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244331) (lf 1044936275599589432) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 127550328700988) (lf 1138821)) (node (lf 1417385) (lf 954848888547180572) (lf 1417385) (lf 1417385)) (node (lf 6241787917) (lf 891794096455729172) (lf 6241787917) (lf 6241787917)) (node (lf 16175194347) (lf 7453151215494289850380) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 9297978762848117375020) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916693) (lf 14093639762) (lf 14295916693) (lf 14295916693)) (node (lf 16443662549) (lf 7748398204264028389396) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 9298113878533520130106) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 115455096930364) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732084845) (lf 115460130095146) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 783720896249823256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 860285394489851912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044840) (lf 1099005865245966440) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195139) (lf 120960238452816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 990902974870536260) (lf 9463472261)) (node (lf 127004935774343) (lf 9298239962830412316700) (lf 127004935774343) (lf 127004935774343)) (node (lf 113813078204559) (lf 14966636582) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 111060070252556) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 3342709) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 9298113870836938735660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 97862910705714) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 828743699323617300) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 7822122127965194256400) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023593) (lf 16643981376) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 122609640030276) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 11945869362) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 954863182198259736) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430101703) (lf 1004423672310235144) (lf 14430101703) (lf 14430101703)) (node (lf 16712016041) (lf 7748299118475156291592) (lf 16712016041) (lf 16712016041)) (node (lf 3522833) (lf 936846584397201458) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 8117504252211544850506) (lf 11208302727)) (node (lf 12416524455) (lf 9150404808059149271080) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 122606955561002) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597586640) (lf 8560117989505461846028) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5301723147) (lf 3383707) (lf 5301723147) (lf 5301723147)) (node (lf 12550856883) (lf 138550143057966) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 1044940128856637490) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 8707773011286746021908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 9297996761853464100880) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 138552693194836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 974943) (lf 127555697705016) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 1117009263874179096) (lf 221199) (lf 221199)) (node (lf 1712265) (lf 860288693293219852) (lf 1712265) (lf 1712265)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187)) (node (lf 3440927) (lf 101159633649720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098951421956) (lf 3391835) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 117659019165736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 557119) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 8117477196528920117260) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389073414974177288) (lf 107213658521640) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2007225) (lf 131953610063926) (lf 2007225) (lf 2007225)) (node (lf 51133398294557) (lf 1004418177973239864) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 129753513033766) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 837755296490422296) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311917) (lf 105015306608690) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257863) (lf 945870277333106768) (lf 15638257863) (lf 15638257863)) (node (lf 1958079) (lf 14764703812) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 94568469331996) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 1004393986301149204) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104127590573) (lf 909801896486141960) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457325) (lf 7674755362948341383224) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 990902974870536252) (lf 1204359)) (node (lf 1876141) (lf 1134992876326354972) (lf 1876141) (lf 1876141)) (node (lf 7315431437) (lf 936830092729516052) (lf 7315431437) (lf 7315431437)) (node (lf 16040943823) (lf 91268860657676) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 1351139265865949226) (lf 8855274919476792344620) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16443482325) (lf 14967079004) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 9932603412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570453523) (lf 1135026965952036954) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 129757338239036) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 134151828045866) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569883) (lf 927836086473162776) (lf 51131384569883) (lf 51131384569883)) (node (lf 614467) (lf 122604673794056) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 76974940848136) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 120960372670546) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3195205) (lf 990906273405468740) (lf 1155205)) (node (lf 819750800968704134) (lf 774711499179786280) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8191291231262545068174) (lf 1004411579695415334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323209296) (lf 127552744914956) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 136350985551916) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 122607492431922) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 8117396136133673811988) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 6346436645261274316816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11511308765289750265880) (lf 1135043453861691456) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990887) (lf 127550328922180) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 115460666966066) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682637) (lf 1135007169977434136) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430036103) (lf 1062972116733624328) (lf 14430036103) (lf 14430036103)) (node (lf 8255283307) (lf 747672308961034248) (lf 8255283307) (lf 8255283307)) (node (lf 3293461) (lf 7453376416366379712562) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 9003074068540780544074) (lf 11208417415)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222141603906) (lf 936842187357421610) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 936825693676208140) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 9297996782744185028662) (lf 16308986035) (lf 16308986035)) (node (lf 121510733373595) (lf 105015708975160) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130805) (lf 8560280123490093989908) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642887) (lf 1134986279256588304) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 136353804124246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 1062958370959122502) (lf 16443613413) (lf 16443613413)) (node (lf 2105591) (lf 13288128572) (lf 2105591) (lf 2105591))) (node (node (lf 778255) (lf 16107044888) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 122604942295052) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 801715505026449416) (lf 8389501035) (lf 8389501035)) (node (lf 3162407) (lf 990893079265771576) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3178845) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 138549740404776) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 13289119814) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 8707800028486463782924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 878304193461829676) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 9298276005921082507318) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 1044940129259290680) (lf 8389369941) (lf 8389369941)) (node (lf 8255135803) (lf 91264028999718) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1116978477548142616) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696767516) (lf 122609505796159) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16577781959) (lf 1099000918584492112) (lf 16577781959) (lf 16577781959)) (node (lf 8658067577) (lf 114362497499206) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 7822203199355556839452) (lf 1318945) (lf 1318945)) (node (lf 7315529803) (lf 9932890132) (lf 7315529803) (lf 7315529803)) (node (lf 1135039063399415980) (lf 1098953083654275080) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3506479) (lf 8117504242315940200504) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c23c44ef8a4a13ba275c52509d513a629284e889db14942765081874a42028c1c3a32305458e2b09162a2a30e9c8a850c3871e430a8d7c61d0ca946b608d82d3222604fa8d5c11100b6090a3e2c8bf0f890b1611f82450afa0b128d4c2c101d2038404351a789b607f23eac7d503c1469601a83a8a34704fc8d0d1230751467e08e8a568fd322fc3f44871910621c2406c8bf1019467602d81fca3373d643908f5aa3331874327519784f20d7a8cac06d1b95464e34391918752463e42288b4a31b046c52b518b8f7e22d28c4c5810af21bd28c3c5eb0be215228c2c193215d0afe3bd82bf03f9460e0308583078d4606383870105cd45fe07480e5004d0ea61cd83a8a2fb006c29d8222a2f715040108242a2f33aac7b381a51c7945de382850d0e8511de1d38476a2eb0e4407090b2a2e700ec8a991718a6a088a8b7c579220a005412250438912410a822c491091241123e8c83b0fa145b63838360936b186430b8548917b22fc45e48f791ee26d44c5832d130d26d619c833314a123de19d8331066e26d2473d16d11ce0ce447b516d86760cdc475516b8af216e273dc405083e39ea832c8011079413e770904f090e419252bc39b006a04f489183a888ef19dc23b49bd94ae26f24fdd14d143a284c1b489faa2d3061c05d81c2a2cf1e342fa8740986730cc6c484871a9139867be8eb1090e3e9223bc13108ed23f647e8911066a23ba709ce611c26121c72e5165874a175c2a4514da29a2ab41b58aa0a2c700fc1558222a2c3278453e806d12d9457e2a0802104890d8e1c6836295cf00ec02b80868fe720b43f94a5795ce0cd41958a5695cf29a41978ae6937b26f44c98329139d45760938478a2b7006c0108086a2b3453c8a95157803e021a8aac5270995454e02b8244a2a314942938472a29f16042be877a85a70854169514d86de0dd4584514b874e049c23b51498e0e0d8a86bc78d21ad451e1d38476a28b158411185ef0a91450e2b5804b0b2a01cc8a0c8950f5722043d548538af209023fcc8530ff144fe06982b686cb0e341b2513d871a1c1c1b2513b8bae028c1485139841a030408742c787220b1a89bce251c620a6472051358aa21652899c2c3226318943108548a25f084c0458276a25b15441d4512b84ae0c841235037882e104c2009036a253372c07a8e2ea24f1e0439551258426024413b4845910221123dfc8810f7d448e42387c1905a1f02890c41b083a36b288fc53d0a7e1c4a88ec5370a721c4a843c583210d446e2ac857921e14466306838b01a60ad288bc8cb119a228a88ac78307291d2606080bb0e92016c013511390021ee2888d0f10f161dea377c3a30a52149c1e346e38dc61bbc3bd510f812209d2400c8c5100144362f281138bc22b02086c11303ce0432885c0e302154426098847a86070e2418151078f4e20fa882c55d0445440e1d1805d01da0f1a880c027211a0b8c19050ff8aba43f615290fb807e088a87cc09907e543de0c5818707e543d62938603004e06140fe50f391ae1fe23e5c8cd0f9543c638187010a91033e2e786288197032c00b80cea1d702641fa50599f3610147c44e7f9cfe410487590349cff416420384051cfd416682c841f1ce943be2e983f10e121522876c7050a1a1d12875c40d080a39a2874c60d044e0ada220c52901da1102873c09907ed4396384846b09d5438e2868746a1c3156486fc5cb0bf94376070810ca1b700f48548026a1b30e3438790d78c2e1dea86ac525071a1c443bd41cd8d361d0a0e5c1cb03c60732869c491023604fa868c57100a20ed23d3c8c70f4d433e30e8652a19b1c1c3bd50cb8f1a1cfa864c7951079431e420889b9172226a862c7210d111e763ce88b30d11430e36481610641430632386430ef542fe244811d027d1ef644f87bca17b055435990bb82ea1b6c85cc7c91106230285bc61b0ca542d60f381e5058e1dbc19150b38c3a0b1a858c38902a61ad418286db1016235c45d50af8e0a13aa062c09701891bb637086ed0ef542b61d290ac8caf0c3c02f82448ca319443b08656a15b175c05183f4a14f429c71950ab8e1e0d82851c5490c5219a43bd4007800e001485150a9824604840fe509b9002231445647dfa1361f7a853c2ab1ef511063138440a14b0e4416250718a52189c2224749836a06ec05d81fd024241c23a3c7470eba1d22838c0c7004e06d40dd9070a147198416947e78a5211023d1c7a30fcd213e440884ea14342647b8509f8eb618fc46a885391ae2282424c8c510a51e563ca8848a13b212484dc8c5111d1fb646287eca13310247bb48178f46205a84bc5c30b823ca2432c79d10c942562b583b2912316543ccc799112120163ce880490971e6442547e1918e1f82160c3910581424e46287dea123200c3f7c8b90fdd423e2b685948f67229c3d9460382b6057c01345ff8c0614dc2ff508d82ba0564013508b8e0a062c27550898ca6156432a508780c209121cbc385072d01e603c807f004d42160f281ed0391420e8418fed080e3fe2841c40b083a3f9a840c18703160fda83fd07f1ff6107c7f3507f881a101c7f8507d874a41f4810841f202141f62068407203141ee3b28763036e06f40fe507983ce07bc0e450778eca1d740c48362a0eb3dac3198f689fc33f843198fe2a0e7016c838c05f03f941be14e82991c49) (ReplayFast.packedGroup 6 0x204640888d4a52711ec2525291a2fe0b1a947c3a7074a13a2946c0ed058d4a2e0c481c6a4ff49fc0ba485f8fae217a944c18f03f94a1e3ae8761250b13b4941c1ef0fcd4a0640d87fa8fa305f437e87d1036549fe3e287d2a4fb09ec852527b83de13b293cc799110d49de11682c305821dbc0fa8322a36f03b48db52758b2a1e6441f5273839641e40e4810b007201ec927520fa41e0e62938d12b010d49be0f78110a4db04dc74f526b8bea194a934c7cb0365499e0ca8362a4cb17d48f65059a0b23dca931c3bb0885498609b81aea4bf01b407d525d872e06cc92dc7cf106d496604b9257807e0322919c5e12465433e3c685f5219d01e60c2818700f1495605e90f4a4a701940ba52518c1a43a43fc863ca49f06140c38026a49b089413347d98f661f6242dc87710b51ec60ba87b101f5492e0c4913ca4931d7c3b38744a43b1e0c1bb921ca48f38f471984031c6d49161358f0ea487101c7bd52418d821dea91fc3e1247b184c21646718ce21dea15ac613056948ee2e692398ac217f291bc3d704cd48d691a841d08163dc291acf77080e3e32919c0d30c1a4402918c17d06d606ca917c3790f060e5a916c76906c948ae0be86fd06ad48a62e6828ca4371874070865524360442913c0c123e148963c19223872e4886396921f916620c290ec20b016247ea90dc25f21654866116832303ea42ca8fac78923e9485e16082c70c420a423d8c7c50f6148560eb91faa4271bfc1f084d480ff01fc05f810ca4230e54907d1bb02e948368468322a4171c4427752098c3a481e2da8654a40b02148f552038be61522900c0bf0172009a8ffc0d323f547f601e80c6a3f70e5c8e780f885cb1c2c17251f981be0442172c18d05ca0d9a8fbc0e104f242928fad1d3237e18f23e8c72d0fa2234a8f9c5b5216147c6042810ca3df111c8f6c5b50ca147ae0718110a3d3060c37f835691c323840d951e7830613528f2c05704850f4e07184430caa0f4c08851e38af2090a8f0c15502e9477e0c584eca3bb07bc08551db82fe13f48ecc6fb09a9475e1e88110a3ab20b4468474d832a1c442764641876e10fa31dc6410e9a18ea8e9c20523a31e241cb51cf8f6a20da3fbc0e121490a8e1cb82a30fee20d28e6c0e12371472e452863ea3933ddc2098e3ca38f00dc8e2c0990199470e2088e32a3831c1427651bf907222aa8dec0b50bca0a8a8ddc7c9106d46e630e90a4a36f189c85251b58c260ada3dbc0fb0f6e18fa8d9c865108546c642287daa32f1fcc3ee513f9eb244ce7a5841f1c5d44b61e383dca257014c02a81fca22b15642dc510f83c22232880c0f90c7a1ede3db88aaa1df186c22150d7803a021a869c557232542d630d864ca163186c32a5095890a3a824dece3f1f5a0a6c78d48fd88ae1942473c61d05852386053810c8e9300f43a442bf87220afa46fd12b048523761c7910091b70e4489948d9866642c246bc38d232d2336017912c91971c0c86b48c791ce23f2462c38b227d22fe47b89bc91730e1488a48a78b8a443a441c1e9216922061ce909490f70e94877483b806a434a0e6c78b03990b3e10a82ce87330e141cc42b587160ad2139c21304e509de109827684eb084c13a43e7873e0f9a1d7c39d075d0ed61ce83b4860b0e24182422b842208aa114c21104510ade1c582b685670e2c159430787120c1a16ac21505a90b4610a82d0872b0e141ca4393870a0e4a231c3a108c50ec61ce83b087670e741d9445f8742117a233c3a108cd11861d0846089ab147c26a442d8a4610b23ebc83b0fad20e641d8838904320ec4104811907620423dbc83b0f6d078644181e08f9f220c3e748599106216242ec88310b920b6441887a8f6b220c3da47c991061f22009c82d002520ae416882a8f5b20b43d64809905a20223cfc8810f3d219e4408866914b229c45247f7914e1fda3f5c8a70fd521be45f886e916723344654877919a21da40dc8cd10351fd646687f49113235c44447a191ae1e8243ac8d710e921ae46b886a9033235c40c480b91ae202a44fc89f1165209e44f8826902b227c40a48259172209230ac8c70c29204e4638812910b23144424793918a1e4a430c8c510c11d6e46e875a91ab23843ad489d91b21d6a446c8df0eb5222e46d875a911323543ad4615913a1852299c8890a65221e4438532910b221429947dd911a14ca3edc88b0a6507863ed81e08fb31f640f047d78fba07823e9c7d703c11e863e981e080271e84009479f8f3e004a3cdc79b00251e5e3cb80128f271e4c0094359870e0d621aac38706a90d5e1c3835689a7147c26944ab8a4212aa256c521095911961d08464a30b14948c2517384b245ca8b7c25b22dd45b61c6916ca15f14948574ae784b22b9a8a4c38d229145761d3915ca24b171489250f7874a43da87cc3a521f1442633b9108a1cf0e9487350eb874a43aa868c39d21a1439629290e4a1670e4485950ab871a42aa845c50d21150b0e1c882c285930e4416444458a521112273c52509cd0fe61d283f887e70e941f943f1874a0fc221fc529087d10f6294843c888714a4221431f871e0c7a191c38f06450c961c7832488e70e9c2394367871a0d9a1b0c38d06c10d7e1c6835e88f70e9c23d4475874e11d2260c52709810c761c7831c86430e3c19043c787460f1a1fac3a507e90fde1d283f688f3)) (q (ReplayFast.packedGroup 6 0x4c6c60d83a9107a1e544008885184e0bdc6188c691a42046c9764c27871a0e441498ce918a20ecc2e2842507ea33b260dc21507360e341c8838f048214f411f801d0526159429f801f00864c6c23e8c1b19d23144603848d090e33e467a914708f2135c2538ced076a1714611c84f0fb5306e23e821507360e341c8838f048214f411f801d0526159429f801f05ee30c46348d21091a121c1a68d8f1b0e23dc23c84d71ae5303614a8c4f042a0e6c1c6839105260e3c3308cb306921b348c9847d0922122c2428c0d184e308c23c84d718362fe41a688f6996719ec17d4c4f842a0e6c1c6839105260bd417c8ce918a2340c66f8661069a23dc67683f507ee109444088510f2a202441e82d50752047c2458cf51807135c67c4be18f3a213247bc5c5232e449222ec02f26360e6c1c68391071e090429e823f003a0a4c2b2853f003e010c99b827118561db40f88cc11966313c17a82f70426300c66e8491075220f43ca83b3076a109425383f5198a171404888850f26117466782cda28e11ec24984ec84e33284615934d26361d941c7877307220c9c63c8d0d047e090499b8043003a14f42b2827119822e5c0178251059a450c0b588bf17c2300a166c38f11ed09c61c6839105260e3c5c8802f04a235646a98251005e08541cd8327071a1d941c78773072205ac199832b117e44d45248a5b0dea223c16682f90f2609c45fc4d59864e0e343b2838f0ee6293c52888bf130e1bd434e816b05f229641b68c0c9aa701cc3d6889711ee44d2686c21704dd2f8617c86f484df32846158c791a1a095c636931b17c2343412b8d53049234f41374acb86660ce4547426f805e0e6c1c687650ee60e4463f8c4d0ad64cec109816b17fa0be437a8cad0daa0bbc89a92f918d631cc3cc8661069a221c1378aca9a1b0e3c1c8823f002a34326a9d34d172134361c7839122e209025f0d34d17c200bc5c84be1a636365c6ac824904ae2f846368d5904921eb444b87a5100234f49a6932f25ca0be41788c4d17222ff46398c6b02d60d3408d89ad065a0b3a5f0c7ad108e0ea41c687650ee61bd45f08c6d1aba358c36a848b0922354c60a81c113f634326aec7ad18da225c97286d519592f8644b8c6d17c2107c2038d5d18fe15ac97285930daa18ac86f8d729b2f0e3c1c88535043609026aecd991b2e35725f0cbe117e6365e36a92e49b2714f43004d59871e0e4411f8015044534f61c6838f0722346e1469317051530ae9a78d3d0aae15546cb8d9305ee30ac6318cff854e4bda615d34f1a7a155c6cb931b1ab24d345dc802f0a5a33fc5dc838d071e0bc417c8cd71a3630ac1a6816b023627044d982d50652201c3d5933aa69f154463c534d84b24b729a5c80d0fa54d2629e85f8a68f157c35685430bf14d162078c9a918b42e40b847f9a5b21fe4462534386522bba9a0c5cb21d54cfe2af873d0d594cf626b8472a31b12448c6533b809601ca99cc47d09954cc6427933107e94cde1c6838f07224c8e11f8241003e4c8a99ac04b02d601ca999c09705254cc621283b2a65f4c6c63f532d8a22135c260532b8d9a132a994c38d07224c9e2eb80a305254c962e18884a64714fc173532190ca213298fc52301b6078298ec84b0f2d4c6e1c783912633160c0308246a62f14f498ac01d048d4c4e2e590e6a6230074063525ba4b606c2987c42f21594c362b583aea617135c87353098cd61ab2983c38d071e4c16098867705cd4c0e2e585f88007000c002827721220b52980cb3b06662b9297fc455022126b61c68391138226b4135899ca5fb0e341c892eaa5f705ac8a152f9871e2a56556832b15294bde1c6839124514bd6196832b25e704f48c58686a5e30d3456f8a6106522c2a977c34d0b8644ba976c34d05a94bae04b828aa5d315ac973c04b07694b962b59134a5c7199408f8462a5c3198434352df8cd6457296ec38f07224b6e02b823ea5b3183431e50ef88aa43ba8fdc789041647ea238c47109814b5e3c785b30c9d19c633a86708e5b1bf4396527d804e45fc93e52d5815e080c0d9523d81b648f2969c75f0ede193a968c6b302aa12b2967c1950e2213aa966c0dd01be009a8e7d1cf07314b2e37e8354a5931b1c19252c78d6e055c18252c582aa1acc25552c3901a2072960c5050fa30dcc3e852bf8256009a95ed08d004e0b6419052bb85ba0d8a86dc09721b54ade04b80cca21b4adc8868abca5730ccc0a986b506094ade88685e716d54ad689d84ef013e063c1488545004d1cbe2f1872ea567058426052b1830a070a095c12f025607f2957c5e50bc22b1a4d2c9a90bc226924f3c5e70bca279a956c45321594aae00a801d019925b64b6844b16954aa61c6818903f9498e075861b24c548160c48364a1131d74385870f211215228f7d20523de4a9e2248b4aa3df47bc5b452a58c4e03b422152a3a31e1a028f4c36904d647a2913c357103620c290dc09723e548168f78447253e083490251f38b9a0a3a8f7d1f3041a1e34223921b244e47bc2f592a324962c7c59b8abf15aa0da492252a3851e026c04b810ea4cb1bfc8f351f38f1a111c4b6844b23e62d2a913c44724ca111c913929fa53e25b2950c18922914a7e2278b68a53b03a411c82c68fb31f6407c529b809208aa946c62725194a660fa8324a52f0f24222529583aa0d5a46ac6fb0e59) (q (ReplayFast.packedGroup 6 0x458c15582f905de0bd412487431b22335467e85ff0c02153c33086d50c5616ec93c859098af0be43b587630e8633c42018bdf0ac20aac30085cd18ad33c697b8ca50ed61d8c3b88d6d1a260be417a87431aea1bd467887230daa2db29acc495263532fe08f86650fb92c4e2678b1298af07cc3b58365194a1d8c3b88c571a76342c17c82ef05ea352437a8743197e339c391834d0daa2c92617d36f25ee30ba6cdc499263530be9b98c2e9ac3429446f4c2f994a30bc2a88d44985f32949b78c2f26ba36149ac8c671ac2149429483f10b7635140199375107a0ea424282f91b354dd610993749ac3149c294856d0ad635829bac3a1110a199432f8cdb05e6366a9b9c41f18f94dbe9b78c7ca6e3047c16a4427884e48aa9b7c40719154db62508c008b17162c442536b8ada012412782289ac335848c18c48a65f17341484c1989364cba5fbc5270a5215b42b58bf72306306242fc85f085934a629385290ada15ac61e91831a51359629385291896460c6b25369842a0bbc66a4d578a4e14a42b6856b188a460c6ab53678b9a17ea9b2c5250a5243e2915c0510ae20eca410c65f231642fa331c8650f35036629290bf0d12066406c404d8cc21f042ab839b1076046c3448687040205fc33182d505a613f4269837302a621e443e880d10421f5c95c804d24554d8e293851d0a4a14a45ad8b4702ae4b1406b936190de1f4a9afc4a122a942f619d90bc8f3b1e744214d938a6a364a998c52526614c5e0f581f30a4a4c5a9aec5270a4a14a41f983f10046150c23d535b8a4a14429acc5250a52028c2eb83f881b31c5428b40d781ae03643c9521f917a1b6a394d21f0e514d5e293852525f14d5609e918ba3161a229a9c32106460b6c9a8c2350a914d3e4be89dd09fa278a9a6c69d09950ad606d82b4a66f115c32a51cb8732472c41a5333a43e1caa5f3c5270a4a045408e811b17ce2f5433b847aa6631cf4288532f8a4e1494989531b8cd6454298bc1c30a254c4e093847499db198408d83a9107a211c42188010f8233b297cc3a722114bde292852924bb172c1f852158a0a113c05782030f020de490a925ca5eb1c440ca8364a48f0de41b989c0800f155c45688b51002211400383a8a4471e0c37d9222a46b48d492352ed9c1e3a942038ea08cc7198c37e82d4a5cb114422150cd8f1a4332889d11305a947760f191dc90cf219c40352b38e0a139a8b8c5cd0bf945363628548a25f172c1fa50c5851e366629e82429b2f175c1fb4d8f8e0a1dea6c3c5110316146a6b9c5110a36358e0c584ee9abb20441824d598ad6012c1d94d53981e069445a87bf217d351e38387409a5b15b494d4d258ad61652690c7e10f2d34363b3875f1a0f1a9c3a04d038d924aca67fc27f03220d7a67cc023019933d626b915c99db227c16a883b06e61a22674c7170e36338e44488bb0db5337e01180c899bb081492e4ccf823e19942324cc5a63e2232660c00d05a932ee41c88c29967199497647dd85aa20243ee4c699002208a631c209073131863c38c5d8dae230c41c839898b31e1c1cc4aa386f22a8a026c211011e01340094c538a6e31462a186ac989f046c01a813d22260b4a3d1c7a3108d261e0b58986986b14bc1694c078f261ee2136c26d05de313c98382e9186a31446718c0719ea337c01a84912322303a628cc3504da0bbc627930718f22ff464a8c73023a124401a8c0f116a1efc09e816b08222e441eb8c8e84db0bc46568c7904da329a4d6c2a525f909b6627826d179d26ae36a89fa84db33fc33d9307071a1d943b9916305560bbc174826d17f231846288c53006a124408e89ab217e04f40b58b8f04ca1bd463186d5229926ae08e865f09221ee43df8861116a11943438689099a1b5438a931318c617fc62c864907f63172136cc6d18e60aac8b1839b0cf60e343b2877317fa325401a84910cbe047413682650dea328436a914d0d0e462c09f426d97fa09bc108838f07222e44024816b027a26b43dc92f50f26266413689aa98ab05ac52b4c4f986a155c63c4c3585e232b2618c01d019130ae00c8023018d309e2438c9498371bcc1a44c0f8912197c8624c0d8942053a601c6d50d0d2fce1c683910b9a4cca5ebc56b0c66164a5d0c0712282164a001c34d00052e662b58592876b19ac8a3426f986a0e3c1c883b504dd2e1e32490e088bb0e3c1c883b584b6214a166d107075109c601783a9220e01c2137cc3504e209bc12b8c6c84df09c41378ca118564d3498d838f072208fc12093370086007400f853d0a7e15941668ba117322e5c17a82f7170e2f0c01a8c0c859b0e341c8838f048214f411f801d05261594021933704e209bc14a8c2b26360b346928ce3197631541ce82f505ee08546078d471a0e046c330834d11ee0b546969331100d0b361c68391071e090429e823f003a0a4c2b2853f003e010c99b827104de0a546508c2b263600bc22e8c4f181a306c2988665076a33a46288c0719ea337c1a682cd10a21e543f9883d225e44941d48bd719da123460190e6876b0e341c8838f048214f411f801d0526159429f801f00864c6c17b8c311ac631a46908d87069a0b3442887950fe620f4897912507522fcc6b9848d21ce135c6c742cd8eda07c41d983b5084a129c1fa82cc983708541cd838d07220e3c120853d047e007414985650086) (ReplayFast.packedGroup 6 0x15cc62551938aa24692866c38d219944261c5931ea1df0a6497750e981b648fa0c1c1832425422e1c590e898930574624501f86ea474a696c24f1a59405630d92e488e31b042384edf840a48ba466c39b1199229e10988a6990700ec6414d918552486a24ec49d25bd359607190ee9aa311449314c478a4a422a026c04d188d34ee0f181ef021d34a600d89b484eb170c13a4d1f89ae0fda687d217051533f6106927299d715cc2ba877a9967142c65943038d6a0c0a670c55d04cd330e13c92f49973025c04990a4996711a46374c938046006408381bf018d320e132910498df062c2754c678ede1da433c89b49897171c2ac8548989308cc1914c45841a037c0fe4c438916124476f4c4186860d1c1204c3d8ada08a261cc52901c607f261bc20902e130ce1d1858321e130be617841b080a407a617d015081240425ecc52116bd2f5e2eb80a30a1a0fda5eac61f0a912f3633686ac976f028426f83f6973f025c1484b858a4a4a225b8c2052461203e196832b13c11de633082d28d0f0aa4064419d893e144a06ccc7d01b21a1c4078b850aa2161c678819d006a04741d4883d108e20043e08b7105e232e43bc8bd4970b203c193868701b215449ac804d0eea07dc0f987710b0e33c42b18135033a00d408e8bb70752211c3e08c83173e1de45c24bb7805e2df42a8819d059a4cd25b8c11d0cca295c19782d2901f036440782f717b1203e34385510b0e30bc018819d023a0ea442387c105ee33843bcc1a5027d036606c8687a6b2326206cc0d90aa2161c6788563033a00d408e83a9107a211c40087c105e204fc343916321fa336c68f8cb318cd1a1e5be804d0b0e33c401a8551033a0ea442387ad05ee20fc3cc84ad0a4e092412c82170b2a164c366862b0996127c3548bb70bfe06a468f40d985ee013406c824918de09443bc81fb03ee1dc45ca856300ae0bc487e880e81b32df42a8858719e2067401a83a9108e20fc3d6879917ae324c637933507ae2e52026c58719e2013462180d90cca30e434382f1189503663438c4b01b2067461e8587186615441d488470f8220f4430804d1886330c2928465027e066427d9155188a1a7428a468781b2067461e8587186615441d48843113e0134621865f186e1a1a06cc19d187a161c61985510752210c44f88470f8201346218b71188a127c625865f01b12dc661e85250a52100c62092f721f231242108bcc809b30f4293819d16fa0e742c385511866013498d9151189619649959192809b0ea4421889f108e1f0441e88010a4e14941d391091872085422d8cc316e214742498495188a312c330804c9987149c292811d0236310c97c8c38986700d46784591889229b20cec587198633ac23e81350a4e14940ce8cfd092230cc2c88c4a99fb11f42938525187a34dc2c8c25708ea454400f853f0b21067623e819c99d7330c23e813516fa1dd40fb81f30ee24c6c69b8c430aa200d42b182f719d6320e01d805704b2320a675ccf719d62eca661c47d026a2df42438483091230f46a48d3b19860bdc67e854d2662351267ecba5005a339c675d15504a205ac36691429987158c22d877503ee07cc3b8803b00ae096417b8c8385e2088c190813322be49f411f4bb799fa2edc61fc02d2669068e0e187410a2906763b185270ee21bd4265404d9076464c52b82d3033a068c0269362986f1b348aa4b7d8a4e14a46419183186d203e19082c48e33197c2a88035090e464a377c6eb22a912b62568d288b2309141a184ca895b15ac2b68591095a11f424884871aca4c6c6a844ad8b2215ac2b686ef064e15a4295852f0a4e14a438c8d650dd6203c8c183d119d612b41768c38901f164401a852b0dde15ac2b687191aca1bac1d4883d10020c9c2b4852f0aca30fc5be8d9119d612b41768cc2895b00d41d4883d10c22004293811b14ae0b4c0b283050996203c24a88711aa212b42314b7d85fa0c24661811b05a51c662c880350ad615b437785690ace14ac29791930da230dc01a83a91086227c344919316fa149c28e852923061c64445880d18760ba46614c3b806a0ea441e880102360b4c95c8a568e3314a429391830e32343a5bec5270a522df48c18b7097ef1e9c3dd46ef8ada15ac61d852b0dde4d5c5fb8ceb0b223544694811d090e31526a8c5270a52310c8c18d508b2316446004bf78dde4d5c2b6856b187614ac29783d11aa216445fb932524f24d746b286d5232634a29aec2f10ddd4c9601a8d288ddf15b42b58c3b0b222fdc3778c3f03ee1dc41908565264a09648a953258b222fdc2b5856d18761bbc661811b19d64c94295847d18aa34a2992c56d0ad630ec2c88bf719d605ac12886ef0ed61d8c0f987710b0e455437a9325131a1a7410b83631a1e27644d0837113854c962b5931b1aa249e62438d288ddf15b429585650a4e149429491830dde0f4461c8b8d003e046c0b58d2914ae121c23e8475188533ae29385291752460c5c645918b0e04d42c84c3b8a4e14a467591831875364612e91529aeb150c29c86009adb025c1474d578f5a2142678c59118013356250851298af460c13345918b22315c0e085250a2612842c84cab8e82145a62bcc2f17a52fae109854d264916462c88c2f0a4a14a45e98cab193e102487c8c8a8b2330bc6008561194a1dac3b18cf1073e315c5f58d5726d2)))) (q (q (ReplayFast.packedGroup 6 0x24d41b98952a957178439654a9876e1302a53cfd71fc610147ec49118f0e2442a52c0d501a62b3aa51c4f327c952861b683791265527e23683c6a93b112c5a4549b8b8e17e2a4cc7690ec20aac3a054658bee15228cec7770eea51948ce8246a92f1da4a2a85f502ee26d2a4ac13108f150de16b943706c5524e1dd8062a9230b6c33c5311802a4c429b8c66126e1523e0e484a1038552360a181c2a34f12cc8d353c18ed21dbc9e0497592f20cb44ba48e991d60cb447449118efe2ce2485c9110656242aa45c2d719fd52262af85f8a90f00d44104fefa01a395c20f8feea90b1e1c1ca546f874651baa41ca19160a0dcc59c5481892a13aaa3fc127029d50c63b487610a1250c2a3ed05f014951ee25783dca8f30f74a3bc57b078d51d621f84ef09da0edc24984caa8e7101c76954718ed21d8417b8740a8df0e949fa946d81c610faa35c787166951a62248a20a6fb1e1c9be546781be018a980c9bb065a273257ecafd26014e2e3c3938aa8cb017ca1e546398924af2a30c5e116710a4e2e88292a8bf08340608108a6ef07949bb545d81be0574031544b8a6a512aa2dc01d002a08cc8468062967b2cf450d8373160d516646f8266a8af1da43b086930e81515634a9166a8a71acc9f253fb83ca4feaa28c9cb04022862a27c2ab0219513659a8449164d512e29b8628a8931e0c5b652bf8eee1dd43b7806309820e9c95f53f58a824fd2a1ec7770ed21dd43b0943ca88f173c1fa54458eee1dd4a21c095012607f29e4c095279151062e8828ea87f027c0fe537ba6f621caa1ed14f048d5076a0e91308ae715cc2be8266a83f06d406642e1874616d430c87770ede12bc1df84b7136a009c17088df283e319aa1dc45723d949be0f1926ea8730b5c8a4943783da0c82a1ac5cf21d550ce22d92cea8631aa43a1542f8c32186c261912ca85b00f4066942b8046053aa14c49f0926319aa13c78703630ce40d853f983ca4fe29b4c0e3010a4da2a12c0dd0199508e2e8828c83630dd409b85010361485e00e80e9242d508630e93dc918b231436d541f85ee099a062c03f0189507634a8740920f0b7c9b1446b8a1611aa475c8eb0666241aa0dc6a90e8150662659417a82e340c1d19130a82f0e9c89854158e7a1802a09c46d0cf1504697a8512a81f0f6c08653e58a46060c37f93e4836308040d88394a81b04dc10483790a0622e40d8c833106e1f143e781b0a8170d3454e53a38d524e8a634cc69070150263b487610e85501e2368c46a4cf0b7c9335405a1f6088c01d810ca80706249f9540186420c7c0ae8242a4370d8490d8362a7ff430c26553fd83220a3a9cbd3970fa54fee0fa8110a7f307d408753f7879213029fac5450c5132fe10a8cbea7e71da490293e703854fc62e385faa7df06249f6c2d706c54fae35493dea7d3021413353e78ba235b29efc7690ec24f7a0d8c1b102e14f9643b889ca7c715cc2dc53e18eee1dd40db8149259a07f29efc74127bb171c2fe4bd58c462f529edc2df06c54f663bf867f0dad4f5e00d802501992a5e1958a9688d711ac63753cf868208b49e753d5807a053a9e9c02f27494f463b487610e814f3e16d831e95971d843b783470d221bd254acacb15294f361d386770a914f2e1168882920324042a453c9837203328ebc2db06411d2e1e491d68dbb11b428946d98dba1d2c36c53c786da1bf433f872aa78b03bc0fe53c381360a3a874cab1153a2aec42dc18310b643a29e0c4ef03da13029dfc015003a083406653bd8986460a9ddc06507560f729dcc49309dd4ede1bc89f6a76b115c2d38650a35747948d5537f868e4dfa9d9c50d23bd4ec646286d6a75f0b5c86153ad82c20c929d5c4ef2753124c28d53a782ae12aa9b5d36b242d4e9602592e91aae01c2408c3890d6e20449634afd86720cac57e4c39841a30e29d1c50f0e8521c643887c9095605cc22d813509494e8616b91488607054c181537580964dd45cc539fa152058a9cec6b506661b6a83fc12d03f92a1e83f8e591c9a10147274997950e0ce44cb539b832a063423c50b982ea42e436b539982c20c8a82ec7690ec21d12683d05d1d0e101c82841d5840a0de445c41cf90ee20c20bbc7690ec2341a0b9c177039e05ca0d8c1d503614e5e4068302a72b460c88182c0a7270f5c08753918f0e48429c7c33b139948461049210a71b0264064537980c2090a9b5c0e526f11f7e2b6936b0fbe164a9c5c20926f94e267688c431dc54e1e066810ca70b1ad40a9910ea707015c02a83248f471e8c8c95381865a26629bfc7610ede1a842d686f4a6fb0e5490fd21f10654dee41c8394a6f3025c160537783ea04229bad14100e14dce3138458a6df038c9b4c45302214d8e0c48362a6bb178452353598d6a338a99ac0e105814cc615d8628947b28fc523836d14794c96070820d02214c7e04b80c8980f301c09f505f83c607bc0844e89a0aa417c2038e88a6370d94902819101994bbe01b80c8a5cb08340e14a839486179c54152df886243aa944ca6b06e2296a93cc035092249ce33090d2a4c7198408d82d4a47f0ba41b15231841a0422917c11b0ef1486e04f828e997f0e8465f482189122082909c55118a923de1cf88f6a1131da484448dd8a8e2372601c54f1805354e2a98d528ff318343fc472f8f021cba8ffc20b23fd456696e91589897) (ReplayFast.packedGroup 6 0x10147a74ebd9d723b0c2428ebca3df3aec8d380cf276a43ea75dc0cf0ede47bc9f580bf0172508c354869d27c6469ca2890fd05ee0bc499a940327e60404083876f27c23aec2655479823a121c52b54518ec24fac3b491a70e8a033c8f794230d3a1aa434a80c10ede0bdc17893e128360e9c1d2949ea84752649f5541d8ed21dbc2be824527ce5244898541b8ede15f4898940104814fce9f083dca7d747bc06790faa7cf15f412150059f6212447574feb805e434a6fcc49728fd36ee6dd8491090e40126ddcff309123faa6dbc65f0cc2378a6dacdf91b6a36dc2428dba9bf337e424884871c1137e66ff84891bf14f861e493fb064222fc9d1cf5127033d642088f4aa57f130426551efa34e05da8f4c03d093651fa8d3c0cf22c54676730848909223dd267cc01919f141be32f8688a0031a9c800505d8ed21d843a0817720031a544da4f0b86d64e0277eca6513e20dac52f4deda0023bf41278dec9ddf187c873946c9d77180c95f4e2b85765102713c0350922434a561c04b00923bba485c677292923a69f08a1885c3012c0248f0a819f033c170943a819f085c04294c9019e0384170824901e2242c10693a327a204443a5817709961a541ea84a72262505c47482f71eae372c7a593d31e99242e06782e112160f2482e821b27d628d607086270c421dbc2658513146a4ddc26083a708da44c251ac51309961ddc3ba810721d6469ca4f490b8ec2033c313862105c21da4086926f27ae4aac875890b0b5e5072485c62720ba242c261947892171da4265851309de11b40bb9130819f021406748ef87fe10447b840cfa992033a455cf0f05363daa39fc29720de3c722b9d4c328a106c6955905e819f1d8417080cf041a43b49b481b1088e52e410b87610ed21d1427890ed27a2181471388ab284623ba0d8c0cf041a0b849b493f50ec21da43a284f127a219ec87687770eea18143b7810d24de4fec05e80b70382030487c8c4528824fcc47788ab23de51c4a31943d04ce161c0d88e2b065a506a0d8c8ab23de52c436c820911762064a6340cf85c251ec2b981b1088e114c1ea83c904ce417410b86290ba247a406787690ec21d0433d86a905e2132c289949f2186136ca1e919d255607fc51a890b14310a7e54a899c8363085c937810d28de51ec3b082e10ed21cfc3a2944b27d615cc06793e723d21da43b084cb0a2650b427784af07ba161c3a0867b0362513450c93e11ec506c626594c3053e53840d88ebb06722b0ca3acf631ec20fec7ae541b88922baa39fd3fb24de043417087690ec2038ca0d94cb0e7d506e3b487612836187c3b4876f0996144c1db94d328e928d63028a35053d51ee17b947aa9c3530ca58829ea9971a9c34a8bd4a8f70b849e85403a7ea114ca37490b960a2b345548b3504d6242a9f0cb0506de2aa29c0c17d19b94a0610c8026a3d31da43b092f50e821d143548512a1d3070c799c14327c1282654a9381134d25d64ba8a0891df2cd45998b05164e2b3455483e10bca09ac79948ab91562da45b28b4b157e2c7c1f083690bca4082455c8ef115650bc2f290e9151122ae45088ab103220e4a638ffd84120ce4a6e48ef96c62c7455e8ad311de4a048f44e27a8060bcc9504a3583623ff4a718e270bca27da14fc76f146a27ec41887f5157e2da42f2829e9ffb317457689b9284e2a4a75dd4e10b0e51eca3494e329963ff475d8fe9090e288aa71c34118ba281aa70d4b129970ce44be54b18f0e52c41cc41b18f0e2d4c4ef8abd036228ba4fcd4cb13f20da45084975867225d2715c32d067226ea485c0b50bca38aa477cad3163a2d2455e826b0569203e407890b067226e2474c8e911dd3b6676c84851d9d537e3b4876105ee1d0a170c5c705c21874a6b54dd8f120e62a6cca2f06d62c72475ce3f0daa390a474c8e9067223aaa4fd4d9099551167c48f7308063e5aa17c7890c790b86a6885f10c8a190c30d86190eee1dd4a17820d010a49bc9fd810d188a511405e83dd05c20f1a9d1c7690ec24e8aa17d4d10be217d432286430c3618642e387690ec21dbc04293fb021a08649eb80cd136a4d4c00e8695287a099c174874318ce50bc289949f07b9536e7b18f9d1f3226ac7a85095a12a3aa2a64c5b7299153669e08512a9af086c10b85fca9ab04940a754d3a6161302a68c2170b8e086c2fe54c98ec21dbc1a394cc9c4f1e1c713863d115620e41cc839706722b0c4be4e27945e2af44ef8ad3163a02d419c826b1c4d283ea648a0f06d227da31cc7890c71533e3b0876f299b1a7437a429f95aa2afc58f826b053d532e1ba836b153d53261ba836b153931763c386cd0d6a203c62e54c7935e268c4ee91e913894d4e1a09352a6a30d040b0939923ae4d429fed16d27fa4522a62c1e503ea042a51ad4c3146a0c9c485943913f647445b44a3587260e643c48a3495870dd41b5899a946b28d41ba8ac2a9870824102897ca98353041b68379141d5306590836b1465475627c91d489a71bec0bf84fd09a52826504832b12fd28e609386789217203c57c48ef921623ba509ca3906da0de45094a3994720dac59254bf880e3fdaa5ecd630a2152ee49a895ea973173c21883f0a96f142439f51d58f060db40c191d50e5952d62778510a96712cc0b154b199761b62a57c0af0fa152b6028822aa94305340e54935a942)) (q (ReplayFast.packedGroup 6 0x56c238485f8a46217a3eec2150fb948ce1c592509cff113c9194b0f866a0cdc4eb457d9cfe05de587841108320ffc73340cf819e05dc20884191c9905de728841f1fd1033e8018ff108263962003c177282e001c93680cf0ede15f4a0d88bf29320c7aa0dc17707ae505c00393a28afb05dc1eb9417000e49b403d80cf0afa4f9c310941b0d4e1a542a483a5118e5062a0dc7690ec2505c3a051979f3a3e6436a9196a8333d647a883ff1e9d505e067916302ee001c936808107ae4fe4a7293f59ea249ce7a584131c5d49b61ed94cea3eb10742078e50a3df041432851a9807644ca003c007235217d4a3851a9a352001c22b817723770f6c32851a7881e0ff47b8519d8b9e0fc2587cb0f0802104c81d4b0f9ce20fec73c4007800e1da43b08b0f0d3a1d02587cb0f019e05dc84a80070ed21d843b791f50e812c3e3b48761000e033c1a48b0f0e81465e7ce8f7323223a9a874c5590bf90e4e0ba91bb0725425602b93e69ceb100c73a506789f62d42771c0a109c6065a51ac4891cd51c6683384871dc5001e067876f000e1c6434e91f48e330ba48d391a902ee0f5c69d93f9232e51bc8748a3509921b341ed87690ec21d0c28985db0e2a0bd48f7871909ae42548ce92ed2323155c01a849123221a2a8cece4308263e7284ad0a71ee610047b847199cc2288c38c8e0f1d623a8474d803324e51c660d28e431c6638fc38c8e3a9cc3467484a8e60a3df3cdc7188f6d1d3e3d7433084910062434a8d4c1770102033c8995197800e05dc04080cf23520a9c8994a35800e05dc1eb91a727f2033c3b78349057f0ba4192400782ee0f5c8d393f91a760f44040807b07b6176c19380cf0e2a1da43ba87610c0a1dbc8ac93e706120bf41a193a10c4e0aec15f8b0f03fe083489985f70e860bd48cb8493283a001c51a8413298d465e26594cb0a2611b4a0b4a359ee63c447ae8f390b2251341a68a351639001e7198e3f1c5a390c70785510922001a899c5610445422e20b841d1ee5001e33080070d113fbe7f78eb109163a827f7c48f091a3df2587c6a70d2a1aa4a0c417782ee3aec57cc4570219278619b89e0946b18e42c78449161d283e2c78fee914f03840844177819e229c0bb87690ec21d0434e93e30d5247bc75d84cb141e51c451a88bf1fde2cdc2c78b34941f1da43b09133114e1d0434e86a90996033c0bb93e30e8a19ec8f78ebb0c0a283c223845307925254a388a35117e526457c81ff27e92be6a0d94dd0f1220bc41a90f3114a18fc2c78ad515f22d2c6f6c0db211528d60b09196941f033c0bb87690ec21d0434e93e30d5219ec8f78ebb298a477486e8a0f0ae651c48cb941b1fc252648a488bf146a37b27f0c57d048128d67f0926d146a31744f0541b96d2317457b526da9ba3f844198a350f8a31740a98c3716aa04dc51851978ede0bc419046398c7253728afcae3065e272a572cae5065e273251aca0706d62b6a453c8a71d760434a3d8327088e417c3b491330bb6181426482a705d20bd41b292e50ae628d459589cb160a286409b8e9f1d1e0d3474d4a35a7e6506c5a989df24da28ba453cebb226647bc10e905f26ee04342238453054e28d4a2980cf29ca17dc9f182950792229a874c20d21d20722453c5c71e1a372c7a68f571e96084c127839d0ad61544774857d048a457c314801d22620abc89786591e9e17148cb88a6a8a7033ca7285db0c0a1dbc190945305de4b942b994c6946b44cc75d905f021a114c22393770bee171c2ed80cf0c0a1dbc19382f705d20bd4a6f8349064a4b942be85730c520f2411c8a3509265074a63c90f27e62482a0dd3f329b1500e1b58b0ca3eb1aa417694c6a3df1d84899876923ea1d143a0869d0d521a54a4c94e3043e3aec067876f23de0f24a4a94032836114c15690ad29c15256070945f1469514e3b79494a3eb033c8998ebb021a1da4153905f06ca111c2ed860528a61cf417c81cb23e953963b788bf118e52568eb83230afa4512a29c7690ec244cc3a182a71d76417c1b2810d088e4ddc2ed80cf0c0a514ca01949523e9514e3b4876122661d0c2788ebb021a0f24153905f06ca538ca3d8453043e033c30280e128be28d4a1884c328a5538e8998ebb019e51c417482f50bb60a9c8b6810d20be4b94223860523e927ae527836b13d553862659399117e2a1a9f9d3f329b9534e16b916ca8a7299453d8a7d14da297c53b8a79070a1e14a2954cb8692532668184caa98f0d249d684caa3eb3bf48fa45918b2229eaa4ac20d21d14cc62be9330a7eb1dbc9bb81090642037c07088bf27ce36ae6e58f57049e3ba26cecdab049a3672899d3eb2932033ca4a93f51d761dbc086937728f60c8445f9132a987107c7a554b1947e260c19c8a44a92b4fd49f594992929527e2ae93e2a92b3aec067876f021a4ddca3d8321292952663b4876105e21d02a4ac8bf1eb151ee1ea94cea7eb4faca3851bf9ef210147c74f33895e04ca507c20d298a4774085910b25ca072407093f51e6523a650788e88c7346fc31c545194ca27c41ba8a40a8974fcc8e85423a8964f728fad1f514f54fce8df942e955727e45554a9b954e27d41b58a9aa7d715849ee5185a30a44ba8fac9f123ea29928f7cebb0219467e2ab919e9d77033c3b48ebb0c2e186c8f785f522ce43ac34e82f7292e231c9f0cf4b1eb2) (q (ReplayFast.packedGroup 6 0x42ea5bcc76f086a13025bbc32716df0ccc8618af491b3130ca1583eb195e236426b8b6f092212146128b7708262f925bbc447038200f428d80c701c60edc003844296df50aca918bc90f9a23641d2851d0822104c5b790c117da54446ca4b6f871a2dbc5c08bf304da2dce5b98b77162a0d345bc50c1aa460e943e688d908261044a1584d70a3a43046c18be52a230aaca9b50c1874a1f3446c8caf0826104426e952710d21f048608bef2a22146c0cc81c1185a00d485f5511aa4e218445685570e2a41ba860ccaf2a4e2184456865f2a4654c42ab851d218217e45a987150e76113c3408ceb12c646cc3669115010a00bc5c9542b995e548c5e487cd11b2137426b83a50a461474875841108262fbc5f68b6f17ca54c424290c10bf214245a0514d802e50aa46cc4d7229a54f48a684d711b21f341d283eb076e131c5e49523195e148c29084471a7e34d469383db09122e8c608804b076221443d69531098207d43018443007a4f8c5ee82492a2154f63e683a51792548c291844721d62d2422789611a7e0f6c1e79531298a13028a6c4dd0f9a548ca9e84d7074a0edc80a81f5229a1302a9ecbc92a4634fc5bd83a50a3a43ac5ee95312a79236626b84c311b154f620c90c11a8554c62ba86c10a912366263852316822f24657874f16aa0edc4ea8d0315da23642908d351a4e549c99090d08f9b172ca9884d707d21f34930c52309862d023e6d53d083213c42638caf0a4607640e981dd169619fc5a68c471442274c09b92610f9a1f140b8953f86722c9aa9ecbc9195e36546c18d430aae46cc01783db177954c62e595310986350c657851f16a2144c209849117de07046165531aa62130c28f8513082210642f2844f12d22f740608abaaa63172c2e9851f16c6130c288878d0e8154be257849309ae347c2a1847297932f242088c7aaa53147c2908b5aaa3f17242e584e697c7172c2a44bc998f6104c63d8bc9195e153c5f184852366549c0178863177a212c98683d11abd2f8e5f183fb1ae12f8e20783df1b063634a9484d70a8654b4a988c2c979332bca9e8413081e0aac1fd8c890b96153c5f48bc917ca12148d99527005e2f8c4314bc989ae347c00b8023013a02845b7851d092654bc23a849109662f24a8f81fc97c72f8c425930caa7b548c20983fb17a2322403bc5cb0bfa180401f91c5013243ac03b80c897c72f8c1e88b82aa77148c28f80910b8a0f9aa9cc5230a3e14845ad83b7168d54de2fe86010c361e34382877b229b1b048a655358a7a17f2a95c01f029d548e63d95232a5554ce2088d8caa57103c64e55258a4614845a1552388265494657853b0a6e152c28e95332a6a12148d99527005200bc01a886310964c3420883fb0ac230b46af8b81177a35c40e0952b013243ac01381212a4554d62b084f10a6e10441fd9528aa6715842088beeaa631244249952e9adf135c1fd8d6eaa5f147c5a8552d8936457267ac49b19e954ae2918521008601641d88d5ea36712141d491b32a4d54a66c68bef1ae24c2c6c155278a3e148432f845eaa4b15746515523806e439c21b809909be07f408180c6aa430264013551f837a51faa88c0f52a21547604980990fcd4c3629185212619546e28f8521023a1182a8cc79525d1545e02583b0aa2b0aac0a680ccaa2719941695511805601c2a87c7210aa617a215bc0db056d4e5e08c811702364e5aa86c38f0d7e1dea901c5ed240542f6103806d2179542e2e686009b2f028c6cb55098d7a1bd266fc01919bd41ce8398246a9ff53fc161550781d20912a82d0ad2a020fd2337c6730cde1deaa81d12f215a540607290a4a9ff039414854fd8cd2199c3bd54fb80da276aa7cc143029245faa7bc20b06d20e5aa7acb6106da2c62a79c36302661c443858472a36b036c8da54f18bea1942a77c6bb0d721522a32c5ef28c953b63c791870d721a3437a51cf8c16113431e40fb841601b48e780faa9d31684a7454eb8bea4662a74c5ab21e118fe1db92a489a31d5431f43d38c260e2c28f8833106e20bc43791091112134425540778c3611543c6820d07a501d603b800100e9539e2ab883b0cc2462aa72c57f0ef5538e7aa8f590e3e3d6aa70c20b289516a61058396856f184c91e85a9056d537e8e780f898a3157c62885faa9b319ac23954cf9ee63e5c2468ea68e331c648294fef9fde3ddc7d584911d55532e2468f74a98f14d429e85faa93311348fd4fa19f423de42438eaca43f487c1cc54959eee3e7c2438eaaa91b079c0f780c125ca52340a492cca907174c1f8547b8ed21d74327459f8ed21d742cf864ea8e316742d390f0a8df3d2c7aa841b1eb11ffe3b4875d0ca50ad615a923d0b5321743ff459f8b3e16a4878546b81b23292454c5b302831e3c32a413b8282001409d46e38ab214f42e486e30b7113561f0860b0f02178427c86fb0c6e22a4416885d09aa10b60eb842ca8ab0db44f654539b0e4b9428d541d834e06ac74f52bb81464c9c95d8026a8370cd419489b8a82f27bc535837314b528de1b68a36a79f5304a414f8f9ef238fc2038f8e981f154c6074d538062354a998c5d1266147a60e091e8a7671e14a3553998e0251528ebc6c323ad4de636193ce86070ccc18152678e22499a235c70908d5241e3858906a5bf1c149d9526d8d924e62928c58326f111c62e792de82b7) (ReplayFast.packedGroup 6 0x76422388e116ba2dec5ea8d5b07d2152436293212a212dee1aa80010c72127c47081d9088e157c2ad90b516a64f04227896301c60edc1ee844300f60204a154b5d874e0e941d18d3491c318e41aa80010a3e234624f8b508c73147c31c81d906aa130c5a8463983b2111c31c921f095e49ea31cc1d90c7207bc21c93210ece12c4275463983b2111c31c87690e570edc221463996ee147400081d90c72111ca888be28c7319ac27581ed03e22de4a7e41d986aa000428f8521088e2d6c48d8b4f03b218e45b086930e0a1a945ea928507d215245f2852106aa2d3c000863916c2147c5ad81d90e0a07bca4046398a4218e45ae8715089e259c07192210a42076431c87150a3e2d6c00083e929122dda31cc1d906aa14845a7891b0a3e2d6c00084470c3612ec31c8a2b08d6062c34f814d038e186c22381e717c91a7e65d854907d213b231cc5210c720764347c5051a3107661aa8521169e147c5ad85090a162d8451581d90c730de459841d980020d542908b4f0a3e2d6c284850b0c721a5c5158b6109e219ec3a981d903a61d3c223872b11a21f3c96a81b312ce104c20c84011aca42c46a18d2f0aee2f8a31cc52106aa2d3c28f8b5b0a1628ac2848b61000213c448d867b0ea61d3c2238b5d0bc2113c393896711a2038c3e7922107d2238453b863917b21a3c34f94ef17aa4c0c5bd46398a42163c31c8b3091c307640e98521010a2cc41bc88e095ef0cb446788bd27b12ae620c84131a8510ee334866b18dd0d5621d83550d9a4ce2464c1950e220d8a1aac43b0a420d544ed46419b06121c6a1435588762f6400085211236147c5ad867b0ea614740ec81d30e9e1a8434e869116c22f5459886411572435458c8af51192234c40c883906aa22e41658327066a0cac53b8af32a1a0c7c11a8cba95eb13fc3954ab98d7e2bcc19584ff26660e52320c52116c2246c28f8b5b29ea0ddc55c92f5050253bc86a443b8876190428f84c716c9190628f864108760edc071896908fa000433d87570a3e074c0ee874f13ba2bdc57a8c5d16652bde33d8d031216430c1938341217201b453c44bb8abe156c326443b8c8210ec99084b10876111c3209321097610f41f483a50d8a1af4364876703f2147400094fd01c607bc23e84eb267e1524000867b0eae074c0ee874f088e156c32683dd253e019457b844f12a22e044964af795ee2e044ef44bb8ece12ec885532183f207d428e84470ef60edc26084e1087910ee3b7864103ea10ec26080010cd60e9c21c93c117a91906a7d8641088e54441db843f088600049908b790cd6135c5f18b76a6430fac1d28705000207b4259860309d61cf49908411083200fc5ee54fb8c8211f40008447098e0edc21f901508864d1ca7d553183ca070aa7dc3eb074a11f45bb84d70a362de430193210822443420c80c317b92ddea7d8b76aa5325142278a7aa8570fac1d28603004e11bc5bc4b81866642e25bdc51d29f650ac5bd841117014c866c18d43090e104c616803d17dd488622387e724424f0430d949b264153ee20784151a8550ae3bd84dd16ef54cc69c4641888e1904a7d847d000219ec3ab851f03a607743a78447074a131c1db942b16ca2774221890b17aa156c1ee806516ee42e2a91c55b0d59544631183c3088553ee000867b0eae147c0e9874f0cd650ae26383b713ba2d9480a8d0316c62bd419986d7118620e4a6e8b3297c70e942af8be2a78300042af9221264335c41fd8d428c731d640e983370c7148861ff84111a5d46ce0c78026a21707bc21b84ee9793083488548c5a4420e52426c3b90c46110a000cbc90a46147c2908447000223145ad8b47236612bc21e861b16c6131c4ee8b65109a2cca8d9c4470002148c28f88c5168e14845ad95391adf10f421f876f174f07d426048c580022f246578447118a2e9ca15843d087e1da40f784ee974f23140008447174e10f400088c5174e0e9ca91861b236614849908b5c974f2e9c5e48caf079e34fc2458d6f1b154c86290844728da113c4b352838e0a13ba93dc43d087e1da493d521f89ce13a43b49282918b2e9c65785230a422d0c4628b4d0cfe131c5a5520b832a482a462cbc900022e9c29192df144214842918b4313a604dc2638b4b2a7e23125d3c0012a46111c5d385230a3e130c5a08b51122e0edc6ad93c1236711b45ea4ba78a422e9c5a750c19a5e103c6b54d8187f60ff469c4d5b887a1f9c25783c303de32ec2774d35a78210f265dc7090e1a15225f6c61b0fcd0006000840f18f500060008c9c974f2f2426489db174e2d7a5f2c3b908852e9e2908b310eae074c3a78339243d23663828742918b1d5c0e981dd0e9e2312426c75703a61d3c19c86db197653723e6c0e3088500063e68bc9195e148446c84d72856356ca9280011aca16c42da896716be29dc4ed94fb06762fb2000ccaf1792236426b8d5b000234d420884131b062f9415590e0800332bc5e488d909ae50ac6ad83db174e000442688652a4e121463d4ba79a4e43045d340018a4614841d783b10a56000402591b31745356ea1585230a42356c6c08d3f0aae12148d9952700024c841d8542b87a20f3c5dd8d3f1b02430601790bb8aae46ca46cd5290f9b1f3446c83f107ee027428f844709860edc80a851108862d8c227800712d12fce05083f697db1d5c0e981dd0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x55c60368d9eaadf0e8c1d3815302aa55b64848d03123555ae4918785124155a60649078a17b1e142c790bcaacf0e941d392b2aacb112c48a5563815e06caab0c14d0949557e1b9872caabb189c1d183a501da1112aadc1ed03ca071aaacc4570b620f72aabc61b08794a3e0c5928e923f13fc279891eaaab03b4838555385ae2d0a2cdc5350a7e166c4ee55518d7e0c7c8c49400aa9f06140a181c6aa9b0cec19b89d0aa971dec2709546aa931cec39a877aaa8f19bc23c554589b21c4aaa1c4e1094955062e385c90ef54f16a2193c4a69314d49a454bf8c3a52faa9fd1310a921734852553d8eba19e259ed24f041a07f408780b721192c8e809841d1cbd28de2e385cd0fed284659e8a3714220de45914a3786d628da946d28d288e42b416155398cd611e21f6c0e707d91a6634686990a9154de94690acaa670a3c14585d506c554863c781dc8137173404d551388962c9a99cc543267154462258a6ca9f700ec10b8086a9eb038c06e83f4a01f155c2a8900ea97f1e3432a54af99720332a55c0bb229952661528d6ca903066c08c813ea87f1d7c3b7865499830d34660827681374cbc146809b058d0fb61f687e6a8671cf4981542ba4a2421c8db90c32305507639e9488a7db186ca3b53db81c20b1a22ac0e30c3611543f344d5889213529ecc5cd05522e7a8d7c4570f1e16c48d753c18f1a466296cc44f25b14ec633082d2a343468409d473f8e7e44da9d6c6c927594e7e26b890aa71f0edc9a5c4530f990d9e3878366a67309f446d533385ee0bc48615329883e3ce2990c563044536661fb92c31b314bce2e984dd07ed4b0e6cb91b707e54a5604e843307e54a1e26e9482a50b0914429805b214911964308464a4f71e546ac52418e224fb2913d433095548860a9934b0605487e1b591d2a3670cac9f941b382fa0dcc0d943c58c360f14221449d89ae1272885c5272481430625886caa17319c417350b58a7217e284cc55f0bf941fe32f811d25e527967868f35069a3d220e8c20d038d03f657e89e481ef03dc0e880fc89a31e144198835117a229426886da8faf0e240a987d6a0db277c22489d29f1307b41b144fd8f0605fc27e8cdc9d830354a4c4ebd8d860b6c1924ebb880a42626ddc36b23a605f49134d8f8e164f6a6c0c781295535be02483058aa209c2159c22706e21bf413582b303ae076c1ab92c306091fee145809b287d0ace1b8826b0dfa0acc3fe87fb101a206c94a83049ab713642394d359d82121c7f84d219b763af2684c90b1a0531be08f9512880331bc2008f73080e3e22200c40108263dc2637ce391c660fec71b4c5d8ede42541914be58b960fda5ecc5a30b5a15225d3d39f03f92e067ae8e3108263d8a5bdca091c9a39441fd8e4e941328247f484011fcd282620994be853f282414f4b798aaa15442ab906c96ef15645ae85f896e70cdc9c74b6f93ca0cd459d4b5f8bca179c5ac4b5d8a7a14dc2dc4b49871e056483f8b438d7e0c8257ac2d906392bae3b483629573493c0e149dd936a193a114cd210451276e104820b12592386a32874091a7507470781a91c610b4e2b682ff049a16544479093100208ac00582d2919f010488247578cbe11920c7c18f026510ee10680c1039107764da865483b3523489c40018a46076421d8a2103ba0002347c193236518e601b952083bb14842918b430cf61d5c0e981dd0e9e130c2638b411696274c09b953f276110ee29181d90a3e2d1c21d850d169a142c278868f0a422d0c000867b0eae1d4c3a784c70d5a2d2c5e689d30a8619a43358d6321d618e439388cf117a1b5c193833321862baa31cc4190c7110ee00081d90a46147c5a3843b03161a3c48a8521168614744708b7711a61b140e481e9041a25842278b490986131c4da84391b1e1ab2470c00103b2148c28f8b470876062c470496785e20d8a470c68f0a46076448a851f168e00045bb8d8111a614f487590c091a732ec5f184ec875f1e541d7468fa78200042af853703b243ac34780010abe2ae2347cbef0c7310445ee44398f1e1e3435641d98002076431c84390ec21d7422388d3092a127c46892cf09d631bc5bb83a507d207bc2af87370d1e54442a4468fa79e1484515868f16c1234e00081d90dce10e422388d30f1a1ab42af855b0ca1234e00081d90dce234c39c879091a718e40ec8001088e4a1c5bb855f0e6e4c0a31cc44703b218e4469851f0a422d6c19387610ebe0edc261835513ba242c5b748d38c72000433d87570a3e074c3a786d7118620e41cc8b328c730764000851f0dce2d9221cc6390a3e111c0ec875f0ec20004335852108722d6a31cc1d9088e1d743b080010cd618e49678c6f09d6078c46981ef0886074c3a7852116ee176c39b83b70e962d3c5b08a2b1632259c28094ae91a7000434993cf1a12103c68c46398002127c0ec80010e721d4c0e9874f0a4218e428d88d30dce1e42469cb61169e19ec3c78b5f1662241ca7a8af511a620e4a42833913b5234621e910b0fcd18e60ec80010cd61d843af844708730edc1aacba708850766000844703b223843358355076e35ba1aac0010c720d5428f88d1000218e424f83eb0002238433585470c7207641aa844716ba1ddc30d843916f22d4c0f2815f0c06113c4b180810216495475d851a96bb199c336851d29fa43549948b7291c3) (ReplayFast.packedGroup 6 0xe960fa81f700361e3c35f838f0a7615142a083a50ef616c437a864f0e62180417882a7237250021d2d15b03060e8c7a583a51e9e006c2d883dd0c8a564a31ec01b004a46bc2d8845722f61944309916327f105de14a917c804b243c012892102ee18f400d4177852a006c35f88e30d3a05da012c921042e006c35f921911c6060c0128545051e0bc419081ed06be279447f4183830623b2471c78f0b661bd246bc01b07465562463c4c700351d6e3c594cc8daf16dc13341838306243c19a89188307060c2a3853b0a8a150436b890f120200942a28291121a0da492289048daf1b5c0c180250a8a0a44193890f24ee0cac48446d791f60cd44874183921e0cac4848327121e0cd40c1801b05ae561c11686d68307006c19382d72aa607b41a5818311ae45f236bd55303da00942a2835f042e0a3a31ec5b308ae18f2309c6bf0645060e8bd88f505ae231a00dc01b0eb6060c30983a5074e3e2c1d284851f25060e00d81830c270e947b8418380360e941d38f8b0eb6006c24382f9074a3a9200dc01b074a0e9c0c1920b12190f8635a832d0dad060e0c19577123a0f8448a41b3a10639520c1c183003624320c1c75b124606cc1d283a72416060c30988e3123e1cf461785132542243c17682f3065a3d2c7a784051a69247e4718613074e0e94905875b124606cc73085132542243c175832d1eb63d4c2428f4a91c7184c1d383a5241606cc2884613874e0e94905875b0366151c29d86130d5a247c6314613874a48d43ad853b0a8a0e9c471861315ee52542fe82a905e645b2309c3a7074a482c30948e3874e0e949058cdc8307060c4714cdd8c26318e1d38fab1f3e12147bb4183894e060a617c3a5074e3dd47c584051f452bde1d289259f523aec7c648e3874e0e8cab648898ece1d0a309c4f31239006e3ad8923003613fc309890f11121dfc9e38af7121121de7448e7b207a1034739461387460e9c68181828037006c4924387985e408480c8403204d060e0d984ca8037184c0c1956709e24a0c0bc8923070e006c0c191d92505184e0c183a7188e23ca00dc183074e311c47989230c26060cab384f1250605e4487820506d6006c09a925b11c9006e1b5875b004a060c00d83a7188e031c43b88e490fb459ca6b4877874e02bc709475b8366245a37fc20929b9184e3c3890e870f243c053878706d633720c1c91d070e243c30984570c26248c3c381b3122e13cc22888e5088e1e342a3853b0a8a150448a818310b621f4482883929ee24041ea94ea8c27248c3c381b3122e13cc1a585470a7600942a285412af224540c18c6310fa184c41c8905219e240414894f7239a239231ec3a324bd0e1e73c892111c62454aae956b070e248c0d9891d0a3e1bfc4448917120a563c472875b113a13cc069844f0f66229443b863d23ce103407c820711d939e6a36891511c755ac471891d18c70e1c49181b31112528c48b48e38c162482445d09d1a491f2e00393da836706cc49145e78aa2464c2b591b0836706cc44543d38a1e12920d9c8ed03664a3c48e83d32b2a243c0aa87870412483a1e9c3d30f8a20ccaca890f0f0e318a1e9c06503660554471852107a6243c2f386a90a8e14ec2a28541074e0e1419c8c37026a129427888f311ca05fc83e806d0faa23ec3e592d506ea085c48043d383661aa40aa88e30d66151c29d85450a820e941d380072b2a243c1c28787041230dc09a84a509e223cca36891507c20f4c9c389212b1e4f9448691f712024f5c2fe80b50bca39e29c3c0250036115c867938687a724141e9839897c3153c5f08880a51f1424ab348e38366143c1d386a92ac1223610680c1114d179e100820711c510b6a8c88cc836706cc479842d123a142c947442d836623cc0a68923085a2484479890f11da0e944468455122a0f842f380c125ca476682f83d71a75179e49285470a7615142a083a5120218042f3837720412236aca89250efe239483e8177111a03ec48cc21711f5223622395792ac905de472907d124a151c29d80250a8a150400d83a51202180406481772439222e261891a885b248c44489250efe18ac44584f1085922261d183a70d661ad4ab6442d8df6147c2f0958f2b16222444688a1085a2454aae946d120a4b64472442d90ba20b422483e1085a4762445c1b311e60534490958f124a248c3bf958b11da0e9c94784a50986247433d891b12321bec359888b117a565a48cc5210a3e24620d9c1b3124941f606a80d32b1906ce48783790f060814282819911da248c19c8395106e20c43e788b320fa06cc486507d874a0e9c9058517123a30bc46a41b386e606ccaaf85db20f9566e16b82faab33153c41055978dae565619c890e998b184c6625593880a3d62892c665224956460718444ab1f182c306958d922a5574482525ba4b616a2ac5c385121d56260f9877a918f0c9c46395878d7e0c7aac2d0932959449608f9091869a0b548489124ab0706241af44678a42147c2335581800e1fdaabfc25b04893e2616b831f063a1d9c7c45519aa3220f2a56c571295955f617c81caaaf71d9c3a0546d87460e94a365283874a0e9c94155778c360e941d19576aaf30e8c1d29556aaef114421e546d88a651b292fc08507b944e6a2f83d722711ede103925e889b1e1406a844d0c16163c3db55758ede0b0aab9c1990a2d)) (q (ReplayFast.packedGroup 6 0x4fa9d3c40717594e5617a9163251e4c5c64f539183d607cc0e18ca518262f4c68581a5251e327c29293170a2e127c24987151a92566469b538b85d20bdc2ae82f5272200fc8b190ff21f61d8c3b58741251e327c3ba81fb03ee07ac0f987710a4a14a487c85170a2217648b484930cf204cc9c5539183d60bd40f981c30de60ba417b855d272146362ab918ca7234a3c64f87750ed607dc3b187710a4a45541a483d509260c9433c857922d6152432985eb0a2d32ae9478c9f0a4a07ac0f981c30ec61dac655538ba34e15229c3cba521a62f1a3d1c7a3295949d6366927507514e16947849f193d1bbe9478c9f093e1bba8a8d28f22a2327a9bcc49f0a21454624f9150a5b309440168073187e4b629a9c83d066656129a8c33306624cea609cc13006a00bc5c54c13982600b45d251a18af255fa6b4c03523413326293852519924be46b453438792161299cc4c906914bfe19b9342a2a31ba48aa4cd18cb2197c330915119a14b660248b7ca59b150c29c85fca51f4a3c645840318f94af608e8c98a51f4bdc94752bb8092012c5be5291802a30c2947c5250a5243e49478d4508422f7a947c41b083a2fc2941c4dd2a8549ae3c6926aa48f491c4bb836d12f14a0611693790432086c57a8e7b22b549fe35b93a6a1af005c86b527d806e49c293bd1ab277e090a92fc6a10d221522833c78d20cd22a645485b3159626d2833c5f520ce194a92dc6610aa61c842e18689115a1fb44008cc091174ba4128888aa0ff05ac83f5255823a121c231524f88423dea922c61b08a2481a920c7810bc24b62915c153072548662f093f2a41f080c2829562a41b16ac2d08548a407065492052018146175c14748f5a7de0b5c6ad88f4a3cf06240e851d988a623b21d2c60b0749472e07580269a1b02f49724281a2f20a046868548a363030c05d86028d0f025c3434c2398460eca8d3c5790aee018c013519d8e0a1d028c3c095283d45fe875920a91ab1e042f088d48b331dbc3b086f48b2f126c8a5452b8b3214ac2cb457b8af6539200dc01b2a4145f600d92baa2f7006ca9f4b3d80362cf234cc01b0d3145e600d94648b37006c2cd515b80364a428a2c01b26712f6600d8bd88c73006c31c48e18036238234fc01b0d3d32ee00d8cba93bb006c4ee468f80361a3a55cc01b1571077600d81dc8b3f006c2cf51318036495288dc01b249d444600d948ca213006ca745101803653b287ac01b29dd43c600d94f8a1b7006c90650a3803651c284ec01b2405400600d9000a0bb006c82e508d80364d4a844c01b26a141f600d9280a0cf006ca4b4079803601e281ec01b28b5409e00d946297ab006c5ea4f8d803650a2633c01b18cd33f600d8cfc9897006c6254eef803649f275dc01b25993a2600d92bc9cff006c86d4e7b803644c273cc01b211138de00d92009c27006c8c349b5803626d246dc01b11b536de00d91448e93006c3a44d7d8036446a6bdc01b222135de00d90f49adb006c8784d678036428a6adc01b2119180e00d8602804f006c01345498036152269ad0ad25864674a804d318b1e134268ac11b0cc21f721c9c209072533763b48654999707c4ac44c918f0239fa631c20b07310b463c182d089fb0de427e4c5f8e0a52da61bc3432aa530be3398d5a878b03ac1e24af582b22bd21f6c61f07d9307e0008c1e975f00046484af7800234c2491c001175d24860008d7c923f00046bd491d8002332a48dc00118bd24660008d66922f00046bb4915803645fa438c15510e1243e1c49384921b3bbc3e6490986724e2a408c5211021241619c939091ef084c47b48dd8d862372480c50120cd23fe075949291f746dc9ca48f58ece0c92479cf6508fe3d72476c0e30fcd10ee286843a91cb055493f48e3889e02c42f291008fc7000468a47e1906e217491e460f88fa11e21f1cf3d069a3c52168c36d0b5103ee19a80fa82e701b40b941d9840e01b40b74181aa6e4cd20b6c01b03b1059e33085710aae00bc1cd804904220bfca5687e50fc61f8442787ab100a221c915933b00e21de4168860f07c6112c06a816d02ce060442f48d786c60d7c2ea8d6c91a7038c97f48c78dbe1b9c3bd47fd83821ec604c91fc8a8f191432594fc8a8b1aec2c2454183ce07bc0e3453ba88a469c7c683fb1eed050622881408a0736dc6f586651c1113de27b850316cd060e4699178828316c430d814082ef13bc27487050a35009671b8f71083e3e42010c7892395006e48780250036132401081830a8e14ec2a28541120223b4ab78917041205dc472946d122a537441988370f8a30dc0ba8135026e019447980c1041a229c482910902f24b920bbc90f004a23b4104956f004215042a2853b0a8e24040c194dd10661f140ba806d123100960bb8025003518f62ab83a8874f012c18243a58bca512a1d1c3d70dad008600d8021004b13241a3891703060e9c7a58f53090e121474e82f91eb5008631e88fb074a0094490890f0042150412283a311ca35948ba8909120a089c0c1801b07460e9c48a91b50ffa1f1440692c712361af426088ed02a208240ba463d81e2456c1d2863d1242006c4638183074616c41ee844720fa246c4768157040e1ec231ec02512110e9603288fb074a235c49043a591da01b4472402580360d0c490802500361afc3c7863d074a2d0c2d882f10de9) (q (ReplayFast.packedGroup 6 0x33ce73c836499e314741234ceb8f860322673c51d0a91336e092802699a31c7c3928f6c988b32ec6224ccd871a0b743e18026999302840bd4cb18d1e13aa655d0f5000e118a087c1e903f2043a652c0a5004d139e65d84e6993f1d7c3b7865295fb04a40b140fd95fa4c0407e4c99873a0e847c04c8b8b76221a63ecacd164e37b45714c558cbe23da622c5d307f130f665d84ec83230644610c18d004d1d8e3b192aa9833086c10b860098274164605c8ef1f220fec7bd4c0182b204ca5fac78f0b6646625f8d2f512152f9e1428191245a42925efc05f00b605ea5e9c1ef21ee420430f84428937126c9894bcb8cbe49525e3c251187d2efe2a7908e976749b423b4bad80764c825d4c44915612e9e2ab91a49077124441d91230c792e965d28ba71dba122c7664ba788fe120476a4ba59db23b825cdc7070e852e5607690148db3163c19d86d8971b0d048134b8b87ea0fcc2e984ea96ff041c3684b7d832a0d941b190ad279a482a026c04d24e12dd6026927c8af701342bd4547809a151a463c04d118d2d2602693c4967b0134aa04a57809a552a4f4c04d2a8d273e02695489387013459e497f809a2e9a376c04d0dd91fee02687fa9197013485c4875809a2d223e1c04d288519be026866e8ef70134a7e4775809a41ca371c04d0dc51dc6026950c8ec701346224749809a33aa37dc04d219919c602686708ddf013495446d1809a39fa095c04d0255149e026912a8a4b0134465451d809a453a256c04d22b112a6026874888c701346bd442b809a43620fec04d1acd07ee02690a882ff01343bd417b809a07f2027ce031bee10746d3404d98fa01341fd8c8b18fa0134209841125ee4d945f8404d98fa01349478c9f07ae013c36684c902f635e46cd8c1926ae35fc0fd8c2082f7013c366804d07b6329425683d718fa05ec6bf86ef28d633cc1269135112a33c44228487232505ee02786cd009a0f6c63e865f1c4e33c2027cc7d009a0f6c652855107a20f5c6a68b7f00ca4a3c64f85270a3a4d7c610803502f6132c23e849f09260ea46bf8d79107a211c421865f023a1e5443087c1113e118c3ab813f180641bc254817f040205d43e188750f42476c027842b1101097e02b825f23c507ee6688e2683ef0fc42be41eb8dd2132a0d1c9c913b20db44e1417ba51e327ca3c8d791b364d5c6bf918d1999042e33282d481b314e42dc404d809a05ec9478493193d0136026810b19ee4a3c64f852501b201340858d0502f611f432f8ce70aae1284609863d1086227c34487151956302a085c6fb12fe05ec36881a308fa03640858ca519e2094496c89930f5a1b5442388cd1a91042e0d1804d0eea07dc3b187710aba0f5408591630ca622fc8b58322821703640bd847d251e327c24984a112fe273c36881a303f607ac08589e901ea249c497c92f066e24aa4f4cbcb17be2fd45f3876a939f30846bf8d79233e34ca4bfc17b251e327c25086d102d63002368c0d9178e068c0bd847d251e327c24984a118262e945d98b8b0aae047432f8a57270e0cec19c8a648347068c12d86d1171a03645e3824902f611f49478c9f092612841e78c13174a2ecc5c58ba9023a197c2ab863d14ae4d4c71346d182f64a3c64f936d0da205ec23e928f193e124c64c8c7d115f04743b5c55718a91bee264817a8da3036465841a382f611f406c928f193e329467886d10daa124c0d146d199e203643b8804d0ec61bd410b817b251e327c5ca816b139e269c3688d2306ea0ddc4bf850f13d11b460268cf1172a05ac0168ca50492153c8a1924d16f9164e44888ae83e7198417f922f2136300a0d1cbc71a92362408e921282f745540bd82ef0ec601349478c9f18321dc406c876b0cf21bd402085250b6e168488288e10a2105ee06c8771009a1d8c37a928f193e1dac2db81f30e82458c98b40d981b2454465240d9a51e327c24f804d0b0e33c40bd8ce7009a161c678817b03464a3c64f8d9b1a6e0364127858719e205ac95d802d00e61e948498d2d05fe1ea43de928f193e149408e81390b2606642a685150e7a0bc466d459382d6036412792bb005a12b403987a50f5a424c44b8d2d0b2a0cb44e541a3809a161c6788ba502f70364256928f193e366c29380350aa24e140bd8b9b176609342439275099505ee01a84ad0a4e4aec12784cb0d9a44d444a87ab108a01cc466816b090e33da026c1a30492098c6788257009a31f46528551006a0e6c10884ad064e4a3c64f851d172a2dd495d86ef1962124431e8271107a211c421883f212621843e087ad113e1e6461e8d2d00e616542c9860d01a61ad40b481650d9a1b449cb91550f2604fc249817b1932443c83786fb0ead14a66c785488347068c5e9938b19e2329417a876b0ec60bdc6098d451a161d046a4854d0e424a3c64f85250a2e14440cc8493104234da0d1cbd3271633c4652928f193e1dac3b185250a5200d40d182f70e8207cc23e849321f2145c0cc8cc9027e1ef442188cd177e10145d64cc98236047466484051b0932ae08e88470f8255cc09f41f3a51e4d6c64f41a397a632ac17a82f7251e327c3b5876303d607cc29281a297d7197c5f54cab85ea2f4c9478c9f093e32aa5e9d38b19e2329417a928f193e1494294925d22c6304c5e99391272a11f424993a7119a211c3e092bd080e344a95ec1a5257a) (ReplayFast.packedGroup 6 0x432ac7c4d90a2156360af9130ab17092422b958b0b4e5012ac5c457049223f4ac4c5612809266619a8329133108161028398ab0b0dcc54c53afa75e27eaabfd25107b92a8e1b58aa2aaf3440485c4cc582fa3312abbc9a906da266a9dbd3b715812b1e0a18149004d2ab63c38783158d25ce4d4837912e50e5e3948396934f55dc5568335134d55de19b833b133955be51f8983065628ea880d1010d761d6aab6c6170c32497c2cc556b844a09046dfc26f0a39115614a84551b7e158422b94049743153c5d0556796060dbc50b5565a07e40dc736556383da02946ad497fa23625faab0c55f0d5948ae38890949acb0e3c6ad802702f604b41924af38d1e2fca574ca6b065e2ba24dcc3b91ac90e4e91589b907262bca35bce8b1dda389c77c42b3969e2d5c58a8aed15a21adc159555d8f1e50fc00d855f0de955664c78a6506562952529ca630656294a1fec41707fa103c733555394ca29f452f89f11e171e1c785554b94f213ec4f85549803a0f1aaa3c77b0d594d4e28289f08d8b1b142c251f58d8a4d4a84ac4ed09de124c8a35029a3ea3ffc2098e54872705541c950178c3a4252808cf4b1e9e100c7aa4fb587f63d3a763cf511beb3d3c1fd8f4a9b7f115c80886509b6736cc6fa824f1b7d37d680b90291f6a49e47634db39bea37c46d992791bb9550e34c8740aa8300b45d042bf857e0c8aa9fc53d078d548616b8324aa33356c1a44ba1849e2e82a86c5350a7e1ab283fc02d20fd404614a845528e2503a50fc09909be0fca50ac41107fe4042505cb0b142a282c1b88a1eaa030a647144f018096012478054fd871e152495e8671280127864f089caa9f30d0ca7bc78f0b364b4c32786f50c2e497aa77c6c902c20c8c17493aca96b0fc4a5a83f2a9db0a3414594b58a6e005c11154999ed237341278eeaa26f3c347ac82991e9122ae7178f59053a3d2239fc73f115644da50ac36906ee285222ad4792876115c0428b0724de4fec01f82950ec616d422a8cdd29324d046c994b4a9d7491c4c054b587ba14ec1e384af098652d2585c37506f60dbc58554e9846a52daa72cc4d0532329aa66ce3f053a3eb222ad36908aa08348e254b78bd617c46b693bea9472d945a58b1f10b62b52a4cc78d000e1952a4bc78d0be2077214dcf111c660a6c7bd54938aa215347bd548d9d7648c2a3cc08515f1518e7ce8f3d28c63e52a3bce2d26523d12a39d2bd06414a662ac8600a1674a6485953438ef64d0aa07c457281d47e603d91f8a8e3157487d546d8f0a1b6aa35c0990889519659e85fca30f00f48c3535f8d922e32215c38d02fe10ac9af5463a6e2219c971545b8ece516a73bc3fb1ced46268c486f50d7e091a898c0b72261516e2ec92bca88b4c1425254438f1a193aa14c7c30199440e00e9102a83f19bc8a3541583d207e408453378f1a001c99b4cdd8eba3372a09c77504cd4f965ef823ea7af4f143e18196838b08340e253c78a3a1dd29e2c107020205ea9dfd2bd02fd4ee61c882c3214a016c9c84d85817a36129d8d3b107b94e4e918820d27254ec62639476a74f1afc1a1875aa72f1e2c3b849419282249a9cac61d07221e3c87a817e92830cac4a04a59865629629c8c51d04894e2e1018944a70f05fc28e92bd04894e162468ba4a6db2e94248904ea6cb04cc013535f8e1615229add10b0d8a15229abd071167d4d4e1de8584a4172b8c9058b36a68719bc2525317898623ec1ee53018daa222a97bccbb28253a0e24384911d053b5e3378e1d8256451a70cce151c3a121470c4e1ba8e63b5a70bce151c36101470b52d98992146a805cbf700e93fce805848d091e3fca805cfed0922402a96bc48b1d7d4af636386c30a914aee65d92a98d1e13b2947c5d302fd49f629b8b9ea09b1244247904ca4eb026c16152718b9a1522881c02302c53cce0f781f5122a3ccc88152558dca1bc40bf524da93214dc87d522d8ac21802905c333139546961bd89d0a33f35b46f6518b8c4239ec4838290a2ff001c9f84b0783d207e40884a1b94360dbc58351598eca1ddc3274f03a31604fa77fc6010e02152277dc78f24be3a3687a86f492a7254c1b8895e9cf31b542a793b09b7f36fc77f8efb1d1a39e47815155967a273c3005151896e0f728a7d3431ad944d61e49466a2571b2c4e75123a0be4b92887c3dd21ef12bc26550d987aa043286ac3650e1e14a2866d0ad0af942e66f687670eb542a604b88d70515428e050912ea11f45b48558c18a0370e741cf901aa1031e348518740a0e7166496b507195d20ccc4e8505996120dc459f50278f1a41743274f8188b20f248384d239a4617ea770c22504de19c418b8b3d0a91380e04c83f5019a14f487b8e029dbb145c28d8cbb27713b6626184b31cfd3b5619c944c9cff05dc2894e79805e20ea701c22504de05ec6ad87749bdb1a746cdc78b0e8136261438529843614a26c2c2452236356c0bd4d7f8ece1d7437a4d7b837e06e40bd46fb8df643542884d7989864a4a6b3cd6706ee0dd45144d37820e34da6b3cb2f06f6285a6a6c4af230535268db845887f3025c2eb913b22fe0fe26a2c5d5118d34de01e8b7f230e2f7a699c55f282934b62af860119cf17c43c685470e62339a691d0f508c5344e5eb8d0b888a1162682c2470eea0624955425d84ba479267bc4c7078d2e86024856d1741)))) (q (q (ReplayFast.packedGroup 6 0x23f42ce920b276a097493787ff15f2090c6a8872d20ce089419383630182029c9e787ff06c61f8c556838b1ed63d9c20a8f628717130c99b85870ae63e34329877d07160e5441987e904a92ab628d8aad1ed610547b34af982a205b415291cc955b146c4dccf9b1ee6219e20d8f968eff333c4338c6e87172ce459b877f0715241659c84ff16551cb66ad83208a3b2784908425d82da482c8b1816d020a46ea0b6caf9281e097c0b8838f02a2115c47e8d3b27f250fca788cdd054e0c8419282f502da473412e82f7137214743be832700ca0d8c2ed8905098654949e7872d1646105e20b840f1cb91cb69e7872c920b4f3c556438b8ae60e2c4e5472d8ae63b141c58395120a20c40aa88b316c21cb458c438b96622b3459b8b05164e286459c86b302aa0e2c6624aad8a3615cc7f78b2b072a20c44598b5714462c54282872c8b672ab41fec3fd0b65097e22b825f1b4e569a824c483270a41228e1d36d1c82470c71c536da6da3dcc20f8f9aa6db10642098f7a84bf115c0a8825f02e2369c17482d70182029c9059067266e27849d1533794fe4d4caa94ff99ff2103c20a8ff084bf115c12f504387e20fcc29e8a73803a090a12fc2e91b4e05c40a893f9021a327c328832304be015c8e6827b01023a224c6ca7314c60ce44c64da79b4e05442f981710bda4af4821936d266e4b04336845700354db60a885f30bda4af41c786430c8e192433893f9213a15e4191533788ae05440b882d7208617d4905816d266e27847a481510bea4f3a99bc9ef24223f6e9b68fda93630cdc19a89b093c3278419a833b166d48465328a7d0672263a821c17102a20e3c90886430c8e19c4821521182e20c2418581510be617b495e8ebd213a26d42c2845707a20432905d4791b4e50ea8ced45d1c6d433e5668b27160a216c59950c796ce2d3456b885b1641413e27785971879400e86385e89ff3400c7f4841b1ffd33ce814919d082e39320b8c171287605441558cf2920b48444829448901f203c9054cf3a8f205c251fc32b15d905c60a88cf3147e05c47fc904f10a602fc05c85f508ae16749da83db079e49ac9fd861728ce1524013815b28ae132a827c15108ae433a7fcc5b1147d33ce57c83db147f054451f817182e24cdc45f4a45880a3fe20b8c45702a2413c52282a5018205c42ce83db24de3d2467993cea82f43ac609540da0123fb42088ffea7d304b40bd467d866a491c33e53ab84de092c5c8504fa09e2be2529ca5313194db672584131fad4cde2d88a44a4ef329c20f8bcea3df0cd419489b6a09f0f6c522c8fd148a49dc8f781510552115c66e904ea3df05448f78105055233741b08365025a01ec71b5277948a49dc47e52c18f1e1bd293bc151054e115c66e8d3b06c941ce888945e948b41cc522817124a722fc885d3cf1e9141ce885815093df41cc4f7519da0523fb2885c45702d92ba657489d08cfb0cd433e89c694b329644ca4a458f1e05c422b94e8918b5564462417182e229140a85073a82e0de41b58a6093df27cca2a89ee82e305c4a1d8c1b02e223f282bc5010a0a2d5a827d26f06c905c60a882ab02e1410e2ce909ca07f0b741af503785be0d820b8d47902e13b164f189cb138a1bf41c9404f8816013a462ca7f131e29c4532940d13e10e4e3c188c482e30d24379878f08ae195430c810d00ca054447e84c91a76131c375832702e2427428d8d8f279e0bd41c989cb167228645958505026e3b121c9c3931fde2752662c6fd198922e65ab8b1506da2caa394c7830e5222e273ec7471cef46742894e0585260074a1e4da785560542556d057207e101c73e4a4588ae419a51fc5f511f928ee51d8da7080a36b251dc41f080e38124c1d04f26da410c5d248d3a756145a34cc12b13d119f61b594ea8b67559481b8e7682e305b40a8c17102a1166e2f8878d1c2635b48854151a66e054222ac5b322021e348ac92d30b3641cc292869882a305c40a888fd146e18042b088fc87c319f44d1415182a205c6ac584550b6a29020a8c45702e21944a1f8151044a09bc46983e1010a08d411993fb021a51642b080a7007e0b6416b8b8d2b2a1f0c0ff92c08cfb2afc19c8aa887c319440a883e1021a364c93b43e18ca205446c991e482e30544328822504de05c404293fb021a49bc6c98763048d05c66c9824082a3115c46993e92b5a562c22a8a3f1306291c5228aad08aa234cac58a3f06720824a1f862b01e23ba41cc8f5710661f1445e8151064605c451d415182a2494c9fd4171867208240a983e102ea05c433e9540ab5b16c422b88d30ca256ae6ba955cab4f16c432855778f1e53a6ab68654a6b71e34112826f29d145d69ad817e91a7234c12b95a691a71154ac5917511a616d460d53b1aaee2672469c8d32b1611548bac3411481234e99b84572b5645d4086926f0ca233740538d9111a607fc10683650ac24b0632885db08aa35d40ee877d158227dc9608a9c91a756ac0868b0727f649bc46981110f86037c9d882e920fa0bd409986511b260f7425783c6a763044406f88d306921e3c9d88654ab570214ad355a989ae144aad3c4552b1629023a2c78d0e895696289853aab4719ac09953b7a76e2aa2ad0c0a107e5567e00a8bdf27921d1aacecbdf0485565e2d385489803124c2508c00ab2b02dc05e802692e725cc4ce5593a2c6) (ReplayFast.packedGroup 6 0x1640b8887105da014c02b805511063174221801b03d2043c107916315f226e4547ca8f270121c64388349021e00dc043805729de132a438c10f02e207a401b808700b2083c57c81990986015402b8349064e07fc029806505da006c17b82bf05d21abc3b792592892110c94f859120da51349d9858f073225ac41b844b10e22d12213cb8b0a750cc674f8f5d1eda20ec79b4171821e00dc043805702e20cc421388bf021e00dc043805300aa016486b8c6d1e9605ec7a883fb018e2f4c7a74427a4da132a198c10f006e021c029805506920e3c0bd81710996015c02c93ad1a06242c0c5931085db0cc4087417189860bb423e810f006e021c029805700aa01640218ba5117e3d447748c6d1d3a3d5c7a68f4b02f6464c41e87951102109c2128f4f143e4d040b84ba5821e00dc043805300ae01541c7831d1d7a05ec178931122ae2be470d42ed821e00dc04380550692015c75e84c32622043c01b808700a601541c7817b00b2455c57c818b08f6129417693830ede110cad0853a9307260c5d2848f2091393e3b987650de9386e0c592928367420c0d995a30806393a70bce171c36103420f8eca8bf7157c59e87310bf556ee11d8544ab734a3c1f855b78a3639029c8cea108fe3aa2927d28f07ed39067208e33249e3dda720d3910836107472053919f52107c71e487ba15a009643d8024a713157c2ff93dd0e624e4273bce770a354e163c586f498874e246219384a51f173c94755b3ab663fba171c2e3064956d62e785d324a956ce26b8e60a81b135c23a5035a81a00d40198e0e881739a42059034ab63398452953918ee24e42ad7d17111b556b65ae90e8ab4f0e3c35f8b3cab47420c726558b8bee3a32835d35314fd310e9c48c43091a41aaab2c751244951963c58e8ca7f31e2c3a153bf879a342a087c10f2add32961c793be9633446c652410f87ae15840878b1908024fd42e593030a3a43d41ed875aa4870cd419489bea19b4a948665065a1ea1d6a618d28d29e5285e4648d9690f730c49218e4084a742b4156410f84a62c6450b956f068646a42b082a728ca0b1437983d707a21b943788545021e10043e6887b02fd285e50b956e98631014ab24a178076021c029805905ee435c1298b190ac20f5c37884010b9644bc5f2930308861c148bb87430eee083c5db804c93ff281450b897b144a30c44ff50438bde4af43f54d3ba0ca48ba4d3d0cd05591fae00389ce84a70d241c783271632019417b82f505d2562c10f83d707a2470c2009455054e172c98189a7257a001c69d93f929ea4eac15f89cf0f9a05ec11290430b2251340ff82530e0a1fac3a188350efa0e62ac5d1a92adf0f5c8e15565881a38caaa0c50d0395296652c8ae8a53b1afc7444b6f933255ba533c4cb21864e7c681499196de264494e8a6696df2dcc5b74a8fa0da513419a8590933b3d647a886331ead26664cc8a8f065e2672a9ac0070b0a467aa90cded0a35545671f8ead1f5e3d0c7bc81a50e423b12a7dcea7091e3e72622d2550a8a1f3462254f39b2e232499354f19eda3a7ca74c4911eb9036629f80d8a3df0db452f4a6393120db44ca4a5394a647bc570832f1391297652e8a6306da29d2a73c6df0dce2cf4a4442d38aa2199416954b19d163bb42438ef2a8f33d2c74e84871ea55196003949aa8b33d747b68e9f24f23cda13fc131260a09fc0134a29941a28a41b68a16a8af07a40e146e38dc643a2a2ad3b51ec551267bc8f431f5e20ec756543b97aa110aa07ce7b058d503671980311d414ed671c8ea7034a49629d5ca370fee001c2fc529d86722a02777d29d1ddd4e16829848f20954db63b39520a5ff157c39b9464a50335942a452599ee63cf47ce883b1d4d493623b8e60a4434eb426552118a363fba905c5352a690b1696e805725b6038416251cda57a436a8d9cd5b063942d62a190b4a2af00648ab51afa4a2160c47d4b1987ae2c628bfcf7d1f26101c7214211823608428becf4f1c5e101c7a5514585ae0d82844c5c518452dfe0808b7ea0ff122483f43a588920e9282bc341250130c61048c3087fb111c1fe5017810245fa41dc0351075235627c88d49ff314dc8a24ec58922539a6dfc6c92111369e9d58c6c8e171c2c81b40c5854a03125f3c2a524b10396152924c810703945f3407d810601f40134d65844a36fa114c58102fd08461088228998b0e249104c318c1a46ca5bdc18d29e52dd601f95148dc7171c37147df849e1f7a5b0c49526112c8e2209250963346ec00d91a895f306fc0dc8b748037006c15591ba95cf17cc84e89b50b09006e00d80810f1e16c432a90d70c36511c2004aad869a34524d3c349257a269a00dc08100360f6ca1f89a78692435c01d8ae72a320afa4aed05709fe28ca47ecfef0fc7415c511401ba37617cc2f6808121ae0f6ca1f803b15ce53ec86d8d5107ea2dec45f92c10d22006a22bc33b12b90e2e077817a866300dc618808684bf269ca58425d8bae2bcc8be41719ff250320b6d2ff15c20cc459641518cda568a040c17102da1afc12f920b04ba115c8d7808127f655fc192408182da1e3c12e84570caa05c435f825f241605449c180810716405c05c810301fe35921c5c17102da1afc3c7825f241619549fc9017064909762d8816da41605b48b1817102a205b405f80b91ab6097c22b8c9f064a)) (q (ReplayFast.packedGroup 6 0x254c1bb895e9fe3130c25894bc9fcf132c0f2948e9c2b0bec094907c96034544265495f92be0da44ab437186e20ddc5804a459c2a3f9c20d8a449c2b3fc480484031ff5274670a89d106e22702352c6930d4a15227f3cfed08123f9a942c20f0f86031a531cff11fda1084726498b94c6262a923c41b1ea926364c68b0f13920cec596492f8ef6548a22bc92f066a115a921d1e5018d12a60a184a8a3cb026414185d8a3b3018486d50038aaa400c1d451a3aa2225120fdc721104103be07781fa938f491ca7589d106d6271a574c0412265065e00f819694874d745214a5995d2490c52c4937816a02c449b517388063e428abc1c10195454e5f39136a2532cf436483c6a1af0dd4ab34d0b8796342a824c3bf00c540a612894cca01b110c07591e29f4344a47a84ecf8c6614aa73ac7490a91388e95e8322926302d405889309b3b189c6ce442ba57a10aa710c0810195367607682c8924f249c4a3833912852f4e5e98d9d04a2092c7114e1b8af24a1270ac37706d2271a6ccc17f0af61b2a0cbc01d032e2f7a6bbd2bd063d359e7bd8f5d053a38ca679c02f00dd31762b190fa988b1ce40bf4bf78aa215548064bd39cae368c1278e20975b07bc164468b82520b9a226c06d040e1132342c68b0a5a1a12591cb2323052e165fb813a969701041114b3f874a2d2a31fc4530c7d2c5e5ea91d896132f7c8f14b0381c24f0a541c5e515052be667990291fd1284e5ea843c9423127c28d428586c20d8c1428c20855327bc5088a130b1e0aa2579ca2316560dac58a4adba9ba0e649d98b6885530aa45848373167d2b26a458c2106bd16ce2d98a29165e0dcc581422795920db457d8a7f044e2b5a564ca5f15b6089c5644a1393de28442c78a1292ab113ca4e45b394520de41b58b168817544c4ac43fd92de0db44aa408787fa16cc043840a951f240451149fd88922d024fac68f2b41270e2f2807a90e315642d08d228c47183430589fc85a7359c55b8aa706f227d20b8c1711cda06a470a42a9942628720b8c1ab034a3b3a087c7370e623292081cd970881021e20e8e7480f702d4150405983da54c200dc3db0035015e34784ee8037043c00d80ff020605c43668037010e030402c84c905a6006c0878087017200dc03d817100b24a7426480c101fe040c082805722c638dc85c851b1b320aa40958c7917fa0bb62468c9a855351e47d094b1049a231202cc01b021e021c060817101fe040c03d810500ae00dc26483d10dca458c10f95350a3614ec02c8e37017204acada90eb15e60fdc6228623197613aa043c10f003603fc08181710d9a00dc04382ed09920aa4169c14f29aa51fc0fd8c9504de31e46508c6b05a631b2154c17105da1324043801b021e03fc081810500ae00dc26383d1175a088c72785990a721f3470e8e61044614dc15490eb2b0e4e9c16b94751ace2a6a176c087021e05c417684c928590bb60b88343010e006c08781030d9a00dc8b18bad04460ba429c94590992131c0668cf90552025c8a3838d29ca398454d42a9819a440ca14408782e2006c08780ff020601ec0828057006e02dc0438bad2b2a0aa4727812918b90aa688d9163010e0664193834305d21324198954f07f235dc0958e6118264a3497988d71bda0aa452e40878286009a00dc3d702e21324087803722ae006c0a788710382016663c9345191d006e02b810f006e021c02a81711386184c17683d7098e13248b1821f2622006c0878037010e014c02c915721ae2e1434883b518262f4ca1d8a8f1716323c57c4d9994a64e8a5c2c10f006e021c02980590b32393c2218af9151e3fbc5298f50938705c417683d70992043c01b808726221bac00d810f03320ba492c83f915f23fbc43acb53089e258a1fccc79058b2ff4656883b18d50ace90282e685530acc55a405782e2043c01b8057010e03fc081810507f238dc26483d1138621d496d82c5254a0aa48568c129387043c01b8057010e040c07f92dd1c6e02e4060810513860a9416249c3861e2e146cc95a487f305c4087803700ae021c07f8103020a020496e84c9098e0f444e192db058a454c95285350a7e38741fc91711825270e70d810f006e015c04380ff0206041404092dd138621d431c86bf20921e2c37a93891825412628d853a9c370d0c8b94b458ede516a441cd09099505c670d817100f6220c5a288bf1e96043c08180ff18da07ec0828f510c723ed270dc883021e05c407f810300f60e3c0fd8e37021e05c407f838f00f6041401b89c320912d161a48883021e05c407f810300f6041401b838f03f638dc01386390f860c4c6098e1b0a752aae01a91a2825304a49f44a1b810217fa441c10f02e201ec0828b451436220c71b80b9006e3a2457a876f0d8e479415287f6943705c40878b45017203fc081807b020a00dc1a4838f2a3238dc5c28aab1436304a555d163021d286e87c83d1121927e64fc8a1b1555420e97f85fe968b05c403d8b45021e0414824c10f19f218e48b18c129c3702043f585fe968b043c07f8103020a00dc05b8b45174a009c88d817b025231765d682fa968b0d241c789c2937347d46b6417182e2043c01b8087168a26e45d2c38f117e31b25a2c171021e00dc0438349071e26e69888871806e06d40dd804c82e30f5c438810f02e2220e45f9163274505c60878037010e) (q (ReplayFast.packedGroup 6 0x5504a478063157207a427b86cd098e495423984310cb21adc8bf8f8f0ada153c341824f0b251fe67f785132b6634ec77e917f25da3e3c2488dcf049e3bb2236c73b0e6a116422385db044a35941379179188219bc21884cb08da144c0cc948f0ff225148b0896b0b1e3e3a3fcd161276626bc3fc8a7b00da277a4d7c9af00da292a5f0c715084a29c45f08af30332523c4b1806d13a92f867b68f691b9a3cdc7af866100962f82780d303080134ee80d8f6d1ed237347878f371dd63d7c7b0854f1e02084c330856d211108ee17b82f50ac208ec8e4948d08674c0ca4d949c847711f417482f5042e13241a482fd206a0b8c2b0823b0bf24c0c38782a91f1d08ee10b823b09920d241c782e90ac217bc95e843307ba4fa48e5908b0a1251244e744338ac2085c26483490bde4af4174916d041e11f417a82fd047640d4171838f08b210cc8e58431139e060ca478efd12fa01b449c4433871e0c3c21987350e76359481b4433894a48d4771843285c73db474f8f691eba3cdc2a78d3b075108ee10b84c9069208742b091b705c608ec98b54bd86824c62a58c0af2ae1397667f8e5ca62f116498b549d88024a5e94b8458a393143c0e5508ba11647247cb508ba11638cc2078e38a91f36c46e78dc91076376aa46c1ef03ce070a171d57505c5522e4ed8392947305140a5948c85870b0c46d82c10ede1da448a8125147151ae48a90a485c7236c16081f505c624524bcc8a71a9125561af81ed12f111264aa8961089225aaa2dc96f089e2daa8e5c9a7064918a6314817e81cf039c8e5545980b6110a81bc22504de17dc8bc8d6d251a090c81b85090a1e065aa24c43524b94fa68b5957ea76f04a446548898ebe22229cdc6b518c14b269648348a30b461492e53899aca45e2951c63d0aae4a8a9c1c1bd036e05ea314cd650c5119ce39a86732a894e0697a85b2a0870e3c2fb9042a6eb0294301535da6924c0c72f43bd896a12bc1de867922f14a7e3a491148c47188c9f9528d8bee499e6b687429cbb356c19244d189a21bfa4dcc7691371105e72e8417083a404a915c66f229527ce28084ff13e548865958a2306f22d5a8f7ca7f23de29928d2d2f512160d841af8673273545162c7863a89e713cc2808a2ca243062c27444f7a4420d2227ad3cf25ea13dc51984f514592eb6385835f1cf62eb283fc0152a553b8e0978ee281ef02bc07b46938d261cc42bd91788ee71d9c3b7877322e92fce2e58bf297e32fc49824edb8a26021a387c70f22893b46112826f037e06e45ef8b489d07174c8754e73837633aa5a4c1bf03722d22731d1211bfa10846d247198e32411476d84851da1397e65d84ee9c334e345224a359c323a0c51a8e729cbb397472f840f1cc5417600e932e9b334bd493390ad1b313bee9468bd29b33065446482dd24552cb659693b697a7252c05789f6965b2cb459c837b14312cb61bb837514652bbe1968a0095cf0fbc0134a9787d2144a52bcd6d0e8126063c6905d0ca525e667f835f03de469a4a7c94f130225e24a7c3752349250e36a854f20fd250625a8d9892533d2c717841d1ea9249e1f6954888af115c493466d87aa470a215caef06562cb2199c33306722b82197c4b114ad043e4a1842b0f1e0cbcac386bf0dea19b408789292aba0f2457349298856250c19795870f1e1afc37a866d0ac62772087d5870f1e1afc37a866d29f2569c2af89b50a92043c6c9432f928610ac3c7956d29ee195419785f30bda3bec1e48544865f250c2158267125253dc5b780812ab24a7c19749298f1e55b432a94f704ce0f242b0916322fa15142e58efa886710cc0bd432f97a602c4494833512820cbc4a749a993522a5c55743978f060e5a9abc3771521407680e89a2a1672b0459c89c186d22c824c0c377130124ae4958335065e2b62495c9c1065226ca494c92b065224a2812c8c90a214076554832b1525250e2d8842a928325044a14c639eda3dac38f8f669863404c80e84052049269e0fa821d2ac510ae618842b18c519d620f8dfa885710ac61885b5117e269c2ce85a70c86191c2f6909d29fa4af465286752165269e2158c31117e16742d383d5079e1ffc64f8323063e07d416d9015136a15244d388bf064605748f2803f1d113ae6049946a885710ac6188c6384ce1472215c5b518c6191c2ac86430c9230c42ce8eb9117e10ac47394fd1fe7172c200442b8b9a10ac04d4eb9a2c6318e61885b50b4e0f5464f90fb04be088c00b873f117e0c8c18f81f505ae343a1fec3fd12b130c675c8ff318624fd4223845126ae17d46d5826701023d2c71782a711ce101c63153579fe630c49fa83c91b56099c3158f4b1b963d5c7178f4d0aa200ac9ba80b1148130c67f9826718613fce75c86491fe64fd296bce2f1e1a0a5c7a44ff38b6a30c68b18eb88147028c6184eb9a27e3ae4133865108a2111c96991591b5602045f388e727c20f7c04c83f50a4a318a761c1c123f93ae61ea93a2943b3fcc75c92d71d8525d64ba8a0312f20ccc50e5345813a0fda631c94514fa292c5368a6512221f8463152ff863e0c7495e81f50b96558a96ec1f52ac54b6e1bd837526ad4a7e1249162a52702740bd4e598ce21dec17d4a6394c6396420e841f2011396672c841b1ca94a3605880b51271454690292f529053fee89e92f52b41257e250851a92a7) (ReplayFast.packedGroup 6 0x25e68c2808689f713ec4fb4941825a250406c8ae892830f544a04949815e25224a0c12d01b2482c96684590ac2535c10c82f527ba45c42e591b7128211641eb83c916ee37e4133801f028e532412349418432050c5bb44f58b9a4ff4914412d81b213d4ad6812d24164b342ff856105d236dc8d491630bfa4f748b890ab002a172c20083c908b24a5c2129555291a090c4748d3a8d83337c065924b05cd040e0818d9c89eb04b413080d9025a1584a6b85cb05d24f7410c8263068225041ee84f50196100227ac5cb259a17fc0cc9259089213d43f383ed0d8255a24a0c0d9025a4b342b094d70b960ba49ee82190682482c2ff8459252e2ddc0f781f503f2337c09992350e7643048aa46c18e761cd44a089ce825b03642b085fd0b9604b48b1851d22f904b612480d90ac217f42e592cd025a320c1ea83cf14263b1c2248dd31efe3a9c7ce8f73005a30fc24891070c7904b606c85610bfa172c2ff8715259a04b41eb83d114263b1c2249196888b3fdc7f484071ca104b606c82fb0d82032c10c85610bfa172c9ee920b259a083c4bc812d08b20f7462b84c3077e12bca2b8eda825b2ddc0968445025203b4a094445872207e422284f492f308642b085fd0b964f7490592cd0bfe0e3c16c8b7708b211241ee8979096a130ca7784af139e53ac8e5497992f208cc1334b77a9fa039c94b46c181b217fc2b09171249617f42e593dd05f64b3436082e7260a061466f83d30386072ca4684cb03d2273c94b84b507b91b062b085fd0b9617fc96f93dd259a0e3c16c86c10996220c36483c9139e14ea380c70122062f924bcc459225922dea9b9200857b0af49e1470197e64a4c5f246c18a1e35e2219c94b089e2af206cc23b01b10b0e36a8bbe81b325e421981490286342c2fb821705560a9c177801b01b2245416190a5037a502206cc217116e342c4bc843305de0aac0a680d916ee0ef629f86c3280103665d280d90e02006c26583bd280e1b0486183dd24ba22fc21889cf125122de10b843305de0a9c15589791a161c540a68199052a4ffc45b8b769ff3245473d90a4916f4ffc45f89e512523d247ad8f4b070233d42ab882b1ea622dc242906e9a1710cc4bc814d042e158415582ef2606132c8618b77917e45f2219c9790332085c17d82ab039610cc38a91c92a821cec39a890b289240d4730898d1d3a3d6c7ab95991ea510ce4bc82ab291a158421943e387c63d8a5b3cf531e923c347a791251e692d9693d883c94930f3c13347738ebe1dca4f9ca3109f62d924c2c9f30fc5111622c8d0b277e111498c826692f30aac2b08217047608744bc82fb130a4d245bb8a490036147474e8f491c5e3d5c0d282a913e20b5c1208daa949342d47fc82d916cd26164bc82a70556158410b823b0e2a2e9428e8e9d1e923d6c7178031034a26147ab854f10423d4c7178f491e9645f4248841d211a2bcc2498f54930b16e49f18575276925e6155856112f24c0c4af923492f30bbc10e82a70556158410b823b0e2a006c6fc89330a3a3d6c7ab8f3513ca3d2c7a9854f090a4dc484d906e92ef2614526833914910b0e161897922d650ac1ee41678496059a499cba522da16e48b593e30aea0c7c4e788bf1eaa3d2471789e51b9606ac4f6893300da25da846d2f517e644f2777c9ef14fe4d4c7b34b679cf63bba1e0c4491ea108de1e0823700c5255e95e908c927b1e1431b49358a0a2d9a1b5d4bb126a255c1b5893c89eb07e43bb87e6830f13d491040a5830e0292a08d2052821150665c90a50a82031aa83c24f1d153fe62fc9349216a3fe4a83917aa9f753ec7cb55118e162b2411e854881d7110492880eaa9fb039c5ea87e6a9f3375407a8e3ca9d7139c274823d0d1d1fe6989818b0ff112067ce8f9709023e52a6acf471f4a3c7c8928f92a99738c42098f5ca97b0d1c00d549d81ce110aa2bc68f1cbd08ee11d938984c2006a042c08500351a4e39b8692a6db0b5c9b68360832f065c12142e591b60b948b0531789324c225b3c4fb16cd08ee9c4823b0de64c5c5bb49a7854e269c15f54498ab244549f185750e92332ca2b53e9a1e252329c4d3170bde08ec2ac82ab27120e3c1a192bd27c64ed64e783d521154e2698b8c1b04754c9ea9b9326a62f098c11d51cb89e63e5a5c2cb8500e5458648a82c0a1134c0c94b497f829225fa81bce311eba101c7b0501b80da523a780cf751efa12047bb4eeda95647f276ed1b71b2e5552241d4950906532a51cd05f14724b92620c7eb0e761dca11dc2a704752a3e9c1907e90eb1cc439b8695271112a6112826f0951188ea5e925084770aac11d44f389e62a3a11dc23b20be0bd489182170ac250542ed83272756188c62088750a2d188e8918573021a188c0c18a188c47111c0c18a2f08a6188a620d0430fd61b941a44be1a60648d24b5c4851ec921d62b0934926063b7461e423b85ee08ea075c43f087a03ac9f347f9a2964c4c29f8c3c88eb12bc23b446da6320f721c5cbdf061e0e2a11dc23b08da0f745c082e905ea11d42b08f008347258c03681a288eb4ed422483b710ea39847f787f92a8211d4011952f08011fe643a8fef0a2656cc200446d85ea1584236934929364c0c94b81ef291a164e76e923488db08ec17a8459236e10941e4821d05d2085c38a916d17c239847f7873508da1fe40cc948d00b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d921c9c21712be006c087822504de006c07d849f0992257c2f6855f054e0bc48b1821d294226144649511072526162648eef13c2442a1b6c4f916660db458d495f85ee03ea49ad31702651c26a8693091cbd068e49a8a3309f228b207dc1a301f617d406c45f3844a09bc32586451b0e232a26ec35f19fe3082114c2411fc2447c11440fb9a7603ec2f68c1900350c2e3f185b31ecd03ee69d80fb0b3a427432183cf0c8e192410e85ed1832458c15385f303460c2c1c792bd194a0b6c33787091a06132c26e940114262e5469a44dd871e34ec2f985ed194a1c2460c916305ea4d0c28b948d202a0dae92e84008617386c1a4810e81f7068c69d85ed183203ec153830b25ea0a54385909d0aca1374288916306d5244692e92348def094449444dda5ea0e341a5916309864ce445f83932b06481497c8cdd08a23fa47a58f0d1e9e3d6c7a9900f18a90e4e45f93390986083c28b8701009e552c7aa404f8a2e3d544b7934f00da013c6d1430b81f634ec2f68c1922c6068c18583932672494a20bc51b130a1bda1c9c51b06d722fc1a48928861703ec69d85ed1832458c153830b029a4ce4a4682fb021e46e4991430b9a7603ec10e85ed1832458c15385f3034622fc1a4810f210e0f74325864512520d24087908709961dcc288836b1b4e0c2a1b5c4cb117e0d243b98945021e3e8411290870c961914137830ba2ea137426c8c5681f708741538d3b0bda17cc95e80fb05ae544472e40fb9a7603ec18583930bda30648b1836b279e105a1b5cf671b660daa1c9c1a31a7617b460c916301f617cc1c9830b12220e3c325864526863294252871309c2257a185c1a31a7617cc2f682a7043a03ec4888c1922c60e4c26192bd0a2e27141ee91af134e0afc087951906160faca2a840b29822e024e2c5170c961914652928312bf4f3c81b49119832458c17a895f11fa41ac4f0892891fb4f3c7b346f793de3d9a1c9c3930a3623f40c18f671fde28a21c9c2f5025b0bbc9ff40fb9a7617cc2f692bd071e30648b182a70346176c096814d0986528486a8059291a13c415f91b9235e0f7480a84470c96191465286f70e2639641938d63224a529486394a31222433c4ed80fb07260db44e2512592b20ff4a4590c69ac7431c52f8a7914da4754532412d8be617b495e821d1832458c153812d05d20bbc16d82d9021e427411e8583004e358c265412d8be617b495e838f1832458c15384cb025a13dc0b082f5291a072c8dc851124a20f74260864b0c8a13648ba496f92d213e44b7495d92ba1f8a883c96308962d0284dc20713953e7e0bf8585197536cea7c8f969b0f08d47704d6383960164996904e9a77068c06c4983a9aa3db22cbcf9f090a3eaa0d1c4c90346165c37dc5f50475068e0d1909b1306165c8b182e903963fbc3f181830d6f34ec7d542278fc63d9a0d1d09b1306358c2f685f30f1e16c400d85970d9a361c28d81990686068c0ee8cdd0caa0f7432c8d8f272a186c84382e924b2468c2058db3044e1ada0d1c5971ac6426c4c1864505561e3c2f985ed21ea1bec28d81991b0e006c0e181e902fe17441748e6114e2523c0d18330a1370bd42cb4d638476165a658cb5109f22d5a4c1c3470b2f0aac2cb909b0bde48342d091090bee131c1ea898305f64f3416d910693071e2c94685f70bde43d402082ef0cf237e48bb849a8b2f32c42cb82fb098e11dc10b9163130625060e58940996332c42cb821722c6422a658c3d51afe358c2cb821722c615840209125229a41fca3f8cb117cb2f9491a512587aa166483c90888b2f358c2cb51078b6e56c49fa4d638be617b42d890f52581165e2888d870b2e358c2ac935d098e44926b1c597220e146c2888d7f098e358c892c47705f5165e28d8d870a224d2485a91070b2e15642638eda8b2f35fc26385971ac5441e2b09302938f271c036836aa1ab142ca5050c1a836457a84dcd7f1fee4fe2846c3dd24a2043a827d48d014903be8a680ef029d2c660e5907902862c627fdd4e7268d284639e855f2606507450885112692361c85a870d167a425476d81e925613fde2f7873b2b15315e62b84c09d6f0e3c75b4ce78bd6339a3b1c76325210b0e12682c29fd342b48a84fe7a15a3fea21dc18b08753c9631295ba9e2b0d0c94e46738532496a2e8c5c90ce50af62e882bc9b0b08346c2487d8bde21f276dccbb209d34f608393d69a6f34f469b4d05871a341276cc1ed1db1308e1ce8c229d6f1e34a5b4e51aaba194271cd18b288136266c490d496fb1c445be45e7873a179a708c78b2a8536dea4b86508c130b7c14246078c0e182444247f98ff214e48a54d798796018a69dcf771d5620ec7a04975a5b625d24b5c96b1eb9342e1dd949c99ab33547b14173867605ca23ac49708e9335671c82971e29315e0f681f526e9284e95e8a1297e73fbc4a04a0d86d228320d5c1a7035606a47084b77858e49d40f791489283060c511414b9cb63f9414b8f24828b052c0a280268903071c0c2818b08f5069e75b8fdf034e392a222c121098104b6a3990c303da3f9a06cc12d01b22ba44a0812d01b2535c2e58219088a032c240808694274b7419044819bf2128466a907f0d1e05da222d4d70b9615848b882f504320bbc2ff92cd029a050c96f84cb29fa457425390c3089211141f1848128c511160e0880f0889) (ReplayFast.packedGroup 6 0x4fbc8f7833081db0ba410e82bf05ea0f5401487ff079e161c264834904aa354430d9557202a03b4a4e825d03de079c600954f07f909561a482e9043a327c193854103324964205896d0f0e276c1cc88330fd20954112832503ca45a4a8c454187fa0a948e143fd843a0ab406383ed8132304a15fc4c90052194422883c9057e51ec8b3847d05ea0ba41a482fd0b0a0a941b091ef1b9a3d7401782e2857f51ec8b38651088e4b4c10f821d05ea0ba41a482bf1c820a941b083ed07be11c487580990a82490ca8c8199064a523c198822507fa26bc03682b713a50fb61c393cf0332477ca4786b712de01b41b689e2857f0d248ac8493057e0c3c1f6858590f60ab215fd47b25a6124c7c686790b0a0d2415f85492a324794141c2830559139e6f4841b1bc90fb694281bf03721f0c5ef9364872737f46fb840d1b4903a639e80d8805300a413080e8858b032c0df8cea83bb2b0c13840e981d20772142c5cb08790776014834705ee0362074c029068e03a401481dd0be216d417b82f504ae0ba41c9828507ba36dca1f90f70cf10a163c685f107261d0c2f58645099647d42cd87731c2631e497b851303320b12074c02903ba1e3492286a90be217ac2da804f0432095c17483930e863e34287850901960fb416380e905090fb692e93fd11d240da1c9c7670ed2453c66e41dd805216d40ee875d0c960e4c1ee8029099612bc60c85cb1ae614ea1c9c2f5005216d40ee864b07ba00a42b08c1904320ba42e5853b0b96013c6c98d7524e2130c2498393078e4a44200439387760fb4064839283bb013c6ba80290b6a139c2b081dc89cf0bd43898645005216d4265804f1aea364c01482f70ac230641749271211e172c2738fef246a032c0cc88b90661139e60c85cb05ee0f242738b3d0bce31e45fe84911959139e3b384e690eb540c2e5931507e91c4e1e4804f005216d426182f50e25214e065803d1ce51c4e3228d751b260d043658713183217242e58b3d199613b40f48c9b038e068a389cd931aea0d04365847d0c8a127c2f3c56105d230648aa8c6b0b7631e46508bfd195a31fc10a86610bcd139e7f8851a805300a437980290dd6139a311c48b08fe3e92273c04f09ce00a400d84c907ba188c17a916310e9188e37886e50d9a1c4c38a82f50c46214c63c8cad23222ff2429d3eb139d1c4e37885ff0c471584429865489cf00a426484c70e261c5400d8623009e0d0c2b082f505d2458c89980150032139a43ac1cb17e5139e81a92cd241617f48a382450b96139a389c5d10c47114432280290d9a188c38a887518f232b48c8871290eb17ac2f890f50f1e273c0bf870507e2458c91a46238052006c3c7804f09921b94311826f18f232b45c88ca1049e29c4248871385ea2ff2311cb3d2459021e5f1853a80530bdc06c86230052013c2e3855f20021802014c6230052021c3c686950caa16747094285850a49d2311c01b010e188c2ce86431d6e0d22311c0870be21e3401483dd297e36dc32a862306923af416d815d0e25214e89982e9002a1c4a043c01b010e0f3c4298087005221d41a4838f0c86191c02792990b9a172c59e88e7087a0c4c200853b25222d2243ac0870052013c94c80cb1fe5214e04386470c86214c027929890a7089413785cd167a0c4470d45ed89021292043c029010e0f7402785ed0691021e4298029009e032c2b086010b96021a429c34900520f7402788530bdb35d46c9838f226615848b182e905ea0054694860124e20164a4685cb17da17b41e3875f1ac253ba429c04f005235d46c991330ac2005469486010b96172428d83dd0986124c1e388d10a2d1c4e63384af27d917b61c78d932266158400a91290c01174602785fe8053458c0144547929601b44d140298a8e00a402792cd2416036439e8be32469151e01484510c8a013c1a485f10bd61e341c792bd194a4554382891089cf398453890371f1e45fc976854f09ce0694a478821049e3bca273cd9f049e387a014c04f0bfe013c899801707ae0f54228864b0c8a44bc91a804f0ac2180417485cd215644cc00b912f1b260bdc014801505ea0d241c7915509ce0c4447344e785fa090c9d684cb08fa0b8c8bf92ed060e254c58580b11c6620ec71643079296268c52094b12035060e00a801f1a1503ee6b28246809f085c02780fb05f21cf415581830bea08ec0e5801b054e17bc2af869d10ea0bc46bb916d126622fc6d589e513d90bb67ae8e9f091a3d9a027c0fb05f2013a0c3c153060d013e027818701f60aac9a38ffb098e1b7c3738a1118f22ff417689408727515c28b8059209e2612027c2ab01f6127c02781870abe4c0c043404f8556085c07d86a307ae127c24a86970726061c2af94a12692526c98185f9211249c427385c903de0d94777851d009d0e4e11d818781f6257c1c981870b6a16c43238643125e0e441c78853082f0f6c0874187842e03ec17c801b12be043c112826f072617b407d855f0a8e43d4348956d118e061c15382f122c6560c0e580590ba20c8420b84e1a182556220bcf4928f222e20c3c51b0abe0a9c1789163043a269c47984170e26061c47e84e1120a284ca0d48f3919233fc5f241878a3623f43f1818711e5269e28d895d1ea9151e087822504de157c356950d179a151c84683dd054e087479991b8847b08f47444985a236)) (q (ReplayFast.packedGroup 6 0x58422983c709ee11f412e82e30fd227ec4fc8b1b0b1e0772187c3090552001c18782e9000e1fdc82f914922760092187c03f295d0aa658b834905fa0c241748453061e417c43d808106be151c1548cf2861f2c5c1a48081014e041c01f80cd2852025c04a830f06be4cdca4c82a91635161652f8a6d1496216c53c4309861216122d9cb1706910e1e4ed905520763b4c7de8f31073e17145564309962e0d241c383c906110e1e58b8349017202fca8c93c5020e040404082a5135e130c1e488d11a0604ac7718d3d09b616cc1c349af962e0d2405c80bf2a320f2415293c505fa02fc229829501022344265847d04ba0b8c3f48b1b16f20aa446687150e8e26bc41e88430926287c08a8801113e53543bc906f1e7d0c2616c8309233933cea7882e385c63d7401a8e9e97e701c48a08d2497531d7ca9e428b851e0a2c2ea93629743390c20f8f7c839308340e4814302922ea258bc2f504c605da54ece81208e101c82d49e78bfa172c58b46b7a59a0b9a31ac375289913ee10691dd03850b7601182dd265d0f4e040823a83ff2a245588abb09f6216c54e41818102279a0bbc2570302029c01f81770bb60aac2b08341068e0ba480b93db07a649bc9fd88d70d6e2fb48e288ed285207fc474808101e23d8c7758dcd1eda3da474f8911289a00b45d0863505452fb604081d10a1e17fa35bc18102ee0aac17482570ac2405c1a0834707a649bc9fd803f1ac2471493780810bfe14ec5f984ca87a70aac2b0901727b6364401f8249211e1adc04092cd0bfe041c0808bed07a6143c24083c91a1d2fb6a1480cd19f2440c25c89cf19e6129235bc561055602042fe85cb0b924b3480b93db0bb600fc35b8bed03da44d488d4bed816e02042ff93c503a2180c5ca46b7820e111c040942919f233fc35b89ff21ae2a6a35bc1ed17da3fba0bbc18104ae092410b82e902ee49bc6b18d3b08fa49bc85480f10d6e34226b1c21704ae03849ed936b0ed248fa69dc17727f649bc1748217068e060401f8d3b1ac302dc685c3dd0996443c1df936482ef0ba410d8217030200fc12b82491a1605da687c0b72262180ca334d0b8202342c23e80f10d6e27120bbc18102020ba410d8217007e095c0bb8d0b812e343c06681891c724f6c46b4177830200fc1a08347042e0ba4124825719fe342c596958302ee3fbc45c4d0b8e8e05de9e493c5020e342c9e48cf9238a144c679817699ff53c467f46b78fd22c6c35b8d6f04b934ee8e28c129a1334247b14d2981be038ca9f94f49a1702dc30184ca9a1341d47b48e9f1dd637347b6802d174133fe07889c499e74aaca599428999712cc70e4bed8a2605dc259909483030604040823b0bfe02040c0823b0ac22fb451c847d20be095c12480f1241645c44e28d6d06ca23a264fc72319a23ec263fcfa90e423eaa62bd585155d06065f68c5701e2092423e8257138a28e482f82e9004a0604900835f11d1315e156810d18ab4ab40124c21805600c46d8422b8ada08aa600cda1265237a25f6d05f25ca02041a3821704362fb42ff901720be020426585fd0b9648d45f9c9cf0a2612c40bb4bed97da02043c88e771c812fb69bb810d0e8e132c1e48e770a261d7c26084d700492f96950902497533aec9c14b95a59a482c8954a3b8182448a2d9c7470b650e4e51d83928b0b114c2c244e5a54e2da2050c431014213946654b818e7a3fda5b2cead2a0e36c22d9c2a9188616ca58dcf1b1f5e3d0c7bc8fad1d5a12443394b0b9d3e3d942438f5c95df34248614acb807e50a2564cf671eba100c7b04ac39fba3f942428fd694c32b2c9bf8bd4945302841fa44e589ca0fda509cd6d27f128461ba836915dd27be3b984c093db51a4517425d84ba37624f0cb7913b7276c829855320a1276e2a6854f20a927166e68eeb00923d746e683051ed11c2e855870a935f1d1c8b685091a790b36679802f0599269e01f80cc930b511417d496f863a0c842c091aa92bf08ec89944df89be56824a0cb6511991e762ab879c884310847378e8708363a12210c42120a2107483444218842107c82545fb8ece1d742fd44fb89f62aea499c5ff2416499a385c70b0a9124be71b937692232ea455e48fd8eda1d02084ce37021123ce3e2886f23c24eec968436d93b60db4103895891a30d7c0f781ed2156087c564951100c51ffe53d85e114fd1fa67be8f111e7219cc7bd471383ea04cc07346b79dce3bdc77c86731dc9179e7b38fab1f523d043398f188a8f3eb4a8a8f688a83026492b438b9eba3dac20f8e30864b356c1c5832487fb00fc063436d93b6272a198c36906ee298215ac40f1ef503b619885b5056a03b4a3842b5856a00a48e14331856a00a43284307aa0239c215ac2e905ea0f541eb84c301da00a4813915928f60ad4065803f19be4a445f380c90332560c04c83070682058c16292a906621adc1b690b2860f032c5f3958303320cc4a47830712a6274403691ee860f151c51e42b580520ba417a83d708a203b415a834110f61cfc18342b580520f54a3d82e905ea114422380ed2672095c01283df01461cfc1b088e7204e0ff40cc8ab1151251dc198940b05690ff65968efb1c610afe4e389ee84bb37046e68ddb0ce6372212acf31011639c2076c02901da0f5c8dd40ed842e0afc1ea906700521ffc26482f505d203b41a485410332) (q (ReplayFast.packedGroup 6 0x1584186c08113cd07e6040858503f21cec28780850ae60c341a486d719c2099c8b885fd27ba161c870959109ea23a46398b3d074e1abc488906d289a242459f43a7810a13d447483a689eb0e3489e81e303da2b2c82f43a787aa3d8a1a4c085162e0e344748c72861b02042c2830d06271324ad6430d899207e42c283a70a1e0d2400387cb05fa0e3c4e7830d062613d49b682e388fa128447482e2874f0204905847d010a03c426491150a3a36ac7a68f571b960e9c7a5458583f21cec39a8085042e132452483dd088e1cd439d821707a617dc2f784c914921424278808508a6458c153937720be4cd4711913d117e36ac2c24a49810a020494f9163282907e60fc8a491b4d2cfea268b3f16d129260428a489b4f0f243a5c0852b2507e604081f9079208ecac441f9810a2c5c0f481f90e9536865838b16999304a418a8cc9004d366e0c8913c86630cc451e43bd85b60ef24fcc9f90b21361e39087f09aef15640278b4b0b6a16dc06c49db8d3a276c85c4d6f8b4642e26b1c69d0f1639f22e3c73d093e34cc6ba8d930b8e4cfc6a4c55f1a4a231a5a4d2911692032a69dcd250e8618024b6c96d08160cdc8d14d258b923bfa689c24f00e12e9e2488ba69a17125c8a54d09807237e25fbc6bf27092e961a18b42957302040274a578a9608ea4f4c4d71b2d209e1308b168fe343bc1a687f1104e0e024a0d24f004627a247ecfad1bb225047c248e19f4e37544a08f82911b491c7a5464d88b214941fa44ad8792299a1e0c25900350a0e5eb802483ef4a5c60940cf87a2099a051c0c11691013614181f7019e0bec39987390d2a087c10b850f00c61bec85c84cb218622fc636804d1aca421c256956b0a920f74446919904fa3522026c0630df642e410b80cf0506143c26590c3117e013415680a3150d013603186fb2172085c06782830a1e132c86188bf03ee23f410e850d018202ec0dc81bf1af60134685929527c1033e141850d0a1e242c47082f10506143c0fb80630df642e49e884fb0996033c47e878d06121932067c4cb11fa0c24a5480cf01820f0247ed1b100b1238610b80630df642e428e4283842e07dcaad86fb24921d1c03190b903320bc419088bf1e6a3d2c74e8f5502362fdc2468aaa83ef1bec0fb82f90e8d07de10b814903ee070428680630df642e417c82ef09f61cb46b741f78df6070414186fb0382018c85c814d0a1a23840fb8217003507de26583dd076e07da470c0630df6409c1eb90730292050c22c80e70df607041e482ad05f24f4468946fb809e021469d42939cf60a4a35cc747270641ec47e45ada7a2510a2d1c78b0b4616b452b4063842e018a07cc36d01f11176013823305cd061604290d880c7018c060804f030a0be422e41859a12018c061845d0d72156c05d86e907aa2d749f185b91a1e0f6c1e7955b030a071c0f38443282d1ae617b869d174913ee3af957a88bb018c68489db21c62d7487383d51825018e2ae80630a1e5282031c3db1a4a342403185770b72467c1e584fb009d018e69280592a82342410e86fb05e2242c03185b90aea4afa031c059291a072c22e806322364b940278d6288bb1e2c2bc845d233e35b4470804f0d721faa37dcd09157245ac2bc869d233e1bec17d4ab983960164a468d0900c62ae40f48d6105f635dc96485b89aef1bcc17d4d618e721ccc34e87490b71349617c8d0905ea0bbc6928d610a1a358c5ae916b1aee35be45f82ad1b2e45f26b1d1091bd9358600d8d3ba0e6013a692c74720f2006c918804e9a1f1ce4399877b1ce934262d3859d1a124e642a44d098c2e0f54935471384c61c4a0c2c1ef030a469a67fc217117d2fae75a84051d65188e665817a8b2f3c043118596975b505458b412182424f125bbd58d21092bbe6f48ddd0e4237aa46dc50115690d6e1d08bea85cb130c57740ed810203b216fc56105be508493a42df85ca010401d856119fe043c16f8bad05f64d9c34a8e7b16ed0b7e172803b19fe043c02085611a120bc416f88db26ce0d6c9fc80d89a13342416f95ae9a132eb417d873d26cd33fe2b082e90b662eb2172c56105ca173467f861d0bf933fe2b082e50b9a44cc8ad818d05ba452460c4cf38ac2458c01f8cff19e64f642e680970e0e18243e580c88c1308bc11886090a9133fe01f856119fe32e42ff8081019133fe30e93f099e700fc2b0958119be5084a35469989b21a62630c5eb0be2255a5d9c5e122892e16330811b1e052c6e19a8398955f0824359833918c1134619c84d09507172c84c4a43a3e228ee00d810c943f006c08849f9810241b419a944c93b744246cd42778b8609da4d7c53b2682422a468c339155d216e2c486828fd302148f5471384b60994087462997662fc22e2c2a7247516ce153856122e2152e04080288a8f4c64a2c824689ef00b45c2431183de1c4a187c4071ba106be10180af035d0aa65418a4283bb0774154912286134fdc26542a9855207741068b17010202f408080b70b66356c9e28d7b0dde062c88d874706121e4487d8537223a0c3c1e4945c861f020418884530c510c2611c936a855328ec0eecb1706120aa42d982fd061e077482f93a105d21d1ca76873f08a60094a5a95b30a122a6c17141dd85d20c249558107010216cc58b830f05fa0aa43a380f121f600fc07285350a9650a49e494d32b3a) (ReplayFast.packedGroup 6 0x144a52ec29713ed184e1a1861294a319cc7474a4d843e3fe2524c911010210f2090c12127a9287e08d866126a927f6287850d121527ce08d8661212127ae39c851a8243048c0908c2a934b06fc6658d7a8303060404089a4929f02044a749e7887e46aa0fcc73d03f126162a88b989307082458d485389f2214a4b9c6c3292125ae27c8b7e92ab0aac67942bb85763812343c6870b8b02042e248718b6221c2197c32f283d253e2e293aa928f040469b493f929e25ca499c0c1039124c635f8b8c921324c44fb80af127d234e02785fc8ff327f45a942dd82be519a0d5c02305ba452499741a78356069c72a81a51d7d1f2e04294148f87168465547b18d5205da095d30b09ae150c94a8479192604aa34fd0e50d3d18e6042804e806f00dc9c644f580964c7497444ed819638c202fc22504de4c4402d805f1af50dae3c6924509da16d427a865528620daa27ac6a90f1a49142f580810be200a4276864507ae043c27a87430e0a520c91a44f5844a09bc25087351cb24a02276c4f5010217d4065850f0be217ac3c686390c3213b231cc4c30bea020401e80cb0a1e4a4466f85f10bd61e349a180290a9218e423d86a9094918e63c6870525be359431c810e8e9b005c04c94568da33b0ca5591568cf3309c5fe44ed8d4a34ea1f6d0c31dc249b20ddc66b199500f604a80cb012a0be401e81bb1aee0f541f644dd98c6327c63f43ed87da03220ddc03d03760254064425d82ba0c720ddc4f9012a0be417a82ef038206d40dd814d09da19e43e180990126235c85484dd04ce458c5a587470a72332c2cb8ac914ba1d3412e82511b551376276809509f20be417a82ef038206d40dd814d0cf21b443e18099012642a43d8853f2416332c3a3912109b91ec6276801d0eda025427c82f905ea0bbc0e081b50376053433c86d1013242a401e92bb048e430c3fc84cb142617fc26e477f883645ca368c01d021e1b443b6c5350436090a368c01d021e1dfc3e1809921f61b441e4876c8eff1e3c8c4476d899612cc681880f20211b464548b008cf306d40a181bb038213e41eb85270c7214ea2f3c9d1276113b604a81bb09f206d4878817b028605340e082ef05ea0be401e8cf30bce1b44013946b01321dbc3b486250c421664276867909664c4a33cc6790a92086c2cb898d1489179e5ef921715d6456a2c2c41b1ecd13762cb8cb10bcd025610b809489533d9c7a0834d1e310afe22c8c12812b161401e82a505ea087c177809509ba12a400d8f491b960afc15582f905ea0bbc04a803d09521d1c27d872d0ecb12848a64585807a0bd417780950952147435f872d0992453226ed0ab2a223e22254c03d017612a48d94095843e0aac17c82a5012a0bd4177876509ba1d1c2508eec89bb006c01e84dd14b23d246e58f5b1e1a3d6479a867308fa053c091903f057d137600d803d014e161426e870b06c2007c4aa8d7f117e466c0d14585852a1db43fe91e9130616145b384a114a516162c2872112d51db63b6847d1dd91db600d825d0bce334415f8f6a8ecb0bd417c82ab038205343a3876529c6294c27f8c7f1ecd1d9652c946e8e9b3d0c7d68f1b0ce63eba357cdc104a23c6a2c2cfa3090a3dea0d1cdcd1e923da47b682510daa2a04534894720ea1e248ff8ec1149a46dc5374095812a0bd410b801b0952043a04ac2f505de0a9415582f9043e085c04a94f70f621e3c00d803d1bf2319c0878e1b0b0a32e4aa84095842e006c17a82ef054a0aac8fe8c2b0f624c440498095021e46e411f91e3077a430ca3d90270a3a234c84a81a31ea916165a2872c89f30be4656858518f2121427c91e91929161627c81c1014e09b401e89ad0b0a31ac6398c4d0ce6329c15580cd004630322c2c2f9195913e6053826d05f226b43b2876d0e860e346568c6b193631346398723069a2c8227ac0810eee1d9427a864f0caa13e4014826f044a48da27cc7770eca13d48b1864e89eb16d41378225071e0f6c60d810e88bb09bc1c6838f18d631cc17f89eb14a1112e4fd8c728393448c82f9377039110fe0708a1e887b252c2258ab087a713e453f42bd887a0af421f4315a08e41542448ed284e31554138430d85d213241e9851d03f22224040920b0ac20bbc10c830d1ada129418a92a90e9a312498243d383f205dc042810d2942130c22983d31b3223a47258fd7083a3f7a1e9c45324ba06ca18ac4c325f10c3604090de85c702140bb810c854f133c3bf4177854e07e4042808105c60c342b082f522c624cc3b28176861b0f4c171c2e305560a9c26481f9010a49bc6798d91227a1584a02826704324fec5838889014e176c040920b259a1d8c499830d048e1df474480b70ae6536c488944d11d20a8a171c2ab054e13240fc80850102114c080810724164b349a0856122c608648b889331ada099c98d876505c60bec8c3814d238223a47b48f491ece3db436a89f285c704a4345845d062a1f0a153c2a7030b0aac0c242a787aa07e4171875f0eca0204870855922e20a9c0428b1724de4fec89e825b064626140a6831391d251d2171c559010207e449942a781020c4a120c5570d1107e6120855903f20204264825b22d5090639a873b03f2359417182a7042e410cac0824085c7143c39d84c903f2089413787351aca0204261856122e217f49ee8b9505fa3b8485582e2874f)))) (q (q (ReplayFast.packedGroup 6 0x3f0c207cb5d26150dfe1e781dc86b3129c17482f71e8e0324248802d06ae154c1d48843113e0d643168721181e06a420882e905ee3d1c06484910f3a19641ab81dd07aa3f2c7e48493267a10147e34359819200b41ab81dd0b0e0ba417b8f47064e18b42a98491155604646b483a9108e1f0485f882b0e4246443ce86b3258a14c432e886d10d6206c45d946d0db6400c3c3829906b20dfa1abc23b05d23d120eec2e905ee4e2411d80c90ace07747ea8de91f7a3d1c2a78491119a20f443088470f82210c44f83571fa21e542498903081e04548a386592656389a207caab033239dc37884ca86af00b41ab41dd85d20bdc7a3862d0e42159c20793890476032417a86b51bce335c7dd802d0fae1b340ee881d083e392240eccd71e8e1c842a9803f237e026406381990f2620847e747d7a3223eea35ac2e905ee3d1c31687210ace103c9c4823b01920bd435a8ddf172e30043eb81dd0d9a46423ebc03f1bbe00d45cb8f470e42154c2028de10132031c0cc87931042378a3c9c49302551ad61748f3901920ba417b8f470c5a1c848c886cd0d6a103c9c4823b05d20bdc17a8c6b03b91ad631682e905ee3d1c06485530e424644366840f05d20bdc7a380c9092200b41d4883d0f2a0f2479d92e91ab2129c212845901da132a316c2e91e6d159e174823b0acd139e2738dde8acf3d147a0841b1e71103e17485670476103c3168fb9082a3eda316c41b08223f2a207cfcd1fa6103c7de45678ace18561748f388acf0ba417b8f470192124411d8b79006a4e241ee8ba7107a211c42188610f82227c1ab8f3f095e0ac46094357823a41bc3ab90bf0e2a1334ab942b189265034011952e83c320ec8c682011002498c0be922f0cc2046c10a8491006a0e6c0f083570b86221415887d70ace243a158c045011e1e4a0f0c6b50712054c08d8215006a0e6c40e881f1036203445e81e1113a30ec9ce80d70ace18b42de82b10c29240e25384af25d23f1247bcc6924c5230e400926290f3095c591485b84ae421a3efcec5170a00b46e747dd8cc246b23ebc7d711864e72391d0331e4e361c73246e39cd20694809460f834a00c408d8661069a444c09f45b38ce627cc81d43f98cc21e7211dc0290b8a295c11d80c905ea0fe48b191a92246367c6e08dcd034a29721fcc2f714ae00a42e280810476158406482e904c6098441385fd04de2f0c63c8bb9173a2e3c5cb85bb0ada0e6c2ab8aac86930aac391423b805208ec0cc82e905ee0bd41a4916307f2209a1a4c23b00ca0bd4891423b80ca158417482f705ea0d243ee85b3005203c4040823b0c1e17f49059133002a28dca0a82430dc623a4a78949913891e763ce863c8fbb019417b8bad00511cae0d28c728693458c15582f70692032a391ca3b009d1c6604085fc8e17012c5f9458b89ae52e44a040e58a9e162a064c2f501920394757460fa2da531c385458b8e46122c15c40e581ca0bdc17a802917fa209a072c02922c615849c480e505ea02042e2894f0476257c90580151d3e3a3c7078243052e2d945204571854a49f2072c2f5019203942a58eae81cb03940148eae81cb0f54757855d04c608eca0240c981ca107c17a80c91c1d039617a8ea08193032417b82f51d62183c07282e90ae2098c2ae843717d6162c2e1834d0cc21c842a98241113222b4a8786830c561b342dc856511ee3a922c5ce95080a3a422b8c0c9007e0bdc17a8eb10c1e1c84072855305d246fc5f582150cc215c4152809717ce4bf409780cd0102209c29b8199173e0d2c9508381148e240c56288230bba162a2b8c6610e42154c2b88ecb1d22425c1a6824111ee2264456885b2a1d15c62028ea484831fb44008240886f098c87f42418cc23302097c2a517ce4bf441390fc81930bdc17a8eb10c1e0ba42eb8a1714a21f7c0978719142e0ba42eb8099007e0bdc17a8eb10c1e1c842a98241042e09846d080c88483026426b92c32616150c23c801f267a43e42e7853d0b763ac433082430e5610dc7478ea11d163a8c1a6857104811c6617485d7142e0bdc17a8eb10c1e1c6473086728e333ac47488e97090a1f72097c2f705ea3ac450b8661042a0ba42eb87df07be183c3908553064e2b2c278812f0ce61a247488bf9115a0e6c400886102563a5c9b88c6f199e4b8c266926521f2439c43c842f0b76203474988850ae24b1a097c2f505ee183c3ef82e90bae285c5658eb10e3212140978bf902563a5a097c2f705ea3ac438c84850132183c3ef82e90bae285c5658661007e1c842a985c3069a2bac98584d70a8643e494a933d08f209042178603192604bc0bd826f0ae23052575c2f51d511c6617a82f70c1e1f7c17485d7142e2b2c758855318f23a442e1834d079204ac7648ecd197e15ac1ea871895973ac4528cfef0ce63a6420d8e90942f0bd41748e9a8fbf0ba42eb847d0c1e0bdc17a8eb10fbb294474d45d7854a175c50b8b9e8c1f0bd474f40e585ea039474f42b98d12463c4664241842a0e6c29987dd113e0454307824081cb0a5457582f705ea3ac414e8acb1c1e3a84072803f28e243ec75685350572006c6d842b9855e025c5fe82950aa617943ef841b1d163aac15c86571af60332575c2f705ea0a74565826117fa383c58b8be695970bd474f82991d1d2b266f882991b8529be6dc8de91c1a20ec6fe4a698992) (ReplayFast.packedGroup 6 0x414407a9263100e2014046904d062a03940ab80990562347c81985bb0ad60e7429941578192000c01681dd0236085411d903b073e1e7c024804b1e1205c481940e585ea0bdc11d831504420324826847d03ba03d49318807109e000c007808902ae06e407290330ad6356468a85bb07ca4c2c81d40e584760ba415884af207630bc048836301c9055e01f80a702ad0236064822103ba00c407a9263100208ec17b89e105aa02340014157a14e033207ac2d503ba08ec1a5834d01cb0d5c798408d807e029c330802d02361ee4456813f0d1206641bd808f1e6216cc85391c480630774110866105aa0324001802d0236085411d82f713c200c407281a5060e4144046860f027e3cc43dc879501ea40cc1ce804b0ad635646038885084a0f94856903a81eb032416a81a5000600b40ee811b027e1eec3d382210fba0bf411d83f710b6410478480f50092344a046c23b006203240ee800305aa088417b89e1060e039408d821505d20bd48268315011a40cc15884af057615f2046c9e101ca0c1c8268315011a12248288d431a820694016811b042a0e7402584f50f3e1e5c3cd84a7100e212c3de82bb245e498c6ac8139208249fc0ab834f085205a49b0408d84aa02344f4903a857711f418a904d005a30bc2659051079240cc2b5804b073a31e436683430de21b9492a8e770b162f9481d838705760234784879f112a0d621fbc0c905aa06941108003005a077408d82150476183c3ee813f1e620bf43de930f10b640ec784839f011a01243cd430781ca069408d816589222aaa072c661005a046c7438e710922039455583a9081e068441e871d0fa2230a018c2d504421c8411d82f713c2077406482f502ca0c1c0d2829d00621fc42068ec5208a310c79789e920710c1e3908661081e39ba0b2c2d504421c8411d82f713c20774330800301920bd40b283f7081e38a418384730ce60d34733847d091e28d447b8e6d033256a2239ce29060e27ca1fbc721005a046c0d2829d1aa600c43f88ec508fa123c7958f2d07ee103479443f78cc2085426b82b10e46159c253940d08e6008c2a183f68acf15ac1ce84f525d202244258c8b07ed0ac625782b082cb0b54110872104760bdc4f081dd01920bd40b280310ace56cc6cb456784760092281c8992a1d059616a822104760bdc4f081dd0192000c17a832702ca139e2488e3282e312bc1e4887882cb1c84330802d023608545c28a1f0d120ae40b88165115a22c45ee8bdb1002226c917926306a20dbc2738e6b13d2399c1cf85c12a1e221431886070ad215b46ae44e790c2198410a83a10eae4b8c2668d971cce1704a8788850c62181c2b6881086ff23248b68516844308ec17b8fb10192077408d82f705ea3df42aa841b1f56139c1108aab08fa39846568405083e3e4c0958e4284430bdc7be822105aa03240cc81a51c8600fc063809906fd139e17b84e71ef9088617b8221195a209a110c2f71efa088417b83c909cf10447ce422185ee2e842818221043e14dc17b84e7047627840ee80c905ea046c7be841b1f56159c0cc8aab1cc24c2c1bf4567a38a0dfa281c2f709ce4e2411d89e105aa07747be8f87195a3ebc20d856b1f56140c09790fb1e3e24cc1a685c3080a32fc7c98fa5092656a2281c41f1c85139e040938905ee098c1e786f316ba527c1ea87cd1efa0434875837f880a3e4a16ac2f705aa3db21acc24f177d0b5611d8f6b019253a416a819903ba000c0648f5d0cc200b420d879d03c21c5468c90bb2752345a0f0c5530cc200b43ce8ba71c4e1c6c38b883d03c220fa16acf5d03ba20ec064400383ba4e2411d80c905ee000c7068df305aa37141a69263100e21145d38dfc85ab08ec9c480031be6032417482f705ea29bc0cc81a5011e36b2001d3891b9a07749c4823b0192000c16a86610aa61c8420783591b4a069414e80310fe2123c6e18dfb13d20e4a1acc0c905aa07743308721081e000c9c48359033206a41bf8dfa881f00d4248879c86ff023c6e18ac90ce627cc23e95a91bed0d6616a8721000607749c480c9107631e41ac837f1b862b241a688f686ff00fc17482f7025e0a9404b8be706ae023c29b821b27920d8c0df907716061da43778699099254621acc7210aa607749c480c91bf6123c3ef42d5a7120bdc6ed408f807e0a9495b4003a7120ba417b82f50a0636d41ac8e09000636bc20f8dfe80074e2417b8bc1178a03240ee811b05d20c9c1bf82d5101221a497180031b8e175c70384051bfd000e08d82d510061fbc40387bf0532170c0018277027a04fca40808f040223921bfc1dd27120bdc1a5834d06ae371a1acc2f505ee4e246da81dd0192154c39080310e42154c17b938905d2140c0ee80c90ce61a2445688b5100221149318ba7069636949c48dc306af0bdc1ab4031806206945c243578ae204ba0eed3890476032417482f703ba098c1ab835915de3d1c6ef8035092230048c8879d28e21b342988503052a400c20284e70c56103c6f043598c2a032417482f71e8e0d5c0ee832706b20dfc1e78cb5196e12440168553075220f43ca85871f66012c1d892e70c2214bc2b78e2719d21e721bfc0c905d20bdc7a38491005a0d5c2a983a9107a21841ac8bcb0f2a0774131872123221e7436685310a5e0dfc9738fc1083e391ca3882952006101420d862b1f7e)) (q (ReplayFast.packedGroup 6 0x3aba16ac0030dd90af62e685c5009e1802090c00302410aee0018d49258109be33d817084db0ce4a4242558d2a1a9c2a4424f80061d246b28266848307c40c84221800633aa102c04f0ca107c6124801a832307c40c8825104963bd20f8cdbd1bae09340c8c00f1b5503fe1b1819103da07bc07f41e9a54a480415e41e18c364a9480641518f164e9c2d195a717b1051e6258598824b24dc4a489f681ff0f646bc40df80060494007803f1d7607d40f781510ac6037c07f80e101ba079c99094292a9e12640a394d90962078435680070e6631120f0c69d0a21051e001849908de13642658f150dce33c436b4125801e00fc75d8127024a050c0a381e1042e07d407081e7020225bc07180dd03de4e8c60988bf29ea174ca908b8a83c300fc75d8143284907767cc856b1efd055e24881e10ed63d6207ec29501fa038401f80df01fe038c08080dd0eda088c12d8157046a4d7c896415781fa0a5401f80e101be1db4111825b01fe0404236412f9bb23eb47d88fa312863aba07ec29501c203740f7812f2a66003c89b803f052a07740078ebb15ea4c8407f80810dae03f40ab85e51ed5055e01f829503ba003c75d8af501c207bc09780dd2a660d7c17c80ff03d237647a28ef71d5e055c78e41e98102179407e41dd83ba04040978295007e3aec0f780dd01c2050ca99835f238a0c4a0eec12f02e3003c17d416982d20ccc4db832d139105a621589d6825f000c01f8ebb0262037406f8cdb052a0bc407f80e3020207d40f381ef010204bc1ee9471104e16dc57a8ccd1cc205c40ee81d102d214345af87f91f35077614a91c5052a51d47639567142227ea0b8c03f05e2037406f8cdb1d7604c408081f503ce038c2528003052a50a42858169a1f2304a097c03f1d7604c406e80df19b60a5417880ff01c60f3c09790fb1cc214d41e3800f15ea130c5298dab078e130c538412f8006209c13340f58c3a4dca04dc0030e7a3fea045c08b09e9000e137838d03d207c41c78c790136000c63680f504da2f3c63584f9135a0bfc5fe8c4d025e05a46568c73069a2b6410b8a8d29ca0dd41bb8a0115be1cf40e3412f803603d45e784f917fa09bc0018c6d04da31ac17f809b049a161c112838f04ce261c5c840f582e232b417c826f000631b40b88cad05e204bc053809b049a07a40f881c301ea085c22e417198f200cc0018c6d013615441378e79058631ac44a930705de211433c83a8825f000c636809b04de0a540b88cad025e39e41778c6a82e3029c0018c6d04de0e340f481f1071e0bc417c8c6b038631cc0b882ff14060da4500412f814e000c636809b0b0e0e340f481f1195a393c36a81c3089503d605381e903e20772001c00318f1026e6508c73013609bc1c6838f025e029c27c89ad04da313463580f5069a31b417f8ad9042e0bec52783370dd22b72097c09b18f249dc3e5804e813731cc1378225071a1ddc097809b19420814136826f071a0e3c6268bcf18d613e41a68bfd01ea320c6368b9105fe05ac4d9420598f2101c2098c87170e323a097c38d0722081405392eb04da5394650826f071a0e3c07a8c4d18d604bc6364205a4ee31e20eec1c313ee05c63958bfc81eb098c07a4169892207ca0abc16b05fe0d344d9412f85fe0d3454640f5871e306a072c7330e72359206bc55f136a231a064c4af076902363c48204801f08ec001800f1ef5000e11082d50192000c01681dd006312442ab8cec801f0774110866105aa0324390840f03ba0b54064822101ca22b44009263069e48bc1c488b50f7e1e5401882630aba0234315800f000600b408d821501ea0f3c37983d50b7245ac2b2812f02ae39a437182e1205a3c14206813907660e74180816901ae217a0abc4191c6504be87f8f1081eb039445680c903ba0b54110803104c61574046862b001e000c2a9802d01ea198410a860707420f3c09740e58192077416a82210062098c2ae808d0c56003c00185530e4200b407a85870cc2046c10a8327181e1a2434184910d9a1e142dc8b5d22d615942bb812f04820f540ab80e50b7a18bc30582e1184640b20abc55306a216fc68a40e5825e154c330821502ae1de440285330b8205c4072424187aa2bda0b8c04b042a055c3bc8807109e1e7c1d992e70112109435983f51a56338a0abc38926b104be1ce839f01cb0394793400f8e42154c3308299069a170c9318241100622b43f7868304ee1b3400785b90aca3452046c22105aa077404682990b860904281408d8192077411082d50e421984207808d1e210396818902b13d240ba046c031086e08ec17483cf07aa15f486694f280630774110866105aa0324001802d006202342a9872101ca103c0ab812f170a06640478f1082af1c842a9866105320d342e192630482200c44c88ad0fde17a434182770b12003c68a412f825e032411081dd0cc20b540468721081e3c42097c0c90442122423e800303ba198416a808d0e4203942078c7900620ba417b82f5011e2f9c1ab82a5025e0204413820d03124a8448388d70a6a0aa494580e1049e35ec4d286571e0d03960728f7881eb1c842a9848f03522e12072c2d50442023439081dd0cc2103c064408d84420774064808d01ca498c4038845174d03960ee82210cc20b54064840f06e620ea046c23b05ee278401881dd0442198410a80c905ea) (q (ReplayFast.packedGroup 6 0x94415041918ab61ba42dc412f841a02041248327003643048398305017a02dca388c5d22c643ec6ad81910a6a14e44f38101085610dc2b2818b230e115c03084dd1fde0b942f6848116b22adc2f2812e860b092400d81c885a709248b18f9a859302045728081066a0ca44dd42a1a37e341a138c69d044f22243ad41e1a606172c832415798960b52081c20b29bd03161e781e1082d01e67a883d50792132c1eb8f4b1eae3d34253842d1b9501ae56880c500d601e459580e10036517c08195810b8a055c6b18b0e82af56042e28157215a0a940078a8682af56042e280e10036517c6b1863f0995040e03580e100f2006ca2f9221044d031603c8a7080d701e45388ab5165601e40ab80c502062b445ab837705a6275419a86ff10621fd4419886f16ae178c1bb80e1010a114c31f92a50882189c5a783ab07720eec1ef92d100d6288c5e480a7016e10dc1508269059101ae4ea83350dfe20c4459883710b22d5c2f18377018a02040cc85ff0fc6146c70592250e5e02d403586f921a6108a081c10304e2442400382d48207040c1388b2b156a055c1828ad113aa288c5a780e1066a1bfc1ba8833106220343fa8007274e2bb49638225059209a44e14305898e09c2160d51d134d040e5958ab502ae021410681030bca0c149b782c0860b0cd44ea42c1818a4fcc3058b40820709c43c58085088e043405b8447041a01e404087f915a2038c31392a5030618fc1dc8333086e311c0814271965601e40ab80c50102263456d8b55099634c43fc863f15a1068e07e811082af02045a940c58412275203ccb2b15a2085c03c800f010a0314070824901e2372c0ab82c11dd217140248f5904e23d2a0abc085018a08c4116822f2342372c12480f11eae3d2c182804b1e9a0f24992926f1e92362432b40c5810a03140ab88a6818b415c19381690d221a8434e80c503450a1e2ea838c82af0c9c9e5863080f3085c5688b2b0a66290c5958ad1042e021403c942d050e14cc2de80790c4208b4326808102ae1fe42de863f08ee3a7c7a48f6d1eba3d944578dcc82af0a1c29985bd00f21884116864d175e18948db85c50c623cd47ad8e9d1b963d2c08d81568c9b18c47a8462581021fe2310c0e1011e0b02299c079050e02042298573156a2d4c169c3a51681020e548832b134101e60708083010a48c49b5822f016e01e2041c0e103120b4c11780830cd10b4e9ed86210c4a19ba143c28727b61934312862105a614cc337c1890a5114ce16980e126d64e4a143c0e1044a08c4116822f050e01e405b939280f3083456386690a6601e42de4669841a2b1c68681710252009a143c28706ea2ad2143c2d30cae1c1c0408a2512f628143c4820906560e64ac088330b8a0a1c4068e112572289a32bca9b06ea2832326c0e127b60b042e293d0844f146c1134631947e2752317c17f0e0a1222316cd6501f6152473d85d88c470d1c3ad44df9d621b54756428385063902095c1ef09be2edc2a1943a8007000c09540d78006035a30ac0030f85184600187928c1f000c34541bb800606ea304c0031871181e0018cc88393000c0e440a38006028a2fdc003169117a60018d0e8b8f000c2e345d7800635822e9c0031a911706001864c8b7f000c5bb45bd80062c5a162c00305890c9600183248b67000c7fd40ef800603ba2d1c0031f3d166e00187008453000c114458b80064a7a0cbc003032d162600186928af7000c9154577800625fa2b8c003151d15be0018c408ad3000c9c1456780064eda197c003065d15960018d7a8a67000c70a452780063962292c003161104a600181288a07000c2fd44f98006387227ac003251d126600187ea8913000cadc4473800621c2237c003210511b6001859a88c7000c8ba445d8006551a22bc0032b3d112e0018d3c886f000c6c2442b80064f12214c003278d106600193e487ef000c67343e5800634b21d0c0031a450e7e0018bde873b000c8aa439180061d8a1c7c0030af50e3600188c68713000c59e43878006273a1bdc0030ff50dce00188ca86e3000c337435f80061dea1aec0030ee90d66001874886af000c33843518006149a1a7c0030a490d2e00188de866f000c23141fd800607f20bfc00302fd05ee001817a8667000c76b432d80064e1a147c0030c4506361b88b1106d22ca207fc18912cd031600180c5054a025c07f82671c563514147823124bd03fe06282a5012e54346298b9f051e086c10c852906ba182413340c58dd2548c33386690ab62f34629832d054a025c5cf8d8f120e50dc0f1818d22de086483e80c501fe47e2196c55b21f90c56a7f940e8617282c18542df84b20b7a189d25127ce1f32185c9f71546315a183c08113f10c060b58e9e85f7081c06080b9001e087417d83010d7e356c61b872d05de0bc496c84c91fde0c2a180c2fb040e085c00d80c1054a0aac52c830125b2137417c82f10d46294c27f94951baa3aac7d384a9234a05ac12889888603085c155820705f6296418080c125b10c0637484dc85f7081c155823d801e276a103c2170a39068e73d87f68187160411e409584ce090408780c1018602ec053809522c62f9c02681a305f60c0445f820711ea262a180c24104ce3d6c7ac872114fd081e45f899108ae0ce457a820714d64584648897685f72a044c98a850bc23d64170cdd902d6) (ReplayFast.packedGroup 6 0x1c499d8985261203c447183390e2a2f9c1be834d17f50eee98688510f5a0ccc24a8baf00022f1c2468cfb00060ff467784051a010eae1998495175e00045c483cd091a2ed400183fd175610145de43298ac60cca0e2c04f0b8d022e0458333038a0bc465e408b811611fc2438329038b0714201432997fe0004199832902420bcc669432986660bcc48e408b865220f43ca808a8653147c29081c508c2117c002852d07510716431884b01174c34045832908120f54491408b87ae0f6c49040018a3e00040458a2d0a462d1c5d78bd108a610b2045cbd1077602d463d841f038a022c5d783d9075630b40d28d1c87570eac19943d997a231ec203808b183a069468843bb80022ebc2918a210776114c49c43bb97a231ec000841f0a4628844788521145607140458baf00660e6c19980f1015210741f88417076e135c6168d831abe19041dd83cd009636541ec8bbc883b00042918a2108a22eba0e2c001175e2f440e2808108a2148c51080af12c107160e282950666119c541843a838b2ebc0e284530002022c63d8bd10a46549451089d324c2107409b8c28838b00045e88bd3009e10ea000c08b039607145d7833300021cf42474001838a022c5d78c7b17a20ccc28f852108a611440008b5b083e0fc46168431085e143c399873916a205fc2588640885f147c2908b5b09861442000c1c5175e114422983f10a1a142c0e28baf08a213c45e88c7b085e135c20f808b18f60ccc33d80010eb21d4c3a78c2d1abe19041e68b5316ae18dc88b8726838b022c63d8bd10a46147c5a38437083e071426b850b0a1a2d0424e8641185912765d78bd10baa0cca0e2cbaf0a46147c5a3818b01162f4421d81c50bda116221bc51f0a462d1c5d78c7b17a20ccc203841f08ce35c428585ed0135022e63d8bd10666148c0458437080e107c2338d7105e6157c39e8cc70a362f94688849d161a0af41a68c5a893b022c233833317a231ec203841f1ae21cf45d7848f88a611442e8446798f62f44203841d1ad50fc663d8bd10666101c20f841d1ae2105c6b5408b88ce2ebc5e883f106662ebc045842f093a123c63d8bd1083e357c6c18cd90806218c42583290cc5022e199849d175e123c5e88c7b00660e6c2918521215a141c489841f07e20f5c1ea8d5f1b0633646328d95177a047c04545d58b9617b4a44450787922eba247c2f30665119e5d78bd107e210ee63d8bd1083e10746c6443789460cca216c0af12d1108e39e849f071a558220bc73d0ba10eae2af83ab28650fc619984a30abe172c2f685b30bfa0c1402783f107ea10ec8a64409a61a0ca45dd44038cca047c23343fd8cd61cf42d9933f2b1e19141c643cd882e464a199c403195e17543108333079a2f7469c848f007a30421e6c3330c4217542018caf091610b401e8be8866718842ea83fd0c2200f42ea83fd079a32bc31f83331852106c61643fd8c4217542018333195e147c5ee8d431a721c7c2048d2f0132108c43f850703320ff2211c795175e0f3419483c91a4d0f361e6867117450f362ea8baf195e0f342458436879b193431085d50cde2ed41e6803d18510f362ea8baf195e00d41e68d5508460f646c5467187ae2eba337cbaf0666106c331c3d7177919362ea86108c4319343108403010a2e0a310c621175d19362ea8c7b195e1934331848b1939198e0178baf195e106c1e48d550652432431e464d866632a231fc6630c9a2ebc20d863e8c9b2ebc199864c8cc70ca48648ba68c9b0f246af463f87923552310c10517251846201833317de106c5f445d598f617545d786110243070425081208c2317545d783d7175e32bc31290bb0c220f2431f4611995e189485d8baf0c9a18843088c248c4312445d386210cde20f2326ccaf0c4a0ccc33184910c9919be3ca83291761198e6168405183919365d78333195e108c1ea91bf1b2918fe1998caf182e353c6af84910c4210146a54625805e00d45c446218a3e124c26b8b508bab2f44201cbaf18f617541e48403195e101c0198333083e35c46af842308fa12442458c2d1b1a049c26b940d252a144428984b30d71175619983d5083e3652201ccaf006642ec199841f1b050cce199840317a10a3e26d828e8807100c5d785d50b9648e42f6c52301020eac22880b112c117562ea84071911178e87492990b3a1e34709864306e1175657b8caf0a420f541e483d71a7e349c5d1854f2602003c67244d989420dc42bd952d096213640bf45b98c8a4f72299c6e124164f7419b44819486013a22bc5570c7a434c41f852f112110de1eb8bb48807100c02744238c7a105e864930c88070ccc5e884031912101c63d44038ac231d45d780810a464c0c37d84531fce2884a018b2686670aac5d784032682114c199440398f60ccc2018caf084617fc291851f08a605dc5a38b4125be1244a168bfe8807246457b8caf0806122c2428491123e245c8f48c1e8807105c48d953b109220f442a8865195e549c48b8403123e47a45d38c1e885b122c2488c288667108c2ff80cb0666150496f44238102013c5d78081082e032c63a84510a46147c9a08ab1168e4b7c97a818c882f17145f343bbaa36047433143ab8a460204228804f15610cce3ac851f03a6077c3a78abb12d2238c5b143298a461484a8b430588a6013a051c1bf03720d4405142e58726))))) (q (q (q (ReplayFast.packedGroup 6 0xfc83e8221271a3ae425f8b45220506d602686a701be045466f929102a21ce4399817f06be143487c8be724962d142ec862d0ee60c540e94151809a037c3b787612002050c8768489057d052666f95388287158c34a8bd481eb02947cd82b51f5102960528f73082a3dda052c41110cd01f67508ea5080a3aba026c1150099017623184ca809b01f402e81c101ea013402dc2830e7d013607a805d0292050c03e81b7037a0704286804d001e016c06f87350e76029496680d9028e05441c384290d7a166c1d1821b22e253f42248cd4814b01f439d873500ba0704287850d001e016c22a85f10bd6491492e84cb014a118a07ac05d00fa0704287850d001e016c07a873b036a11542f885eb248a49748be8133053d06d60da807d00b6003c287805d038203d439d81b7037a143402692cd241607440a8950906ba166c1d1840083a3037c02d800f00fa143c02e81c101b203d20dac07d01be016c007850f00ba070407a87350ab216d49ee82d501b103d66b780a3a27e00948e184ad053d0176051805b04364f7c03e850f001e05c44fe8e610e2a066402e878b0e7606d44f080f502d23d2c7ad8e9d290e3d4a07ac07d0e761e2c02d82190a1e05c406f850d11060f2407a41b580fa1cec06f805b04320f5407acc13271a470a02ec00f00b603d46b780df00b6003c05180f502e20d5c0a881b50432535c02e8ff2836b086c10c817113b616dc02e81e1291a4a5a07ac0f500b6086c06f80a300fa143c06c87410e0604ce6df84ca81eb037c05180d901be01f4287800f02e227f47308d4706e6337c0b4913e814701f4007805b0f1a05c4051873501ea481c1ab8e1307ae093a07ac05b001e086c03e850f02e227f422a8715136a398432c82db02d23d2c7ad840f1d390296322840080fb1d1c03e80a5009a03d406f9409039600fc0b8805d0f1a337c1b940f5a49636440e540a58e8e01f402d80df2ab63184052407d8e8e01f4007805b01be04ca052c88901b2188c88493f880fb013402d80df0f1a2e6c2da9409240e193c2f89229008200f422888890e86050c83c90850c5e35b40528b1900fa08da026c0f5281203d402d81b5009a167c865404d81ea003c02681b50f1a2e6c02d845506d649d4118846d099506d600780f500b6037c3a38133911203642db938481eb003c02680df03a203d4099800f00b606d49f482c7046208b48b781f71f021e342d685271c2507de02d80df03a2086c07a81b527d20b1c1188d6d045a08bc852850d037a0bbc2b48ac70aee0a2423185490f1a2ea422c84bd1db9074602d81d103ee53449e841f780b6085c09980df00b607440da821b0afa4fa48b890a483a31e3490441b5807e337c4aa8be7122a4f4485241338a1a2f5c8db8d34822b003c02640a38b6a16b204ad56b0b02091482e93b880b7003c02680a3029244cc051814d001e025402d90b909960bbc082d0c3117e44fa051c00f0036025402d80df039601640b895410a1e242c0518e61020a13ec85c8309131a3e844b14105a47644cc39d92cd0032077c06c40a380361e34abc85ad021e132c2f585f10e6a1dcc4f7817f0c3a494204ac00f003602543c691050aba420408780150bd6190c6be832c812b016c33680df0ab214cc06c405b807e003c02d405d8d0e4b34360405b81be00f402d80df02e2458c3a393d117ce14340df924b00ba159c307878d0a86439c0fb405da2c61d1c06f81f5009a0b1202dc0df020a07bc0f381f5007e017402d8171038e0b6416280e7122a018c0518ed117ee025202dc09303822b1c444805b21b5017601f81050126079c0f780df00ba07040a182eb21e22224073832480bb0d0c01f81050126079c0f78171038e0b64286850f004e01744414105807e003c026810502c204540e0850f02e2132c111855d06321d6a08ac1610e8e5024444955b029a132c3c595a708e61d6a082c56522c61d1a06fc081041a037c07e80c1020a02f405b8101022a553caca813323ce0744aad818b001e06d43a3817111124b343078b8d22c506d634a869d0d5254e40b2806b055e0dec13881b5264109c6307816913ca2c520dac233207a0f2c133416589064e44a4a4133801e03f406f81b50856083408a81010b7e053426583d504e1045607e80b7017a037c08085651ab6143c0e081b901820204099866902e2045400f91810b8a504435b41338c064d3208ac0df01fa070428780b7017a04042b28d5b0c0606e43348171003e46046f684ca81fb02140e440df948603f406080b705660b7c05e8ebb03de045419981f50266037c39e81d082670bc409941159ee6045405b819902ca3a9c199c1c1024e109a0b2cf9d0aae059216fc20d010a0442159c20d0fd103f610687e9041a290c05e80c101020214524811124de03f475d81432a9e2fb439e87f902e227f473040d785be46a2064c0c905661a3439880d68653062c8ef84ef0a160ed2159cab90192157c3c786df071218020efc6f51afe1afc15941d382c617ea064c78f01021584155895522c6003c45487130dea35fc35f929101f60e8a045c495019100065d7800107923202038c5cb0e324e32000c08b192e31ec5d783d519464c343ca888f107a214441587ad0aa20ca4199849500021d640e981df0e9e148417b82f905e219c431283ab0752012c1dd8c091d3e301444582510d9a) (ReplayFast.packedGroup 6 0x393419883250e761cf4018807901b100c67258e5b0b32542426c84771d3a391401a803080f300cc0358e4b0b8a4694474406b86624b34192873b0e7a032c0bb8cf9010a01ac8a3847909b612cca84842b221d01ae39e80cb02ee0cc490592ab0a26158401f807728ad00ce39e83310e760c940199509009a03640fc80b3024a01e4157806b1a4212c424c4125810a114c1db83dc80f3013439e83310e760c94019950901b207e40599423070e12c469087f900f102ce0fc87350a261cec83f914d000e4e3c26c912f0082015a019c04d0666132439e83250b321cec38a812509b202cc7f28fdd15863f5c32f80330f3902ce39d873d064a0ccc2cc84c9024a136477d873d0e2a171405980b5028d02ce05389f70166052c14b8f211e46197c1944125864a1cf45fb86cd0662176c38a8e9d02e2158423b85fd1a420d042e5812500d6069415789ff088e28221a0cfe523223f5a199c3310e7a03640fc84ca866317c41928331136a384c6db83870b020f5c087433181021cf439a9167009a032c2f883310b724fd2198c6590e7a0c9439d87150caa0dc41eb8330864b1cec39a873d0e2a0d6419291670bd6384c1ed85e30cb20cc66e58f4b1eb63d4c0178329890a1e72192c73d064a0364026873b064a1cd41ac911507aa1cf443e82191486471476343258e6a0b54003804f03c1051e39e8081259a051c3c58735064a01342e28f4914d24bd447443258ee2407218fd1c3238e304a18cc69b044d0576309815d15ea38dca6243159ec23d742028f6a85e7298c87c8a4485d71e2c62f42df932e2a2a162c40b058a10f2163c3d314f10b16151837721650afe53f84ff14e10aee32b956682b3056449741b19cfe06c4a2b42b5809a17fa159c04d0ba10a9e040944f0bfd03a607485d08507356c982427da2ba05c2138d47f08ee05c2123c331251228f2114d093100230d494d41df8832062c114405b80b617fa0c6c73702fd062613e8ff882672acc4cf83391549025604a8217019104b6936823507d90326064807107c1037e2488f7880e301c406f8f6d04e201c409686d51ed101c606f8271025a0254099804d0312415c04085e70672086410d81df031a0a6414b88eb007a05c426f82d905b605ac11b8071048e1b546eb83d729fa102c7cc42478432086c03880811bb60f5ca7e840b1f3908de7d886d51f59077e91492eb11d6533414e86d51f6104b60c480c9009a04b42f3824720b104b6096809504e2037c124862b1eda3da474f852b112a21145d38f5c825b0c9c0648133029a04b20c4c13304e20624a3d93ee831306240998095064e4fbc7c485c9046a14a20c6cf1b0daa3c7a099c0c9101d037e064880f01be053419382f301924ffa06fc0c9012a09c4026832705e2158c10c82372236077c96986c70d862f8c93881332afa016482780df20f904ce099804d0192158c0ef875f08ba11f413892d30d8e1b0c0408be30ece4fbca1f809504324ccc178905705fa0c9c0538cdf065211ec14182c5063a08941f0818d1ece3d847b282a71e6d063622380810bce254c1238451031a035407c87af21e646d4566428384e2077c96986c30ece04cc211955a848f0ddc1b483391649077e1938095009a032417882370432158c190831f0e5a556c02c8235262e1d349bc413382661a5c35589b482670be40ef8133019201340b48563261205920efc0950192185c0ef41338c32185c30e8095019209c402685630a924c5c34b890702660a3414f86010ed2194439f84711ae5077e0998563136904ce29c86970265032602682830192150c29c86010102013c14140c98506020402780c9050601346c940c984e20a0c84e83271ca2191415d809505661afc36f856124e203241eb826703be007c12393e922f5077e3c781df02e10ace2648327009a09c414180c90f1e0be4a848d7f0b3215ec2b08e8d0b960a266b99234850709c419394f6812b0c9c138851d29ee0204027851d0f1e09c419382832ada0a24ad383890b92173490280948513147413883270f1e0a242b08e8c851309c428e83272aee0f94141c01b064e043a138c5b50b62147212ed54d132a0ce4535424f8e661ce40bf423784660972076c49f01d906de93481b6846311442a580c483b7076c3db422fa1423dea110c5c50fed01567cc82511ba5014e02980550ae107f64c4832b149d07de04080e301c207f20f0c7610ede0e2487441dd803a47620a4c5b1001e0324a7b411584723c52082c787020503fe1b58d7481bf24d40b8405b8196013602d8115009a0bdc62e869d0d520bc4abe84cb0b8e041202dc115009a037c02d873d0e620be40e5803f12aa1a7435480ff001e0bc49c692df03ba1cf46c8814902ca05a47aa89e51e9e2c4c7a941dd8d521a7499984ca80b70134354805a8003000466241d38002427a0e8c0010fb106f600087d2836f00043ea40a380021e8202dc04d0d3a028c1a0805b05e64ffa02dc34100b649240db804c8147003c05141b59d5e12347d440a3809a1a740da8115053e028c02d80df007e38620dbc2f12ab60c820dac0a3001e013434e82f100b6492402680df22a6203c19082f92ab505467a88ea703ba374c7bf92e71aae30fa051c05b2afa013202dc50f009a054434e800f00b60454051415181be013408a8733037e054439c8cdf036a2f9c353929102fe)) (q (ReplayFast.packedGroup 6 0x114249806f05f23e747b985570092374c0078f51024e3e6498084a7281a47a4200406f80aa01142498ea7002201240378f5100ea11dc2578f7f094e374c0b5802d0492022c3d281510f2a096c8688ef080df004402482630239011602480451f32157407a908b0a760aac03b401180223dcc03780b31f2e122c07340b380de01548f481470166015424084010b96178a059c06f00aa47a48e1406f828e3dcc008847d00aa3a9ca6784911f3a19ac374855b029500460a380491ba600447538f73005e0be47ce82ef00de3d8c79e8f9b0e420fe2037c349119d00460248dd3002205ac0078f50802302cc3de80491ba600b400882f1027a046c79e40118092374c0168f9d02da211c3d6883d0f2a01147cc855d108a0f3c7bf808b009601bc00780551f3a3dcc8c68f3d0cee01246e983cf1efe012c2ab839b01661ef4016845b191a3d443b5824b0276004408c81171de2080c2bc85490b76063486987db0d9a45ac062819b0762035405781d083370eb44e9418d809614bc32d92e7076612ac06a886f037902ce0248dd3005a210c05988290f7e04f408d8f3d05e20632059c8430092374c01680b3031b3e740b6c63d1ee502ce02a84950cd6158c05981470dd2052e356933f1302175a059cf972116158c8b190fb21fa3d8c7cd829505e21c940d483e30701015602a80b31f3a127c7b98f970296106c169908a8297015402480b31f3a003c0a58dd309463a9c7a8816b131d052e024805501663e742518ea7001e3d441788074816719ec02a80491ee601147cc814b1d4e12847cb841b1f3614ec845809916e9015602a8f9d01663a9c0248f951ee612140228f9905ea3d446e9802f0cbe0f3c7bf863d1fd620f442388010f5a4d446378052816701540a5814680ab3e5402a82f9031a3a9a02ac00f01663e540248dd31ea2015417c86e91d4e3dcc0b582f105f23a9c7a88f3d0cca313c17e816c816702cc17c8ea6828f012408ec0451f3102ce7ca811d0092374c016800f1ea205ac09e87bb0f4e02cc7cc92131ee502ce02483cf0117051c6e94049a7123d440458ea71ee60f6c7cc819b1e7a01247ce86d524f101260458ea703360f6c7cc801b1ee600d412480b30091066e0cd82f11f39066e7b9808b1d4e0f6c7cc8035092207c4024408b8116039e17c8f9c81170f6c7cc801b078209847788f511cf2014e1778f3c808f12840294045808a003c0cd40458b0e0f747b9847d008a3a9c02082f91f3a122c2428f971f2a003c2578127281a11d479e8f9d0b0e3d4473c8ef11a9a039c3f38599099501162c383dd1ba63dcc24884871f3a3e5417b808b1ea204c402a8f3d008e011417f8ef08337161c7a88dd31ee6015401780499ee6066c753800f1ea206847ce82f11e7a046c9098dd300360f040248ef083431b5422b419b9ee615441d48843113e0bbc17c8f3d1f3a19840078c031ea106362438f7282970f6c7ce800f1ee63e54243811d1ba61dac7a84147a6763dfa03ac24900923bc412d80479f32374c0b5802d1e7a0c9c08d81351ee61544909918d090e11f4a678f9d1f2a19ac02282fd008e05447bf84a722864cf4366933f1825011e6a684af26324cf422040459e7a046c7b9921308fa04d4a67816b231a3e742438f950cd63d8c246802d191a011409c87b90f7620043d38813059e30fc03a833f07c63dfc07886cd267e0ac45f3857c808b05ac016811b0342066c0d280450f4a1ea44008815059e0cfc785833c808b01cc03a8045008e0742024cf3d0236092417f81471ba600b40b5804904521e94039414784ca3e6479e81471cf23e720a3c587064e089413380b31e7a0bfc1248f730f46051a059c5630166096477882611ea20994124847d1ee6121c7ca866b02961b3498b933f009a085c18f414b9ee63e642a88f3d05fe15b40a5888f0b29052e84994ad028f0f447bf40b3826a533c1308f5104ca3e6412c8ef11e7a02cc7cb82ff026a085c7b181a9028e013435489f7140a3e2415d41479ec6085c12c8ef104c23d4479e82ff028e052c7c4831d2ab60c2a0a5cf5102962bfc4df833920e1052e7b182171f2e3d443928f9b029606344fb8377140506367cb8f630e4a3e6c10b94a1012a25546c88503053e0d841f1837715b1052e502809518a1051eac386a315c24d5c57840b3826a3e74a7d81f281631cc40c64079815e02c44fb406b80621cf403580790ab22fdc06c407980d600c439d873d00f2569c06c407980d600c4469406b809a1cec39a873d0be217ac1b58ca5136a36fc4b9821904e100ce2db8bf6806302140fc804d0b8a1cec39a873d00620f54a08803300d616645fb95090102482c28985610bfa172c03c821904e206c203ccae9226605c400c837280d70014265880f0d921262019c03107aa07e40358b81099500c60fc80310bde17dc03c8b81006501e60fc80310bee17bc0358615099501ae2fb85ef0add00c60fc8081000a1cec39a80310ab20d640f082d509960fb44074031810a043404283dd006212d424c403181020134955920b259a0e9c1e34005864a00142f785f7170200c40fc80338ade132a018c04f000b0134198873d000a13240fc80d8800b1cf4019806b1cb60c9472b854f06621c5472680311ca6197c242807901b21b3434092a30a2622b400284cd08c901e62a780850572368a018c06b0066) (q (ReplayFast.packedGroup 6 0x35b42e580dd2636013403d8cf9255605c417392a9025a004206ec08501ba203c96b40dd84322e3406e947c828b02042ff800f00620506040856122c617f42e5851d036504b6265816107920c24441827c80bb001c354805c810f003c04340b1949218d44f6408787aa05040a280070ab2021c2d082d50ece0cda043c14500620f540588575025a1a54043412d828a02c4018888881630f545218155028a001c058812d07aa17140bb8085079e132c02693fb098208645f8947f02e1055609683d5010222fc8708ec6825b0204ad6812d028a0f5404281550ebe05e40b094c502ee132a0bcc25b064505562d2812d028a00c42ac9266825b0514003855901021cdc35487310b1604b42654145810206142ff4141842e1d2a084c6e92a1a0642081c889006213ea06ac15f0211033e6188a1520420fec80c407b8f6250b2000c001009a0afc2648141000213c403d8a7f058e05545328783128a1474067845114da0354a5080a70205033e278800100f629fc1638a65128a082c0aa81790282062c06a8a6d019e051453b40cf94fe01ec4a284f10002299416381550282082c0bc818b01aa29b46a880ce8317251490e8205148105e628e8a7d031611ac532858700de16742d3870d0d3e30f465990ad14ee481435991ef26f90506278800100f629fc163815514ca2514105818b088e468c0a281411aa229dc067859d0b4e1a7a067c0cf14ca47bc1bb88c925ea4b3c38893ef02f209fc52040cf94fa29944c7851d019e23cc4194179807e52820aaca7b0ffe54a44a2814d02f229f4351815514ca082ca7093f323de0c9cacd84e082ab29ec532860d149605548f78377198629020aaca7b0eaa2514a9487ff029a05e453e86a3131e29943c185a9106621bc2628a7702aa064c9138a5e832725145328a7b0f0616a44178819029a54a4a508171014e0b2c8fd81d7259505e63668a650416263c28e86ff27e620cc3a8886f03e24b3c8f787290cf6129203dc2c7057e0004278818b041a05340e34001a0d613c44f885012a9629c4382807b128a4e2c4c7817928a23bf40cf81cd1986232453e8a4b05960b5c069800114a905e6532807b128a02bc0bc8a7b23a620c43fa86a9032646f45204193809e1d1a0bcc70509da17d43a2407b931e08040408a7b14ca064c520945123a602d42f283a5106620dc4188a6d10de20343e787f500f609a40cd8179032a06b452f813504d6292c35480071b3a08940f98a7d03e212920f9c7050f1613143b88a7709c24b1c52a419b810229ec8e9883310de263c38290af03e2073453e4193931e0804382819b039a17140408a7b14ca1e244c78a7d0a3a07cc0c98085060a49ba0f9ca65215e44f40f88efd26f5066e532898f0402066c53e851d03e6064c85791c103e242b4439913d10723bf4067419394da02042c88a7b14ca1e244c7819503263bf41ca8833106e21bc42e81f125660f7c8569447247a1fdc52541f3810a066c28e8a7d14ca263c040870508a62b6c419886f03e249bc27541f188b611a49628a76839f073c8ed41e19c1e139c72140df9f5e037c75641dda28e11dc5bd41d1877e5652091d2bd024607442c18549021a02e446e41d1a39a388c05c94c4837b14f449341bb9cc606ea07cc36d12962afc54480d301f21ecc41a8c59155106ee6d486751c1506c620c824083572f1c8a08b988353020406581a9001e00fc040938d035506a60d4804d0ac2542c0408d931a4a481401f8cdf22c6003c0cc938d007a02547a58e9d03623d6c41d8f3507ae17cc08741b18b8e40420d4c081019606a432889551b22158466e81b1007e481432a878d0efa0204328938d0bb6029c66f8d7529fa00441b682c48363185c0d48e21009a06c49168650836300fc040938d1c42003c32281ab812a4f820d4c5b528e100ce1a2803280e30a5403841a582be4122059c0c10165066e34d82ea824700540ee40ef8c86078206bc5b50461033e104826c8073125401c40a18f12260a04fc55b0bd1011e27a80a0807307d40dd40298052132425180ce805318e40238039005201340a78123035500a601483d707b6027c06795770ba1033e023863907ae0f6c2e680d919ba035c177921b2451027e0238639013e066a023c639078206a40d280290072006c10d80d704ca0be402383d7019e06c406c85990a8a083c1d0828501dd011e00d8265034a06a4014804720fe17fc18c82f9035203620d8c4c9094603620d4c01b04b2006c01485b505f2086c0d28d0905de319c01e803925fe085c1eb957719ba481c1b0878d0616203c7ed41a5805200e41eb804f056602540088df5271a49ca04fc09f01ae47ca04fc0d70b9a0a3404f876905de0d8a0d1c4930c51066e2af8d930c02174c629418d921223ac71741458316186c1e28469196613a43b3875d07d60d540a283c3197612ec941416da22244e20b3d56528950546a1c94d30d8e1b0c140414b834604320a3c3b7024d04f673d93e6824f2f549a5411d8a7a13d472f40c9809a03242ff40e787ae0042059c0810569026e4c68b4314a5022e6ac8f7880ef24ac0fe8a5a80eb4ddc190406f8b3a565a02ac61d0c32186c539944680a71afc86d40498dd2548a022c49f0135004600883cf028d00467b9806f05f23e740078f51002201246e98c8d1efe011412d8ef102ce014a022cf7f00aa) (ReplayFast.packedGroup 6 0x8f20aac031010a4b644ae900920d209447054153842e13820a7cfad04a237620a2c28f08f104ce16f82b7026505062f082c8826b4e94557870a825b053ca3f84450995042e08f810a8257125c2cc95090af5049636786d30daa074a091c50502cd042676a84e481e7082c4a540ef862250ea051c04d0a2501be1ea806e80f701ec02680a080f701ec58a8b531656258c5ab82d1106e1ed44ea80a303ae113c90e87b702462ad2051cb2b12c601ec58a8b5705a220bc40c86fd1172082c5a992cb0596028c077867b007a05c2077c5e1072d028e03d8b1516ae22e4595896305a220bc40c92cb059620cc3e280a116a603cc09a80ef13aa42145d28aed0c62028c0a98e4b03b20d1c53840ef962a0b4441888b301dd03ce595896305a220bc40c92cb059620c445986fd16a6072c278826f224d03be2788d8081432cac5a9807b162a258c511921f106e1f3c050920f16ad028e105838515da18c40a980a301e605ba050cb2b16a601ec58a89631446487c41b87cf02fa2bcc3c5869d25aa13c446c890080f72cac5a980a1144603bc5ab87071bda013c03d40ef9446258c595921516a502864ea896316562d4c0268b5702120ddc55a80ef0142048e10b8a7081df17842278789106620bc41a880d21e622940779241239e50bcac18ad116821d5416582d71b3a2bb41128186821327540268b5712c62cac1058b5323a220c441a88b3114a042446a92410bc22d445688cc30e224fbc2ff86311fc504264b1804d16ae08ec1a394bd14e201b42f08df281df09a413c911915a101ee03d8ab4810f08241bc808709fa103404384d3099e488a076ca4900210376228801081ab111c04091070c3642dc06b8654809f00c402740c5924a1dfc1174087839e3b7a03fcb2b13aa0ce45aa407ba03e20c43fa8375237901d600a801d0472436a037c3cf07b60044024806f00f6302c8e1807f26964fec486876f0b9e135c2608087018a132403a85af0b7a4e8c4ab880e80eb01241e7807f018a13249a58075293d0316024806f07b601fc1e7934b0ede4fec008807b1816470c48684d70982021c93787610c1239da043c49f03d501fe024806f00f60044605807500fe021c8e18099042e337c948907c810f127c2ad85d7021101fe024806f00f6470c0088c0b0ffa02641e792a500fe085c2ae803f17ce04ac0b8800f018e4e8c0df85250346398428e84c900a6294a03fd1c300221504605407b81ae00c4043406f81ea00c403d4049809226bc07a404980220f6c0378081006204346058e83286a43ac16a8b5d042e01bc04083db021a00440188c0b21d650d474182d516ba150c1e7807f093e012402680c1807e471203fd3fb021a49bc1c880110062302c2de93a3101e16f487c809914ce142c67c907c80df0f6c03f85590476013c07780870b3a191c0878d2502fe01bc361916e80df16d403785cb22c61002043c04f0ab2482c96680e91a4a055a03fc011089200446059287238650d416a90eb0a8614dc87c87fd0b6a194c4b693a301da441c21c95b280f703d429d804f01ae438203ac5b5001e0312018c00f010e021404080f1006201d41e4804500f617fc2378a83009a1b7c03f84cb094e1b24258880f256613cc06e8249028101fe018808100f61aa42ff407b8062020403a80450abe171403d84950992130c03f9349216a5224a4d951f0442085c3c883890d960354121831b003e048c060870f0895048e040807f0062157c0228be081ab020403f9349001e01d403d84c3216a132401894890f220e2436583c9010a2bd4a2e8e37001e02141789377063901fe03d86a9006101ee0188081010e16cc39b873100f645e49a68d65000e47d203dc031010201d42d985ef0e6e0f242af80850a7e199c346866b03ee132c184815b03ca035203ac031010e021404083dd00ea01ec2d987370e6217bc1c7825480f701d40188087010a0f742c482a680eb00c40408087010a0f742af85030bfe11bc9ee838d096a1aa4265403180ea1584040803126920214155905f260601ec51c859280f701d42b0808100624d2404282ab20be01ec98190b5246a144476d945280f7131c03a803101021584a4d85f90b924c0c3c8817f0556130c2588288806301d40078087010a00c42fb85ef00f6114c0719409109a08843e6812504ce01fc0918546824b114c071884d22f2003c018940903064e3c11085f70bde021ca328313001e00c404284cb02ee531457c8ebd117d01ee007803100ea17dc043807b0f161bd435d8a1280f701d4103800f006201d42f7807b21d6404203dc07b00ea003c01886fb0bde06cc1fa914d034e2874511407b801e00c40bb892880eb02042ff804d010a02042ff807b02ee003c08184c9024a04b4407830d00e904b60408453098617fc0078031259a171496b89f70366461468581a6824b01ec04082e30bfd01ee043800f010201ec2ff8031044d01ee04085ff0996021c092807b088e1fe4836812d001e00c40aa412da89a082452480b113da509c59f407b828a02042ff800f0062132c043807b025a05544fb88db20463ffc8309063053e1b549d74155810e02141068cfd2a9e07441ee412d801e00c402683c90492132c253800f010e021407889f711b60f8406ed0071bde3fd49e98fec80f702042ff800f020605149668031241617142b0821929ae)))) (q (q (ReplayFast.packedGroup 6 0x25e2043d51d25dd01d600d83dc80bb281c195897c808f0214003810c8087001c0084021808e28a200fc02f0751001e018800f004201d434e86a90d4e021c00384cb21f64ccc06d88bf1155001e01080750d521a742658453010e001c99988bf0086007c11f82450a7a0394a828a44803f010c03a80210d521a742659333043a1a543538087003e0234399873900ba0624ab5408d804201d4354869d0996057c00f8087117e0f2492484c12a72291427180b88087008403a86a90d3a132c1e4808505ba008403a83c90d521a74265808707aa001c36282550d4e26e499988bf043a0bc40468043016603c40d990fd0bb103c6010808700ea1a7435484cb266622fc10e845313ea02e40f28039215e0bca05cc021010e01d434e88bf085624a2059c9b90e72144c2d1868f097212c4277818f15cd023617c8075801e02cc018845301fa01d407882ac80eb00c40108103016601d43a380fd08a6087402180850202041c05c812102e204a4013808d099614241f993e0811b130c0d286030a2602341cf40fd8062114c0598075010e0bec1ea808501fa094c43b82e50daa29f207ec253054102ce04380810042056c1ea8007008600c4229874702461424a5a812f044614d407e8107011e52bc9558d9b032e090453d8a7d27c202cc11b40fd88a6021c01080310e8e048c28494b50926010c081815b079203f4096412f88a6021c01080310e8e048c28494b50926010c081815b079203f401f812d81b622ac04380810042056c1ea80851322179443b8a9d0542385c4a183928247010c0108103010e056c1e480310e8e03f40b884531cfa1d74091803f01b604b49cf8024825b132c1e483091a063b6445f90ad25ad048e021851308a6021c11185370a72048c0808107255633e4875814500ad048e043802102b600c406d873f0062315207ec041094204b206dc08107aa2af412f814f1481023626d8308810f0f540428087001e099a043c02102b600c40218453010e023c43d4087804200c4043821b011a036c00790c309961d1c250817081b70084a6982351ada415c10c821708a600c40038043088e0b6c18b8549171a17648e283ef0e7e07fa046c219042e003c02180db101e02342298031011e03c68568a8681b700842298031000e010cac094af10f50236229803102aa4f8408081071c05021e10c8217001e010c01084530492001c33d86a90d3a0bc417c84cb2186021cac094af215a00c44078a86810f00840188085010203c44079319010e3a748b689e51e9a3d5c6e5913713362a7c5508a990b1a00b409a40879a3645249fe81e320be14f4682407587aa0502010c4530062021c0108b2716721e040978a65011a111c03a8acd01b603f4091834315c6178491941238bc23d6207ec08d025e138435f83270042272c07e8043010a0bec9bb8c3706424f3c17783011b9901d6046812f01fa0214091832709c21afc03a815923ae0c8416c8167002e09ec526412382de021ca30802188a604bc0918a7f13c60cd4043808d008615cc22380211699048e0978043024627c4046808701023b7c41a88a50ffe111c0a6863a8247021c0218573088e05b40bb833512fa0de40914177888e4fcc302860b0c1a05dc2298ace82ef08840b7416d8bc2021a010c60b004205362c38140811b021c021812f011a1e0407e8447029a299450c8b370b1e114c593860b09aa17842828b33127a228445190f31166557c5829203198631f20a6c043010e04bc07e808d0a3a15cc22392190ae61474a6e87510c0a182c306814d15aa47dc3fb8b1f04d236ec518414d906a2294046844708a62ecc536408d8a3a111c53f8a3316722db4698808c825f085c07e408781fa085c0408b350102277c53d83350102277c0218a2f16d6075441b882d010e2d8c0188453001e14140ea88370f9e0de40978b1d16e2029c89f412fa5ea42b4a5340fd810244340188043165a3daa021c00f008502ce2f28a40808701340b6814d0086268c059804d029a010c07e80bd016e04bc042816d041a05e45b7829f02ee461c563839f0dad05e605b80bd009a05340b680851ab610ac8c382e0825f05b40408abd009a04bc0c082a902f224c495785e111a105e62f089a882ef0214170414d82da286a021c085039201340b68081221a010c059804d025e05b4042817705c205340e08947230e25ac7d4842b02be132c36b82be82ef3dec0428dd902ee02dc05e8101009a04bc0b6820d0332274448386ef0c0605e475781c1128e22dc062417982f211f424384f91f4505e6078900b0275010e059804302ef3dac026816d02ed010e026816d0102443405b80bd02020134097820d010a010c7d48179029a0bbc17c89052b06327c4e04179a5160b844e840439bb206640e085651d5e0b843018d5b13a24bd4ac1851115fa11f402184f6816703f40b680b282ab020496b8abd088e2a244d1803108a62a1c1ef8aa915621f8437f412f825e03f20a7ca0f157d04be0b6800f025e02ce04080b3009a44347ac414182b602140a790730062132428d895d02820d0c7aa82fb1c8105060ad8085029e41cc264895d0a36085c00788c502aa3d540a08a5882cf087478a414f82ce1b3404280f1079205e46ec8f7b005e053a0bcc15b02ef0204886414f9f5a37647c294930e16053c0b7c00f1eb1059e50d815b8062) (q (ReplayFast.packedGroup 6 0x181c10d85b5015a02d47c690e4828b00a4adb4141805244fa095c099018d039e52480e68013170c1398277056e002444041278dee06ea08ec61f0bb104361a786a481d3013434e878b0992001473e40d9a296077206ac1031e9101461268050804313d401040b58052277202dc02900b502c601493c0815b00a4327403983ca00e2050c02917e9026e014947a80ff0c9c04d40798aa607ea02ed58306fd014e248876a809314dc08e4045892235a2019c28724bd001600281410d52001401484c901b100160278049000a013402780cb005200cc511805300f238f4719923509162a0c7214033809a013c0658005006602d471e823b1c5e00a428080a100fd0016026804f019600a4966803304760114002873501d21cec0ab8bf7016201ec02e80ad1c66390c0f08485025638ea058c02901d208ec02792cd0e6a055c0228bf7000a010c058832b010900ce0278029021a013c02689a313ee08ec00880d5156a04dc09383d707aa38bc6cf8e0f1c7e094452083e1203a0be40194141809e012209ac627287904be228807481e7135c67a849b0a8612cc68f93450ad21d92003c00701e504b600386d080f7001c03d405b800e016a050c007014103e600380f881d3001c0744127800e2f4a02fc00700bd00f6003803c806f001c01b4123800e4a5a090c0070b810456003836c8223001c4e3410d800e10ca06cc00701b10426003945a820f001c2244101800e2f9a075c00727190396003931e81c7001ca9440e1800e4c4206ec0071855031e00380c68197001c06540d7800e083a067c00712950336003894c817f001c4b240bd800e256a05bc007128902c60038950810b001c4964081800e24ea029c0071271011e00389708087001c4ac403188b2001e00780bf008e00fc042808f000e010c066951d0ed24c6c04c803111d2033a021c0850102014c02184e5276641b4a26820901ca02fc5248047007e03344f680b1013203741ff8fd8810b083401880d7017e010c04280070102052c9b4891080a7021406b800701c608342db83dd098e014c694811080a7035c0038085017e16dc263804701c602dc05e83dd0062010c04080cf28320134070944d149241b48c183770656014c57d40e181ae16dc00380e081c7035c2db8047006202fc0218007010233e4955803f004e026406780b101c3298447640d780de001c042810d000e0214070804307ba00c4040859101ae302c9d180f50a3a138421a809925e64e5c96c40d781ae0384021808101c61642070c241010a001c07580e12afd03ae07580d7841a035a075c0bf020203ac4cc8107017e040404293a7165a040a083c0eb020202fc12f40eb8202021407581039ed209446e640eb820203ac2708085000e4e9c50593fb186d03ae28e8100817f04040428007040e085c083810902a6040c0ae812101d610d492890dd197202fc08a4121800e049c3e686a10b31042610b83070085041e10b8043060e138410b81030b561684042800702ba03ac8b28147235e049a081c007077a475c0f2843e820300c400393a280a30bfc028822a81ff01bc014902681fb0cd48ca40f180524b4a02ec05d143103960218081021241b206ec375016a0a8a06bc085000e044206ac029000e016a064c3db07ae01c2046c30b127e50dc4ba8a94810f00a4156407580de01c6014865080d700a48f640498bfe00a62b08071009e08ec01480c91e96013430085cb1f6900a602486430052013c038844704764404ad54029810201c4223806b0092190c1ee80290ec201d406a804f0c2e032c2658087011a34cc845408d9cc21b747f74087810201c4223806b0092190c1ee80290ec201d406a8db72ac2484203ac04f0c8601c4223806b00ea03fc2b089b48093013c04080cb00e2111c02492070f1a01c422384010b963062024c071088e01ac03a8071010e111c0244087809e01c4223806b0102186c22181e901ae19540f781e719ba1e341ee802906ca021c0e1830b299501c606e80e70476043c027801100e219143258561011a0e742c0864903520924040862b038a03946ba86010b9645f47c7917f0a9e1b5429588951126211444f80f108fa130c25084c925c240d4365863d1dc23ce2078c0950a35039611d85eb22020dac9ad804d000a21d4289903716fa3e3c4d5917e811b013c0088071035215843258645246a172c851925d225e1804857802306d60cba038c011009e15840d48223002e01c4324823b225e45f47c782511b9e0c3c6cf4071809e15841118017002a06a4008804f0c9208ec0878081225e01c4880804d07ee063453e40718476192c322810f1aea364c15e8601048609148bd8ee103de0d9c123903680d7013c1e48011047601ac6c9808d07a2043c03080b901ca146c6ba8cf72ac2460c25b83c91a9a02048838a491cc201c442993f481cb01ac6ba823b011a02e46c983d1021e018467b95611a9a02040728597220d03961e4801081b716d413340b987a24ef4087408d87a201ac11d83b7021e02348d7856105790236046875f0476043c1dc83b70792013c0358561057a180447d81bd263202ce10c8b8c811b0f3c1e490b080d708ec2f8878d0bd601ac30d83d1021e01846199245065901ae11d806b07a2043a035c5f50bd61e342f8808104760184619918307923534231861d009a4944a1e80cb00d6) (ReplayFast.packedGroup 6 0x904520800f246d01562b1804d0e7201141af854907d20672029c7390e6635943548255009a002454b8030808b00242188030806b18cc001402782022e82006c00d055600fc02a86a927a2013406380930256002403540218012048a006c2170019007e0048030801b0174155800300aa0a9401f803d001a3a8403e841b08220084755400d80ae0174155800300aa0a9401f801f001a3df420284111f2600860388010801b00fc02e82ab0006015c0068721001e008414a82a500aa00d405d8099003e009c28b4035818e066423e8f4b04ba1a1445a87bf027605ac00d8dce804f00247888f710122000c2e18c770e4211f42668109182600c421283e710ae215442487f3113e226413b82750d0a543c1a9860d024a0112010c2ab0006015c02e800d0e42154c14a82a500aa007c23e803f006a008420284110022014c0388c85004e142c06380890752400c2079191107a19743f68275001e183409293e0804f00fc152805500ba0aac02b800d003e000c208801100e2101401a80270176145a013c009018e06640dc81bf006201e47c5813125f2009c301835100be23fa038c09925e604ac902850b037e4a5487381290aca150c6ad82e680a73c4c04c92f3025648140cc850b00f24a5478b82830ac90086298840e803f002400d800308fa007c02980a508360f2401088e080a73ddc6e78f79000209440078f4a808b0ba47a5401f87aa0292006c2ab0006015415282951eda01c47b48f5d0b0a003c7a48f0f007a3a7c23e83db09e23d7463880a71b9a05ac2a9801f00a6011441e800d0016045c08c87ed04ea0b340698203036d01c61558003054a3c3c7b6803d1d3e01547ae8ba7082220f4008807109263d941e4835b0ad63d7a038c5850005017602b803d02e1015e02a82f70556127c35180030a3a223202ac057009a00fc09582ab054a015402b8c0b009a158c01f80110256022a02bc05d0556304c004805500e201741788563054a00fc15580570176560c0dc81bf0062144438491b705e201bc1e486eb0dce1b7c3968563042e1a440ef8bd50b4501c602a807105560a9401e82f10006158c03b405d80aa0bc403882ab0006158c152803f007a0a5402e807782ca0bdc01c91a526122d0c10b82ed010a12a403b8f54810b1c94042848d1e223ce49788f4a810b3a3c74d92f11d39017604c851100ba031c26b81991616021c0468085069a0252043c0871e2102560048b1c811b025479c4085810a021c046834d012b3cfc2438e9a811b178459040879e2e121c74740859e223ce47ba834d0216200c41285e1070101c603882ab010a000a038c071007e0134095407180e20aac043800280e301c415580550ac60a9401f808b818a015e004851b0a2627ac399803101ba038402b811d076a19ac5ea8462810f0134042c009010d015600482ab000601540268085010f2d4c2f08b56810b002402a80bb009a0a9401f82ab007a3fbc73085112b1e56cc0388031023a087c0b8800f17e24f34061862880e30aac609405580aa0aac1528071010a137405f89d9042e2cbc00d8a75001e03f2042c2ab054a0154038803f025614649c0831480e300fc09580e11b362bcc18a4055801200fc155805527a2031c095809300d7048c6094055807a4842028c009079200c47b7842507aa022a017c003083e00940798e3a8007007401e91c300060f5c6ec401d803a000c6ec401d80363dec75783db1f5a524c00e8fb1006a098412c8f591dee0f5c1e88f85005e1f944228055075100be02882f11e8900765d3883f0f32006c13082591eb20b0c77b4003800601bc7d640038012007402a8f7b0006009472083c91f0a00c40258425110221443d6802f01e63e8c24282f91f6100be7579005178e0bdc7ac4003801211f4017839b007a04047579005036a3c7424383c904263e8c0188f8500060bc4212804b1f223d146ac809102364c7202ac47d1ef6470c60980f5007a00fc757812b090e01347d184d70a210076032801d00aa470c01e82e102dd015600480551ef500760048f7b00ca007402ac3c907aa23f4010c4250061007604280090022113c4ef4009803a0024010401d825e003c00e90ad0012021a014c12708410076038801d07aa03b200ec01d011a043c02a80ad00e20024014878f00d644fa046c0e700e301c401480090e7d01c609790ac801300241eb807107b600260078149001101ae00e825e801301bc0388447021e0894035847d005218ac09780b9011a372c7a58f591eae3d342aa801f107a21043f68795113606a415282951e1a3d2420285c30012543c4f282f11eb5023600e851c80d701ac07f851b00d600a40628075807e04aa035c029012a3d2c7ac924700ea02546e5812f1e9600bc0148f59033203fc0968e9d1e924f84875800318a63d4c03c8f5a803b007410b81a8803b0074014812f004242b44738257227e00740978021215a239c1168257014216d405880f1013600a404a8cff011a0e2a00ec00f003900860148024803b00a401280c901b616d4078809b00d604bc05a804d0f1a11540908d650912008400e809d01f6035c0bd816109961e34014810d18bd02d605a878f025e01ac22390ad07be032406d82250052050410b873f026502d60a08095019216d406d809b00d604bc0569447003a03ec04e801701e20084244814501ae))) (q (ReplayFast.packedGroup 6 0x3a4006800b0112044c0014011801a002c1f0801101d2132401d8015001a002c80e401580f61b9c36f82f1001208d45a1925f03da00e4024851102c9004626384c90016004400f801900120052008c00d00164074006800b0112166426384c9001200ec35f8233046a02cc011807b1fde0094730802d08ee5034008802703ea0082014c00d009a016a009c00d13462afc08a8007002605c454982cb06062aa4405882f0101006601a800d80de0024017804f001e132400684c700320164014801505e244fc5a18152805300bc264807a803300bc0078017042e000406a801b001a132402780e901ae00640308515005100be103800f006500ae15780f8803f415c00f4027855e0d2a003c29f000d00660888018800f001c55440199b9a19f46e54001800a000404280028003013400d800b00ea263c04580e914fa290419c8001001e006405b88f913e23ff40338069015e0414aa98833106e075c06980d102a220343e781af00622952012c00901bd001e0038ac1157e2a4c55a867f2735007e00f8a4b0016085c544401f8492014c00280030bc22b5c074801b019a082c3c48a4b13620e642278d3115a9004e01e84a11251002601e8041000a00f48e182ef007a005c002800300de0094a3b801f01e60f2410a8425193200dca4980091b9e38cc0288f751ede00ac428884b0cca047c2b5804b0026221c05480ab0bba177c02e8046801300140378003007a00dca4984a105de51dc10a8017005e107c3328d9f1c6a15ac0258c230bba170c0048e25090a0be401340379ef2107c71f403581062a9a016c0050069006e00d80e9167200dc02a401b8086426c0228b2b166e002c021802d00ca299402f89cb00da42f419d805716620edc00d8dcd00c623043e487b503b605d2031c9cb008601b419d90bd089a2864035858f15521b6436d867f0d622ce41c1806310460ebc700405f939601145958b3700862994032806d026e05cc03887c680af010c4e5844d164d011659b802d14ca010c4e590bd09862cc2016c05700be299403b804500da003c01640718f6603da032c055089e010a030c1951986480c0d8405b81d2002c1f0800527c2030489f403f8016268a01dc01704cd00de002807c80670014006913e80634ae418184d10ada0842016c0171b95006600d8dca802f005c1eb8018802f0f5c008800d002e00b401b88ef1ef5005e208802d0005005692681708017005c0058005000600f403084a100160bbc19382f9007a001400a800300b6132c8618168803300148e1400b8016005e00780051156040489b400b800a01bc001800b0532005c01f829501d6040478884051e25002e00580031d3e3d7c00c83d701263d7200ccf690a9a373408180328017005c1e8801907920f3c081800a8033005c001829907a200fc14a83c9079e002c07286ae802f000c00c80170792470a00cc003006219b400c838b053a55bc6cf401980060064032803b1ed1019600c8003299a00ee2a680338bca06aa018ce9f053a383a00cc0652052040a00bce35053a3d7a00ac2950e7e00ec018829500061cfc17886eb1156158c17c806f00e24c8400a8017003200cc12085e5011500ce34886a300de0a54862813d006614f42c18f2505222324a9c84c700e6058c03f829d161501c6018873f05f201bc375824904ce01e4530807080f31cfc01886eb115601bc36680030066160c039829d18423da46e68e9f1ebe153497d40318062000c02d84c9010d01ce01882f11c5a0be47078e310bb61cfc2b1806f1c7e15347199035083638f40398e3b090e0ea408d883d108e20043e0810b06de04fa039c49f007219ac5b084c7076a30bc06c802305260e32030c5db1c8100ee1e883d703d200ea02dc05b0bb601846b38485005e390202dce43053a3db2018c04d052a032c0188041800a3902018c04d052a016c0658005000600c423e86a90a12003c26484a107aa40d42f2913f004a2e8403c8d9704920a6c0d089bc806300140018031008217940044031800a013414a80cb00620092020c04d00e60a5406585130e0a013483f8005052a1cfc1778041119251fc95a4073809a0a540658005000601860f0829d29e1016e002804d052a032c8e1400b801600b6006805a8017000c01e800d0132003c008808d011602241ee80610b06024404a8f4b1b9e3a84016816b011e3df436a89431d9e3dd444a88971a9a1efc3d5881700e60cfc00582fd027204d40cc82c0811f373c7a5803d1d4205ac01f800d05e23d7414c8f11011e025c026828b223636244e8408d800602340084099801e0044133808b0132458c001808d8c66023204cc00f04ce022c0088005000618cc7bc84131c7d0256001809388220042048c011011b10447bc405d809a017203ec5e1000500ee03e801080631a54353808d09ae00c417c82f1002201f40a183e9049e027c12a857f07ba00ec077408d8d52028a004c00916a501ee004807a8117002453d408980122af2043c00916bd021600487fe8103002456d407d8012041a03cc009132101de0048b7280eb0024071407180124cc2035c0092765017e00480bc80bb0024040405780122cea02ac0091669011e004804680a70024569404580122732018c0090062013403a8053008a093c02a853d0aea2edc02e873d0e7e0ab402b405d80a61ccc4b3932680af) (q (ReplayFast.packedGroup 2 0x5c0018001000e000c005801b01fa0012003c00d007d001600680ce8007003c037800d0052004c008801500160224002899d088e000c00f800d000a0024005801d000e127c4464003801a001400580028027004400a8019003e002c0148012803300340058089000a267422380038006530c0154015800a) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35643 : (runProg 6 (evenMask 217) (s35643,get4 s35643 0) p35643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h76 h82 h88 h90 h94 h96 h98 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7670,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z5115,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1928 38),(R (R Z6116 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2804 u102 102),Z6853,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u100 Z180 100),Z3756,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1058,Z5310,Z1058,Z1058⟩,⟨Z2142,(R (R Z6367 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2986,Z7025,Z2986,Z2986⟩⟩,⟨⟨Z383,(R (R Z4300 u48 48) u112 112),Z383,Z383⟩,⟨Z1355,(R Z5655 u96 96),Z1355,Z1355⟩,⟨(R u38 Z2366 38),Z6487,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3151 127),(R Z7344 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4920 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1525 u26 26),Z5947,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2635 113),Z6663,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3266 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7710 u94 94),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5168 u48 48) u112 112),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u38 Z1944 38),Z6144,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2847 127),Z6920,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),Z5361,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2175 108),(R (R Z6390 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3006 90),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4712 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z5704 u48 48) u112 112),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6530 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z7424 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z683,(R Z4945 u76 76),Z683,Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5990 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2681 100),Z6718,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3327,(R (R Z7554 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3635,(R Z7752 u98 98),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z965 u81 81),(R (R Z5204 u48 48) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2027,Z6264,Z2027,Z2027⟩,⟨(R Z2885 u24 24),(R (R Z6957 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z287,Z3863,Z287,Z287⟩,⟨(R Z1176 u88 88),(R (R Z5414 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z7116,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4771,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1422 90),(R (R Z5819 u48 48) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2532 113),(R Z6561 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3225 u94 94),(R (R Z7497 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z715,(R (R Z4991 u76 76) u96 96),Z715,Z715⟩,⟨(R u100 Z1801 100),Z6025,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2706 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,Z7599,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7827,(R u65 Z130 65)⟩,⟨(R u82 Z1010 82),Z5257,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2105,Z6326,Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z6986 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1271 90),(R Z5601 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2338,(R Z6452 u94 94),Z2338,Z2338⟩,⟨(R u108 Z3105 108),Z7169,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4879 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R (R Z5859 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6596,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1873 38),Z6066,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z6810,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3500,(R Z7640 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3561,Z7683,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z5125,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1932 38),Z6123,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2811 63),Z6873,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z194,Z3771,Z194,Z194⟩,⟨Z1065,(R (R Z5323 u48 48) u112 112),Z1065,Z1065⟩,⟨Z2146,(R (R Z6371 u24 24) u88 88),Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z7036,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4456 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1369,(R Z5661 u96 96),Z1369,Z1369⟩,⟨Z2380,(R (R Z6495 u94 94) u98 98),Z2380,Z2380⟩,⟨(R u127 Z3162 127),(R Z7360 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4925 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5959,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z6672,Z2652,Z2652⟩,⟨(R u63 Z3273 63),(R (R Z7539 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3603,(R Z7731 u94 94),Z35⟩,⟨Z940,Z5177,Z940,Z940⟩,⟨Z1984,Z6155,Z1984,Z1984⟩,⟨Z2855,(R Z6936 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u38 Z251 38),Z3831,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1112,(R (R (R Z5369 u48 48) u96 96) u112 112),Z1112,Z1112⟩,⟨Z2204,(R (R Z6395 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u90 Z3010 90),(R (R Z7089 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R Z5731 u96 96),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6536 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,(R Z7445 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z690,(R Z4951 u76 76),Z690,Z690⟩,⟨(R Z1736 u36 36),Z5996,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2686,Z6727,Z2686,Z2686⟩,⟨Z3355,(R (R Z7562 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7758 u98 98),(R u1 Z91 1)⟩,⟨Z970,(R Z5211 u96 96),Z970,Z970⟩,⟨(R u38 Z2033 38),Z6288,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2897,Z6968,Z2897,Z2897⟩⟩,⟨⟨(R Z296 u102 102),Z3873,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1181,(R (R Z5450 u48 48) u112 112),Z1181,Z1181⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6420,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3063 127),(R Z7128 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4792,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5832 u48 48) u112 112),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6568 u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R Z3229 u94 94),(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5005 u76 76) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6031,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2731 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3437,Z7612,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3706,Z7849,Z152⟩,⟨Z1023,(R Z5266 u96 96),Z1023,Z1023⟩,⟨Z2110,Z6346,Z2110,Z2110⟩,⟨(R u113 Z2943 113),(R Z6994 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4072 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5607 u96 96),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2343,Z6458,Z2343,Z2343⟩,⟨(R u108 Z3111 108),(R (R Z7308 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z576,(R (R Z4894 u48 48) u112 112),Z576,Z576⟩,⟨Z1502,(R (R Z5869 u48 48) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2596 49),Z6608,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5056 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z6087,Z1911,Z1911⟩,⟨Z2775,Z6816,Z2775,Z2775⟩,⟨Z3510,(R Z7645 u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R (R Z7689 u94 94) u98 98),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5135,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1936 38),(R Z6131 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2823 63),Z6889,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u81 81),Z5345,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2156,(R (R Z6375 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u90 Z2995 90),(R Z7072 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4548 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1376,Z5686,Z1376,Z1376⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6503 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4934 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5974 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2669,Z6700,Z2669,Z2669⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7544 u24 24) u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7737 u98 98),(R u1 Z40 1)⟩,⟨Z950,(R (R Z5188 u48 48) u112 112),Z950,Z950⟩,⟨Z2006,Z6166,Z2006,Z2006⟩,⟨Z2870,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u38 Z263 38),Z3845,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1148,(R (R Z5393 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u108 Z2218 108),(R (R Z6400 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3023 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4751,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R (R (R Z5739 u48 48) u96 96) u112 112),Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R Z6543 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R Z7451 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4964 u76 76),Z694,Z694⟩,⟨(R Z1787 u36 36),Z6007,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z6734 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3394,(R (R Z7566 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7766 u98 98),(R u1 Z104 1)⟩,⟨Z990,(R Z5236 u96 96),Z990,Z990⟩,⟨(R u100 Z2062 100),Z6302,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2908 u88 88),Z6975,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3878,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1257 u26 26),(R (R Z5490 u48 48) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2314,Z6428,Z2314,Z2314⟩,⟨Z3082,(R Z7134 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z512,(R (R Z4834 u48 48) u112 112),Z512,Z512⟩,⟨Z1454,(R (R Z5843 u48 48) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2544 49),Z6580,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3238 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5011 u76 76) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6047 u24 24) u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2739 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3458,Z7621,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3722,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1037,(R (R Z5294 u48 48) u112 112),Z1037,Z1037⟩,⟨Z2125,(R (R (R Z6357 u24 24) u88 88) u94 94),Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R Z6999 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R (R Z4173 u48 48) u112 112),Z353,Z353⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5637,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨(R u108 Z3116 108),(R (R Z7313 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4902,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1509,Z5890,Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z6623,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5069 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),Z6096,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,(R (R Z6829 u94 94) u98 98),Z2790,Z2790⟩,⟨Z3522,(R Z7650 u98 98),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7695 u94 94) u98 98),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R (R Z5144 u48 48) u96 96) u112 112),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u38 Z1940 38),Z6136,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2837 127),Z6895,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1085,(R Z5352 u96 96),Z1085,Z1085⟩,⟨Z2168,(R (R Z6380 u24 24) u88 88),Z2168,Z2168⟩,⟨Z3002,Z7078,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z411 1),Z4676,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1383,(R (R Z5694 u48 48) u112 112),Z1383,Z1383⟩,⟨(R Z2399 u102 102),(R Z6519 u94 94),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3184,(R (R Z7407 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨Z671,(R Z4939 u76 76),Z671,Z671⟩,⟨(R Z1631 u24 24),Z5982,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u36 36),Z6710,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3320,(R (R Z7549 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7745 u98 98),(R u65 Z63 65)⟩,⟨Z960,Z5192,Z960,Z960⟩,⟨Z2019,Z6244,Z2019,Z2019⟩,⟨(R Z2881 u24 24),(R (R Z6952 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1167,(R (R Z5404 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u108 Z2225 108),(R Z6408 u94 94),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3045 127),(R Z7108 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4764 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1413,(R (R (R Z5749 u48 48) u96 96) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6555 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3215,Z3215⟩⟩,⟨⟨Z706,(R (R (R Z4987 u48 48) u76 76) u112 112),Z706,Z706⟩,⟨(R u100 Z1797 100),Z6018,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2695,Z6746,Z2695,Z2695⟩,⟨Z3412,(R Z7593 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,Z7801,(R u65 Z118 65)⟩,⟨(R u82 Z999 82),Z5246,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6318,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2912,Z6980,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z5587 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2327,Z6443,Z2327,Z2327⟩,⟨(R Z3095 u44 44),Z7159,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4855 u48 48) u96 96) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1473,Z5851,Z1473,Z1473⟩,⟨(R u113 Z2568 113),Z6590,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3244 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5041 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1863 100),Z6056,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2750,(R (R Z6804 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3464,(R Z7635 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z173,Z3737,Z173,Z173⟩,⟨Z1051,(R (R Z5303 u48 48) u112 112),Z1051,Z1051⟩,⟨Z2134,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2134,Z2134⟩,⟨Z2961,Z7014,Z2961,Z2961⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4239 u48 48) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5648 u48 48) u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u38 Z2356 38),Z6478,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3125 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R (R Z4910 u76 76) u96 96),Z618,Z618⟩,⟨Z1516,(R Z5911 u94 94),Z1516,Z1516⟩,⟨(R u113 Z2624 113),Z6632,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3262 127),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5085,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z6110,Z1923,Z1923⟩,⟨(R Z2800 u102 102),(R Z6842 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3536,Z7663,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,Z7671,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z5116 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),Z6118,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2805 u102 102),Z6859,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u100 Z183 100),Z3763,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1059,Z5311,Z1059,Z1059⟩,⟨Z2143,(R (R Z6368 u24 24) u88 88),Z2143,Z2143⟩,⟨(R Z2987 u26 26),Z7026,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z390,Z4311,Z390,Z390⟩,⟨Z1364,(R Z5656 u96 96),Z1364,Z1364⟩,⟨Z2367,Z6490,Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R Z7352 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4921 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1526 u26 26),Z5955,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2636 113),Z6667,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3268 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3598,(R Z7714 u94 94),(R u65 Z28 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5174 u48 48) u112 112),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1949 38),Z6146,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u127 Z2849 127),Z6929,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5362,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u108 Z2178 108),(R (R Z6391 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3007 90),(R (R Z7086 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4716 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5706,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6532 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,Z7428,Z3196,Z3196⟩⟩,⟨⟨Z684,(R (R (R Z4948 u48 48) u76 76) u112 112),Z684,Z684⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5991 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,Z6719,Z2682,Z2682⟩,⟨Z3328,(R (R Z7555 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z7755 u98 98),Z88⟩,⟨(R Z966 u81 81),Z5205,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2028,Z6272,Z2028,Z2028⟩,⟨Z2886,(R (R Z6958 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨(R Z1177 u88 88),Z5415,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6416,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3057 127),Z7117,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4773 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),(R (R Z5824 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2534 113),(R Z6563 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3226 u94 94),(R (R Z7498 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4995 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1808,Z6026,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6783 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,Z7601,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3699,Z7829,Z139⟩,⟨(R u82 Z1011 82),(R Z5261 u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2107,Z6338,Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R Z6988 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3980,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,(R (R (R Z5604 u48 48) u96 96) u112 112),Z1277,Z1277⟩,⟨Z2339,(R Z6454 u98 98),Z2339,Z2339⟩,⟨Z3106,Z7171,Z3106,Z3106⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4885 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u94 94),(R (R Z5863 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6598,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3251 127),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1874 38),Z6067,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2768,Z6812,Z2768,Z2768⟩,⟨Z3503,(R Z7641 u94 94),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7684,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z5127 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1933 38),Z6124,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),Z6879,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u81 81),Z5325,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2153,(R (R Z6372 u24 24) u88 88),Z2153,Z2153⟩,⟨(R Z2991 u26 26),(R (R Z7054 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z401,Z4464,Z401,Z401⟩,⟨Z1370,(R Z5662 u96 96),Z1370,Z1370⟩,⟨Z2381,(R (R Z6496 u94 94) u98 98),Z2381,Z2381⟩,⟨(R u127 Z3163 127),Z7363,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4926 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5960,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2654,Z6691,Z2654,Z2654⟩,⟨(R u127 Z3291 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,(R Z7733 u98 98),(R u1 Z36 1)⟩,⟨Z941,(R (R Z5179 u48 48) u112 112),Z941,Z941⟩,⟨Z1990,Z6158,Z1990,Z1990⟩,⟨Z2859,Z6944,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z256 38),Z3832,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u82 Z1121 82),(R Z5370 u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2212 u44 44),(R (R Z6396 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3011 90),(R (R Z7091 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4740 u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R (R Z5734 u48 48) u96 96) u112 112),Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z6537 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3200,(R Z7447 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z691,(R Z4953 u76 76),Z691,Z691⟩,⟨Z1765,Z5999,Z1765,Z1765⟩,⟨(R u100 Z2687 100),Z6728,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3357,(R (R Z7563 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7763 u98 98),(R u1 Z92 1)⟩,⟨Z978,(R (R Z5218 u48 48) u112 112),Z978,Z978⟩,⟨(R u38 Z2034 38),Z6292,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2899,(R Z6971 u94 94),Z2899,Z2899⟩⟩,⟨⟨(R Z297 u102 102),Z3874,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6423,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3068,(R Z7129 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z503,(R (R Z4795 u48 48) u112 112),Z503,Z503⟩,⟨Z1447,(R (R Z5833 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨(R u63 Z3233 63),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R (R Z5008 u48 48) u76 76) u96 96) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1850 100),Z6032,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2732 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,Z7614,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z155,Z3716,Z7850,Z155⟩,⟨Z1025,(R Z5267 u96 96),Z1025,Z1025⟩,⟨Z2115,(R (R Z6350 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R Z6995 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4080 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),(R (R Z5628 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨(R u108 Z3113 108),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z579,(R (R Z4898 u48 48) u112 112),Z579,Z579⟩,⟨Z1503,(R (R Z5870 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6615,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5060,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,Z6088,Z1912,Z1912⟩,⟨Z2781,Z6817,Z2781,Z2781⟩,⟨Z3512,(R Z7646 u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R (R Z7690 u94 94) u98 98),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1937 38),(R Z6132 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2826 63),(R Z6890 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R (R Z5348 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2163 108),(R (R Z6376 u24 24) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2997,Z7073,Z2997,Z2997⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4633 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1377,Z5688,Z1377,Z1377⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6504 u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3175,(R (R Z7403 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4935 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R (R Z5975 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u36 36),Z6702,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3317,(R (R Z7545 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7739 u98 98),(R u1 Z42 1)⟩,⟨Z951,(R (R Z5189 u48 48) u112 112),Z951,Z951⟩,⟨Z2007,Z6168,Z2007,Z2007⟩,⟨Z2871,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u38 Z266 38),Z3847,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1150 u24 24),Z5395,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2219 108),Z6402,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3024 63),(R Z7097 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4756,Z455,Z455⟩,⟨Z1404,(R (R (R Z5743 u48 48) u96 96) u112 112),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6544 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,Z7466,Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4979 u76 76),Z695,Z695⟩,⟨(R Z1788 u36 36),Z6008,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,(R Z6737 u94 94),Z2691,Z2691⟩,⟨Z3395,(R Z7579 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7767 u98 98),(R u65 Z115 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5240,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u100 Z2063 100),(R Z6306 u94 94),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2909 u88 88),Z6976,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),(R (R Z5503 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z6435,Z2318,Z2318⟩,⟨Z3084,(R Z7135 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z518 15),(R Z4838 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1456,(R (R Z5847 u48 48) u112 112),Z1456,Z1456⟩,⟨(R u49 Z2546 49),Z6586,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1854 100),(R (R Z6048 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3460,Z7628,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3724,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1045,Z5296,Z1045,Z1045⟩,⟨Z2130,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z7000 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,(R (R Z4176 u48 48) u112 112),Z354,Z354⟩,⟨(R u90 Z1324 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2353 38),Z6468,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3117 108),(R (R Z7314 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4905 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z5895,Z1510,Z1510⟩,⟨(R u113 Z2621 113),Z6626,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7524 u24 24) u88 88) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5072,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z6098,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2792,(R Z6837 u94 94),Z2792,Z2792⟩,⟨Z3525,(R Z7651 u98 98),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7697 u94 94),(R u65 Z23 65)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z5145 u96 96),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u38 Z1941 38),Z6138,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),Z6899,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,Z5356,Z1086,Z1086⟩,⟨Z2169,(R (R Z6386 u24 24) u88 88),Z2169,Z2169⟩,⟨Z3003,(R (R Z7082 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4680 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5698 u48 48) u112 112),Z1387,Z1387⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6522 u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3188,(R (R Z7408 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z677,(R Z4940 u76 76),Z677,Z677⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5984,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z6712,Z2678,Z2678⟩,⟨Z3323,(R (R Z7550 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3620,(R Z7746 u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨Z961,Z5195,Z961,Z961⟩,⟨Z2022,Z6248,Z2022,Z2022⟩,⟨(R Z2882 u24 24),(R (R Z6953 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1168,(R (R Z5408 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2229,(R Z6410 u98 98),Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7111,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4765,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1414,(R Z5750 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z6556 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,(R (R Z7492 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z708,(R Z4988 u76 76),Z708,Z708⟩,⟨(R u100 Z1798 100),Z6019,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z6747,Z2700,Z2700⟩,⟨Z3413,(R Z7594 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,Z7806,(R u65 Z126 65)⟩,⟨(R u82 Z1000 82),(R Z5247 u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2083,Z6319,Z2083,Z2083⟩,⟨(R u49 Z2914 49),Z6981,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R (R Z5594 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2328,Z6444,Z2328,Z2328⟩,⟨(R Z3096 u44 44),Z7160,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4856 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R (R Z5853 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2569 113),Z6591,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3247 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6061 u98 98),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2753,(R (R Z6805 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3465,(R Z7636 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3739,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1052,(R (R Z5307 u48 48) u112 112),Z1052,Z1052⟩,⟨Z2135,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2135,Z2135⟩,⟨Z2965,Z7015,Z2965,Z2965⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4240 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5649 u48 48) u112 112),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u38 Z2357 38),Z6479,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3127 63),(R Z7321 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4914 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1520,(R Z5915 u98 98),Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z6639,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5086,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1925 38),Z6111,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2801,(R Z6844 u98 98),Z2801,Z2801⟩,⟨Z3538,Z7665,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,Z7677,(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z5120,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1930 38),Z6119,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2806,Z6861,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z186 100),Z3765,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1063,Z5312,Z1063,Z1063⟩,⟨Z2144,(R (R Z6369 u24 24) u88 88),Z2144,Z2144⟩,⟨(R Z2988 u26 26),Z7031,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z392,(R (R Z4356 u48 48) u112 112),Z392,Z392⟩,⟨Z1366,(R (R (R Z5659 u48 48) u96 96) u112 112),Z1366,Z1366⟩,⟨(R u38 Z2368 38),Z6492,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3153 127),(R Z7355 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4922 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5956,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6668,Z2645,Z2645⟩,⟨(R u63 Z3269 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R Z7716 u94 94),(R u65 Z30 65)⟩,⟨Z917,Z5175,Z917,Z917⟩,⟨Z1977,Z6147,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z6932 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨(R u82 Z1108 82),(R Z5365 u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2187 u98 98),(R (R Z6392 u24 24) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3008,(R (R Z7087 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4720 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5707,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6534 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z7433,Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4949 u76 76),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5992 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6721 u98 98),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3351,(R (R Z7556 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7756 u98 98),(R u1 Z89 1)⟩,⟨(R Z967 u81 81),Z5206,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,Z6280,Z2029,Z2029⟩,⟨Z2888,Z6959,Z2888,Z2888⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨(R Z1179 u88 88),Z5416,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2271 108),Z6418,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3061 127),(R Z7124 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R (R Z4780 u48 48) u112 112),Z492,Z492⟩,⟨Z1429,Z5825,Z1429,Z1429⟩,⟨(R u113 Z2535 113),(R Z6564 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3227 u94 94),(R (R Z7499 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z719,(R (R (R Z4998 u48 48) u76 76) u112 112),Z719,Z719⟩,⟨Z1809,Z6027,Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6791,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,Z7603,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z7839,Z141⟩,⟨(R u82 Z1012 82),(R (R (R Z5264 u48 48) u96 96) u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2108,Z6343,Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z6992 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4036 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5605 u96 96),Z1280,Z1280⟩,⟨Z2341,(R Z6455 u98 98),Z2341,Z2341⟩,⟨(R u108 Z3107 108),(R (R Z7293 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z567,Z4888,Z567,Z567⟩,⟨(R Z1497 u94 94),(R (R Z5864 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,Z6600,Z2594,Z2594⟩,⟨(R u127 Z3252 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5054 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1887,Z6079,Z1887,Z1887⟩,⟨(R u38 Z2769 38),Z6814,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3505,(R Z7642 u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7685,(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z5131,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),(R Z6126 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2815 63),Z6883,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u81 81),Z5340,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2154,(R (R Z6373 u24 24) u88 88),Z2154,Z2154⟩,⟨Z2992,(R Z7057 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4500 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1371,(R (R Z5683 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2384,(R Z6498 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4930 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5968,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z6695,Z2658,Z2658⟩,⟨(R u127 Z3292 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7734 u98 98),(R u1 Z37 1)⟩,⟨Z948,(R (R Z5183 u48 48) u112 112),Z948,Z948⟩,⟨Z2001,Z6163,Z2001,Z2001⟩,⟨Z2860,(R (R Z6946 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z261,Z3842,Z261,Z261⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5371 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z6398 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3012,(R (R Z7092 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z5736 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6538 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R Z7449 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z692,(R (R Z4955 u76 76) u96 96),Z692,Z692⟩,⟨Z1782,Z6000,Z1782,Z1782⟩,⟨Z2688,Z6729,Z2688,Z2688⟩,⟨Z3359,(R (R Z7564 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R Z7764 u98 98),(R u1 Z100 1)⟩,⟨Z979,Z5220,Z979,Z979⟩,⟨Z2040,(R (R Z6294 u24 24) u88 88),Z2040,Z2040⟩,⟨Z2906,(R Z6972 u98 98),Z2906,Z2906⟩⟩,⟨⟨(R Z298 u102 102),Z3875,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1247,(R (R (R Z5460 u48 48) u96 96) u112 112),Z1247,Z1247⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨Z3071,(R Z7131 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4809 u48 48) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1452,(R (R Z5834 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6576,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5009 u76 76) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1851 100),Z6040,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3454,Z7616,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z7852,Z158⟩,⟨Z1026,(R (R Z5288 u48 48) u112 112),Z1026,Z1026⟩,⟨Z2121,(R (R Z6354 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z6997 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1318 90),(R (R Z5634 u48 48) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨(R u108 Z3114 108),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z582,(R (R Z4899 u48 48) u112 112),Z582,Z582⟩,⟨Z1504,(R (R Z5871 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6616,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5061,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,Z6091,Z1913,Z1913⟩,⟨Z2783,Z6822,Z2783,Z2783⟩,⟨Z3517,(R Z7648 u98 98),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R (R Z7693 u94 94) u98 98),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1938 38),Z6134,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2829,(R Z6891 u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,Z5350,Z1076,Z1076⟩,⟨(R u108 Z2165 108),(R (R Z6378 u24 24) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z2998 90),Z7074,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z406,(R (R Z4636 u48 48) u112 112),Z406,Z406⟩,⟨Z1381,(R (R Z5689 u48 48) u112 112),Z1381,Z1381⟩,⟨(R Z2397 u112 112),(R Z6507 u94 94),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3177,(R (R Z7404 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R Z4936 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R (R Z5976 u24 24) u88 88),Z1629,Z1629⟩,⟨(R Z2671 u36 36),Z6703,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3318,(R (R Z7546 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z7741 u98 98),(R u1 Z44 1)⟩,⟨Z952,Z5190,Z952,Z952⟩,⟨Z2015,(R (R Z6238 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2876,(R (R Z6950 u24 24) u88 88),Z2876,Z2876⟩⟩,⟨⟨(R u38 Z267 38),Z3848,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1153 u24 24),(R (R Z5399 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),(R Z6405 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),Z7099,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4757 u96 96),Z459,Z459⟩,⟨Z1411,(R (R (R Z5747 u48 48) u96 96) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R Z6547 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,(R (R Z7489 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z702,(R (R Z4980 u76 76) u96 96),Z702,Z702⟩,⟨(R Z1789 u36 36),Z6015,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2692 100),(R Z6738 u98 98),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3397,(R Z7585 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7768 u98 98),(R u65 Z116 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5243 u48 48) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2066,(R Z6310 u98 98),Z2066,Z2066⟩,⟨(R Z2910 u88 88),Z6978,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R (R Z5504 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,Z6436,Z2319,Z2319⟩,⟨Z3086,(R Z7136 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4845 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R (R Z5848 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3241 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6052,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2744 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3462,Z7630,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3733,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1046,Z5297,Z1046,Z1046⟩,⟨Z2131,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z7009,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z366,Z4208,Z366,Z366⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5643 u48 48) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2354,Z6470,Z2354,Z2354⟩,⟨Z3119,(R (R Z7317 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R Z590 u44 44),(R Z4908 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1514,(R (R Z5898 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u113 Z2622 113),Z6628,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5081,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z6100,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2794,(R Z6838 u94 94),Z2794,Z2794⟩,⟨Z3528,Z7656,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7705 u94 94),(R u65 Z24 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5146 u96 96),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u38 Z1942 38),Z6139,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),Z6900,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R (R Z5359 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2172,(R (R Z6387 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u90 Z3004 90),(R (R Z7083 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4696 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z5702 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2401,(R Z6527 u94 94),Z2401,Z2401⟩,⟨Z3190,(R (R Z7409 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨Z678,(R (R Z4941 u76 76) u96 96),Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5986 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),Z6715,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3324,(R (R Z7551 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z7747 u98 98),(R u65 Z66 65)⟩,⟨Z963,Z5196,Z963,Z963⟩,⟨Z2024,(R Z6256 u98 98),Z2024,Z2024⟩,⟨(R Z2883 u24 24),(R (R Z6955 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z284,Z3860,Z284,Z284⟩,⟨Z1171,(R (R Z5412 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2230,(R Z6411 u98 98),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z7112,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4767,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1415 u26 26),(R Z5751 u96 96),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6558 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,(R (R Z7494 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z710,(R Z4989 u76 76),Z710,Z710⟩,⟨(R u100 Z1799 100),Z6023,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,(R Z7595 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,Z7815,(R u65 Z127 65)⟩,⟨Z1004,Z5251,Z1004,Z1004⟩,⟨Z2099,Z6322,Z2099,Z2099⟩,⟨(R u49 Z2917 49),(R (R Z6982 u94 94) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),Z5596,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2329,Z6446,Z2329,Z2329⟩,⟨(R Z3097 u44 44),Z7162,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4857 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R (R Z5857 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6594,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z6063 u98 98),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u38 Z2756 38),(R Z6807 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3467,(R Z7637 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3741,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1053,(R (R Z5308 u48 48) u112 112),Z1053,Z1053⟩,⟨Z2136,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2136,Z2136⟩,⟨Z2976,Z7018,Z2976,Z2976⟩⟩,⟨⟨(R Z379 u24 24),Z4248,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,⟨Z2358,Z6480,Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z7336,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1522 u26 26),Z5918,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2633 113),Z6643,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3264,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),Z5094,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1926 38),(R (R Z6114 u24 24) u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2802 u102 102),(R Z6846 u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3539,Z7667,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,Z7682,(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R (R Z5123 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1931 38),Z6122,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2808 63),Z6862,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3767,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,(R Z5316 u96 96),Z1064,Z1064⟩,⟨Z2145,(R (R Z6370 u24 24) u88 88),Z2145,Z2145⟩,⟨(R Z2989 u26 26),Z7034,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z394,(R Z4428 u96 96),Z394,Z394⟩,⟨Z1367,(R Z5660 u96 96),Z1367,Z1367⟩,⟨(R Z2371 u48 48),(R (R Z6494 u94 94) u98 98),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3154 127),(R Z7356 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4924 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5958,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6670,Z2647,Z2647⟩,⟨(R u63 Z3271 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3602,(R Z7728 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z922,Z5176,Z922,Z922⟩,⟨Z1978,Z6154,Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6934,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u82 Z1109 82),(R Z5366 u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2189,(R (R Z6394 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R (R Z7088 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4734 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R (R Z5728 u48 48) u96 96) u112 112),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6535 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R Z7444 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z689,(R Z4950 u76 76),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),Z6723,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3352,(R (R Z7561 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7757 u98 98),(R u1 Z90 1)⟩,⟨(R Z969 u81 81),Z5207,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨Z2896,Z6962,Z2896,Z2896⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),Z5417,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6419,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3062 127),(R Z7125 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4782,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1435 90),(R (R Z5828 u48 48) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2537 113),(R Z6566 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3228 u94 94),(R (R Z7500 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5001 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,Z6028,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6792,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3436,Z7605,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3704,Z7841,Z146⟩,⟨(R Z1021 u88 88),(R Z5265 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2109,Z6344,Z2109,Z2109⟩,⟨(R u113 Z2940 113),(R Z6993 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4056 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1287 u81 81),(R Z5606 u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,(R Z6456 u98 98),Z2342,Z2342⟩,⟨(R u108 Z3109 108),(R (R Z7307 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z573,(R (R Z4890 u48 48) u112 112),Z573,Z573⟩,⟨Z1499,(R (R Z5865 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2595 49),Z6603,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5055 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨(R u38 Z2773 38),Z6815,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3506,(R Z7644 u98 98),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3578,Z7686,(R u1 Z14 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5134 u48 48) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1935 38),(R Z6130 u98 98),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2820 63),(R (R Z6887 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1072 u81 81),(R Z5341 u96 96),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2155,(R (R Z6374 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2994,(R (R Z7068 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4540 u48 48) u96 96) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,⟨Z2393,(R Z6500 u94 94),Z2393,Z2393⟩,⟨(R u127 Z3165 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4933 u48 48) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5970,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6698,Z2665,Z2665⟩,⟨(R u127 Z3295 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7735 u98 98),(R u1 Z39 1)⟩,⟨Z949,(R (R Z5187 u48 48) u112 112),Z949,Z949⟩,⟨Z2004,Z6164,Z2004,Z2004⟩,⟨Z2862,(R (R Z6947 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u38 Z262 38),Z3843,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1129,(R Z5372 u96 96),Z1129,Z1129⟩,⟨(R u108 Z2217 108),(R (R Z6399 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R (R Z7093 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R Z4749 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1402,(R Z5737 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R Z6539 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,(R Z7450 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z693,(R (R (R Z4962 u48 48) u76 76) u112 112),Z693,Z693⟩,⟨(R Z1786 u36 36),Z6003,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2689 100),Z6730,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3392,(R (R Z7565 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7765 u98 98),(R u1 Z101 1)⟩,⟨Z980,Z5235,Z980,Z980⟩,⟨(R u38 Z2046 38),Z6298,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2907 u88 88),Z6974,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z299 u102 102),Z3876,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1256 u26 26),(R (R Z5484 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,Z6426,Z2300,Z2300⟩,⟨Z3075,(R Z7133 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R Z507 u76 76),(R Z4827 u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1453,(R (R Z5839 u48 48) u112 112),Z1453,Z1453⟩,⟨(R u49 Z2543 49),Z6579,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5010 u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6046 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2738 113),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3456,Z7620,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3719,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1027,Z5290,Z1027,Z1027⟩,⟨Z2122,(R (R Z6356 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z6998 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R Z4116 u76 76),Z349,Z349⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5636,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2347,Z6463,Z2347,Z2347⟩,⟨Z3115,(R (R Z7311 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z586,(R (R Z4900 u48 48) u112 112),Z586,Z586⟩,⟨Z1508,Z5879,Z1508,Z1508⟩,⟨(R u49 Z2608 49),Z6619,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5062 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1917,Z6095,Z1917,Z1917⟩,⟨Z2788,Z6825,Z2788,Z2788⟩,⟨Z3521,(R Z7649 u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,(R (R Z7694 u94 94) u98 98),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z5141 u96 96),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u38 Z1939 38),Z6135,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2834 127),Z6893,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1084,Z5351,Z1084,Z1084⟩,⟨(R u108 Z2166 108),(R (R Z6379 u24 24) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3001 90),Z7076,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4660 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5692,Z1382,Z1382⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6511 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3182,(R (R Z7405 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z669,(R Z4937 u76 76),Z669,Z669⟩,⟨(R Z1630 u24 24),Z5978,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u36 36),Z6706,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3319,(R (R Z7548 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7744 u98 98),(R u65 Z62 65)⟩,⟨Z953,Z5191,Z953,Z953⟩,⟨Z2016,(R (R Z6240 u24 24) u88 88),Z2016,Z2016⟩,⟨Z2880,(R (R Z6951 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z275,Z3849,Z275,Z275⟩,⟨(R Z1154 u24 24),Z5402,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),(R Z6407 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),(R Z7107 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4761,Z472,Z472⟩,⟨Z1412,(R (R (R Z5748 u48 48) u96 96) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z6548 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨Z704,(R Z4984 u76 76),Z704,Z704⟩,⟨(R u100 Z1796 100),Z6016,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2693 100),Z6742,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3399,(R Z7590 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,Z7799,(R u65 Z117 65)⟩,⟨(R u82 Z998 82),Z5245,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u100 Z2075 100),(R Z6312 u98 98),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2911 u88 88),Z6979,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1262 90),(R (R Z5505 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2326,Z6438,Z2326,Z2326⟩,⟨(R Z3094 u44 44),Z7150,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4848,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5849 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3242 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5040 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6054,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2745 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3463,(R (R Z7633 u94 94) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3735,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1048,(R (R Z5299 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2133,(R (R (R Z6361 u24 24) u88 88) u98 98),Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z7012,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4212 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5647 u48 48) u112 112),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2355,Z6472,Z2355,Z2355⟩,⟨Z3124,(R (R Z7318 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),(R Z4909 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1515,Z5903,Z1515,Z1515⟩,⟨(R u113 Z2623 113),Z6631,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5084 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),Z6108,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2797,(R Z6840 u98 98),Z2797,Z2797⟩,⟨Z3531,Z7660,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7708 u94 94),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5147 u96 96),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u38 Z1943 38),Z6143,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2846 127),(R (R Z6918 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5360,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u108 Z2174 108),(R (R Z6388 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3005,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z426 1),Z4708,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R (R Z5703 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6528 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R (R Z7410 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z681,(R Z4944 u76 76),Z681,Z681⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5988 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,(R (R Z6717 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3325,(R (R Z7553 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3633,(R Z7750 u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z964 u81 81),(R Z5197 u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2025,Z6260,Z2025,Z2025⟩,⟨(R Z2884 u24 24),(R (R Z6956 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨Z1174,(R (R Z5413 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2235,(R Z6412 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z7114,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4768,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1418 u26 26),(R Z5752 u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2531 113),(R Z6559 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R (R Z7495 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z712,(R Z4990 u76 76),Z712,Z712⟩,⟨(R u100 Z1800 100),Z6024,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2705 49),(R Z6768 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3418,Z7597,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,Z7817,(R u65 Z128 65)⟩,⟨Z1006,(R (R Z5254 u48 48) u112 112),Z1006,Z1006⟩,⟨Z2104,Z6323,Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z6985 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),Z5597,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2330,(R Z6450 u94 94),Z2330,Z2330⟩,⟨(R u108 Z3100 108),Z7167,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4858 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R (R Z5858 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),Z6595,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z6064 u98 98),Z1871,Z1871⟩,⟨(R u38 Z2761 38),(R Z6808 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3498,(R Z7639 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3742,Z179,Z179⟩,⟨Z1057,(R (R Z5309 u48 48) u112 112),Z1057,Z1057⟩,⟨Z2141,(R (R Z6366 u24 24) u88 88),Z2141,Z2141⟩,⟨Z2977,Z7020,Z2977,Z2977⟩⟩,⟨⟨Z380,Z4268,Z380,Z380⟩,⟨Z1343,Z5652,Z1343,Z1343⟩,⟨(R u38 Z2365 38),Z6482,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3140 63),(R (R Z7343 u94 94) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4919 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1523 u26 26),Z5926,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2634 113),Z6652,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3265 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,Z5095,Z758,Z758⟩,⟨(R u38 Z1927 38),(R (R Z6115 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2803 u102 102),(R Z6847 u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3542,Z7669,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35643 ok35643)
