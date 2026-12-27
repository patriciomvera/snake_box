import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27212 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13423370275) (lf 90117) (lf 90117)) (node (lf 319523) (lf 117653515911192) (lf 319523) (lf 319523)) (node (lf 16309248211) (lf 1117010369023246422) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024345) (lf 8707908112678497615880) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9740061023700435124228) (lf 13691805742) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92484965266054652776169490) (lf 1134992876326158364) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101305037) (lf 1004418175020449804) (lf 15101305037) (lf 15101305037)) (node (lf 2023663) (lf 828743699860488212) (lf 2023663) (lf 2023663))) (node (node (lf 5570256915) (lf 1135030262339436640) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 123158993305640) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 122607492366386) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 945846087607533604) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 1116991671687872528) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 1116991671688364084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 8559919828922833928200) (lf 16980484325) (lf 16980484325)) (node (lf 3277139) (lf 1044932977064869938) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204363) (lf 10939662352) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 963870381587218456) (lf 30239724216359) (lf 30239724216359)) (node (lf 135804116164807) (lf 9298167932724164952142) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 747674509863337996) (lf 2056315) (lf 2056315))) (node (node (lf 5033517067) (lf 1008913531129298998) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834773) (lf 1008916278163537948) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 909808493555908628) (lf 2105569) (lf 2105569))) (node (node (lf 15944596496389) (lf 123151744958480) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260044443) (lf 1135043453861691432) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076870068535266164902) (lf 1044957721445335096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 828753594928267302) (lf 3359023) (lf 3359023))) (node (node (lf 51131384569877) (lf 117661166649360) (lf 51131384569877) (lf 51131384569877)) (node (lf 129206375243915) (lf 9150593966940080570422) (lf 129206375243915) (lf 129206375243915)) (node (lf 8657969261) (lf 7453223270889304653832) (lf 8657969261) (lf 8657969261)) (node (lf 3408225) (lf 8707809059874974351416) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 113262784528408) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 138551887888408) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033349713947) (lf 122606552866852) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 891789696731480076) (lf 2072701) (lf 2072701))) (node (node (lf 9887580933094851559428) (lf 123158725681248) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148056213) (lf 9298122869240100470812) (lf 12148056213) (lf 12148056213)) (node (lf 843843) (lf 1004418176631062564) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 8707610890496253411364) (lf 3326217) (lf 3326217))) (node (node (lf 1677910035) (lf 98959536488464) (lf 1677910035) (lf 1677910035)) (node (lf 2105505) (lf 1117010363385823278) (lf 2105505) (lf 2105505)) (node (lf 128108541542600) (lf 122610311200836) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506487) (lf 1044926379995103270) (lf 3506487) (lf 3506487))) (node (node (lf 270359) (lf 117655261069328) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 16980582643) (lf 765686707470549000) (lf 16980582643) (lf 16980582643)) (node (lf 3244397) (lf 1044956066809086012) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79187223900077411688054791) (lf 981891931620196380) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1400997) (lf 1135024762163740696) (lf 1400997) (lf 1400997)) (node (lf 9224371956382669815962) (lf 1004413776705437704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 747678906030800916) (lf 1056891) (lf 1056891))) (node (node (lf 5301723147) (lf 1008919579315667022) (lf 5301723147) (lf 5301723147)) (node (lf 1107986675685277862) (lf 1008905279020367912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 8117396144929766834212) (lf 3375385) (lf 3375385))) (node (node (lf 18143619751945) (lf 113254932529168) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834057990151) (lf 109963243290676) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 122609640079442) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 828760191998033970) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 112160655245336) (lf 1237135) (lf 1237135)) (node (lf 6510206993) (lf 1008926176720978010) (lf 6510206993) (lf 6510206993)) (node (lf 7986896951) (lf 8707691939896383438856) (lf 7986896951) (lf 7986896951)) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 89620666875920) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 138546786975768) (lf 1368227) (lf 1368227)) (node (lf 14832787605) (lf 1135026966556016730) (lf 14832787605) (lf 14832787605)) (node (lf 13872528070710259286072) (lf 666609714691473420) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 109960357789828) (lf 136352529055790) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816485367955) (lf 900818891990007836) (lf 102816485367955) (lf 102816485367955)) (node (lf 16980353229) (lf 1062972117002059788) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 828743701202665492) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 138549404860528) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 113257214492712) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927719) (lf 1004418177570586674) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 1062939679261392932) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 112162400288784) (lf 14698127515) (lf 14698127515)) (node (lf 127556839325832) (lf 1008916279908368438) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 6567707497755597504520) (lf 1957999) (lf 1957999)) (node (lf 3211609) (lf 945857082320977976) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 107212852920344) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1135007169977434136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1108007568553951382) (lf 9298140915524447191126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332443) (lf 765688907030675468) (lf 8255332443) (lf 8255332443))) (node (node (lf 11476770955) (lf 109964250529850) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 927853683893977116) (lf 31339638464533) (lf 31339638464533)) (node (lf 8657838169) (lf 1044957719029415956) (lf 8657838169) (lf 8657838169)) (node (lf 3227907) (lf 8560199058696801173524) (lf 3227907) (lf 3227907))) (node (node (lf 10182728842672787832836) (lf 85764591550480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 137451504222362) (lf 100063074762798) (lf 137451504222362) (lf 137451504222362)) (node (lf 62129454227497) (lf 122609103093820) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522863) (lf 8560118003799113007142) (lf 3522863) (lf 3522863))) (node (node (lf 86322065875085) (lf 138551887888400) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634004080183119200394) (lf 9298276005921082507318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332435) (lf 8560027915313891016712) (lf 8255332435) (lf 8255332435)) (node (lf 3514795) (lf 8560280143281303289912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 123151745048600) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 123158993305624) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 122609640030271) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 1062926485121695756) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1206980094371930116) (lf 113263389466702) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65424633258007) (lf 1008892085954936860) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 1044957720103157796) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8560054952304818077732) (lf 3293453) (lf 3293453))) (node (node (lf 3691175955) (lf 13690535952) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 1135030259721961518) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 129757338239044) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 828755793951522858) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 119854284357648) (lf 221199) (lf 221199)) (node (lf 5302181903) (lf 123158994157664) (lf 5302181903) (lf 5302181903)) (node (lf 1990837) (lf 801715504489578504) (lf 1990837) (lf 1990837)) (node (lf 3285391) (lf 1044946171204288580) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 89620667564060) (lf 13355786375) (lf 13355786375)) (node (lf 1941669) (lf 1135026961187029016) (lf 1941669) (lf 1941669)) (node (lf 68725718605853) (lf 1044957718224109576) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 8707610881700160389140) (lf 1007735) (lf 1007735))) (node (node (lf 13892706443) (lf 1008923977362178134) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 100063074762792) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 1062972118746890278) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 891802890870947876) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846101) (lf 7516569616) (lf 48932092846101) (lf 48932092846101)) (node (lf 118211393167559) (lf 112162266546228) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 122610311200856) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 8560118010396182773810) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 85769423388696) (lf 1318945) (lf 1318945)) (node (lf 184725470445584) (lf 123158725001312) (lf 184725470445584) (lf 184725470445584)) (node (lf 16712130791) (lf 990866690986704904) (lf 16712130791) (lf 16712130791)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 100066497314832) (lf 1138821) (lf 1138821)) (node (lf 29139809902597) (lf 963869282075574296) (lf 29139809902597) (lf 29139809902597)) (node (lf 1761367) (lf 136353133035632) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 738667308729532428) (lf 16712130793) (lf 16712130793))) (node (node (lf 13422895236) (lf 112162266964020) (lf 13422895236) (lf 13422895236)) (node (lf 8929043885775664726162) (lf 8264961085922410414108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9298167940976811278492) (lf 1004400583371014164) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034801) (lf 81368424349716) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013756563) (lf 98959536357392) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1008926169741606952) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577798375) (lf 1062972119552196658) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 765703200144965670) (lf 3424553) (lf 3424553))) (node (node (lf 14698111115) (lf 1008906378532012048) (lf 14698111115) (lf 14698111115)) (node (lf 50033081278475) (lf 112162400763958) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 666607517547266056) (lf 7449927727) (lf 7449927727)) (node (lf 3440987) (lf 1062950674377441336) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 107214463729688) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375714) (lf 1135009369000722456) (lf 126456052375714) (lf 126456052375714)) (node (lf 53332287348761) (lf 1135024762163953750) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 828739301813977100) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476885643) (lf 102265521045562) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 1135019266753396764) (lf 101716973740181) (lf 101716973740181)) (node (lf 1153045214564941984) (lf 1004400584444756004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 6789149506826970382372) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931263069331460) (lf 112160655245328) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570860061) (lf 13422690350) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 127550328922172) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 91265371176998) (lf 3309875) (lf 3309875))) (node (node (lf 121506840682645) (lf 13691125776) (lf 121506840682645) (lf 121506840682645)) (node (lf 121509793849485) (lf 8265069188806141919290) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056435) (lf 6789149491433807593480) (lf 2056435) (lf 2056435)) (node (lf 3309923) (lf 120952453627964) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1105927) (lf 10939662360) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 981897974504865816) (lf 1400875) (lf 1400875)) (node (lf 138003407855819) (lf 1004384089891045384) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020088513050138345532) (lf 738671706776043540) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 112710479093893) (lf 123158993854560) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 1134992876326748188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 801731999512805414) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 801730899531415588) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 123151745089552) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 8264961099116549947444) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1004423676470984774) (lf 7315742763) (lf 7315742763)) (node (lf 3326269) (lf 8117396148228301717546) (lf 3326269) (lf 3326269))) (node (node (lf 86441664369572614215221262) (lf 1117015860944044048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717199) (lf 1008919579651211342) (lf 131405532717199) (lf 131405532717199)) (node (lf 2039989) (lf 828737102253850632) (lf 2039989) (lf 2039989)) (node (lf 3482023) (lf 129749620555844) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 100066497314856) (lf 13355901063) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 136347495825432) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1567320846489067548) (lf 1004393985764278284) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 115457138689183988937637950) (lf 765693305077186580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973577) (lf 1008926176385433690) (lf 1140973577) (lf 1140973577)) (node (lf 31339772715033) (lf 1008908577555300392) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 122606955561002) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1044925280483246116) (lf 3359007) (lf 3359007))) (node (node (lf 84628054252196339615170568) (lf 837768490630152208) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 118210990497927) (lf 927840486801653812) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 1062970465587028060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260747) (lf 990889780730888242) (lf 3260747) (lf 3260747))) (node (node (lf 2214797329) (lf 100059182333976) (lf 2214797329) (lf 2214797329)) (node (lf 63228026183699) (lf 138551887888496) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 1044909887320522760) (lf 16577880247) (lf 16577880247)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 13691805712) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 1116991671687872536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 65426915254343) (lf 9150548944137946316878) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249018041) (lf 8707601870102859120652) (lf 17249018041) (lf 17249018041))) (node (node (lf 2885787659) (lf 109964250497078) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286643) (lf 9150422815860589019164) (lf 33538930286643) (lf 33538930286643)) (node (lf 778327) (lf 81370236289044) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 81369766526996) (lf 17249050849) (lf 17249050849))) (node (node (lf 1220629) (lf 13690404880) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1117015860944044072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 1004413779926663224) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 801731997700866086) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 981886979388424208) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 8265105215404137693238) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 6567779555349635563528) (lf 131407344877774) (lf 131407344877774)) (node (lf 3244381) (lf 1062950674377506872) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2483134469) (lf 13422059544) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 119860189937688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1549304248486510616) (lf 1117015860944175200) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250203) (lf 8560117989505461846028) (lf 16846250203) (lf 16846250203))) (node (node (lf 1155085) (lf 117661166649379) (lf 1155085) (lf 1155085)) (node (lf 12148170901) (lf 8043744272225569259548) (lf 12148170901) (lf 12148170901)) (node (lf 876645) (lf 122606552842276) (lf 876645) (lf 876645)) (node (lf 3457287) (lf 7748380198661611896868) (lf 3457287) (lf 3457287))) (node (node (lf 12147990677) (lf 1008892084880637968) (lf 12147990677) (lf 12147990677)) (node (lf 516151) (lf 1008919572671741998) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 122608834625604) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 909818389160558630) (lf 3359031) (lf 3359031))) (node (node (lf 990879889489084564) (lf 1117005965339246608) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120960038027404) (lf 9298140900131284402234) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880243) (lf 8117315064743311228936) (lf 16577880243) (lf 16577880243)) (node (lf 3228009) (lf 1044946171204288572) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764803079) (lf 89620666974236) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 1135020364117164056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9224371956933029675210) (lf 1004403881100640264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050861) (lf 8560027921910960783380) (lf 17249050861) (lf 17249050861))) (node (node (lf 1171471) (lf 136353133650040) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 837768490630152232) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 122606687060006) (lf 1892515) (lf 1892515)) (node (lf 3227925) (lf 7305739405685070168100) (lf 3227925) (lf 3227925))) (node (node (lf 963870385950048390) (lf 98959536537616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1459221259480481796) (lf 837768494254080052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 122609103208522) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 1044928579018194986) (lf 3195205) (lf 3195205))) (node (node (lf 1826977) (lf 85764591550488) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 1008923977697722454) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461781422260) (lf 7748461248061741924360) (lf 1135043461781422260) (lf 1135043461781422260)) (node (lf 3408249) (lf 1062977062656868440) (lf 3408249) (lf 3408249)))) (node (node (node (lf 22541666164743) (lf 119857706909736) (lf 22541666164743) (lf 22541666164743)) (node (lf 1466419) (lf 109961632088092) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 122604942229516) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 801722103438393364) (lf 2105567) (lf 2105567))) (node (node (lf 1204243) (lf 123156241973344) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 123158724870184) (lf 66524279119913) (lf 66524279119913)) (node (lf 1908965) (lf 1004423674591936554) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 1062939679261229092) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 963869282075574288) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489772093634) (lf 981883682330198068) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868452) (lf 6051162634893771505672) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211601) (lf 1044932977064706098) (lf 3211601) (lf 3211601))) (node (node (lf 15100813469) (lf 123151745089560) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668770955282) (lf 113263388786766) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 945830694444744712) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 123156241842243) (lf 155653) (lf 155653)) (node (lf 352291) (lf 123151745138712) (lf 352291) (lf 352291)) (node (lf 14698569875) (lf 1135024767532761174) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 6051198665889813790732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9740061028098481635332) (lf 123156241842222) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031301390908245950482) (lf 109961632137244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980386013) (lf 122604942458892) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 7305739396888977145876) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 1135030264486920288) (lf 5570453523) (lf 5570453523)) (node (lf 16711622837) (lf 13691125800) (lf 16711622837) (lf 16711622837)) (node (lf 7449944167) (lf 122607492431922) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 8560235096289913225252) (lf 3260709) (lf 3260709))) (node (node (lf 10537361555) (lf 1135006070465789968) (lf 10537361555) (lf 10537361555)) (node (lf 128106595147913) (lf 1135006070466281524) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 8707493781512778776584) (lf 15906676941) (lf 15906676941)) (node (lf 3342675) (lf 101159633649720) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335435) (lf 136350381572112) (lf 1335435) (lf 1335435)) (node (lf 25841275035655) (lf 1008906378532012056) (lf 25841275035655) (lf 25841275035655)) (node (lf 118211661586583) (lf 1117005965339525198) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 8560036924712169029644) (lf 8389615731) (lf 8389615731))) (node (node (lf 80396297311661228071944203) (lf 100066497790006) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140480991253) (lf 109961632677916) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 81369766592532) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 7516389392) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816283967642) (lf 1008905279020367918) (lf 102816283967642) (lf 102816283967642)) (node (lf 1908841) (lf 1062972119954849848) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 828753595465138214) (lf 3440943) (lf 3440943))) (node (node (lf 51131384569869) (lf 123158724870160) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 9298167919530025418806) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 7748371176069194350600) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440993) (lf 990893079266000952) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 117658683621400) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 113263388508184) (lf 31338833158153) (lf 31338833158153)) (node (lf 104576584825608357357961290) (lf 122606687084582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019293) (lf 909804095509397516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1206973497100812292) (lf 13422690339) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 828761849185206420) (lf 8265123215508996046876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 942187) (lf 122606553071652) (lf 942187) (lf 942187)) (node (lf 3522827) (lf 6789167521225479897124) (lf 3522827) (lf 3522827))) (node (node (lf 1677910023) (lf 100059182333968) (lf 1677910023) (lf 1677910023)) (node (lf 17181376672) (lf 1008926169741606958) (lf 17181376672) (lf 17181376672)) (node (lf 1117020816129425608) (lf 127550328922180) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522871) (lf 8560280133385698639910) (lf 3522871) (lf 3522871))) (node (node (lf 516129) (lf 1117010363385823248) (lf 516129) (lf 516129)) (node (lf 5302214727) (lf 113263389507662) (lf 5302214727) (lf 5302214727)) (node (lf 2040051) (lf 8560054936911655288840) (lf 2040051) (lf 2040051)) (node (lf 3260781) (lf 1062977062656868412) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 1008926169741606936) (lf 1400973) (lf 1400973)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 747678906567671828) (lf 1056887) (lf 1056887))) (node (node (lf 3154239495) (lf 1117005970372755534) (lf 3154239495) (lf 3154239495)) (node (lf 1107986675685277846) (lf 98963563118632) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990819) (lf 122606687289382) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 117653515911184) (lf 48930482233365) (lf 48930482233365)) (node (lf 12027736550504854511682) (lf 1135017069340753972) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1004423677276291154) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 828760192534904882) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 963856087935844376) (lf 1826967) (lf 1826967)) (node (lf 7583948817) (lf 119860190117978) (lf 7583948817) (lf 7583948817)) (node (lf 7986798647) (lf 74771354583048) (lf 7986798647) (lf 7986798647)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 10939072528) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 819754091852234776) (lf 1400995) (lf 1400995)) (node (lf 1728661) (lf 123158993436768) (lf 1728661) (lf 1728661)) (node (lf 13872496543862660726840) (lf 666609715228344332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 109960357789828) (lf 819754099167117364) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213598867) (lf 918833290499489820) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832738461) (lf 1004392886789505044) (lf 14832738461) (lf 14832738461)) (node (lf 8658067577) (lf 8117396136133673811988) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161191059) (lf 85763786211344) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232307) (lf 1117005965339246632) (lf 67624059232307) (lf 67624059232307)) (node (lf 6912794663) (lf 122607492595762) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 8560280132286187012132) (lf 3309863) (lf 3309863))) (node (node (lf 12550627475) (lf 927841584031383568) (lf 12550627475) (lf 12550627475)) (node (lf 127556839325832) (lf 109963377508406) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584211023) (lf 6789068426640514777096) (lf 7584211023) (lf 7584211023)) (node (lf 3277145) (lf 101160975827000) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 10939072536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1008908577555300376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1108007568553853078) (lf 1008923971792142422) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 6789203536828359393292) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624254603) (lf 112162669617210) (lf 13624254603) (lf 13624254603)) (node (lf 33538661720085) (lf 981896879422521372) (lf 33538661720085) (lf 33538661720085)) (node (lf 106390194929471084095537184) (lf 1062972117538930708) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 1044916484390453268) (lf 3252619) (lf 3252619))) (node (node (lf 10182836931263069331474) (lf 85764994203664) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1126002723126591642) (lf 109963645501486) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500738601) (lf 122609640030268) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162419) (lf 8707691956389057855526) (lf 3162419) (lf 3162419))) (node (node (lf 121506572230805) (lf 113263388508176) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058123378647646346) (lf 109963645943866) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 8707601867903835865096) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 108856349327420) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 123156241842200) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 13691125784) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 121510733439179) (lf 122610311200831) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553852) (lf 6125057704176870785044) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10537246859) (lf 117661435084835) (lf 10537246859) (lf 10537246859)) (node (lf 65424633159703) (lf 9150593952646429409308) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 1062939679261450276) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 6789203550022498926628) (lf 3326221) (lf 3326221))) (node (node (lf 3691175943) (lf 113254932480016) (lf 3691175943) (lf 3691175943)) (node (lf 614467) (lf 136347495825454) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1004413780866187334) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 828755794488393770) (lf 3522875) (lf 3522875))) (node (node (lf 778267) (lf 1117012562409111568) (lf 778267) (lf 778267)) (node (lf 100949364644899552838074382) (lf 13691846768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980582629) (lf 7453286321284087955464) (lf 16980582629) (lf 16980582629)) (node (lf 3375473) (lf 115454627168324) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208351879) (lf 1116982328255512604) (lf 11208351879) (lf 11208351879)) (node (lf 1941645) (lf 123152819290136) (lf 1941645) (lf 1941645)) (node (lf 68725987057693) (lf 1062972116733624328) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 6567806583544469602324) (lf 1007727) (lf 1007727))) (node (node (lf 13892706439) (lf 117658683834454) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813353) (lf 1116992771199516712) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 1004400584847409194) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 909817289648865316) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846089) (lf 136347495284752) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007486189767) (lf 1117004869854494772) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 127558314950744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 8707691962986127622194) (lf 3162443) (lf 3162443))) (node (node (lf 2214830105) (lf 1116978477548142616) (lf 2214830105) (lf 2214830105)) (node (lf 1728595) (lf 1117015866312949856) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1044909887320457224) (lf 16712130775) (lf 16712130775)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 102265520603152) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 981883680853491736) (lf 55528894308389) (lf 55528894308389)) (node (lf 48934106587207) (lf 138552156323952) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130745) (lf 738667309266403340) (lf 16712130745) (lf 16712130745))) (node (node (lf 1138699) (lf 981883685752750132) (lf 1138699) (lf 1138699)) (node (lf 8929061900174174208146) (lf 819740901605031964) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1826911) (lf 828743699524943892) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 891794094777925652) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161240211) (lf 100059182202896) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 119854284357672) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257863) (lf 122607895019576) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 8560054953404329705510) (lf 3457321) (lf 3457321))) (node (node (lf 14698373275) (lf 100063074762768) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 1117004869988712502) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 8559955857719852957704) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 101160975892536) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 100066497314840) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 13691846680) (lf 126455045701766) (lf 126455045701766)) (node (lf 66526426882073) (lf 9298276023513268551766) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 7305739392490930634764) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624369291) (lf 1116999922454822970) (lf 13624369291) (lf 13624369291)) (node (lf 12416622771) (lf 7896134290838605381660) (lf 12416622771) (lf 12416622771)) (node (lf 1153045214564941984) (lf 828752495617966116) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 747687702123823140) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 927827290380009488) (lf 10537312403) (lf 10537312403)) (node (lf 68723570810909) (lf 136352864600110) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196222757368004648) (lf 127558314950716) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 990883183661121574) (lf 3326259) (lf 3326259))) (node (node (lf 121506572181645) (lf 136353133035536) (lf 121506572181645) (lf 121506572181645)) (node (lf 130305886871693) (lf 963872582355566650) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990867) (lf 747672308961034248) (lf 1990867) (lf 1990867)) (node (lf 3342691) (lf 127550328700988) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1006706695) (lf 13087146008) (lf 1006706695) (lf 1006706695)) (node (lf 32438747488267) (lf 1008919572671741976) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410684874907) (lf 1004392885984198664) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498287898684) (lf 738671707312914452) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 13758472325) (lf 123158994116704) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 9298275991627431346204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 1004400584578973734) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 8560090981101837107236) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 7516520464) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 819754095744565300) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 1044957722384859206) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 93463052255274) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 1135030259721961488) (lf 1319067) (lf 1319067)) (node (lf 131405532684431) (lf 113263120351310) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072805) (lf 828737102790721544) (lf 2072805) (lf 2072805)) (node (lf 3539315) (lf 1062977062656868420) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13356032135) (lf 13423370280) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 138546787516440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101305051) (lf 1004396184787566604) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 119857707090010) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 102262098051112) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693605) (lf 1004411579963850794) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 1062939679261163556) (lf 3408159) (lf 3408159))) (node (node (lf 84628054252200188107210760) (lf 109963242799120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007083520135) (lf 8265105214304626065460) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639371844329750628) (lf 1062972122370768988) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293515) (lf 1044932977064640562) (lf 3293515) (lf 3293515))) (node (node (lf 6509830169) (lf 13422100504) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668972421186) (lf 963883583645859918) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 1062924286098440200) (lf 16577781975) (lf 16577781975)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 117658683621392) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 1135006070465789976) (lf 12148056197) (lf 12148056197)) (node (lf 48934106488855) (lf 8265123242996786741326) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016057) (lf 6789149493632830849036) (lf 16712016057) (lf 16712016057))) (node (node (lf 5033271307) (lf 112162401181750) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579237) (lf 9297996768450533867548) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 122605479100436) (lf 778319) (lf 778319)) (node (lf 2105597) (lf 1044916484390223892) (lf 2105597) (lf 2105597))) (node (node (lf 15944596496403) (lf 113254932348944) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 1135030259721961512) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 1004418177973239864) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 7453286337776762372134) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069837) (lf 1008908577555300368) (lf 51129237069837) (lf 51129237069837)) (node (lf 129206509478091) (lf 963870383332311094) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946281) (lf 6789140484234552836104) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277149) (lf 891813887195267128) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630618117) (lf 13423370264) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 123158724870168) (lf 57727112241189) (lf 57727112241189)) (node (lf 1549304248956297240) (lf 1135030259722092640) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250171) (lf 8707691942095406694412) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559947) (lf 117661167280214) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716973625493) (lf 8265105201110486532124) (lf 101716973625493) (lf 101716973625493)) (node (lf 942181) (lf 122606552907812) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 747687704002871332) (lf 3178761) (lf 3178761))) (node (node (lf 12147925125) (lf 85769423388688) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 113257214492718) (lf 516143) (lf 516143)) (node (lf 136904835899593) (lf 122609103093828) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408183) (lf 91265371242534) (lf 3408183) (lf 3408183))) (node (node (lf 990879889489084556) (lf 1135020364117164048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129756131049612) (lf 9150593969139103825978) (lf 129756131049612) (lf 129756131049612)) (node (lf 16846315731) (lf 8560036922513145774088) (lf 16846315731) (lf 16846315731)) (node (lf 3309929) (lf 1044950569250865212) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617368583) (lf 819744752848519196) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 1008923970718318616) (lf 12550758539) (lf 12550758539)) (node (lf 8191345281055680184474) (lf 122604673794056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 8707601874500905631764) (lf 17249050845) (lf 17249050845))) (node (node (lf 1140973575) (lf 138552156905596) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 109963242799144) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 122606687125542) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 7453313358275015016484) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 100059182383120) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459221259480481796) (lf 963880283500363828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 1004423676739420234) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 1062942977796112426) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 85764994203672) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 117661166862422) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 828737104132898824) (lf 2023543) (lf 2023543)) (lf 3424633))) (node (node (node (lf 22541129293829) (lf 123156241842216) (lf 22541129293829) (lf 22541129293829)) (node (lf 32439284441139) (lf 981870486713860124) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832853149) (lf 122604942295052) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 8560090972305744085012) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 123158389456992) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 13422690344) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638241445) (lf 1044957720505810986) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 891802892078989348) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 981883680853491728) (lf 6107144219) (lf 6107144219)) (node (lf 7896134315035445444742) (lf 1008905280094470196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639757) (lf 6124949611188743929864) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244369) (lf 1062947375842623538) (lf 3244369) (lf 3244369))) (node (node (lf 1843361) (lf 7516520472) (lf 1843361) (lf 1843361)) (node (lf 14698602707) (lf 981902380201885782) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 990866690986934280) (lf 2039929) (lf 2039929)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 10938941456) (lf 548869) (lf 548869)) (node (lf 417827) (lf 7516569624) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 1008926176989413466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417176) (lf 6567707499954620760076) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9740061028098951421956) (lf 123158389325870) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 92487031319405306755432466) (lf 963856087935991836) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101304989) (lf 1004423672578670604) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 7453313349478921994260) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 136350381572208) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 136353133035560) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274567) (lf 1004411580500721714) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 990882084149723172) (lf 3309861) (lf 3309861))) (node (node (lf 10537361547) (lf 837769590141796368) (lf 10537361547) (lf 10537361547)) (node (lf 15570903238) (lf 8264979114614571089974) (lf 15570903238) (lf 15570903238)) (node (lf 16980484301) (lf 6051198663690790535176) (lf 16980484301) (lf 16980484301)) (node (lf 3359063) (lf 891813885987225656) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 138549404860432) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 100063074762776) (lf 56628003282983) (lf 56628003282983)) (node (lf 1108007568553951430) (lf 1135020364117442638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 8707610877302113878028) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 1116992774085738550) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 1117002669220626460) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843297) (lf 122605479329812) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1044916484390289428) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 136347495104528) (lf 29139004465157) (lf 29139004465157)) (node (lf 137451504287914) (lf 98963563118638) (lf 137451504287914) (lf 137451504287914)) (node (lf 62129454243881) (lf 14965833788) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 828753596807315494) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736280084) (lf 13422690320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478226456770) (lf 1116992771199991862) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 738665111585325064) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 1044936275599753272) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 117660831105048) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 117661435084824) (lf 57728185999397) (lf 57728185999397)) (node (lf 104575551798932480008470554) (lf 122607492390962) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732019261) (lf 76971720081420) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1206980094371930122) (lf 13422690371) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1499191) (lf 981870488190664732) (lf 1499191) (lf 1499191)) (node (lf 942115) (lf 1004423674189283364) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 765702100633337892) (lf 3178765) (lf 3178765))) (node (node (lf 3691192343) (lf 102258474024976) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 123152819290158) (lf 1597507) (lf 1597507)) (node (lf 136355080093896) (lf 127558314950724) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359035) (lf 8707908129171172032550) (lf 3359035) (lf 3359035))) (node (node (lf 778273) (lf 1135024762163740688) (lf 778273) (lf 778273)) (node (lf 7449731147) (lf 117661436018774) (lf 7449731147) (lf 7449731147)) (node (lf 16712097973) (lf 8707628889501600137224) (lf 16712097973) (lf 16712097973)) (node (lf 3309933) (lf 108857557303364) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10134560903) (lf 1008892084880957468) (lf 10134560903) (lf 10134560903)) (node (lf 1941675) (lf 119854284357656) (lf 1941675) (lf 1941675)) (node (lf 68725987057755) (lf 122604674023432) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 747678907909849108) (lf 1056879) (lf 1056879))) (node (node (lf 5301723143) (lf 981902377450422358) (lf 5301723143) (lf 5301723143)) (node (lf 1107986675685179542) (lf 109963377033256) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1597603) (lf 1004423674323501094) (lf 1597603) (lf 1597603)) (node (lf 3473689) (lf 8707691955289546227748) (lf 3473689) (lf 3473689))) (node (node (lf 31337759285257) (lf 119852807602192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736546106338197510) (lf 981896881033134132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1044957723190165586) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 828760193877082162) (lf 3211591) (lf 3211591))) (node (node (lf 1826959) (lf 981870486713761816) (lf 1826959) (lf 1826959)) (node (lf 7584096273) (lf 1117012567778066522) (lf 7584096273) (lf 7584096273)) (node (lf 7986667575) (lf 891787497708158984) (lf 7986667575) (lf 7986667575)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939121680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 109963242799128) (lf 1466531) (lf 1466531)) (node (lf 1810581) (lf 1117015866581385312) (lf 1810581) (lf 1810581)) (node (lf 113643749955258445145505848) (lf 6125057699778824273932) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 109960357789828) (lf 837768491234181172) (lf 109960357789828) (lf 109960357789828)) (node (lf 6863008549520194945170) (lf 8264952078723155656732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16980353181) (lf 1004393986301149204) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 8560117993903508357140) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 2684551184) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1008923970718318632) (lf 33539064422427) (lf 33539064422427)) (node (lf 108203214782563847118569510) (lf 1004423675128807474) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247))) (node (node (lf 14698111123) (lf 963870381587218448) (lf 14698111123) (lf 14698111123)) (node (lf 15570903176) (lf 1117002670965456950) (lf 15570903176) (lf 15570903176)) (node (lf 7584210991) (lf 666607515668217864) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 990893079265771576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 13086605336) (lf 1089541) (lf 1089541)) (node (lf 127005875298439) (lf 102262098051096) (lf 127005875298439) (lf 127005875298439)) (node (lf 9076798001593970114710) (lf 9298167937122211463254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 801717703512834060) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476787339) (lf 1008908582051905594) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172608782372) (lf 1008918477186793500) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 140752589668572) (lf 1004393987374891044) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260675) (lf 6272640672762163413028) (lf 3260675) (lf 3260675))) (node (node (lf 10182836929063844724740) (lf 810733698323546128) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504349) (lf 1008908577555300398) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642281) (lf 14965997628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 91264028999718) (lf 3227955) (lf 3227955))) (node (node (lf 121506572230797) (lf 117661435084816) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634058124478159274122) (lf 1135017069743407162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13651140118578511626290) (lf 6272640657369000624136) (lf 13651140118578511626290) (lf 13651140118578511626290)) (node (lf 3162467) (lf 111055641018428) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 123151745310744) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440712) (lf 136353133035544) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 138003542139083) (lf 127558314950719) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 6567779561946705330196) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13758472331) (lf 119860459233370) (lf 13758472331) (lf 13758472331)) (node (lf 93694038668630720082395158) (lf 9298167905236374257692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990885) (lf 1062972118612672548) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 801730897652367396) (lf 3375377) (lf 3375377))) (node (node (lf 5838921751) (lf 117653515862032) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 138546787516462) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 1004418178912763974) (lf 8255283307) (lf 8255283307)) (node (lf 3277117) (lf 7453313361573549899818) (lf 3277117) (lf 3277117))) (node (node (lf 188431) (lf 1135026961187029008) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 136353133691000) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072825) (lf 801715506368626696) (lf 2072825) (lf 2072825)) (node (lf 3408241) (lf 120952453791812) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13355835527) (lf 1116999920441557020) (lf 13355835527) (lf 13355835527)) (node (lf 15906152589) (lf 1117015860944044056) (lf 15906152589) (lf 15906152589)) (node (lf 1567305453124927516) (lf 1004384090159480844) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007711) (lf 6789167512429386874900) (lf 1007711) (lf 1007711))) (node (node (lf 113259295359110) (lf 1117010368419266646) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772813337) (lf 1135007169977434152) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 1004403883382341674) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 90165859549220) (lf 3490077) (lf 3490077))) (node (node (lf 84626873552489231146975240) (lf 138546786975760) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 113812943986823) (lf 7896134304032744914996) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 129757338239064) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 97861098766386) (lf 3195211) (lf 3195211))) (node (node (lf 2214830097) (lf 1134992876326060056) (lf 2214830097) (lf 2214830097)) (node (lf 63228026216531) (lf 1135030264822464608) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 1062924286098374664) (lf 16712130743) (lf 16712130743)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 13423370256) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1008905279020367896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 65426915254355) (lf 8265105228598277226574) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456441) (lf 738667310608580620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1006739467) (lf 1008905283517022260) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 900822190524940316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 1004403881905946644) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 909808493555843092) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161436819) (lf 102258473893904) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 1135026961187029032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15638257831) (lf 122607895085112) (lf 15638257831) (lf 15638257831)) (node (lf 3506473) (lf 8707628905994274553894) (lf 3506473) (lf 3506473))) (node (node (lf 8043618171440365453450) (lf 1116992771199516688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 8265069186607118663734) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 6125057697579801018376) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 990893079265837112) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 107214597963800) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 113263120072728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769369) (lf 1135026961187209306) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 828739303156154380) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624500363) (lf 13691846819) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 8265069172313467502620) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752589668512) (lf 1004403882979688484) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326211) (lf 747687702660694052) (lf 3326211) (lf 3326211))) (node (node (lf 12147925139) (lf 963856087935844368) (lf 12147925139) (lf 12147925139)) (node (lf 1423171021246464028) (lf 123158993305646) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 13282196226605860044840) (lf 129749620613180) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375413) (lf 1044926379994873894) (lf 3375413) (lf 3375413))) (node (node (lf 720662262378037388) (lf 138552156323856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 130306960629901) (lf 9298122885732774887482) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990835) (lf 747672309497905160) (lf 1990835) (lf 1990835)) (node (lf 3539303) (lf 129749620391996) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1543577607) (lf 136347495194648) (lf 1543577607) (lf 1543577607)) (node (lf 58827831894059) (lf 113257214492696) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003407855771) (lf 1004393985495842824) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599021) (lf 7453223277486374420500) (lf 16980599021) (lf 16980599021))) (node (node (lf 13758603405) (lf 13691805808) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957927) (lf 123151745138728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 1004403883113906214) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 828752495416639524) (lf 3178773) (lf 3178773))) (node (node (lf 14429642887) (lf 136347495235600) (lf 14429642887) (lf 14429642887)) (node (lf 178127595151426) (lf 900822192135553076) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255266891) (lf 1062972120894373958) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 1044928579018129450) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 136347495825424) (lf 1319063) (lf 1319063)) (node (lf 1071978770998051014) (lf 1117005970708299854) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2072757) (lf 7305739390291907379208) (lf 2072757) (lf 2072757)) (node (lf 3252619) (lf 990907372917162066) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 13691543592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 1135043453861691416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709890977997) (lf 1004400582834143244) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 801722101559345172) (lf 2105591) (lf 2105591))) (node (node (lf 2214731789) (lf 1117012567442522202) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136281) (lf 117661166649384) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 1004413778987139114) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 90165859614756) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107194376) (lf 112162266054672) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127008023109831) (lf 963869283820683316) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868458) (lf 1062977070374420584) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342667) (lf 1062947375842558002) (lf 3342667) (lf 3342667))) (node (node (lf 6509830161) (lf 13690535960) (lf 6509830161) (lf 6509830161)) (node (lf 12470404365078690807826) (lf 981897982155374670) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 891787498916200456) (lf 16577781943) (lf 16577781943)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 119857706909712) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 109963377033240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 103367511432038939215151126) (lf 1008919573745631310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 747674507984289804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2885804043) (lf 112163273752630) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 963880281889751068) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843423) (lf 122605479165972) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 1062930883168141332) (lf 17249018081) (lf 17249018081))) (node (node (lf 29138736029715) (lf 117653515730960) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260109995) (lf 136347495825448) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 122607895248952) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 8560090982201348735014) (lf 3309867) (lf 3309867))) (node (node (lf 33537050976269) (lf 13691846672) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 9150548930943806783542) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211053) (lf 738665109706276872) (lf 7584211053) (lf 7584211053)) (node (lf 3318163) (lf 8707755016679445807160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 13691543576) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 13422690328) (lf 31338833174537) (lf 31338833174537)) (node (lf 51133398278219) (lf 9298276029010826690656) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 76971720015884) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559941) (lf 117661167542358) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416622757) (lf 963856089681149980) (lf 12416622757) (lf 12416622757)) (node (lf 876647) (lf 1004411579561197604) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8117315080136474017828) (lf 3211529) (lf 3211529))) (node (node (lf 810733704834072708) (lf 1134992876326060048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515681) (lf 1008923970718318638) (lf 1515681) (lf 1515681)) (node (lf 1117020816129425608) (lf 122609640030276) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424567) (lf 1044926379994939430) (lf 3424567) (lf 3424567))) (node (node (lf 990878240020267148) (lf 981902372551442448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1062970472097464460) (lf 9298167921729048674362) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846315699) (lf 8707610875103090622472) (lf 16846315699) (lf 16846315699)) (node (lf 3342697) (lf 120952453791804) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764917767) (lf 112163273539612) (lf 4764917767) (lf 4764917767)) (node (lf 15772115115) (lf 117655261069336) (lf 15772115115) (lf 15772115115)) (node (lf 9224371956933029675162) (lf 122604673859592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980484317) (lf 6567788569145960087572) (lf 16980484317) (lf 16980484317))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 112162266054696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925315) (lf 1004411579695415334) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 7748461263454904713252) (lf 3293461) (lf 3293461))) (node (node (lf 48929945346069) (lf 13422149648) (lf 48929945346069) (lf 48929945346069)) (node (lf 1459221259480481796) (lf 981894682009878580) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1044957722653294666) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 990885382684606506) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 810733698323546136) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 1117010368754810966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 8117396129536604045320) (lf 8121147479) (lf 8121147479)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 10939662376) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284424723) (lf 1008892084880736284) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733389981) (lf 1004411577950584844) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 8707664924895688933396) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 1117015863829921888) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 136352864600104) (lf 66524279021593) (lf 66524279021593)) (node (lf 1941733) (lf 1004403883919212594) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 909817290588504100) (lf 3178789) (lf 3178789))) (node (node (lf 3959644179) (lf 1008905279020367888) (lf 3959644179) (lf 3959644179)) (node (lf 8486430125394151096454) (lf 9150593965840568942644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484331) (lf 6789032397843495747592) (lf 16980484331) (lf 16980484331)) (node (lf 3162451) (lf 8560199075189475590194) (lf 3162451) (lf 3162451))) (node (node (lf 1335331) (lf 136347495235608) (lf 1335331) (lf 1335331)) (node (lf 16309215443) (lf 1008923977966157910) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295513) (lf 1044909887320686600) (lf 66528440295513) (lf 66528440295513)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 13086425104) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 136347495284760) (lf 1351843) (lf 1351843)) (node (lf 1810643) (lf 119860458553434) (lf 1810643) (lf 1810643)) (node (lf 13872528070710259417144) (lf 6789068428839538032652) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9195012228) (lf 10939662382) (lf 9195012228) (lf 9195012228)) (node (lf 102816619602099) (lf 1008892084880785436) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103322218653) (lf 1044957718492545036) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058960071049438) (lf 7748461254658811691028) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10403094675) (lf 136352529055856) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1008919572671741992) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 1004413779524010034) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1044925280483475492) (lf 3326245) (lf 3326245))) (node (node (lf 12550643867) (lf 109963377033232) (lf 12550643867) (lf 12550643867)) (node (lf 13490503816) (lf 963880283634581558) (lf 13490503816) (lf 13490503816)) (node (lf 1135037413930598604) (lf 6124985639985762959368) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490135) (lf 909828284765143096) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 89620666875928) (lf 1335443) (lf 1335443)) (node (lf 30239321546759) (lf 1116992771199516696) (lf 30239321546759) (lf 30239321546759)) (node (lf 999917328870719638) (lf 8265123247394833252438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 6789167508031340363788) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 1116999922186387510) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 1135017067730141212) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510321753) (lf 1004423673115541524) (lf 6510321753) (lf 6510321753)) (node (lf 3219847) (lf 1062930883168206868) (lf 3219847) (lf 3219847))) (node (node (lf 83417800140907063963435012) (lf 138546786795536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451504287898) (lf 1008906378532012078) (lf 137451504287898) (lf 137451504287898)) (node (lf 66527500754985) (lf 122608834625596) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 8117396146029278461990) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663781805736280076) (lf 136352864600080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8043708269824413548682) (lf 1135007169977909302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896979) (lf 8117306057544056471560) (lf 7986896979) (lf 7986896979)) (node (lf 3490145) (lf 1062950674377670712) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 119859854393368) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 119860458373144) (lf 57727112224777) (lf 57727112224777)) (node (lf 104576584825608357357961242) (lf 14965792828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 1044912086343778316) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1206980094170578948) (lf 136352865214584) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 9150566931048665137180) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 1044925280483532836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 765702102512386084) (lf 3244301) (lf 3244301))) (node (node (lf 5838675991) (lf 13422100496) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 1117015860944044078) (lf 565315) (lf 565315)) (node (lf 136355080077512) (lf 129749620613188) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440955) (lf 6789203553321033809962) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 1008926169741606928) (lf 221207) (lf 221207)) (node (lf 7449731143) (lf 119860459274330) (lf 7449731143) (lf 7449731143)) (node (lf 2072819) (lf 6789203534629336137736) (lf 2072819) (lf 2072819)) (node (lf 3342701) (lf 111056580591684) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 1351821) (lf 1117012562409111576) (lf 1351821) (lf 1351821)) (node (lf 53332555816989) (lf 1004423672310235144) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 8560036929110215540756) (lf 1056863) (lf 1056863))) (node (node (lf 5301985295) (lf 1008923975214694486) (lf 5301985295) (lf 5301985295)) (node (lf 1107986125593821334) (lf 1008906378532012072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 1044957720237375526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 90164517371940) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 123151745138704) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736550504384708614) (lf 1008918478797406260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1062972121699680338) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 8117396152626348228658) (lf 3260743) (lf 3260743))) (node (node (lf 999887088542466190) (lf 1008892084880637976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 184725470445646) (lf 1135026966287581274) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712130803) (lf 74772696760328) (lf 16712130803) (lf 16712130803)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 98966985670672) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 112162266054680) (lf 1351717) (lf 1351717)) (node (lf 14765670548) (lf 1135030265090900064) (lf 14765670548) (lf 14765670548)) (node (lf 13872528070709319761976) (lf 6789140486433576091660) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 13422895238) (lf 109964250480692) (lf 13422895238) (lf 13422895238)) (node (lf 8929061901273753084066) (lf 810733702350274588) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 139103053652125) (lf 1004396185324437524) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067553) (lf 8707691946493453205524) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161207443) (lf 3087204368) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232299) (lf 1117010363385823272) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040927463) (lf 1044957721042681906) (lf 16040927463) (lf 16040927463)) (node (lf 3375401) (lf 6567806593440074252326) (lf 3375401) (lf 3375401))) (node (node (lf 12550627467) (lf 981884780365135888) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1008918478931623990) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 666607516205088776) (lf 7449960495) (lf 7449960495)) (node (lf 3391835) (lf 1044936275599523896) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 98966985670680) (lf 872488965) (lf 872488965)) (node (lf 100066766635142) (lf 1116994970222805016) (lf 100066766635142) (lf 100066766635142)) (node (lf 66526963769431) (lf 1117010363386036310) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 828739301277106188) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624270987) (lf 1008913531397734458) (lf 13624270987) (lf 13624270987)) (node (lf 11363464596172608782356) (lf 112160655933468) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709958095008) (lf 1004396186398179364) (lf 123709958095008) (lf 123709958095008)) (node (lf 3285391) (lf 6567788577942053109796) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 109961631989776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 123158724870190) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196226605860044900) (lf 122610311200828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277107) (lf 909818389160493094) (lf 3277107) (lf 3277107))) (node (node (lf 88521223348365) (lf 123158993305616) (lf 88521223348365) (lf 88521223348365)) (node (lf 130306960629963) (lf 1135019268766662714) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023667) (lf 6567788562548890320904) (lf 2023667) (lf 2023667)) (node (lf 3195235) (lf 5906137148) (lf 3195235) (lf 3195235)))) (node (node (node (lf 738671712145571973) (lf 123158389325848) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10920940896786378424328) (lf 963883575726948376) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 138003542139035) (lf 1004379691844468744) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 6789140490831622602772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537246853) (lf 123158993305635) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855654) (lf 1116978477548830748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876163) (lf 1004396186532397094) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 801730898189238308) (lf 3440913) (lf 3440913))) (node (node (lf 12282159251) (lf 119852807553040) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 900819993112264756) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 122608834773062) (lf 7315742795) (lf 7315742795)) (node (lf 3309885) (lf 828755795830571050) (lf 3309885) (lf 3309885))) (node (node (lf 778263) (lf 123152819290128) (lf 778263) (lf 778263)) (node (lf 113813078204559) (lf 963883583377424462) (lf 113813078204559) (lf 113813078204559)) (node (lf 2040037) (lf 8560090965708674318344) (lf 2040037) (lf 2040037)) (node (lf 3441009) (lf 127550328864836) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208417415) (lf 1135014318951071772) (lf 11208417415) (lf 11208417415)) (node (lf 129753781928076) (lf 1135030259721961496) (lf 129753781928076) (lf 129753781928076)) (node (lf 1567320846287716380) (lf 1004392886252634124) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 765693304540315668) (lf 974959) (lf 974959))) (node (node (lf 1140973581) (lf 1008926174237950042) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136309) (lf 109963645501480) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258149) (lf 122606955495466) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 990882084149493796) (lf 3522845) (lf 3522845))) (node (node (lf 84628054252200188107210772) (lf 819754091852234768) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023060679) (lf 8265069185507607035956) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 1044957723861254236) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 97862440943666) (lf 3244363) (lf 3244363))) (node (node (lf 6509830173) (lf 98959536488472) (lf 6509830173) (lf 6509830173)) (node (lf 50033618214931) (lf 136352864600176) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 74772696825864) (lf 16577880279) (lf 16577880279)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 13691543568) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 98963563118616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48934106587159) (lf 963883577471844430) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249018089) (lf 8560027917512914272268) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812045835) (lf 98966986162228) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 81368088805396) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 945837291111677972) (lf 17249050873) (lf 17249050873))) (node (node (lf 7748434236364146507923) (lf 13421969424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 123152819290152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 1004411580903374904) (lf 16040911047) (lf 16040911047)) (node (lf 3522857) (lf 801731997163995174) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 1135007169977434128) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 927841586313281590) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 6272631650169745866760) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 1044936275599589432) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 107214866432024) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 117661166649368) (lf 31338833174565) (lf 31338833174565)) (node (lf 1549291054346977304) (lf 9298276025712291807322) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846315707) (lf 8117396131735627300876) (lf 16846315707) (lf 16846315707))) (node (node (lf 7453250302387237781643) (lf 13691846851) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170917) (lf 927827292662120476) (lf 12148170917) (lf 12148170917)) (node (lf 843877) (lf 90164181827620) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 981870486713761808) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 13691125806) (lf 516155) (lf 516155)) (node (lf 13282196226605860028456) (lf 129757338239036) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391797) (lf 1062940778772791334) (lf 3391797) (lf 3391797))) (node (node (lf 8117288054694580748428) (lf 963883575726948368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129757137707210) (lf 9150566947541339553850) (lf 129757137707210) (lf 129757137707210)) (node (lf 16577880275) (lf 747672310840082440) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 1044943972181000252) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 136352529055768) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 1117005965339246616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003407790235) (lf 1004400582565707784) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 738671708655091732) (lf 16980599005) (lf 16980599005))) (node (node (lf 918820095354028164) (lf 136353133387896) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 91263693455398) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 828752495953510436) (lf 3195157) (lf 3195157))) (node (node (lf 14429905047) (lf 138546786926608) (lf 14429905047) (lf 14429905047)) (node (lf 178125514752004) (lf 8264979113515059462196) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 93464394498090) (lf 3178821) (lf 3178821))) (node (node (lf 1319055) (lf 138546787516432) (lf 1319055) (lf 1319055)) (node (lf 999912930287337614) (lf 981902379933450326) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1876149) (lf 7453313342881852227592) (lf 1876149) (lf 1876149)) (node (lf 3375481) (lf 1062970465587003480) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 117658683621416) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 810733698323644444) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853197) (lf 1004403881369075724) (lf 14832853197) (lf 14832853197)) (node (lf 2105583) (lf 801722102096216084) (lf 2105583) (lf 2105583))) (node (node (lf 10035172900632860393480) (lf 1135026965952036954) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638497305) (lf 119860189937704) (lf 31339638497305) (lf 31339638497305)) (node (lf 15906709733) (lf 1004418177033715754) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 1044925280483311652) (lf 3473695) (lf 3473695))) (node (node (lf 1269787) (lf 927840484519739408) (lf 1269787) (lf 1269787)) (node (lf 127007486173319) (lf 8265123228703135580212) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 5460866824533992112136) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457359) (lf 97862441009202) (lf 3457359) (lf 3457359))) (node (node (lf 1319069) (lf 117653515862040) (lf 1319069) (lf 1319069)) (node (lf 12470512451469747699730) (lf 1008919579919646798) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 909801897425715208) (lf 16577650871) (lf 16577650871)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 123156241842192) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 112162400288792) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215052822) (lf 9150593980134220103758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 747674508521160716) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885902347) (lf 1008906383028650038) (lf 2885902347) (lf 2885902347)) (node (lf 33538661834789) (lf 981894680399265820) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 2105593) (lf 891794094777991188) (lf 2105593) (lf 2105593))) (node (node (lf 29139004465171) (lf 119852807421968) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109979) (lf 138546787516456) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 1004423675531460664) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 8707664934791293583398) (lf 3326251) (lf 3326251))) (node (node (lf 51129237020685) (lf 113263120072720) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 8265123229802647207990) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194665) (lf 738665110243147784) (lf 7584194665) (lf 7584194665)) (node (lf 3375457) (lf 909828285704781880) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 13691805720) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 136352864600088) (lf 57728185999399) (lf 57728185999399)) (node (lf 67626206978131) (lf 1135043453861691504) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 1044912086343712780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 119860190797914) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416622741) (lf 9150548916650155622428) (lf 12416622741) (lf 12416622741)) (node (lf 942183) (lf 1004413778584485924) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 3087335440) (lf 1237015) (lf 1237015)) (node (lf 2105529) (lf 117655261069358) (lf 2105529) (lf 2105529)) (node (lf 136355080093924) (lf 14965997636) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473719) (lf 1062940778772856870) (lf 3473719) (lf 3473719))) (node (node (lf 990879889489035404) (lf 1008923970718318608) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129757137707148) (lf 1116994970223247418) (lf 129757137707148) (lf 129757137707148)) (node (lf 16309182643) (lf 6789167505832317108232) (lf 16309182643) (lf 16309182643)) (node (lf 3178861) (lf 127550328864828) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4765048839) (lf 963859940924637212) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 1117010363385823256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 6789149498030877360148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5301739535) (lf 1008919577168183374) (lf 5301739535) (lf 5301739535)) (node (lf 828762948696850582) (lf 927840484519739432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925283) (lf 1004413778718703654) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 828752497295687716) (lf 3326229) (lf 3326229))) (node (node (lf 48932092846103) (lf 13690585104) (lf 48932092846103) (lf 48932092846103)) (node (lf 1630279) (lf 1008916279774150708) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062972121162809418) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 1044928579018358826) (lf 3293509) (lf 3293509))) (node (node (lf 1826971) (lf 109961631989784) (lf 1826971) (lf 1826971)) (node (lf 7584096335) (lf 1135024767264325718) (lf 7584096335) (lf 7584096335)) (node (lf 8121147447) (lf 8560117987306438590472) (lf 8121147447) (lf 8121147447)) (lf 3506553))) (node (node (node (lf 9739988966106397196292) (lf 136350381572136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878470707) (lf 85769423487004) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053766813) (lf 1004413776973873164) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 828743699323617300) (lf 2056415) (lf 2056415))) (node (node (lf 5570224147) (lf 1117015865977405536) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 138551887888424) (lf 12416639157) (lf 12416639157)) (node (lf 1876133) (lf 97860763222066) (lf 1876133) (lf 1876133)) (node (lf 3195173) (lf 8560199067492894195748) (lf 3195173) (lf 3195173))) (node (node (lf 3959644171) (lf 98963563118608) (lf 3959644171) (lf 3959644171)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726093) (lf 630578718649188360) (lf 15906726093) (lf 15906726093)) (node (lf 3227987) (lf 990889780731117618) (lf 3227987) (lf 3227987))) (node (node (lf 303139) (lf 138546786926616) (lf 303139) (lf 303139)) (node (lf 14430134419) (lf 117661435297878) (lf 14430134419) (lf 14430134419)) (node (lf 66528440164409) (lf 8560280116893024223240) (lf 66528440164409) (lf 66528440164409)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p27212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c3be46718ff619c23d9c7ff0ce11ec63fb86708f5f1ff433847ad8ff219c237dc7f30ce116b63e985ac8a1b1ed428644c78f5e131a37cc7ad098d1bde3d984c68deb1ec426341d18df20742378c6f703a11b0e37d81d08d731bd40e846b58de20742051c6c30145018635c8060801b1ad400646b18d620032356c6ad00191aa6354800c8d471a8c0064317866e0c5a18cc3370631111e24b8446883b126420e441f8932107a1e5c49b07950e4e1a58392872f0d2c1cb43f9869a0fe2255c49509554236104908ca137082c84d50498a3e4122834c55720d1411e1a89046874f0d441d350518b7e414281bc351206d42ae279901aa06307e48185033866e40ca815c349205540d624f9034843b081c10e43dd89460f7222cc49f08b10eb61a883ac874b0d441d24fe5841a3f921ebc4a307ad0f5625183d487b7128c1ed4235841208d2118c20904610a36106828c85230834148440586a61012117c209045d0dfe1a7837e885b1284216442b894210aa214c4a108510a561068294851f08341474293841a0a4a12fc20b04bd0e061a7838086fb0d3c1be4379869e0de21bdc34f06f50eae1a883aa884b128421244278942109a230c49f08c1117624f845c88b7127c22d445f893e117a7efc3511fbd12be24e84ae895b127425644b3893a12ca84bc34f215513962729096a0a713fc829500d894240320dfc20d037d4316022908f0279430e27c85d8a18301ac11947dd8f461b8e3ee86e28de71bcc0e850bf807e0d7285ec12f20ca0d7285dc0fd06b542e627c853f216f13542ec47118fba1c423c3c7a90f0d1cf63ee873ca16b061c0da50b3845e08c400784c9043942c607d835aa15f1c8438750ad80ce01cc1c550ab80e6147c1c050a989ae007c11944b1890612c2377c7550ddd399631983248a8714542a14e219cca3cc40ce8e20a14f1e8c3edc7dd0fb5429628a853ea147019c850c045010d0d6e1a3803f025a41941ad509f894217cc1b7842aa13b28fc03e89a6a1370d442b484e6a13329b458c807d13a1425e26b801f04694256023909380ce021a38fc7530e3d424600b801f010d423e00d8086a11b019c11a508b8a3a14643434283840a0a0a844c633064d421e34d8342a10b082428a8230a107037413b50818c660ca283fc187037541f6345864ca0f713b42994439882610e283cc2030132096283bc43308622faa83ac4ed06b541ce026813ca0e319ec339861ea0df301c6098465181541b6346864c8ee70d2c2ab877320d10d6601d8358a0d716c42da8324a0d3080c05082588d4b13c42a883470406026401d86a48ebf1e743af506789fe176236ec79d0db941963b086df8ea61b7a831c4d309aa18fa7f4c51f1fd1418635081fb0685417e34d865ea0bb163419d80dd04e91f363f487eb0f99414e10382c120a5416e1a3835989e20d6282cc099204518761a784a309420e0225ac6a10969185630a861d0d0d415e0508256a0ab0f8c061472b8fc61caa15dc2070576414e026821c896b12740fd84b4a0a3045420242d186720b42827c03506b201fc826c6bd0eb1412e01a8358a0930b547f443a781560e9a823c189030a0e9a4d5c3e507be26aa390c7f50e4141163d086eb8fd61baa048c435012107362ef81cca08718bc31684e6a08315842cc4233841208ca7f4c2091fd140fe27c861b0a7d40f6318847f0cbd40ee0bd8448a07316341108276a06f02ac1d550358c6a100422e47a78f521e9a0e6c3390442163413b81cd05a540ce3158181062d40c624e8485096106fe2df8115052106f60de81d3037d40be07d812ea05b13bc10b502b8a16017c1b350298dfe1af63f286bc8d671acc27c8fa4a04f404438047858f0a1fd43705025848e0852811c02f204303cc06147c18eb6167c355c6ab0f8215ca80fc7630ead40761358e3486ab0d1c1aa501b83fe00e410c435d868e0d7280cc5510ae5405e1ac857720271d6c808c7d50f811ace35984ff1dbe3e4c02084e909a2132410a823b048e3c946ed806704651c6680887188d671c14359875f09fe3b7c7c9804120251a9612c87190d4a1d5c1ae50158bee055c1715013868e13a41ae476b8ed640463f18756a01f067c063500d8bee055c214500b83de074425586f10fea1e7a804c12f200f1c0c36dc7c90db540160e8878f0fd61bca801c3e30ae5400630886170d0d3ffe0a385dd02e618347fec6e70f521f7a048c339028a177c169860d0e721fd43eb408f8122003c0474579893a12d21d4c351075115d62bc84b90ae93fee7f1813c9ff3153c2bb43a98ad202d41d44fef84ce3fba7fbc63b06493fd627385990b621a1a7f9c4bd0a613f8e083810503cd1c3610682b91fc50f6625183d88d6f1adc3864ff18fc61daa3b1c6a50ec51ede3f187188f03191c2bb476d8eca1db2357c6af0f011a9e35387b68e5f1abc39747658d4e1d923b9c3950ee61c727f7c2691c911dce35987728e131f8c384472d8e5a1c6e3ea871a800b001400183f68da31f443684fed82a205540154feb82a6053c0154fe980e608d27f3c7450fea1f9a7f2c2b102120a427f1c1090b6a0a427f0c1d503b606ea600ca4d181a10c46004fdf830a06241d54fdd83ae07740dd421583fe08527edcbc907ca26721abc34706ad35de7ed8d77005e00cc7014d779fb6361401c8d769fb700c401b803d1af1) (q (ReplayFast.packedGroup 6 0x47067fe816ea37f016404151bd8c3e17628ddc4db0bb102fe36280be8d5b01043568216a37301640b28082a36f026406151a98ec61d5c1ae46f5a3521bd28dac569016a097a87dd0fb0a6146ce2a886f8948b30045fe9135148946c62ab839498031044600842f086629228d7c6af0ecd43f627790fd0f2927462198435137d270e4e18925086227428d6c49b01ce0742803c0fb0546401a81bc55d206d434e04d90d3018d46ae00c80d6a34313d48d051a98ebe0d728d3c243234b05ac04151a389de468602086ad0431467e04d80c6a33b0674097519b8aba161a8ccc001000609643968284a277177c8ae86912275465e04c80c6a32b0c248c9c55120f146463638700a00f04b48038794a31f141402c8366a31b00f48c5c12d200e085a8c4c50520f5461e0209162a30b16ac08183f6a30705a40965181942a284c2328a1aa2ff004c10e517d808e45ee27f821ca28316d41474bd380ce08ba20ec43308392d560eb81dd2281267e5aa899f17a20f8c4d1499f87ca0f7c4cf4b55934a2f4c1f08be895132a245b1833116a945e6020917786aa43be87782148b7316f42dc464f8c4e193a8bac057006a020c8268356a2e7064c31e845ca1cf1a3c873504f8d3a413a8b8c1790c4e0c5a8b7c1fb095d45b62c2865ea2d717d4173437386e614e41c251698d3a15e28b3c5e5029a0b4a20ec1470bba10728b2c73d0e8d458e27a835c986710d42188c32a2c3177c17a860697ab2fbc1ef8bd4a2bf10d42178425146d457617a81450bbe0b4a8adca3b22b341dc5ec515782ae10b24f6c46513d945560f9817297bb454c5ee8435146d454e2178431147d45462ee8608a26b10d4600410f8226043c0f350e187f61092869c469072d308e0c381e68307122c8788183005526e64dc8c3913aa0f8461149b993720f941f18c1e937327441ef89b8982303a48694c0d829a44d24d9c3e517d515ee2bd89b29703061c844457b981a0f946084547891218c41cc8b810ba611641db81dd080215ec87083d68a8b15142648546a29f0fec214514d89fa17628a5c057045545260f082e6a28f071c0b65145824607ac0d251438c4a193a892d1250349060e0c18133036d450606a81b4a27f09ec819513d82ae10aa873d0e7095544ee3a187b29ee309ec7b8513987f619ec22e5137830e06e289ac5e505a144ce00d813ca2570e648955131a24605ca897c14d0bca1fea896c6ed034944ae339867708be44a60ee83d8976f189c3128bb6a24f438c0d350cf88ee433a892c6ed0e91448e37186b8a243077422f511f87f6403288ec6cb0ec1446e3538758a233035483f51178c7609741945115808a3ffc0155113808a44467ff80869e6737a479982391ddd43561f5840e970318c486a4b7d87320ee25b5c36d07ad26064c08b8107ca2df45b5910f83f6434635090d0a21b0da41c2510b8912417a397c489077d1ab6877835c83f31a640fc414182860504141872f0d5943ce0bc90f2830b060c0c2802aa1e70cc48795109830604cc0dc51078cea19ec32f462f81aa16140de907f0376197c0c2862f20a6441612f826ea2071a64319865ea20317bc34345b98b721a1a87fc1f720fd43f629990fb8d4e1bfa87cc56704bd43de31d8328a1eb07ec258c699096143ce3138318a1e3034409b81b6a1df1c1c3b050ed9fd60b92875c63d08c143a60a6841ea1cf1e843da864ca1cb012406b50e38dde1fc2870c36b09cd437e0338232a1bb14541194487828e05ca0fcc1f9090e12ca86dc1f9095d43660bd84690893189422450d783f2121425750d58732117a869c39d016d434624084b2a19f0e640c9863d08bd43361b483d6a197120425650c986d20f6c340842aa18f011c10e50838c62117a83ac6a30ead415e023900aa09f07e4259504b8a2a423281dc6af0eb940b63128446a02f04bc00580c6a01713ec10e4fff80c601940f346b18d621bd23ffc5130ffb13dc29f47fb83a21eba3fcc4f721491fde1b4842a8feb1a3c23584aa8fe704542df82928fd71b8c0b947e9892a402a3f2c347202d1f8e1a3904e839b0bcc0e647d588663ffa048c2f5012112c624e84b08fa700d483a477381421dca3e8c33b21051f261a3904a8f53155c82b479d892e40ea3cac1ff20590a06102828084eb0cec13a42598406096212bc20304ad0d8e1a4836286cf0d241b342d386720b4a115c201045508a6100822884ef0cec13b4271867609c21cac34b07290b3e19c82ce859b0ce41664315866e0c52139c33b04e5085e0ff8216843307fc10c4285840a0a123aac03f06ad0fde1a683f686cb0d241b243f3869a0fca1fac34d07e9111624b84448893125c2244443892e110a361c7550d85028e3aa80a28e971d543a547438eaa1d0a394c7550e511c5e3aa871683a31ea40e846ed8f521bb23a9c7a90f291b4e3d486d28dcf1ea4373400d8ea600323a8c7530ea11c1e3a987068d971d4c36546c18ea61b02399c7530e651ac63ce86b08d931e7436440618fa201823bbc7d10eed1c963e887248e271f4438947b58fd61fa23c7c7eb0f1d1cde3f587368df71fd437d46b58fea1ad23c6c7f50f191d163fa87448e731fd439c479b8f921e6a3c5c7c90f151d363e4874c8f331f543cc477b8faa1dea3b7c7d50edd1b1e3ea86c68f131f943c447798fca1de237cc7e30df11a8e3f186a28efb) (ReplayFast.packedGroup 6 0x104c1358d531aea0d3c03484f10c3a0d7426c85010eae00ac37c80a90aa233ea113c49f094647ec3ab877d044e11c455c840b0092359420992231aa6284c09e4ab9a3f61d8436f84631a8a128424f8ca9081e00fc1a990511a1e03ec69981a1245511c602d8227086247ec3ae879b08c607640ef819708da11c40dc849f08163594699843d0c8e357481b8d74844f47ec3ab877d1fe2127c113840b1aca2ae481b8d5d087a0fd41f9800b09860e5a911c67903b20afc1a14ab99aea118c33f8679093a1284699865f0c8e300c61680d5157147ee6a2835706aa01042788cc904da35d2113c49f08c6103c25085b3080a0084654835320a2343c07d82051a8a00fc1a381e3093a1a0c25184a7182a2f646138385212e47e467382e709a62e641d68d5d07221a8c1138b0ca37b10546ae513587620e9a853c05f0a160d9260cc5ab07ed0f16312868f086207cc3be834d01fa05741fb80e10b4e1b0c1e287b296cb10d460c476f893a12845b246a98d521dbc9014c29888206046ae8415075e0ec467d8d750d4a321a5eac1f30d2612ac853860c96cb44d45fe4a8b85fa1f5252cc0690c3929465b38a8b08ce2d92521c75d06ad278626d84048a1347ec3b044178942128c6b591f91851105624f84a3045302d42b483ac833316d414940e597aa2faa02dcd6b1a8a278407284632446313424e84a10926127c251840d080e32a46b2803f01fa104c20b84151aa6425c6738a590eaa1d5c3b0875d0eb61c2436f86cb0f164044096833300b6294c531843b0c4a1a2c83e87ed0fce1f6c37d86070b26142417c82ef0451016e6a2803f14862784250849f0946016c6ae83af076247e46ba8c8709a613c41d680b519f615448db83e50ae5016e0f780e50d1e128c250909719ce080407e8d45007e0d1c52189e108c63134249838f14a2321c04d81990d46016c35a87e7077615b43294a518946128484b8ce7040235141a38a4313c2488c24f83b523f235d428084f10a9e1be41f68a5107be299252cc03f02521b6c3ae87549487039432089e1093a127c2488197081a101c6a28ca91aca00fc3aa80fd2475039652c849d01ca29241ef8a4a81cb128c52140e181c203943514a5993c2122424e84a314b229bc1ef8a7293c346f44f08d6f093a48bc53751bd9ade127424f89e113ca07640ef8d330376191c1358d74a30304e44f24ac1893a127c8c04a1b8942127c9134a138042006c084861d1a1e134c8f683ad087a35724f0cd6f244619fc33c849d03b2077c24f865f13c2284c0dd90371aba102c6b285cd087a35ac531842f14cd284e4f085d51426488c0f184a10d06128c6b585cd081635946a284131aa6425c50d810914d30b9c1824a1b8946128484b8ce7027a41cc0228cc918d2286611c917493c319fc33c865f1a6635bc0ec81df195206e40d0858513c1284e6b7849d093e2b045098a190baa27964f28a1b14c611ac5344a1b88ce11a45374a199582284c0ec81df027206e2509cd6f2446127424f8a151426119450d85cd143210bc6b54ac19a422b0466482a51a652b0691e9229052e078c33c868309fe2b0491f82e30b6a46f291fcd210e1a343c14c8d32a47b48f4914cd211a660a5c1538299054a32a46879229199148f6690867f0cf207640ef8d330376197c152826d199130a62098d52958307640ef81b895732ae4250849f1852119c5604ab98942127c232846b157148ee83281288f131e243ac5239894226b425084a3246a0f845f95235893a12845fe510b8b0a442a917c4a71ad5488e2508a5d0942127452d84a307be293a8acc5fb093a128421a9158a437321c2768c83245e48d490d860318ee48e41ae87610e0e488c27e82baa473010491bd05318dd486e9179235190e13b490d87bb0ebe0d5291acc870942128c8298c6f0476091c6388c4f2467019c84b804524630e14046522f98da321c01f84ed06ba1d843838c7904d231bc15591f2a45b10cc5b9522b854204ba914c10920e5489e1a99050a44b0b141415223842a31ba910cc7d212e31c290fc49f094648762ae83a486f701a41bd521b89da1284251918918fa425c63885070a65486631e81930651479e2a789ed89e2479a4f2c9e513da279a90bd11b0a61485627689d18c0608fc29949c393a2270a909c51523fd477604d91dca42316a42d58316a41f144c1be400987ee00241b35009855606748048218a41b15a41d5520b81e60322904c09b0185481e2a792058b3e15ca901c09b0a9e0e52900c50500b20d928ffc2d5046947f616a8290a3f71b7c09651578bee455a8fcc379070201a41c6425b84b6063c19151ef82060a7c14291ef043147de81d835ca3eb13d48f9c041043147c62e88b50a3df1cac37e51ed820616ac1fc51eb82ce020a5dcc00b05092a6e5dc8bbd08ce2a6a04ec201013a016c00651e98026008406b51e786ba404c2b951e586ba478e81d83f6a39b015c8e651e18aa215dc1989068a06f0ecc81b51df808602228eec43d072d476e0cf9196a3b303cc8db51d78a0a0164298808107c60d92813d0270ae54756282859f0a61434e7fc854f21a5466618491988edb1db41ca51d3a32a1c743649196a3a306748cb51cf81fa04b28e6c03506ba413404051cb849200d43b087590d821a9c04182f520f547263608082a38f1c641ae51c58e7a1ae28e1c4d30b0d))) (q (q (ReplayFast.packedGroup 6 0x2e413741178072016c27781170ec20d746874117893e02dc251855d075a008404980110ede00e402d86cb0e0e031c08b8297032e04f41c98ca69a1f127c05b84a30aba0eb4049876f0072016c27784a1193a350468786c90e0a0854654823b18ba48cc66d4d0f8072031c0d18d249a1b43ec10a4cfb821204f267ac3c3214d332688d835c995313bc8124c8789da0d72527c3c30826293a634cd55212e33a2601c03b18d102de05b840d180531a61348cba98c309946784c4d8a0e1414623ccad212e32f2614d11d06b9300e02d8ca10136300c64e84ed00760d743ab8ff10786480c1ca8c291955300e6018c9c87e31a8c1f886f89807016c650803b09da02dc1ae8c030c82311c32e8caa988f1d6c80884ed1ff1300e650803b00b613b41ae8c9f016e128c2509097191a02e424e81d903be127c0da849107761d6435387610d961d5c7f8809b1802300c2989055072a30a62ab8265191d300e11d82691915300625084a30a0e14146469097193d2a96552846717d5002626184bd00112b0e25084a30a0e141455cccdb212e34e2523c4a10946338c84b8d4e919f091c8df48cb808a1dc6033808c8e6f336484b8d268de7042414944718942128c283850519ca425c6a843bda0a6330205bc05b016e329c650809b193a13b401d835d0ec21b2c06383938346326a08bc4ef2035036e21e91ec816f016c20580db0726026410180b71ad2358c6ad8d41069a155c276803b06ba1d5c3b087b70efa0ef42208d0d020616ac1fb800d0df2104c02885010c3a354205bc05b0816036c1c98099040602e40ef81e5016e19fc2388d571ab234ec276803b06ba1d5c3b0877d0de6130c39b81171a0d1cde2058d57069a356424e84a10946040c8f683f7001a104c0288d4b0c3a0d3c84b84d919be015c630804500560ee40998c01094e17345568469181d1bce3be87b7069a026410183bd0882341c08185ab07ee003437c841300a2140430e8d4a88e3155c2388d3d087a47743ba87710e3e1abc8f68d03077a1102238c55709da00ec1ae87570f6e3fc48ee83bd08823424695830920d111062da810905720a4a1dec30720f10e4e33f81df19e233d467b8cf909da00ec21e835d0eae1df48f68ceb022f16d408482b906520a4a06dc40b01721274250849f04ca0ef41c980db1a7e34f469d81171a81036e02d80db1ab60d1c1ac87571fe2153c901875b20221d84365803b09d6400c90440db868e0d643ad90110ec21b2c3ab8ff10076016c27590d304c2036c65f439381720ef424e84a1093e357c6b98d6d1ace045e21e8bfb180a10c452341018346031a06dc03909de1d5c3b08ff10efa1b2c38391f3042a091411d82470202026c06381171a5e34ac21e80da820334a414f810081b747b406d810199be346468382d50e19036e8f6809b0726031c1cb80c3098607b406f83f901fe040406d81178346319c8518ce481b7124c62382af0e6e1bca02dc117190e016c06d8ca9081a11c46b740db9196016e6a288cf199213d408b8c8700762ae4654805b08820d7202dc0db1a8a045c643803b00b6127424f84071aca35ac07e835d0eae1df41fa84311586122c60248cf80b613fc4678ab9195235ac0b481671a4231a45f9c2bd218d110608b8ab91ade32a46a28c8700761d843658441018e33ec04d91bc9573036c6a28117190e00ec02d840b081a35946b78d6b06ae1d5c3b0875d0efa1b2c3cd80c708da002c21883f4919f036c6a28117190e00ec0cb88cb1952102c16090731aca04246878357207647b2465c117119e321a06dc117190e232c6b7840d1952036c467c19d1a65036e6a28117190e00ec06d83570ec21b2c8cf48cb9a8a045c643803b01b60d5c3b086cb013610f46b2840b201e32a206dcd45022e321c01d8d5d082a33ec04c80db1aca102c2038ca91ade067c1ab84c58ec21b2c06340db822e321c6ae841519f602641018d4500760d1c02d8c4d092613146b7840d195235ac0b1815d01fa1dbc6ba905b0eae1d8435186cb01b51dbe1d7921e81b7026401d86a5018e030c0c0862b0f3a036c80244c5822e321c6a2803b06ae1d843658117190e105467d80991a8a00ec0638471834634ca220c117190e351401d91da882f465c88e905a822f045c6b543c58c0a089e3ed87ac822f089c6b781170916105c91a84a3093e0e9c6ae848d1a8a1034654803f080e359402d8c4d0942124c8fd8bfb1806232c5f9875708820f1220bc4a3093e089c6b7811709160e9c6ae805b081a32a40b38c691a8a00fc2038d65068e1274218841304d6354c6ba80690c3a13c42a7850106ba233c602875707da1be208bc2271ade016c24e81170b9a1224600876e822f016c1138d6f081a32a40b48d211a8a11c43ab877d022e0acc5098d7509e2101c6b28347093a128424f84a309220ec46ae854f098a10c420984171aa6140484b8ce704021be41f68ac302462dda262c49f093a12446a284710eae1df42068ca9080e359407e803f00b6313425083f518522ae42628abb02462dca55cc4a109462acc0918b6c898b03f43be83f7098a0fd42508493078a0f7c6184117844e35bc2068ca9080e359407e8d0f022e3062509c49d093e0ed432e849088e3351420687551951045e1138d6f080e359468785ab040a10340ef81e3022e016c654816718d2010c6a2803f068e) (ReplayFast.packedGroup 6 0x22e45e78bd906ce169c31480e100ba3154300c129087218040bd81ef03a20f1c3d74ca98942127c07e80fb19c2489c6694c559582045c1f9849d0942128c8ac852f18aa2f3c1ef8bd898ab104c2038ce081a3148c623811709da0d743ab876302322b041f9849d094207640ef849f08c632a45eb8bd906ce119c0288059178a2a7462a81b701a20222654c523188e045c276835d0ec21b7c56084a1093e104c670835320a2334c2d984050026006c65481a119b1333e2189077024617445af4ca981f604a40b3808d18a931361af8384988f00fc020810119592b0608b835f09811cde0218c7a8a4f078c3418067158641541f6c2e3045d0ed601891b8822f2ae41a3811720361f4c3b086df0a460ed4238810107da00c4293812902ce291a293c3b508e2148c0808737033a149a238c4a10946311a1dac52308e2323c1da840b20e50ed61a68ab9022e406c01987d3076a1d8255cc4a109462ae2238c471148d0fb607e80fb07da41cc2df8ac094b300cc65447378942128c39b4471822e406c019824709de12842518167200e2b0450d907301fa462c1558736876b1c1c6544117876a349c1da852308e235d40498037033a045c65e905504d22b046aa826123a633ca08bca5909aa148c277811688e30ed452c84d304ce328465e8d4b09de09ac6aa92070f8e1c1c238803d0556086208bc11707da2fce01e900887db128424f80f901fa101483943b58942128c84b83b5195a0fb42cf826919d10fb625184a1212e0ed46568cdb148e148c6268c8f09da00fc1ae87590d4e296426483f30a5e180c5f99002876b12840348a5909aa127c1da84050026021a1dac523189a323c83980fd0946128484b8cdb09da00fc1ae875b20221d5c52c84d3076a35d48048cd8876b07fc7f884ed068e0fcc6508cdf04c6333c2ab80a10df20e5c1f6843d247233941da920719d131a61558cd8989b128c250909719b6296426985230232024c0808d5d1aea32b46748ca10082167c8f38cde980303f48c14a5994b2437c66e4ac3857a45f2260c523070911c666e85232146323a1f9c5230a02141c28284c12036296466e83f3191e0e1446543f38a0e1414260901b07e60a5c2808cdd08e245f4626447185460aa45608471200513061f982970a0a141c28084c1048e3134561861d04663372561c00f22f513061f985050a0e13045608ac318020a8466c4ac39a8a12dc2918c69189a45e45614c698946128484b80770202059c1c589f28983351403b83f3052e141428385010cf2128434184a30a461304801861f02d6180c51f85b518d2425c1c54c6983c61a0c66e82e50c3a006c14844c18b6a141c2828c0107e60a5c28084c119ba0b54148801b23fd13066a281670062130428090250d821d846344c018a460404626803309823004634c7d31585300625b90ee9583128425190c687e7141428383f3148d15be12382168a4f099c6ba447180ce47fa1f9c5050a0e12dc25f85010942127c1f9907306a6414420585b318022b0c202803f01f2006c1ae835b0c3a1d5c0b38cdd18be341439584708a4b00f40964471a44a42321f9d079096e12fc56183f3081a300407e803f06b60d743ab877d07ee10c423882bd23463132238c49d08e214945bd4471893a2b821f9cac307d641e425b84bf097a12742918471081e046415f81011aba313463480410d5a403c29285270eae1d6c4c0877d202217342b78ac116f6119421883f2a0f3141c28290030a4641e40808c4d048a12dc3568ac2a0f3141c2829003148e180c34185230cf2187c250849f094605a442b907901fa03ec8399051218f341484b8cd2a0f314142838a47200605a425b835b158541ce25084a319c2425c6a6505589fe40ee15b90c6a04b18740288082a03712842518c5f212e3152807c4b706b9400e25084a31a2e425c66a4d758942128c9104d6f8476091c62a4c4d8942128c626437b8942128c1bd4d6b809219fc0ef8109088200ac05483289acb12742508d5f9abe48b450a4d5f885e10d45084d5d812609ac05b4c8f812631b4647826b1955323e6478d5c9943127c25180ab0759323e2a78551194210546474d5d8202322c02d8c9d09de01041c94d5384da32aa690cca3244e3242080c2670202024c2068c6c98f31d8c8154c35840613ac8d941018cfe19e4134865f04d2024c0808267190a32243238c789537099c64241018202024c54d4c03887a346254dc04d0cfe12740ec81df093e099c1308c85065231cc0dd8c7915360c2463a893382120ad414984cd04391a9661a8ad08203024c1338c6c816f486c63d409380b6127c25180b7082a045c352876f0aba0eb40498c03126633e46788c8719de1d843658100926724cc24f84a30aba0eb400c801104d2021c62949338ede02e402d849d03b2077c25191d90d961d846438d4101e634940dd81a30f8324e449983df12751a9605b8d5300b63484352840719460d3420a8c8f0aa213ac64e87c106b11a966a98d21016e105464783510942127c6ae8ca320a2324464e86a50612326a6aed0d51aa7348408b80b700b6414c20a8caf0aa213ac65d803b072535162838505148d34ce88d907a9a53332483d4d21822e32ac8298ccc98d3128425185070a0a31a2687c0210279329e3b086cb236d30d661a846718750e4e3e0835c822f02dc20a8117041e)) (q (ReplayFast.packedGroup 6 0x1e52045c467011515be277856e98e300f46384ce789da42fa667c507242931ae01d835c989313c47fc4c4589d6481a620c33b235930d624590f09833081c8594bd7867640e2048c69301212b06198917086b30d1c1ac47a984061ea2559c119020100260048ce6946b13b43e449b78bee44f2467c50f0a221a1a465c5df05a122e62ac84f709cd211603681e690870f945e547d38fa639e414f8e568fa70aac1508ed08f3316e4149479588ce12aa3c5c843108a139a3bfc5fb22b511be23787990efd1bd66d28dcd053e379a157c27b055d18a62ca84e68c0319f41ec443983ee0d0a0d3cab307be2af2045c17b0115047e4db83df138103460f781a4811707bc0d34089893a127c5f08a9f08d62f9a02ec11706920fcc291808909da01740498101191e3574205808b01a2320c6618d6d1ac2342c0ff80410b561bd42a4854f19423562068c08b0a460174647840b0202024c04484ed022e034463a8c8118de16ac081841300824792068c08b0a460174647840b022e3574044835f070a148c0808c8f01a2045c0048349119610e46588cc1023e17f620985ab0206478a293c77d07ed10e6276804106ba1d5c3b0877d0d82233c6318c5701cb104c8c240d189da045c004834901a2456446580e50f761d7c08f836180820d7208fc7d318a5039627683f3231214bc2cf8c6a81a3045c004835f0a463512045c11706be148c044805d0202323c6ae840b00121c3416a84c10d06148c33c861f09da022c6618d6d1a3a010412280d120b5022e24e84a30116180c072408b8942346c69184130b3e2f6a02ec08909da045c004835f0a4600fc1ae87610dbe1c1c1b08527186a0e140458a1b0b6a415402e80f901fa28d4660811f0f2a091468d82d5086f0acc148405d943613b401f835d0eba1e2c3b086df0eae045c1af835b00ba0aac21b84391a5510de50d849d0d06306202ec77d0ec60d241f984a10926127c6208cc1082610e41b18367086e2f5c45c805c8117045c1af8523186a0e142938361011213b401f835d0eba1e2c3b086df0eae17f41ad8297011645f4560408b8bfa0024033811703fe0a8c04545fd81f220e451b408b988a1df43b1834907e61284249849f01163424209843906c60d9c21b8bd700bb0fdc2fe80e100ba18a43004ac1822e0d7c2918c35070a00241b08067011213b401f835d0eae1df465880fb1582022e41c8013011530d62938361011213b461a8d0b01f60d6c14b82a322fa330a61ac52706c202242768a1b20aa358466180fd06b60aac6964c19a2be28ea560c2a31982104c60c4a3781fa03ec6844a35826204a414b80f901f645f441c8d09198216d414882a905aa346a41cc4a1093e1cde2d984048a4f00241b0811706be128424f85230a4e16cc202801300ce48c2293c5271ac203f41b08089022e0d7c29183850012019c01f84ed18aa02346418047198640246964527822e0d7c24e85230a4e1cdc21884131ac60e146678bc909162a8239bc089022e0d7c24e84a10a461cdc1c28bd88e6f13b401f835d0eb21a9c3ab876307e60d8c21a83df0a5d149e08c844588c6103a1b0c08909da00fc1ae87610e0e1b7c08c8361088a118c20784a1093e0d4c82885b3080a004c2938c651a16059468e8c4719860a8c2b74527893e16cc250840501f2004c1a9905102d2059c62c8c57188e314c151812f0342316a222c361088a101c6b4816718cd11161b0811706be148c1c5808909da00fc1ae87590d4e1d8436586c10dbe1d5c3b1849d0942149c0b38c63082611145ec45278ec600fc276811718ca35840b28d1d23ae002408b8349048e330c62382bd04ce004c61a85b523f911161af83f30d06457c218852f07be0d8a1b0c11706be148c1c5808909da00fc1ae87610d821b7c3ab80090cf212742508683093e128c51b8a39146a28ec41c83610a4e2b0422280f901fa03ec6b08d0922a616d430f85d123f911161b083490252038435181ef02f60e44222873718c91116249841b0826312480284449583127451d84a3146a00fc1ae87610d82101c633873787c201fa293c1190942127c2318467081e04a42d980f90809022608b835f093a128424f85231a7e34dc0448c5d0716059c51b8a391476104c8a98d3d0b9a101c52084651a810226250849f0a4e34f42d984050026002403380888a4f34dc00480fd0a4e32ec277803d0e6e402469247378012019c39b80899582022269bcd3f022e00241af85230126323c63d840b1a7a104c2068d411a6e351662a838a9a6f127425084a717b133ce2da85d898d733341238c6a99df41940974c3581fa00fc61a8c6f1972169c8ce4c358e560fcc134826119e6340469b8cef0b5630d2679c0fd007e33cc2d582a1050a04bc184819d18e533ce01f8c7523a233aa674c5b5052632a6130832898e30aa410b4c558086424a623c4ff057a0872621c04b04392f3e37c8549194122ee66281a11971169e2d38cb1055634022d3c2a3054232e2068c7590d4e4752004cce319b62b0408b83f30a4613b462380d1012604046478c71195a07fc004840b19c100261a484a1082622ec45e835d0eae1d8c3be800906ce1be402885ab1ad6334a068c523188e13b4560811718860d241f9849d0942124c251835d0eae1d843ae87590ec61df436f878b0d4e03446728ca9080e338420983f707ea) (ReplayFast.packedGroup 6 0x1a444b2858d0c66266419b862125464a8480a89bd0bba10cc37d87d70c1140563188691123e4a8c4b2858d0c66266419b862120c2271c21a9015242a263a80ac297248a4052950c631253a272448f92a3052e25942c6863313320cdc310867b2542253c29692a50bba26f482ac157136e40343179054a54b1a4437d87d70c1a10d425a89c6a547125487a89c6a5430a5c94fc5fb06094a76318891f0c620bf44a7413180ba016a095c131000604aa94dc5130706150230ac4f709a6156c30a853ea5230d3c948527589da31aa915c4f524e9478e2f791e2a2370adc91550d585ea446a2b7c0330add41362fb90d48c5f147c82643f1869a0fc20a0c1450281123e247862ea5333e9476f823b1e494a5e296929597d22f8c2338aa2a5274a4c122823f1d754a4e78382371e814a4628b84e6a51f1a4c2554ca7994e0d7275ec23f048a3af2793cf271f5208ec770528d9e6e3bcc11d8fc2a437486c806459996322c3421989f88a1f143c2cc528b86d226da944cfbf1e6208ec776527180ce49c263ccc790ead4a1e93b819d25014a1627a86aca5073cb4773823b1f654a067298e6304763a9293bce1f1c2608ec7234db99b7249dc12382391e85146628c8230a3a73c846e882391da92e660a2814717312c3e0ce91d293ef2c3c4fe842f13ed2c3e21a8b0e9b03143c81f4d7b9b0208fc6bd4ebf89f646e2700cdfd1b6e08ec6d24dbd9b7a3d1478682391c0136f675f8dab047636f275fc2471d7d49fe79082411f1d46c605091b09b7336e46d3823b1bfd49f670b82391c4549ee6bd823b1b0149e670b82411c1949de78582411d793ade77f82411d6d3afe76082411e19365675f926f1b52365411f8d9aa4df49bc12282371b7549be9378dde9d7f49dc124823d04863afa93bcf291d6209047714f29848e08e4794527589e213b4786527389de13cc27a8fd2a4e31464119526f847636c287ec23b21f90e5e3ab8ff1072d367e77b8eb50482367a936cdc3047636b2935d26b1bd6367411d8db2a4d749ac77882411d6549ae11c82471e691dae3b58394a4d3376c76f82391e49498657e8af9085e2bd25e6d26117993c4e57e8af9086a27ca756cf130482091c7564f139d9208e47895041879a4102042c7c9006a02126c7c03d1b1d2d8e5b18608a4cf05ec23380d0a45b1774916526589ea45e23e7c7cf0b45498e0b38e7ea4c310d4519525f869e0e1a92ec62502f611a4223523d89fa33ca342c6850ac6097c91e80ad03cd1d2e19b85df05de09ec3d987430e96496e46581c7062d08ae02f822aa4b304e40de52578272475a92ac2fb086a479a929c47322dd494636f87bca49f1c9439f40d78086035a8f9c33323e549361998bbca24b07ac0919124a49715642c352499cfe3d841518ed4a48f16042735221850e488419352458fe640324c6c5dd13194676340919d0c512d062188b40a48710d42198b3ca4831fcc220840ea47f005401180d680eb0db403a51ab801e46aa54ac32f1529462633e86812311449613d91248cc700e4331523d816248c291ac145059942ce8598c2b246a29aa615c435086630aa91ac42f14b948ce2da829096c717742ef8b9a96bb2d8c5af846516b948c62b1825ea2b726dc5eecbdd22b5183e8d6860ea45f41ac833522d8bbe2e62915c5b520cd48a605380a503cd4896007801101d9488e5f7842f17b548860ed82e2a43f103c2d985d8a0a30d4c828521b82ae16fc17351f38c4a47ca907c193241d47ce234817b23e548562ef9214a42f119c0bd87e8a42b403c3d6520f88ee40d28e0c5dd028e4704306520b80ca0562903c42f1441403e2ef900ea3f347e41c251678442459a901c50f0a8147ee26a84db0b3147ce0d290e320f947be17182e102a608ca8f3c68f024611ac86351e58f4612aa8f1c3fd0851462e34581ef231547763ee84aaa3b70da4212440188020e6422c51d9809204f28ebc48b03794756104820d05c1462e199918aa18f07ac25587a30f421b8c37590c702dd462e235918b095546f63c787b0a373143c29f512595820cc40bc9124a33b0da48ce46298b2e18a28d9c429084a05541be51ad86a60d3c21245bf841a0d4c2df84e68cc713cc10a460f9fda10aa305c60f0cc6182a8cec3fd0849462e3d187a10fb61ed4304866920f9462623081db08591e163c29154a30718940bd864d21c606928b8c48b077d457e0ab82e6a2a71a4c58e4b0f88622c3a89ec06907ad40968128be8a2471e140b9511b828a232a20fc5dd083d434e86986e0a1f71cf416950f18bbe0bd430650efa24605ba1fbc0fd07ed43560ab82e4a1a71ce41694175807200048c8821482e305d40e08170a18f071c0d250b3987229c42188c2e96e32dc44bf83e116f5423684690b312220bbc48950b385ea0bec4b7508d932a26041768924a0f341e44c08b5305ea285a83cd07905f60bbc5125079974a0bb4538494b92a6252c839c3df12a141563f982e6a0a30ffc015504d80e608ca042d04d010940e60a381451735409621a8beea01f1f6c3045009880e1092803c68b0c1140162ef8e79828a1fea6bac06700ca0b9a064c0311b3d031608784048003032400080c49ad70e0c034920e844f089c30647cf8fb61f3a6b1d21706b934a62768d289aab16ac8f747e589e21f926a2c02f241534de27883549173143c45c479583de)))) (q (q (ReplayFast.packedGroup 6 0x189c34583a30e6a1f5c3f382af055a401c303864d0c96046401e81ff09d6118c0e78747158240cc18b83150392071c0e5817702fa05fc2a888cb0e961cfc3a1859b0a0610b4123823b00c204a435586d880c310d421983f500c21d9c3b286af04ae131a1fad16f10ca07dc0dc406180c21e0c37b825787ea16b2030c71f001a095c030859306c510b601e8d0c839f189c345827b05de0e8c3f3864b0c9a118c2ef87d70c0e13ac39a82af055a00f439e82cf21aa232c11d8507039e05243a5859b085a45bc58b442d88d604a4928853087471ce43a2925a86f311ac0f790e6838b173c2e184e68323144c1bc416d896a0e8c24d8499092a30542368601156a05b4216837106de1e6c291849b092e125460d8499182a072c0e2866707f640345ca8a53032217242e385c323c62dbc6108c1f03b6048c1999161206a1f7c231912c8323125424d88df11c2139c24c8c15092e306c1fd900d172a148c31a866d0cce23bc60f91610fae1f6439c87b521aa09e422e819303222ec413d8b6f0baa04ec610840f0662118c326445d91c2237c31a846108ba426c2318479065630845d883310c9923be1fd84930bd6453c0ed90010ac211820c8c19125ad1e6e24c849509360e8c60a842d092e306c1fd816d06e2238446f838d0f3606440c6802b008a23ba3cdc499092a126c1d18c15085a125c60d83fb08da238446f816d06de18d496a845c8ebb010c958416d893612541d18bd10746126c24b849518360e141c38077093230544db8b950a4607140e7866714a61d743cd85eb183e45843ef86e702da0fec08c88efa5aa103a3cdc49b092a126460a849721c2306a3aec2f1160d18061d1849b092e125460d847b0c02125424d83a3092e306c31cc18903ee06ea300c0d5093612541d18bf689d318d42ae845e88db126c24a83a3092e13a427f84fd0c022fdc1df86391ae2351c66591870ec21d74383879b11de065c23648ef9a8e010424d8495156a126c24b84951836098c10c9219178e34d231cc3a30936125c24a8c1b09fa18045fb83bf09f213fc27486390b3e331c6a18041230e1d8438388ef156a098c10c92191a622f1e1968bb091df03545fb46398746126c24a8c1c8c030e8c24d8495092e4b5460d45afa24e1932216c3a3093612545e843a3874618e494e842d092a2f241d186010b5d18e62d783a30c02126424a842d17f9180623b912a8b5f0e8c24b8499092a10b4613929d17c110b635083a288430f5496583d887472f1c5fd83a30b6616bc21092c506d24b1c300842888430e8c2d98bfb092616c41e692c8874723bc2168bfb178e12541d184f9221a11dc5e443a397f623bc210842d178e124c24a83a308ee2342210c35306a20d3c31c43a38c524b64969863509ce0e8c1ec84210d0d23be2168bfb178e125c24a840722524b22216cbfb178e125c24a842d22522fec47785b3259123be5e38bfb085a125c24a9139224223bc478862907b60784602839b25a144e624b849509f20e145f05121978e125424b842d11de23c45fd912122724b141ea85b30c5144e65e3842d092e12545fd912986d22f82890c497092a13f41db8c04885b2fec21683fb258510b65fd8bc7073244840ee83d1227210b2890c39917f62f1c890867d259a0f6a890c39917f62f1c24a83fb08ba076c95f83db06d22f225fdcbfb178e125424c88e711d2125c6139121258210041cc83b709fa18a48949188a5832f1c96052cf89fa161a890c497092a126461392cf092e125424c8c2722420dac5ec52e7860210e28c4c63509ce0e8c22f4bfb978e126424a84972312309a5e3c4ad178e11cc5fd4bc7895a15e40ea81d7219211cc5e352e586d24b22971c2ff20c14b861cc83b6a5bf064c31e8326a5bb17ac3fb44218cf61084965442d83c2124c343842d259b0da4966442d885a11441ea52db8b2e0dd41ed455d86a213f42ae529d8cee19d494e52d989aa13641ba92d2a5af063401552d588ee2fda969c62907aa0f6c1d181e125a343cc27352cf87322ff2300c1db03c2180423052cd892a2f22965c1dd079e1182964c427084a078434083daa58f125c24a8be0a48b49142734bfb8932125c2408bfa978f120424b8bc6a58b0f541eb868103c210b2890c3d507ae19f489052c388b2116c33e9128a1d7064c875518988ee2ff231cd18907a918d631a863909cd4b0624c849517f94afe34083cd08590236034808ca57b14442f784e68abb157427352bb8022021a95cc369070d4ade0238087011e4ad60348384811b011c04652b380ce4372958c0ab00554abe14b91a0a55b08e493251cd8472473204fc7b7013e09640be86a2a39716ac1414081805e02028a5c50700ae1d5c8e5870922954aae1f283e316dd4aa62f68686951707c403e8a8aa41b02d490652a7941a01f44b950f38be610aa2ddca7900fa277a2dbc5bb0b6e1a1a7f3c51504691dee345862721e63f9c32643e987d21dec3ad45b18b6216bc34344018c6a100268ecd1d03cd17a611087d08a7b13dc29e45e78bd2179c27352478afa491a952c69f060610e2951c5dd08661832950c5eb253b0da43fb81e107b5107e0a38433083d491601183aaa42b1a7425650158aba0eb228dc51b0d0d272e467853c937b1a7425947378e6e103a4ccc631133217344e549998c6226642ea897a933318c494e89c9123e) (q (ReplayFast.packedGroup 6 0x7c1f28431100d009645083ee803f356c67280df10ba00a400f8025002e039c46985ac81cf039c230848b1051118621a848b10cd039e245886c81bf0d3c8d6868106a20d4c21381e107ba076c33d8461113a33946b480df103234cc07388ff11c60f7c48340e783d60d3c1a883dd067210d447888e111f6240c24b817b0b16189480280e711092066427884107be214a06fc029003e009400b8d47113a12040f5834f235a1a041a88353084e07841ee81db0cf6118419c8ce511b2233446488db092e05ec345862511aa206444080df200935a62418029003e009400b8d69091216b26b4cce50912234e469843511b1356e45088bc9aa30d0c30d83849a8f12042d64d43885e10cc42748a1869e42441c3485d8902121442e489d869e0d4c6729157106a229c21a88a10902227245bc2e9068522a683283569133077c34340db808213d48fb80da911f17b417048739d120ad47b2472d82060c24142872d20d120560c3832290030a948fa47358d1e485a1a2d0910689139614382e105be19ec39a4345868a2054272925f1002497c43988991b6e37f411d823f1b4a0af46ed4815a4be21cc40a888f113237f411f90a91b6d226692f84cf09ae1502447c34505fe376a40ad25f10010d1692f8345100237ba1a2d25f1a860d14400c873102a01f441d43ef890222da1a2d25f111e1384014835106a637e46fb8da5068a22641488dcd054609ec6a88d90868b36946ad8ddb09ea351c92f888f0dea497c1a7835322ae22f41a88df71bf237d440084e100520d1416a82931b6e0c1c02f88a907de0d743ab87630d460e448534d5b86a237dc1a98df924be223c270802905520a6c6c88dcd05260c1c6a8c8a9087a10346fd4d47806a01046d24d43899e005c10e48f789ea0852440c58d110121be278857320261f22115c50b04550e5e0508557072d218643088f710dd237616e8234917f10d421888e319ca2372454c35106a622a487588be9a8349e4123927c9a6b074c1a14d339a6623fc34a89069a671a4434988fa9a6336f46dc864724d533be27084cf06a633bc2074d2f83ee421a47bc8f71205347e014801706a6103c2e8813c91ef119c47b4d0d8d2233e62968a8a915f23c4457833123052186430846908d623c2430c86708ca2182677c1390bb133962f591ac8c9f0cc4327446d869e11b41c24ccb83b607540dc41a582f207bc349842f0f2a1e8c3cf87a10fb61d143759033034a0a748a84cc781660eb2662c5590ab61a1a642c435028a0bd48aa4c6786664952625c36f0bee486a614c5830afe139a34bc6970c3d307e0d990da983b132c8dd4b0996120f8458b4c1b8bca051c89190e8981b05444df4bfb8d0219dc30f45cba4e648ac77c84eb1ded17062e085cb09cd27de34f866c8b3327dc2cc4bd18bd617dc1824bc78702134c1d64bb989860a125cace5905423b4a5b7c047010d2c1e1848bb904b12b761d7919a958300fc85e4a9b81f633ba52ac65d259d1e161f08a54883f10bc17e81470f0a107a4dfc5eb08511f363e685a291df17dc8af48df9a6628d2432c32f04f644fc8b28c0c907f05ac8df483d80ae20f215dc4fb057520f611e91a48fb305148e290d48f370a7c8d0476b858e34723b2d195053e1edc37e90aa8e9709ec7b047478942440239fc5b90529100e2668586831b0634201845a8e6b076c193471f8c66417a36cc58d04421b641394061865e0182389c69f25cd11fe0c4847f207a1bde13581ba8db3493c16746ab80fa14b4110915d049a1c4c39f466d8602199e2f6861e8c97134c26d829323dd1806300898105fa2b72300c2f705f62c122d6c83f107a00aa2cdc1032395030601d835d223a03022aac20b040e09ba2a9c3b9202a0efa298c4f509de3e5a281c4f70926161a263cc290001124e26984cb0a7d11b626b84cf0a7d117626c84d10a7d115626f84d10b0d110e4db862f209910b62f682e2874f06140da43a3806e067406342af89e6409c33142578a0e14c20bfc5510aed03d60bf80f5198a2a6c6a0803b20b61d8436583a31a8215b405c803b20b61d6c80884f101ea3314130842d19f1072610180990d4505fe6b980f504d2331207acd4101ea319c27a917902fe08e41218ce51a3e071e28a903e81eb13d402080f502fe45da07ac4a31ad6354427a804101ea312c24e84a10926127c0e38d5b082a32841d3903719f215246b987e506ba1d5c3b0875b0ec61c1c80891f5203216842ce8d690392095c1ef89bf138e104c20c8625237a110a12bc4a31ad635448538c5519c9072607a849d09460f941f180d51a5e0ccc55a41c7894635ac0e48d5081eb312c24e8493093e128c642803904ae319c157817f1ad635446a084f506ba35a43b086cb074603d407784551ab60ee404d83c32472031c0e38bf517ee106420d85530aaa05ec25487fa88ab321401c825718ce350427a835d0ec21b2c1d1875b2022128c24f841519f210b480a844f80324aea216c49d094635cc1df901907eb26ac1f18bf68747030c8db809b19f210546ad42af855e350218ac3e5160d0abe642803909ea45da156c413231d095e64282ad1ab6105467c809904ad0ab6642809b04af35040e7c03909ea072e3e487610d9640820e4c3c3230e1d5c3b190a7256633920e3c76b230d05fe02d823b026105f622a844f081d0186177827b0bbe) (ReplayFast.packedGroup 6 0x203a13ec20d0412216c43487cd11de1a5442c882710d6202467c885e81c720dc071827d10220f94451427d81c6083410581931cca220c195820d0412143478b827b04fa163400e8015112e174443e845d010e20a213ec20d0412143478b827b105e0c4c188832b04aa038c13f8495067615c413b827d0e4e1c940e882c90ce115c60c9832b01ba15c42c288168ae308241038eb30326190479b84f30aee1f1c38391f51e591436071832b0442219a13fc1f503de202213ec6930d2a24142e8889681c720dc44f882f0656083410581931cca22b41298887111209544018641003a081c104801504d621ec1108f171d663cdc13f827d04f62104279832b044207f4123803304321bf438086a30df2404407180590b22178c2b88bd70e521432444c32b04123874110887a910f064c103820b017209bc2c288d0906f007400a87cd010e1174414883690bb17540c9482f905e20de433887a905f083410581931cca007400a885d115a218c47c8837065a22542e88087105e23f422e852d1b8520de104820b106e3c4242ec20d0416064c732885d110722c41f2881290bb007400a80870656081c268820909b2082c4178dad1b2e3704110823b046e194c6df853f06021744441482f8656083410384d104121364105885d1d5a14fc2e887cd11060884787827b101e01f4417488390b60cb4445486d88d24512430c5dd028e1fea429c499092e23923d6c7ad1c21211e235864c907700ec8cb48358b5646646aa482584f63c5a3e6c20d041221822c3c1d50685064e2c3883b032620941f28908832721b442985871076081c10487cd104207d444188f3032622c441a845d1052211c323833108c636f4434826b0c7120d610685d110a2225c03e82f7065e372441a827b1145220e0fa832b041a134410484d908ca211c29f85d110a2225c03e82f7110636c444782211145220e26c903e908f1a3c10682070412082c4148d95108e225c197833311622054434484785d2174417f890510a2228c21a900f23c91f3643688530b0e20ec195820704120f94441881d0f9a20a46ca884705fe17444088823100a2216110852d01211f36232862506561634347820709a2136410585230a7e1744402884703e6205c3e6856d04de02e406a880902f616ba3e6c7cd2285220e2c3883b10a621b41f28883110a11dc40b4885840e134410484d91b7214fc2e888471e65220e231846b1012205c440c0d50c7121b62c3883b10cf202c1f2887c90c30c04447485d840e08241058f1104723b1242bc47522dd214e00e8015010d161e35090312196161a427c22117ae42bc1264847841a082c407832f0666204c40a88088b0f081c26884df0416161c91f826e8ca7083410586529077207c43d884b00fa240441d884f112a174447e887b103e007400a88f90d1a021c42581f108ba211a427c20d04160cbc19988ad102a218a423c20704123654174832b041a14b43ea8dbb11ce0884477889e9077207c00e8209002a20ec41b8841810e36ca41bc81f107600741038015106e021c6ce483b90f601f4425483790f60cac00e8015044208dc11c889f010e20d626884d910523744180853e90634a4c94c482d847a3aea414c207041249aa40cc01d040e134410484d9002a4a9429f8660901b3c9411d8fa4900f350493d8d788fbb07c434890048f5b08ec71f478b80fa05c22aac58501aa1552330c08724d5194e6e183091b9d0cae406888707ca12d4441419383260caa328c6530cc219423c4c2ff08711cb633d86751a6a0c9a31ec241048e3aea2c9c1b3015643922c5cbed154211a45f044e18a0e13bc11d853289bb00fc91d835c89af0c8c31f44cf89221cda259c2411d71126e2a880350fc90cae106820b0c7a0caa236c69f087111862f682e488b31a3c25543538246499a1a8c77d23090d3e0f083dc834b0cb423381a4868b1a4c3ca42d18fba4a3a014c2f705fa2602012c2870585007e191832503a619cc1a14017868a00a400b834f06a20d4c00f8025235a109c33a867b03aa12cc22c840f05a204f414b85d505820afc43088b707df3e548d08ee085a30d4c00f8025081e339409c8cef004a0d3c1a9915709c200a41488b8105a20ba469742d187de0d3c1a98025084e075400f91ad0cea12cc340835103c20f74230867b08b204fc2ed8ce522ae11b442b88a711ea260445981f3030209ec168874118822222236c3ef069e0d4c012842703aa007c8d6867509661a041a881e107ba118424d867b08b204fc2ed9157086a1a4c41a8847106220dc19c862b04f6232c39e87ad0b2620b21f7c34f06a6009421381d5003e46b433a84b30cf600a400b840f07de240c2ea813d0cbe09ac7f043ef803e0d4c012834f084e07548d686750966213c67288ff22ae103c386811906a219ec22c81db0c821a2c677886110ce07ac19388ae81bf0bac8b34025803e009406f916f11d1037e00f80df1a3e0fbc219846d118d0fbe236883a81bf007c1f780df03f233ba1f7c01f209e162c4604025803e0094267872d07dd133e012801f09c2133c26e84d70f1610d4476872d9a3e162e0fb869f069e3542012c02511790fbe21783ee88c3238445f8840887716ac39643ef8862215a073c43b0f120d5a06fcd4311fd0096218883a803f037c012801f11f610c442940df804a037c45088c081bf))) (q (q (ReplayFast.packedGroup 6 0x1054678481d8d62118c1db481b8a9e154465f8415195d2066250849f1a0e489c6ab48178942127c68892271acd204e49e893708ca24e2408d227081d203e62d81671a59202e35884630cfe19e48b6911a9013315c51a8d02900b10c45ef47dd8fba0af415d84fb08c6128424f8803843a004c39b47dd857a2acc23184a1093e1cdc27f917e8fb3090446f47cd9a3a31940b28ca48f8f059c0b48c588f13087c6b7824118a5070602d8131038228d23aec03d21f91bde68484131a091b6612180828d63127c3ae86f70db21ac237bc7890cfe19e4231865f03b2077c37b47898eba127424f84a3135641ba3aec49d135e1274251874397ee0f8c605472d997e10f4660470180ae045a37dc6fb181e30142348aac8df71bec558846515551bee233846b18111b661ef8aaf08ce301a358c49d093e128c5fa8bf708ce2aa2339c1a11a55198602b8059022d17862f08b7e8ca70bfc396922105c619cc2c3442d8d3e161c216463580864442314c1f3024611ac8a391448bdf18bc4db45e788622d921cbc397230d14de90c829482a314dc0a884268bc713e430d8cf28bc32a342348b768b8305ec436407180e221122d6c53b0a720b222c8c21f2116145409845778e7a48d22b8c0eb005515561f190728a6f10944db85ef052114d631284650df61e7c22c44b78a6e12dc29a4547806247aa28dc5170a35005e00b85c08a1b005c61444e9802e491a0e2c0170389139e00b84e889c7005c3ae44df802e18d224ac01725790e9e00b83a6830b005c0c2447f802e179a22ec01721d9100600b919c8657005c3144313802e22e20c1c01703050c4600b8546861f005c88a430d802e410a185c0171fe90b3e00b8fea859b005c7f6402b802e00aa164c01709cd09fe245911884fb357c4c04255875e4872129c34718d600ec83a41fd89e21f8a0e8cead24da365a0e6c03b06ad070611e914a804f009c93741938d3a432a0a5c04111ed050623b840081c711a48c14091840a050203ac33323cd009e1218f28804703ac03a4015804e0244071802306560834104887d1032225c00a81d111450056013887d0046024400e820704120054389845d0cc1009e195802701ba02440c981f70d3611fc07180230676083400e8209002a16340a582c511de1c4c429845d010e20a443c81c110ee20ac0c0862b0d22051c2ee81f10ff5052e0e6889b01220cac0e6858d004e03740718023067607f424b81810c56052c40c85d110fe1f74415414b9122038c011809103260cac106820904f63c5c11083e5029507f6048819303ee1a6c23f80e300460cac106820910f2206411088251125009e0718091032607dc34d847f103a18ac410802306560834104880b1032009c407881103a3088441241cd812215540c9414980fa03da011c02301c7083410581931cca02440fb869b091e22aa011c193012234bc174869b03ee11fc00e801500461e242e8808708ba123c0718149102220cc438827d11490526195858d06760524405887f10f220ac06e86910bbe05b40c0862b03e239e20a4c32b0b1a0cec1108149103a201441184970c5644ea0a4c32b044216343e8872511ae0cac2c6833b0d22177c0b681cd061619c2071c01d002a021c195833b104221f447988511146241406e8497030207c43ec830901c5008e0c980911a5e0ba434d81f708fe0cac19d820d041209fc011882110fa23cc06e84970302052445188ef0e2623ac48288510866051c0f8807d22610526195820d003a081c10484d9002a0522011c193012234bc34d81f708fe09fc195820d003a081c10484d9002a008c405881d0c56009c408814984f60884757903f1e3a091c0438dae804f02440c9869b03ee11fc40e84970656163469782e90676083410488ef0e26206c411880508661774348852d044d008e048819303ee1a6c23f827f091e05240e885fb08ba226c348832b01ba163419d820d003a082400a88ef10a6021c01181f104fa21e443b81810c562182011c027003a008c00a85ac83a3235c04881930d3607dc23f81490e26226a0e0c09110fe1c4c4384149802e0cac06e84e309b2134426f92450326024469782e904f607040a48874829707e443d414984f60cac19d820d040e07f4104820b04422f5c6688f0f1d5e3c6c391872704aa094c186821304220d2c39e81d1059e052c0a485e30bc21ac20e0c32b01ba064c0488d2f05d207040f8882b04422f5c92782cc839b177c164816d03990b26195862b061e1b6443c41cd8bbe1a44195858d06761ecc3a18729039a21d213fc193012207dc34d848f112109f603e827c8123064c87a809084fb14b432940e386560824105822100fa36b2048c20d0416064c732832b0676082441780e304fa0244456886310f6207c186830903da0cb411080dd112a33442e888fd0fb2212a048c27d01c620bc106820b03263994195820904fe0f944098809102e202c184832d0b0a08844078f1f0ba2167c4118091100909fe13f849504fa038c417820d0416064c732832b067622c44348821061a0c2419680dd112e174448287d910a109f613e80e3041a082c0c98e65115a218c196885d112909f6071820d0416064c732827d059222c4196885d112d0b2613e80e3041a082c0c98e6505920f9440842c9803a081c10480150f9a021c22e83e51026202c1968d9505fe) (ReplayFast.packedGroup 6 0x160c88463081e414c0028cc31a7e461c3b087071a7e330c4008d2c800b13e40448463081e0644002805d20a60734104851503c61a0c13682e30b6a0b24084835f070e0824358846300ce011401583a118aa0ee2136c463081e06440029053039a1c34825826d198232ec6588c5301ca00d43578a4284db09b469e8d0918c60a6c121928484db09b46818c5d01ca05ac02c8243006647243c1426d8082461c3ab87610efa1b040728c5702d6016436c41cd80ba078c34182e519c232b466d870d230e17f4669400588c6103c1af805d03c61a0c10f82e50e1a001481583bd104a1bdc69e82c7070208ac385875f06aa461c0e684f1198232041368d66877b118c207805d0d06078c10f82e50e1a34fc68582c7077a0d543ab8709045608dc8298cc2877b34fc27a84f1198609a46b6400588c6103c3b18757000a34fc1aa9187039a13c46618c8304da35b2002c7630eae1d9c357805d0d06078c10f82e50e1a0d7c1de86f71a0634241aa8357097600121dec7670d5e1da435b82c701ca08ac1c0c2370779064602e81e503c607640ef8d1d0702150c67e861d19aa06444258d1a8323102c0c8461d80ba150c0f1868305c60e041af808920960e1a2a1c38106be064402e808903be07940f181d91a3a13e42508683093e083491381091a361c342da841305ca1454164805d03be07940f181d91a3a1ac424e84a1093e0e1c0338045094e00ac61383a118050e0602e8d152006345c30e84a31ad6316402e8267255a32d20dbc5130701064602e8d15192a1d543b086df08c6103c50d8cfd0942127c39b801b01f2004c01f84f9010e01740ef81e503c6076468e87c7025a0a5c15188031969022602e84a1093a077c0f281e303b2210468e819117ba17442e68c9508c6127c0448b5d036e099c65a82a3102233f20c8c05d0322210468b81df03ca078c0ec8d1d0a86335434182e508161c3468d8cfd1097104c41291af230921062a188411096127425088510b9a2f72428c49d093e28e451d84651481212e02e868303c60b9424e84a117ba17342e8849d0942127c5ae82ed171210c45c348418a86338c4258ca510a2210466182370552127425185450ba22b8456f83df15c5210602e81d908c612740ef849f04ce06dc4f288410ee121462e685449097414c2a18ce300ba1a0c0f182e5198608dc41b484580ba07940f181d903be347441b8cc29007118c250849f20a6200a420d0570ba2151241bc70d0f9b34fc68584f505361ab23b8c1e503c607640ef87cc8a8713e42a1805d0ba2173410f81910d6207940f1849d03b2077c24f808916ba30d410e88450ee220dc4208d1d19860aa4652484583b21ac40ef8c3509f2150c3b8805d03be07940f181d90322087c41b88411a3a127424f85cd0ba2414c5ae8cc3054a34b2420c05d093a128424f8bdd0b9a17445ae84a714762f6457c87c708260bdc64a840b1a3520de02e849d1a2e291c80d84a702d628ea02ec05d043e071c0984835808a04f2413c5150a81207e5f68805148120768d08c9c8fbb0aec5594789861220d221ec9e1075901763ee805d195a10f43c4837b197a118c0ec81df198632ec40e805b09da0d543ab8763104a3304205881f0b9a06e4044481f86f632f427683550eae1d8c4128cc1107203e42058c8b2056118c24e9077117613723c4c7dd00ba32ec3ee805d1986314c656843d093a12843c4805b0c362f723c4c3f30f12237c8ac917483231284251819080bb017402d881d8c3610f42a247bb825e0684696405d80ba08ec932843d0f7617ec02e823b093a12849308d3e8f77148c396805c8e072a945f2443d887a17ec40e805b07e600243ee872d1976330c27683550eae1d643b186a70a661e243818c8f081601146608825010e01a465e470388c60464381840f1436169a396c05b07e613bc27087bb0f721d7c80891871a4a1cb46a48d5d05561d72396c6471ff205fc40f4703904e286c41b443d8e062074004805b0d621f7433f849f2216307442081190816024c6ae88450e5a49946928d3d18f6352465086471a7610f458a472d893e32e46378ccd1942191c3968b14908b1274250849f047632e46618c6f199a42cc65086470a5a1cb461b484180b6118c24e81d903be127c64781b9108208ec45d884510961194564852d1595212e569852d15a12116562852d158d2106231849d093e210445d8a8114fa119453d4841a4ca34940d082ab14ed1c0e40e805b0fba0a5c15f82b3191e1c0c41bc463197632c445d84ed06aa00fc54d483385461ab2417c23b24c920ae23184a1093e128c1c6873700d200845e3482990520aac66c823918b520a6646823918a1209e2318c8b1976330445d80fd104300fc454812e903b1f7423184a1093e207439b80f9104e322c65d803f0eaa1d8436f8821052e22ec0974827903a1c0c410c6b10c36118c40e84f9243e19fc33c916c8e071284231849f0e6e03e42078a1b052e468464e8d251a0600f40d0812f0daa1b6c3db872b0e06086425c84bb09e62c1c6308d48903b20741358820904b104c815481d90420afc30d84630cfe19e440e8ca10cbe3072411ccad199a32f465d8c6f1982330c1ac841318f1208630e86b108c6127c2518553089e0e1a30ec6b108c6127c25185130c3a00642a94089893a127c2c5808908ce1194553481f9a76)) (q (ReplayFast.packedGroup 6 0x1420380f48097001407a8407025a07040e68d091a022b0c27f8c570096016c0988d030d06078c10f82e704820fcc096829709da28d43ac86a7253e14ca025c12d0fba0704648803101fa0d3414b821d1a06003c025808918ea34140ce805908e2098467544dd80260662238c1c90d8a20ea0e6c26109fe0a5c33f81df065211c20dbc269195504b609681cd00b604c40db812d038233f42da82970d06078c0e68131043e0b94284828e839b01740e6812d038233f414b84dd0a1319fc0ef8ca889bb13e4238d17f03310706096829703820a8414f8471192a414c65a4471888a13e430d827903c61a0c18290a505cd111600280f5076b103464741c184f204b414b81c11a26169c5618c5b00620ed402d81310482015c40780830d821d8451a8d24876b13fc10e800f0112349c27f821d001e001407a84071a5619fc33c8d2d109633642c8823286f7248448e842f12490d8600791328457015c079807e8383017464d412d85d203e633c81d90685036e660841308e10176002840d01e900160f1849d09421a0c02e800501b603e455983b50262087c172812d03820bb417b82fb173a2e842188844838303e402e800502622acc02d81b7996a20bc68a412d81f200140988ab300b601740968cb51a2a04be277823b0d5904b602e868303c60014098821f05ca03e4559811900b608fc42286030e5a137465d40f9825a001402d8c8f01b605a423184a1093e34fc39b861d19ce00fc07c829d0ec21b7c3dd412d800a323c02d805d08c619e42508683093e3454276861f081e1cdc50d813101f233f40968cb5047620ca096c05d000a016c68a8ce70ec21b7c01f8d13034204bc150880b19f9036e02e81b7025a001402d81310476036c277803d22ee345206dc1b700ba1a0c0f180050262087c172805b025a13bc0ff83f3191e024c205870d18ee345468d8cfd068e0d8406d85ab0eae2f3c68c41b780ba1a0c0f180050262087c172805b025a08ec1f981b7191e0ed438687cd0c0607044c0829b1a06010469441c1893a127c2ea9180836f0014098805b025a08ec2778c710552463438280f90dba20e40db412d825a070462e80050bfa040455981c100ba1ac423181e30d0604c410f82e50a1202e40cf8037088a1b54384837b045620ac1dc422b800a04c402d805d1a2a08fc55984630942127c69c822b058e2044681437b800a04c402d805d038217f40808509033e345411f868303c6087c1728037088a1b54384837b0a8634e42928d028a1317f40e085088bfb32ec0e0c1c1007e1376002810100b613b426e83548a87001455984630942127c4084445825204ac07c80fb01fa0a5c41c92331a110706002805b09da0d743ac86a7088a2acc0e085430bfa333c30ec463081e286c68545fd89fe04b402e8c59207633f22a1c0050202016c276805d01f60d6c14e82a11a251496163822a888b0014098805d196a001402d84ed06ba1d64353844489bb017465a87590d4e001402d81c1088b333c66141c1800a04c2096c005025a040422281c119751116002805b088a09240968c8f07e601740f18683006613bc098821f00ae0b9404186c10f7a274441b41c1800a0704222c005025a040402d805d1a2a32d451a8035048e28643b090030d8246fa1dac00500ba19e4341861e825b11142928a1b000a016c02e812d1a2a33f427680fb09ba0684689412d888a149450d803100ee001402d83b50d7e1b0436d8761101203ec14e812c876b09240188083076a1c02292c05d000a346c0e08d3c888b04641f584448a13099c63d43bd877a00fc01a8c50877b32740188c5c839b07341de8c95054a326a1dec2a90556344a0e6ccb519160a9c65c41b78a4a04ac07e8672832333048e78c8a800b01740f184a10d06128c0c88005036e073484b8d6b01120b94028870d0816414c1de85430bfa01048c387570e5618746318c570a12406a30ec243234a21122fecd3f1572317411b816b0066020a2a1c6bb0d821cac3b091871572340c69e8509858e0a6c2cd43bd998632ec2388c53070305ac11e9174839b06dc002819100ba078c3418d4f1a720734028838120a61c3465e82e50082461c033876118be1b048d34381800a34e40db819100ba078c34182e3070107360e68005036e06448298cbd054a349a0e6c005036e01740f18683039a341438690dd05c907360028d39036e064402e81e30d0609e417181cd20a632f21c0cd0520a632f414d81cda50a08dc1218cdd2096317a0dbc0050322118c250849f0e6e103c07c801b1436022469c8c9f1a0a0a741d08d4e8113128425181b6800b064402e846303c61284341849f000a286c17180890e6e006c0e68381193a340c0b4829d077a0b1c7f38cda870307342508463093e022439b80f9000a286c0c8838119220e841538d00870302240c884f907020a5c14e829b1006322a1c0c1cd0942118c24f80890e6e006c07c805d03c61a0c0028a1b05c606441c083a119163f9c64682c7077a05ac5b78c50877b12742508a0b144617449038a26874305a401f85090ea90e060e684a108c6127c044873701f2078c02e8683000a286c171819109ea4a1411b824304da32348258c5084db05a41ad41cd8942118c24f80890e6e006c07c801300ba001450d81911a7e342c652829d007e0d5c3b086df025a021c3b840898816) (ReplayFast.packedGroup 6 0xc408b823f1586348a06dc0b700ba00fc02d8c870eb21a9c27683f300ae00c403b849d094214bc06d82170456099c1dd8bff083e302a115c49d14d60f844914217816e128c5fc82670775036e05b800980ba00fc02d8c870eae1d8c01884a319ea0f0c0048bf918aa0eea05bc26901f20174025800501ea036c07e8821032e284c05b819d1971015e02b812f8eaa0172096c00501ea101c6b04057806219e40ec812d0bf6015c5618342825b1d64353805d025a016c1f9907a825b1274251812f16322c2c1f0895480af015c096412f8ec21b7c02b805d007e012c00280f5025e101c30d8cc11986300465a412f8062174482b412d893a12842cc8cc280af015c02e40f9825a017206dc05b000a03d4203813119820174025812e8147142c37c405d814631ec0808d3b000a03d42038d3d0062127425084a31a7e017406d8d6b01f234e420983c30bce305206dc4a1093a00c406d8d3f158632ec00280f5081a327401e84071a7a03f4025805b02620fcc277823b0eba085c8c68d5f0dfa10cc159877d230a340a02ec00501ea036c2068c9d0c36017206dcd3f1a2a001407a849d0942036c2068c9d02d203e402d8131047e166207cc0a318f6040469d800501ea101c69e80310942128c6b58a4f1a71036e2e880a318f6040469d800501ea101c69e8031009619e42508683094635944c0861f1ad634e420983c316d9028e00280f5080e34f4018804b0942128c2068d3f193a028c02e85d11ad6186c69c8d15082605a450840a39a7e001407a840d080e34f401884a3014635ac69c8413193a02e424e84a103b2077c0da8d25033a278c55f84351575028e69f800501ea103464e804b03c61a0c02d813107e6087c0518d1505ca180c0b489810eba289c2ea8cbb058e446c68140a380b6001407a84071a7a103464e80fd00622b0c65d84ef17e6349202ec05b07e604c4018804b0cf21a0c2fd861f0eba2b0c65d40318062028a02bc04b250900c602b80310486012c9428d3f000a03d420380570062090c019804b00ba4a140258d3d01b6327435f86db1801036e41e883f157100c607c800501ea00c42068c8a8063001407a840701f2314c02b8cc302d632ec0188119009633040c880fd21760e0436a84bb01b6149a0e0c0f30fc5040600280f5093e128c89a40e18eae3fc48d88263195d015e02b80f9198603843828d3f009647d2070c0f919863194019875f22c634fa02bc0570147317407c812d18a5020e2d5828480af04040e0852501060afc0e080f90096128402b8a5f02ce0d4202bc1c10a4a03e4025800501ea19fc24e81df093e128c1de8471191632ec20385d50566059c51b834701b6064453a8cb9064e32c452b8a6714da21541ad80570daa1b5c3478bb7145e0c2427886a301c21af40c08649072208ac05187f0810704040e08525010610cc15f849d085e212424f8a630946294c42685dd01f2012c00280f50cfe077c1de8471191632ec20385d5056628dc06d819114de32e41938cb106b6015c36a86d70d1628ac18484ed0d46038435e81810c0e0e4411580a30fc111c6025800501ea127425084070b3208e48d085328107070429280f9093a12840418a5b02ce0afc0258351903a322a041c4350382149407c804b000a03d415f83bd0106101c1598cc1032232c41a886d48107012c24e84a10106166411c84708a4b012c29245339a7a104c55c45259aca2602284c3870a2614fa238c2ff210a468466d43b5899a14fa1a6c4a1093e3482156c00501ea33042048c8a8383186c07c844502ce001407a840700b6012c0418cbb1982111427690ba825b012c8d040838096016c09880830add040607c8cb50096468468a40f981f209a413387dd077a04b4080805b000a03d41a685fb057a101c0988c47001e004400983b5146e098423881c10096128424f84a306ae20842848757033a2f1c3b18c4f18fa320c1568c808a13012c276835710421d5c3ad819d0f6e40446448c7323c231fa238c3f318b61f6469243b58cfe077c674434d83c604b433f81df0d060af40988c47060a087c0098ce905cd07066818c7b1a922c3c678412d857a13ec33f81df043a003c00982610652186c86e81e30d060664534408984720852041d0290105012e00280f50112012c09682ab076904b6044813100b6012c11d92651a49012e044805b009632e42228cbb007e13b41ae87610d9604b4666826b04ca31bc8e88cae825b012c044805b197613b4222803f06ba1d6c808881b240902260258089069a330a044c509000a03d40968297009607042d385e30cba128c2388d6b0112149401e82ab1a56349c692882509ea46a2292ccc1197a333465d882509e200fc8d44509825a11c402581c10b4e07346348cac8383001407a840d094611c46b5812d009602240e08c8b194a327c6518c91193a010427a835d0eae1d8c41281cd191911c6025800501ea11c462d8c530556103462844718096001407a84710a1210346968cc30556323a284c47100b604c412086610096001407a840d191e151c3608761146a32ec1558d2488e3012c09681c1052e001407a849d0942186c2388cb10bc612245228cc288e313e4096861b000a03d4238840d214a20a2238c34d025a186c24e84a10b310d3600280f5081a34b41558ca4839b019c90940838066015c11c80828113))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc29045b19e463b5c11d8f968a0f08fc1228eb487d30fa463543518082141c11d83508b5f3adc6d045ab8f5a38722d3c4f52399166e75d8efb07863bf22b7c3710055155e21a8bd48787155c05083c30eda33d22b5c4311789159600a802a8abf2be44f9843115e9151e79b8ded04823f0a2a1cf0704923692299c3f305c511d61df8475045112862508b7a8a4f0fcc173452581fa40fa28dca0324862d1a270c6910c19137e349868b1875130e352846b08ca2b1225fc51321e5128e33d856b07e5128653581231591127e0db863e893b045c8a6449592860bb4486415980320562238c12323e5117e1ce83d888af045c833406f80de08ba225c3f300ad08d62c88234888b07bc0f6895082a306fc0a844158e8e17cc1644413942a0bd45a843fb877611f411443f7889608a21bec1cd06f90fce2fa85f105910dee4e1837a877b177c51043a18aca015a1c0c6910d262fa20b5c6130c32015a0acc02102b105961c0816b02c90e4628e88dc870336340b48de682cb059474c43799ba2498c7c5436383ba075c0dc435b89f216d484d428b85160b221a8c4ed1ac50d3600982c086330424015431782f618942d7430f80c644f2185c0370dba1b2480b42c780724822162c5eb23650b0607c8290856f115c2b283ac856b191c2ba42ad89be117a143c32104bd0a167078ee1033e393a141c46b08ca2a7a0c7c18f0243062c015411b85da1d2a068c4950c1d02761438652812318ac0f78435251e1e7c3c6879d069605ec22387a10dd61d143d1873d066e1a4c04580d106320c5c90891450136048408d8091230a1fa43c1809d0e6645742cd426da136157c1dd425587f611dc8b9406f80de01ac025422b83ba411c7ef859507b5085e1ef8920839700d40e541e7886a1a4c8788ffd19090796058804a83c714b417e860a830b189c198837880e307dc85a405d8096061402e4005800a01c20efc005222107660028634839b001428d41b7800a33120c8c0050e7d04c60028798825f00144e5412d800a48a208bc0050b61043e00286148203001495440fd800a233a07cc0050b7103d60028c2281cb001408740e1800a0c3a06dc005222503160028ffe818700148004093800a0c2a02ec0051ff5016e0028fe280af0014343404b800a079a018c0050b6e0312004c043010d000e005800301850016251800501ea00c400480570172024c6b580f901b615b40258c8b081203f2025c4a30062002402b80931ad6415c02582c1193d012e018800900ae024c82b804b00b60adc648405b8096016c018800900ae024c82b82b51a15012e02d812d00ba015c01d80db20b61d5c3958009012600c402581e503c607640ef859b058a412c07082bb0ed6338a070c0091949016e02d810100ba015c01d80db20b61d5c3b180310012024c82b84a31ad6001407a80e1104a40ac1a68409056a1bda02dc05d00ae00ec06d905b0eae1df4072805a820300c400480572566024a070c0310012015c0499057191a0ad466940db81f200c400480570126036c0708ccd0582415a070c0f9094600c40048057012635ac02e803b000a03d424f825504d232f466182ad197e0d5c209809b07861d5c3b18ff106c612f41ca40db81f200240db8c8a80af015c07c800900ba036c27880e11aa6322a070c00501ea06cc829800501ea284c66640db81b6002422240db894600c46b5810100ba099c65e8cbf06aa0f0c070405b8012001407a840720a6328a02bc00918da03e491b400980ba012c8d080db00b6015c080800501ea1dbc1f584a3006200246b580fda566208a06dc05d00b600fc02b83570eae1df407e804b104204042518031001235ac82b82b701b6067463a8c8301ca31f206dc0311586016c07e805d009634b41d08d1280af017402d84a3006200246b5803f00960d5c3ab87610ec61df436f80571ab2352c600882501ca346466f81cd1a0d015e025805d007e016c1ab87610dbe1c1c2518031001235ac06d8c0100ae345c56191f51979015e02e805b007e0d5c3ab877d1fe21d8c20983c300ae0fda06dc05d007e0d5c3ab87630012128c0188d6b1a9e33d49598ce280b7128c01880091ad6017401f804b000a03d402d84f120b61d5c3b18ff101b6101c6a68d57078633d42a78057072a338408b800b2096342416a812d04da346a06dc101082a017401f805b20b61d84365800501ea101c67b8c8101320e8c695405b800a03d402d80db080e1dbc6b3405b894600c40048d6b000a03d42038d4d078604bc3ab87631fe2015c02d81171a11015e26184bf00ad045e07d84a3006200246b58d4d00961d8c3958cf505063384162904a81b7001407a84071aad016e3b184a3006200246b5800501ea128424f8279244e205c6a68255103233d49598ce080af0e5400383648013015c02e803f000a03d402d8c870eb6404400484150ede04c411f823b00ba13b401880db016e348c5618ccc81b700c46768ac3195d02de2cf9018801304c402d800900ae00c411f823b1a322b0c65f4009816e017401f805b190e1d6435387610dbe13b41f980570232012c00280f5093a128406d82170a5e002408b823b198630ac2038190801302dc06d8009042f017401f805b190e1d6435380570b3e14b466684e10261036e05b805d007e016c64387570ec6015c06d859f042e33d4098421780b6) (q (ReplayFast.packedGroup 6 0x180c11448c994c229bc2178a74918f3e5c6e982471dad23068f491d8917f033c0658328917b365445e42ef85de1f1a45ecf130d6122ee14b883a91733e0c9328ed4916f0bcc50f48b39dc646847cb48b181fa0b22339c67324d122be1f982e4850303ec14048a1914227ca407c2f105fa2e3233fc67f0a87150c122880e91432b9417a8afc847b22846bd8249047a388a456c2f1172522ae5e68bc88b17162c7cb48a9943a0bcc51f48a7806a00fc6c548a589f214fa451c5ad0ac6159c06148a19c7235f41208e1a913f0654002489d8c5e0e1a44dca6d112f0bcc5114895987a10cc616482d8f1a40b2407c2431bf90bbe40789fd05de27c2407c2fb101d19ce339882c8c97437400d864a911f11a44e348899112223c17582f7143920a64148029147e0be45064893888608bc317823102aa43ca414c82915f922462898540911f27cc1768ae49117004c202482d905a3692444cb4f141a0bc456d4887821a0a4a0dfc291037e3032408c02905f22042441c3d507ae1a048a4487f85ba49c486f805709a620ec3198655220921f61968333178121ee943928290f30cac1ea4877a50649dc94092870e9f0c2c3a7833490eb38640ce8e5a90e32c641f2895490df38340ce8e4a90db28c45de8431176921ae1518f6c90a33cec77a823b1f9d0dfe428837e900b20145f6486985061d7223ac475077520de8d08219232249dc94083a301363f2411d8f388db342840d58360836320dc0d889d307c630820d8c3df07ca26ea0d5c045036206ac0ef459b8b36468436c486790ce46847d58fad1e5a0f0c7a948679dd23b1475983c31dd5219648c89af086226b2431c82307ca2082430c23b1e7d217e77c859f1ded217642a85e72505216e7bb8fcb1f8e10ec7ab4859893e06d242ac70b1de1214e24083be843300e410c4851a0c60732225c6590caa112a426c36b07360b2237bc1db0ded17f62af85fc909308dc93248458b322106859837b107f0f8c1f289b9182a294c3488a8a8f0b085c1f28784907b0aac8fa44a38d02128a41dc4c9216d1f1e4c087c713022b5c17a89ee90730a4c8fd8130906f275c61d83e1184920ce7698ec908763c0a211c42307091a761788ba88ccf1a74333482b8c0227d23e3c2fd0f8d20a656d82fb13e5208e4be8911086225e2410cb7b142e10c45ba4803836e200a40ecb5f141a10c45ad481ba4660436088810d009520664c08adb0a5a2d8240bc3a1075520461758a26901f00a41768aea9017295432e8c1c9013051c4fc476b8ed6461a345c69b0d15200e2e692ce8ac347ec08b43a18ac20e82400c5610b2e07123f8c94115c60f9457047438fe21d0a3facc1d259d1fc64d589b107c22fe23f1cb71255625dc1ef897c82e305c40f991dc846b0aac8d04101820208d23eec865165915ae2b58bc8842f248c10b891a8fb30f5c1ea81d703c21a123e6c5670ac605aa3e3c2f314151ef648c8a4b07ca29223ddcb6912ea0f945b346fd8992470a30cc6190df91eb624292588073010401c426d89a6132c26d826c8f33113c307478394da1dee1788ba08ee32bfc5778af9030a29e23b7c4d3099615022dcc03b0b7100e601c803d1c151d0e3a189ae8d6f061c35b47678ece46d23b6d20d25be46d2185c19d06151dae80f90a68ed3124c1d64767a5be08a21fbc3bb07ee0efa1dac4d5076905d627781748ebb3f348d08f048e970f941f18bb08aab2adc49d83e115910c564a58b091296155418a474786560f6a3a2cb0312920f94580473f8076329a399c3f30651100e26d84028e5b004c847470b8e160aac14f8e7a8e173dcc1518e9a8e133b3c72982a11dcd1c067e48eff23423bfc7be82a31d511bf630981b703891bde0ea81b48987129426140b789d602da1d3c015074d1bae279817e8a6f16d429b44178076105a026c04d1265137e34884de8c0f07bc3fa44378b6a10da216c3010859178e15985e28b270ec42c945bd8b7a181a28ec51d00ad126624c912e84071544437409f8406027a36dcc4b136d131e27684c68bef17dc82a455986621dea087c559021d0a2e0c5828a8db33d5c7e38f3b07863f1236bd219244d166e2cd8ec68d8b0eec1d6860388ee0efa238c1eb08e114ce6ba860288bb05e48a242e385c6475416742df8a66082416f4329a3aa1172145c01505160ca21b8c5990c1e10a41b89050869b0d3410e428985120c8a35fc7d31d323bb41518f6e864f2b8458d833314f90a2e12e828b064d1af616684288d772ccc1108b8c8d6f02c412f40e5881e039439b456b8ad628ca358cf9324ca3b7a048c4670121105620a80568d5f3bb48d08fae893f062424f46ad8c5e0e22352c62f1b291a2e31880568cfb19f432f463d9c0218f47a082391e0d127e44c8187093d1a1e343868b1de2090c6f5468b848a09246ce46879f1e3b541238dd0898f00ec263461d8c3a3b54759823f1de1187630e8245046e3cd2341cd8d1cc208e4728467f9dbe3e941238dda8cf33b7c8d08f928ce7090c11b8db68cc3164411845ef8bde23ba31ac6351f65194e88d8f728c6b378c1208f2c8b173c8c1208dd28507162c1418aa708ce2f9a30ecf2104763e3a30aceef1bd2091c7e04607863e044414a4603859e00ac025811105cd17f653c89f315fe2b6c03a8af88beb37747d482471dc1179e2768cc90a5d16e601f8e028b6f) (ReplayFast.packedGroup 6 0x15c42fec32b07b1146e2b883da88bf00ac2b8845e82ef19640bb4005835e0012270c615066617f222dc5dd08b5137e28d871d09c2281a030c37b0e020da44dc81b1042e137c21a893900c20ccc09181eb241e038c4e3471d8a36490c5a04701930225f421a891081db46d43ec406d80da03b236bc42f16e904be32a8659025d18a6180915a8c3301f420f461593ce0f944f445fd94de0f9453945b3951a24b41f28a8e8ac32b2c1998c3c874f07dc1d3415782ae0f44806455d90fa2b4c1978a9886e70dcc196924c89d314b444f406193a62644030899a89c310bc21a8a00895300d401f8d8487bb100c37e84fd0aba492c1ee40cf8196033c015449f848e4992083c04923b233ec08383228897280c03e8ad487a3427c1fe850c86ff07740eb81b4863f486412d83aa839741ac8a6417d85ae0b6418f8899009505d65448175152a2a9a0bac333065a2eb202ec4b500b9024e77891a11f65017602e861b04d2024c02e838d04d60994225833d067e0c0c180837f07a20054174817d0b0615fc23f85c30c3205d424583b9037618e424f832b198d05d64cf83c10656138402b85fd0c7a20740ba847716f905d68318283060e201c6dc83af081a05d415582132502072c6c9849d8476361a1e8d26b0a550dfe7f4806f0a320e240ee83db133d04de11790852159017600a809300ba09a438085c90a1a160c25481370a8a267c19584e117ba094e31e852a826f094c38084a90b0604da129c2ff00bb12a42a2805d060905d62d7877309d104de00a8fe9046208bc26a806b0c51017638085830952112c049826504d209ac41d914d19e641ac2d9833d067e12742b0805d02820ebc24585ef06fe0f5c860888280bb00541dc83d1079a0e644db915b01ca18540cb8fe1026e05d402e80510dae1bd4129852b928e2be41f28afa84a7427438e8f071da23c0470a8ec71dea14ac10281030132094a38ec247053e3e0230ac771050621a430a8f05053e3dfa380c4a90af11b5e5ae875c8ca3085c52983e314d519262c687ae8397072c756463f87ca130a2b8c0e90ae118a63a3899e8b0301ac1ed444b8b9a43d425480150afa171c2ea8581060a112c195899e8953024c25445bd8dae1fca2dbc015037a3f847ee813722d608b402e41758d5e1bd47df8e3d1dda091c0ba40d18d5e03448d0885a8af33f6c5e54533833a3962087c10f125113a67568d9689c30dd42db44d79da63abc1208d98897713dc44844b99b6a08ec6f844a9871a1ffc1c3445b8d221f3c270431f80960c7c443443b859e0b9a0e5c09903950fce0798e1086173bbc9328fb0856f07843a3427d8312116a0e6c23100de16f42c84175a4ca05d40798de2832b0cf419f8578821f255c1988944812712d404940d19e023b1c77e843b1da1024e06882ff002a09a4135872d089e0cf419f830110fe024c022883521421034167907f00c606648b585330d0217c4274849c8127023c27e80150126202c90f857d089605dc8dc83848127113c04784fd002a0994134826b0b0a15fc679883b229a42e490f849d15ba0fcc36d809320d616cc1c2848b07a60f04299802d032a1fc413e9289021e1c020cac7d309520dec859870906ae0f943ab8ff1032a3bac8d88ec4832b069c1b941778b8e19540e684e8821f4684940883724ee0c2c25c84bb09de1c743988f79160e3d62068c26902ee0c0c14b801504ca023c227833d067e2f4c0ca80452142036c0348063070a148c27b87fd021e0ed407e80d10e8e0adc3144195867e023c0bb8303032a17542e492cf0dfa140c0db83850bf20da43a14195867e0cf4047826902ee0c0c14b801504ca09ac17485850b06495c2bf82b30b9214340ca836f0be6427c1c290e103b6135c07e419597a61cb404780770ada482c0ca91a10ca207341b586210c7e118c0d889b9062a137c32487ed0e221f6c127852d21662d8a328c015070a148c07e863f075e21e4314c8450b350656227872d011e18a494d8069039a0dac076863f009611dc0ca830710ee0c52314c38501fa18fc1d7862910cd18fe1dc840f08a21cda314c477075e18fc18386290ca21d3e0ce874e8ca3398c7388ea107863a7a314ce431c3e39041e18e28895312a438586510c511c064c087f1113e14b4419870089531c2c15584a890072d845af83e512e519461518f6d105e3c5a314ce611ca220bc74844a9853e39744178e7686e72b341978a96834f0ccc196886c82ef0c1419f817702fb184c4014177811e0c1400a817721420dcc30c4177802a160c182857f08fe16145e9808f0bf60cfc19e872d00ee09a4135856d05d2071430d84370b8614041b9838525222164043836b06de0734016922524161884025817702fa039423187e30fa60c540d88651095219243f687ef0dc61bb40d383330c52085c1f2885c834f15540d383e50862242a328c8d310f60ccc073865121c64512469c55512720f8c55a48d196fe2a341988b56882b19ec3408414919f0434148489f951e2e0c1988b588fa71f4c7d78eed25124992302c24304923c2a1bfc37f0032006c44f41e58d261812056c0ad03c9233600d80ed0219232e5738ae105da27e2415c1f508b118062a889ec87f718044158a0f05f22932114c3fb077d04ce11483ba800b04cc0d480050055204606a91708f8f07d40f7890a85df0bbc40887c68453))) (q (q (ReplayFast.packedGroup 6 0xe3216dc2db00dd165e87d872284ef163413b430d85e2088412641b785920c340db865e8ac70b5421b44d9802647f224bc0150e350db62b1850e803b00741b642898d021b5a0c5c18b051111f61c1808c875749642db43a58c964212002c04900090dde347849686db003c1b6431f9fee0c7a1bac47d1101094e1d587ed0749060e3e787af1c6e067474540e98b2e0f640eb880b22d21ffc37f80e907aa0dd41bb85130a3e1c7426c82530606200c41985790b9a20140c1865902460ccc0e5852a8307075c0ee80d5030520ce51d881d922e0f9451e480b8dfe165c1ea83750a26147c38e880b0c7a12d45ee480b8e3a1ff23ffc6ff0b2e0f54289851f0e3a36543fec4b50a551fe634f861e887b10f477b46ff8e3a023a157c6ff0d4e13bc2cf8ff3055d0fde1fb83a88feb11ac447469d8d3a27fc57682f516411a763fa869d14e91fd617e82f314511fce7c58f611e423e244258f848f0315443c047c18f82414c047801704de1f660d781a903b11f0613282630f811f4e13190ff04bd1f06227840d20a634bc13790ff08da097c92c8c1c8f1309841338e26825f13f4097475d89e21e0222fc0150e8a117c18a474b879e0e12283c3d30709133e28385b082fb133c75340f981f205f205fc099006e03ec0ce81c9017d1cce71c859f1c751c6e0c7908080a3014411944e98cf619d42c884e88daf19d416c82c08d8f02e4128826e820341c45fd81008d7b03cc2d346bb8706023a34bc06723bd19f601d8677818e1d6c1ac40c781321c6c36390112326031c198817e8c1f102c2144605802e023a0fcc1f9002e16142bc456f8e860da43ec42b98c1e0ae42b745f58cb6195c08b88b08b73154c1ae44059e4e3af4202417d82fa233a270c0f509c1166e206916e8afb0e3c1dd456785e2213a168c2d10d2a454a168cb170d222c620b7c43503e60b440b741a3834610346dc455d8aa209622a9c0390b7114de17b91548a3b19dc33e45178b2e16540e24503979626741f18bc289d30b7411844e78a2e4102270c88705cd133e0ce8e48850f3c1c2cf8f08841309141218df0816302c444c8567050d01ce10480730055018603085f4822316d4088409390aa024a262c86b1dcd12ce36b898088a714b435d443d846e3cf2089c70b172a2152059c1130166114c21e4405880a3c9a1ffc3ff15f112465d18a9108d22e7a217cf5d1f7a3dfc7eb8f051faa15443c444219f7e379c1208f30880b3c2c11b8f4287ff2bdc2338a7887bb177c4c643d188d211ac58843bda566227218cc995063225aa1bfc5dd07790c661108954857300841ff86bc82a326dc0a8428b9e0612cc6d14217842e260212dc0210516097a090c32304b60482142c2310a32418c28e421792fa10bc4bc41cb9b1a3a6c1238e50802f017400b4031a4320c8c0ee803082af13146354135850a0c5200bc269002e099413581cb06fe16142c180150b92143409a82c3052e4184284844f0e5a055c29b8bd3042e103c39b855307a2078496d4217875e101c38e8319062a0a142cd8513042d0a164dc90b306f614b441f4217a52619e20abc37f0b06072c284872d20c209941358269002e16142bf80150b92143409a9257052e055c01282b907721cdc1cc8315042e148c4dc81b10aaa2104357874b0cf1085e1c2862f0c3a26e40d88555066221ec10b91a105fa0a1215cc3af0e3a0c5415c85230ff2144c420859a857314242278015070a18bc399802d0c3a26e40d88555250e0cc48d08357042e1d5c17e87b71db641a47614135a4ae0a5c09d81350572102c2068319002a418400f85090ee24acc94d852323721444170851b062a26e40d8855510821abc3ae8679066211ac1798b8486ff005c0e585d5259e156c28184fd2496466c37e85c920c209a41358265002a0dfc27082c30a121cb4210840f07ba0a5429b90f7080a076c0ee90c90e850f7637e844307ba47e2210c407092214dc210911f23f10f7637e90610886133c27381d303b607741a183dd0cea18bc17244e18baa140c3b8437f82720dfc37b8071087207dc161810d0cea0a5417287c10465072e2e8801680c318146ff82451b4d005e00b87f320c21614134826b04ca42e491e883b229a072c2f8823105de15f434b91d7070a13a43e9855d06e6018421a84e089d326043f884e911651a5e00b85850d2e1fce00b85830afe005434f870188fe187c29c81c48d2f42e43b8457d8c3a22e20bbc6871171005e27e8015002e1fd4843906103ae05dc2e387f2802f13f400a869f20c20d0c0eb87010afa195400b847f01fa1a5a380c4fd2496466c38047f3802a1d1c3a147ed815e1d1a2f9c29b1f0514d606a91d681d703ac5b5436f80d608ba18cc5f306dd0836106831886e30dc47894497892e14d218bc469062d126619c84988f130a7c3c444e789fa139a3e0c7f92159117e22f836d86da146a3c5c2fd0f151d2e17e8331042f085c3a58a2c8aab155446983e50f811f3e3d781a30342381a3e3c0d524ad00460088d0e8f5f39fc7c6819f1c5d013e069804e85232c6457382f513f10a3e0f987c682230a441478111210117c626a85f123dd105633a8414898b00ec26246a58d4a0e2a3b8c385071a01a485045098a120e32398ced523423e0a146c10d05190dbe1b784248e3b0dac2cb83d48e030f643a1465995422a7421889de8c2b) (ReplayFast.packedGroup 6 0x393c8c3875b20221d5c3b1829703fe001c2cf8e8d002a13c42a886eb09f2190494d90b91d06184430b8cf501463a142d283a10b5a023a003c0251cda001c1318e06804b00947278041000e381c13586011d1d00962d88007807600946c580071cda165c029c099039d001e0128d8b01e6001c74685911c9e169c8c38e5f0ec239fc28a86cb0f360b1c739835b1d0900963028e8f09e2001c746803b01724acc72f8c6b13da1d5c25e854f0aa21d8c7428e6d011e0e0c7448e8300be0d9441283c107ee3a1a003c03b09da49d43ac875b0d4e404400386051d1e02dc2de8e6d13da31142ba84bd0a923a14320852f016a17ec1308bd321be097c012883a800f00ec6498d8b000e091c2cb400789da03cc1f492750eb21a9c3b086c1096e0204042800700a6015421a816f03e603040cd84dc8b7b3a0472f83491c9e16f42dfce070b2300ec2c845bd9d02397c1a482671c9d16c61338e068b2f393c2c8c26904ce09847478e7f1c0e39b42b9c4f10ced156e13382611c0e4164736431383ee44da169c2210fa219bc16940738c220e84189405b8092016c039453d83f2441a299c6570cb6015a287c2fd0bbe32140a2822121a5132e28789308993132426581c48a431004950450f8a1e12d4556450f87ca2aba285c2ff0bed13ee4498d9489ef0f6c0f0842a89cb00cc6c742bb90261fd44e6846713a50a4e24685b503ee1a6c1a1871f05664424149416d82da0aea113c16d044d056e0b6815a89c705b43fd44dd82da43ba1e2c16d078913660b686b8899f05b437844af82da1ad222ac16d0d8510160b6867087f705b43d9439f82da1ec2189c4f9022e0b22097c39f025e0054189439f88aa1bf41cf412f825e1954061439f862613e429e839f059102260198088873f156c06141c98b2e1f42032c3fb039213ec00a82e908da2dbc0328493115e0e7a1fdc1c905d2113c23682e907f60e7c0fb834309ca124c33a825f117e09ba1cfc4af05fa22da0e4d2b7073e0ba40fb83430cea113c202832905ca22fc0e444058e5a0ba430e846d03ee34bc177869d0c8e10140d582c30b6a0a54038818703b112be4568a4c88fb374c9328d9a836b098c35b81b488bb0fac92e443d865a117220dd1070a4206da20cc123013d0f4e2d884cf08790e7e1cf8237048a3d121cfcf0d047e3b021b3cf7904763c621a0ce170a663bc216ed1070a3a0f5434588168563005c137429b85ba02c2105c20b1145096e1548ea4840320e401088cc83d302b412f40d7889e035a070c61b05620424144820b067a07a416b80ad067e15141da84930de60c7418d805701c2012c28783d3070d07a61da8fe48393011437b41c78762103a062c84d0bf9027e748800389b23a7404f8e9b018a382493a875b202202dc737826109b23a7404f8e9b018a382493a875b20221d6435387610e0e167c0e38d8d0006019c2788e51215615cc2ba8297097a1904119852f099213542fd85d8818b027c74d84d91d3a167c27882671ca2461c3ad90112032098c73740b389e2471c3d4409f838e36349598003838e363426c8e9d09e20d1c730809f0166099c23e8e0904c23a4c01d8e6f00be15441ae89ed0eae1d843b181c90d96429c1f1800281673a6c04f84dd09b23a7404f864b24e9027e7308e51013e20bc74d409f9cc2096c749850b00be3944020820109b23a742788347192e32648c387570eb61d8c8088367214e0f0467a83c707923a5474c80b3104a106420d83a91d2e39bc2a890190dd61be404f85a10c461fec3a181e9080e12ba059ce5104b63a4c730850b00be461c3ab876306ce10440e38d8d19ea3a5474c88251d2e429c1e080b309b2005427c8407077e0a6c08a922709c60e7c22880c50b7e0d0407e429b9ca2071c6c680431cea468414d87ed1cfd096e7288e6109b23a7412d8e9b0693167c1a8425b838e1aec6c641cb802a0b2412f863704b5071e0e38e5109b23a7427881cb1c121f243b086cb20b20d220e5c1c704ce39420e3c1c7041e01dc0e59264838f083c03b926504861a0c0e38e7e89bb099c70444d989b23a6c1348e510c0a363452c87050ebe28d474844d99d2213dc02e82691cfe394400b8827109239821a5c2a505320a9c72642bb86761922090c01504c6034c090417d8696026c3544151852e4312093c6570cb6164205fc1510b7901e6829817d00f2099c038407980f213647bd407989ba09847ad8fb5057a0c244468ad91f6a09847ad830902fa065c8298ea71fde049c5618df300fa01e405f412781f63fbc04c8037024e1b543db872b177209620bec17d09ba0aea26cc2bd09b113768298ea71f6a0af41508f7b09b3137462342bb958637cc15e8fb520a61f3c3ff417d9586414c75382611f6a0aec7e982bd1be61c640be880513ba276415082411ef6311c83584d91e7d20168298ea71be6059c7e847ff93ba29dc03e892c8fdb0cf40ef42bb857a0aec80580130c363afc103903f2172441c289868b0e6e26dc182420789f60af4103861b2172360424985f48bc7178c32d86570a491f3e133817c8e3302e47f741618e3215720adc16102b61fea2aec309014215723d7c07d14751c6e0fb81b48dff0e1c2a246d7870a011c32fc069010d16ee2dd892e80ff03cc01786c10d9601fc00390228c971d6c80880b70693098473740a38692028a2dbc50909f6)) (q (ReplayFast.packedGroup 6 0x29fc25a827d15c604e429a874484fb12d40fb827d15e609fc3a2427d93f603d426a81a9163e12d458b843512a607d4313832f21ce11945818375162503d60d48b1f096a2c5c0d7827d14fe122c1ba80d5254a07dc87f8fe11fba2c4c571871315e603d42328ae9065e3dc213ec1a9163e09f419985d115c509f625a8315035e14ac00b80a9162606a458f8625162e11ac347808b0fde1932045c6ed0ea612b404541a98b9a06a20d7c4b50e8906a64fd84b50e8a17545718afb04ee29fc25a8b1709aa10d4168910b035218c45798b1308ce06ba13bcd2f067a1a6c24741cb8d8e09d20dcc9e714560cc453741b3a17e1d84365819d0746002c560416582ca0de20d7c1f30956411421e40c5818a1d1a0d4c489002e1c7a0c7d07f000a44da0c5c5eb23b50626209898082b311fc30f410f85f61352075c1f7031218e400281b88197005c88783150152032c58883e5129d032e8878315002e204400a80cb14fa11140bd80eb0912173488583b70e3e441c26a82d10c4218b457885d3066e21343a380d903c22b543fb858d161a177440484e281d7005c408910f019629f40bd844512a20c5458d868d0c4a03ac087833115e2027456a8ae70676163406e8499161a0da496483eb24ba1e4c3cb87530e4a0562087d10f16361a34312881114fa02a41e8810f071e43643c687e720d905660b6827705961152087c811021e29f2075c811221e29f40548b1b07a22b8419380eb021f0eec05c831681d705ec1c790d90f2e1bbc8a289f88197443c18a801710220f9449484670196255c07583bb071e0e6c86c87970f1a1d4c37787e7021e250419983531219043e4ab86251252119c34a8159021e41b20acc015013a24fc4a1816d0bb617942ef894d09aa476c96e83fd0b5a108a075c017102224a423380cb12ae189488784450d2a005405c80cd01a605644a08317021e027449f894301d60e3c86c875302da177c2e884d481d703ac38e802b031e062c88b85d70395056605c8333062d032e24485d50e5e1c7c4a089450ba60cb4621830a815311dc97040a587b61da41c24005835e06a40ec81b3221204e460f80150092102c052804b01961c4c34f85cd0b86173c30d86130e1a0e3405480050c360054142838d133d02a600a8019015602a40ac827d0c2a205421282c520c60df2065c015060a032c16740a5835e06a40ec8015014a00141c38049036644242b88c1f133d0a3694082ab250503d607a828c830f01bc0c380808ab719d41a1439d873a0eea268c3330b81132626884c885b713cc80c429383b60b6a01cc63b007107e60fc829289cb0104272401d80360072276c56f0af10e4e27683928aa713e42fa454fa4462fa211fc5cf0e0108de0038237048a08fc72542379cb208dc733418d9dce179c7784141802a267c1cc81410b060eda0a0c399031a050430a80d30771149e23584ca89bb09ac7e144d589aa2c6435090cb160913562528871163913362328458896f005c40844ad817215f486c44a9a54e2b6a23ec4b50f79100e4c48b8f07ca2e421fbc59f1bbd0f5e1db8742875308840e4437f800e0aac7c842a985520a9404f400385520a94001436d87ca251a192c5c3041509763a9925c8073097419240378aa600e470980371ca50d6e1338d9a858f17b4194423389aa13341198526853b18bc28c83da85330c0c17f85f8850b0f5c40083da843b027c92482a9053a3b320e7c92f07ca2a8a019c033134d01fe0ba91730505011e023807f1f1e0aa414e86531de101fe15082a705563da488d8ee2808f001c04f82a50532396488d8e7a806b097c158403393662fba017c0331f1600d476f802f1bb6011c849880d0d61011e01a8edf005e376c02286790556001a01ac02f1bb61acc02380331f4a09a413382611f4e38d410e8f4f1f1613ac2cf809920321efc3e287b70d9246541d1887280673e4c0198fa709e200d413382611c6a3e2c33e8f4e806b00bc6ed86b325363e6c0198fa7002a3b7c33c91870eae1d6c3b19011096a4acc7928cf5214e3e7c1e0899f0e8600d41df829704de1d9c1b685690bea42e42da820a806b13c413183b11e9e3e2c3c08fa2806700bc3028dda805f00bc13382851f4e098c7a785511f263e2c76f80330cf21f941558647000e10347d1402f805e005c01a8fa50d66209c1638f24805f3e9c0e78e35005e00d47d280771f260d6c339905b0cf21d8414b86cb00fe35140cb812321ba0d84003435b839e1ac2163ce35039e3b7c35e8f92839f073c71a802f04c23d3c7c585731f250abe03b838c806b0a147d380351dbe00cc52c87050ebe416c7c940359f260a147d384eb006a28d43ad826704c238d47a780c71f150a1680e826904ca3b7c7a780531f25073e1348fa683371e14328416f82ce11f2064c041095100f601f803d019104be83180fc825705a409540c198260f9460740a3855e198a044c6990cba12b2042ca6f185a343461e408180de0624142405f86fe289c2f28a5e80ab04bc2e38402804b1d7c8c340079d02001c74786051b16099413582691cda381c0298e4e800f001c2cf84f11d1a00946c587c90ec21b2c383855b1c9e022472f84f9077a209a012c02504ce16fa012ce4f000e167c746856d230e46843ab87632566397c0128e6d04c613e494d8e8319ea429c74283c10ad202d436283a8804b) (ReplayFast.packedGroup 6 0x394068811b00aa00c42e880fc82370db407a40d181ca015430b80130686075c8308015006218442e8823f0742034418a80fd85ee0b42072c0550062039407e8a2505d6174450b40fd81ca00c402a83e512260bac2e8891081cb03d41f2890c81a316541ec40558ba2004c017861706860754830846d0062421427c80d1011e150402a8513097e12a432c85cd002600bc2af84f92406023c40f833323a6414c133834d0306101c3f940d18026185c1a181d720c211b400a861109f2005c19285c3047e0e84068800720a6103413788c1018a0f5a068c6170c22004c00a8539047e0e842e680170686074c830846d09f2034423182ad076e1bea068c031210a004c00a846d20c2185c1a181d30a72005c19285cd047e152430883a1222e45042fd80d101ca03f47b38f5105420c2444f83e512e103f601890850026005423690610c2e0d0c0e98539002e0c942e6823f0a9218441d09117228217ec06880e5005e0754203842910c60a8415581a71ec63dac7a38ecb082e099c71540e580263d247c88f8701423e0c01f875513da1d5c7f883df072903468a0801309f203447908f6101ca3e34156849113ca178408d8123152d039608c8013005e13e42038f831f1200fc073884b02ca4a6c7c240d186e62342061c477028100c6308801323aa00c429c91ef0b6a16b42e886110026185c061858705c9030e308861700260e941a181d3222d00c6308801309f2209c17281d50c2e0d0a009c4b5061a186c27c803120a60af46238305001e004c19f90dd0a4a46e4249820721721b6c33d868b0e6d00c6193861b09f214fc072833f0a4a030c15f82b3052e0cf407e830d00ba00c42038477025e0c1c357812107621424068832103b1048609091a11d461d3c72241219e123bd470a8e5709e206ca018c61b09f214fc072830d067e149406191b9057e0acc02e840f05ce0cf402e812f0062427c0aa8121077d00c6207803104c60efa072c5d50187186c27c90b9076a14fc8dc849301ca14442898015018503f612982ff061a186c4528513064e094c24984b50baa144427c91b9076a0b24159805d05d2148c2848077089e0cfc07e833d0c42077419181d904a21b1427b859906f642cc26f905d067616341f287230e4a0214388868d049a1014110922d1741077600a81db03ba427c06281348593186c2498253064e0afc00a805d09f217242ea82c9067e03f40978477081e0b9e22883b684a70c9c30d90b901cb0054129861b00ba13e424485c70d361474883871f036e1a2c92085130a2a0c1417389b703aa07840a780e523b20efa193c3270a2640fa193c30d061f036c1c3430d8c361512129c30d04a6186c24690b8861b186c27c853f03ee094c30d8515060a06a4884819922d60eac0028cca84a7186c2a282530c3613e406d850884a70afc29a420b8fc615540d8829d033500f601e8e5282ff066c17e89b8829307c40a440c38e860f54345825280e7374c02a80171bc2030c3ad9011061a366c8d080731afa098c6e88dbf05561544003875d081a3772039c055061a366c8d08297008201cc00b8de101861d8438386cb0eae1df43db875b09e200bc187817f1b7e37443cd8dc70b6a1c34220820b218610342219103148905fe08c9011236e465c80c817f018e464c0f6868d060e038c2208dc7081647b46ec430f800e20f46e8430d80aa005c6f080c30eb613c4133826120a637446be8dbf114e031a061c359230e0d6c6be40558a8a01cc02a8de109f2374c0618dd71a6e1d5c3b18541104e144c6d88cf51ba9030e03988b50c22185c1d084f90b86071428980fd04a615e4226921480e70c3c6e9830d1afa01cc1dc803b01860d5a187c4f9002e37841c385131ba60c341dd8dd11afa0d643ad803b09e2031c6df909b0b6a371c3cd82611b350c3618783b106190c3e13582671b36375c6e991870eb640443ab87b71bc213d41318ff9234237446df832f20d10c361d98de11ba60c2e2788ddd04ce366c8c3875b20223744323817f04c636fa061c7570ec613e44138db10a8a480c3b785410186144c0178dd5104a40ac8538dd908220f042058451075a008439b407389f201cc1d78dd7104e099425d8db11b7e0f0c6ea40738776374c6be803b1bc213c41ae87570ec613e400a85452406185c01780730a2614542038dd51b6220946ec42fb80fa14da17ac58d0bd10b8638f805d210d0b761c78448829303740a4428382820a0a168c2e920c20b14167c2cb07ca25bc1788910859728541788b50858b285c1788b52853b0ccc20c406b845e01ac14e4285848236120acc69f02b109f6021879881b712d406d422b97fe26b41f28bfc81b711f42bc80770a461d1406d8403028a0bc4115857b0a760a1413e8b37056f0c3438787210e720b4a142c47d045615ec17881450af21d0c00a89af12be07cc18687150dce05cc290886484fb0f9459a80dd0acd08ae178814503ce177c60589af166a16341d440db8af21d0c1c18017089e1d1423e92b3002a26dc115857b148a0bf401782ff067e0cf482b87bb01b61afc85c85e305b908ae29d83010bda0b8423085b5056d036e850836101b608ac18741a983ee063a07ac4b5162e03d426a81a9086a27ea0d4c9fb096a2c5c0d48b1f04fa181c3d187db01ea13543478c6715c60614579809d15d2177c17a860884fb)))) (q (q (ReplayFast.packedGroup 6 0xcec05a8be301862a8c0bd80bf17d207bc4d28a3d01ba051425786e901c61cd2006c0c31546003404880d703a600c41998bf10e3e099484040d78122030c551800d05c22fc41998031947a02d405f80c3252a003401889a4812302d405f80c315462fa45f18bab065a035c13c827b171610b45f781a5012228f206bc0b5017e030c5518bab065a2f8c5f490330e921bb41a98a3c81872f2c0fb800d017e2fa405a8be30a6a446451e8139175626945b0827717e211941978031811e00c46f440bd8baa2d82006c0bf0af202fc0618bf1134a122c55180b517c62fa40fa868f1662003419d80dd062e02d45f18aa302f602fc5f480c317e21a3c231833306622d845d5809d171628f40a284af0fd21ba4071400d81862fc44d2848b154603bc05e80bb017e2fa41f080b517c605ec0fa8b310676003430380d7095e1ba451e80e3817e02d45f1902509a217445b040d7817e2fa42458aa301862fc44d281f507c202ec05e80ef16620034303813f147a051c0a2902502be05745ed8b8b137e0c042048006801b0cec05a8be309162a8c0bd80bf17d2030c5f8868f08c6230c462879f0f421c843c684af0f6a436492e80ff001a050c51e400d82fa003432787750ee60e542c78274818712245e540bf828248542408bca816b02d423981fb137a050205ac9a517d2030c42140b380ba3654050c01700ba41842954093803a3652046c72f08f9016e450880f1151016651d82fd17d5014e2cf802a80a31ab45e54049809218bc231803b005628d43b0870714b23ba4282818d0bf61d5c3b192010782463c2ee841100b2080c7628cb70d9613ac05c838907e611d41c9902303820f1c1e48d450702153c1f4854d012e056c863404988c600ec05c821f005609bc128862f1bca14141ac89ed0bce1d6c2a690110aea41f41c487e7134a2cc439080ef04e100ae02482070056000c0248fb3011a3bc48d08297022601c4396819880073ecc0468ef12342014400184cb013e048c23e4051811a01247d98ef102a24682001c0491f6600ac0468ef100a20efc8d082970db23ecc015808d1de201448d0829704de000c0898f8f00a60e141dd80b504da1b141e783cd067e0cf407c4053811e0122028c0491f660234778805d1f1e01748d09265043a000a015c02b040e0122015c26300923ecc0468ef10082014c7c7805d1f86416c3ab876323420a5c7df80931eaa00ac7db8385017e1a5c7dd88251e6900ae0298f8f00ba3f0c2a8805100923ecc046809300b63bc4020905b0eae113c02184f503fe0054034904900563cd408a8fbb038e3ee405983970142088c11283f080b7012402180d721ae15e432f838480a7023477882951f6501460468ef11f66052c382875f0082416c26e404980923f0c7d9808d00ba1a1c0ee4049811a3bc42798deb1f661f240ee87570ec21d6c343926b0ec63fc43be8707202247d495781cd1eaa014c16d86eb1c7e1684320805100b60f8c02481fc80b702347788fb31bd6014c71f926b0d0e46c47dc80ab00b63edc1c483650a02038c08982d523fe006c21b40e381560234343800521ca164c7e0910f0505016e046926b0d0e412428f811321820cf402d405180b2014428f8fb68093012408d808d022600141c6892e8093065c09181eb053a00441b091d9009208340858f731f76038c8f641cd811a3ecc0ee8deb1de249ac27987c90ec21c1c8fa86870ada098c3178e3f071203cc08d899d022610341df408d811a09a47e1408d9f6607341338e3f09e215b4129808d212a3edc79a8c6b0eae1d8c85383c10a06214c4cf42538dae07367d9825309e237ac3e487610d9641640e642ad82ce027a14ac0032341094e1308f54843b428c30e42078ee2023a0eed2651de107361338e3e836706640aa4183803a0e120a0d25303f605042588bf082832f8c350814120622a8a0a0cbef15f626940f6818303662d849718a3d17162cc419c81450442457406e8140836711c451e41a7852602c4025418382f6494c5f1417f802e15e20b2c98312fa11944bd4155843a0d2c00382ab05423b2a0a0c73d09b104d616b881a825f23246198894824311f409184ca8207007433340838206020a08dc2d5067a0cfc0e640a585aa2f4a031c01d1f2d017e592822116a5015600291d8806301f407a401d8062004c27c812f003a015400b801502364a6c06d91b90a7e124c2a98511076e1a2c84381d70149007625a806300be00c427c85452372046c004801d01fb05fc18a406381fa004c017805f002a00c427c84b5237214fc08d85110e5a09f4021851b0269017e02f80db0235017e0978031002613e429184b50a8a46e429f8493076a429485c8017077614442898603052e02941df85090d8a03640eb81e100c61034804872d16de0f041a182e505860a541378689060e09440a0869d02aa027c09085992166137c1bd833b0b1a09d41f287210e521f2c2d1864507f617fc3bd805e82ab05940aa86ae82cb04840aac59921660dec0b483e51135050639880070e9e38cc7188e1b0ed6383a097c44f023703f401886fe81fb00c428988a481cb03341ce40d1881a001a02ac5450063185c00984f9006200541a1906103ae015406880e513f2288c17582cb0b8a11f40cd80c51065039606880550026418401880e505e20bdc8f840e5802641842e888ca81a3) (q (ReplayFast.packedGroup 6 0xf946868ae081f3078486082e481d312a4064c3330b75025e064808e812b078409a403f807612d401f82cf0fe100fe01d82ed007d011617b82c4807f00ec01f8a2305ee2b9a01fc03b07ca244c17b8494807700fc022801700760dfc082803e8077025403b803b007e461c3b08707008a001c41e801d0055025603b803b007e461c3b08707008a001c41e859f06a213043178f20807f032401f8e0f010f00240348182807f032403b803b008a001c00b8ee5005e00747718cb3010e002e01f84f106ba1d643bc86a70ec21b2c36f919f02ae002c04b80950252058c0ae84cf0eee167c1c98385097a152c1af852f079610d41f34087800e067476a4045805e01dc01d80c9008a03a427890a3010e01a407c8eb11db20d543ab8763104a102c76e40f981f2041603b91a1007503e614b87c1218903a601780770076032400b8ee5230e1d5c3b180452146021c2058f2b00d23e844128f9c81c728941f28912819b17ec14882fd112d032e5d282f114e1032600e86d6815724941788994814f032c07a40a380fa273a049ca1512220f9450b406180c212d45f640619352010e1f2800c8033122400c4021801a268c82e8b2e803736a42cf8daa803311e42ea920d09061974002826f003a45f40ad401182ce277a002c00501a643d42bc85d3000a010c2e68508800b001424490f5032200740ad4005832243d405985cd0c82099c28e91070baa174c2e3801d00220c1434d871f0d160cf409f801b0192001400c80a3021a08041e780e88033099c08a88ef019a00641b5874280370c1419e801d04c602cc133811b0c5e050c11689b7025a1594884801b0816172c1c5800d17ba10bc1ff87030a5a3f647af8fcf093637f200dc267071600665ee86bf095220646fe4011832234bc87a801d0baa098c133801b0032008405380ab019a004424b90830332055452880610fe1006e13385cd032243d405991070baa007469782630036024c071871f2481038e171815505de009400387ff07de06840bb409399f604f41b0810507d9006e05985d5220e14742e6809306520444177801b0aca1fc40aa810501f200ba00dc01b01c5064687a80b3038a00740048c5500d206420e2c5cd0d360714246853d0baa1f641b18ccb087207dc2e38c5509c20c120e2d1ab010d064624485d30b8e1a6c064418d8baa45ea05fc5c7017d05ae8ad854282631ebc4d140ef860220ea068c0ef0a6502be95a80088147064417f8130800b001467d818c80e700c4123802a80db05ac60e4063803a1dc44cf404d815e01b201dc01d004a00ec047804d1f2e005c7cc859f1dae14c479183d304ae028c3dc8e312022098c16d8f4a809b18bc1c2403b84d23e641338e31009a00ec2cf8062809b13ac031403b84c23e0c7a58551013240643df87c50f6e1b2412c919507460c1c7b1804d000d00966e980251bc209a40128de1003e46846cd4025804a0c2c20680730076099c039c00700e6377c6cd8dd300620aac8d1403b84c236fc6be8dd3007613c41ac875b018e00c2012c025003a0fda012cd7d1ba607146cd8031004a0ad46ee91a105560342012cdd3004a1f120e2cdd3007609843008dbe8383048c04f90c5006106de1238f3c834f1b3c366873d0e420b4a0d2c52d0055063600881148313112c4b3404f8436013a039c01300e505fe00288c082870754149407980ba01e209dc10320bd007e14b801e8207040c059407f88c601fa07fc4332381038e22f852a8183136c0a140bd818226d2059c01f027605fc132826904d6005c2bf8583011e03fc02780b301c60ff48f180bd236502ce00b808f04d209ac00f801d016605fc027813b04ca147c87980bd133d04ee00f8269002e023c02e85d10a8a2f7433f80a0809f04ec027416fa0f242341f2818882b318fc15d40bd83b6304405e408997da0f944d4401f820605fc2c2801f00ba005c081808f003a13f4044869f0bb220ec13485f105de08c445e401f80ba10e41a181d5011213f40818265003e005c047817f003a05d42bf826902b20b7c343805b117102261348089246605bc00d8089045d040e0fd810282df042402e8017011e022400e8d95111227cc017816f000d022600b80888207017435083428113063402e81030cce16d4044914c820701740818544831b05fc27e801d0b0a27dc679408b81161fba0bec33b01ba11520a0c2ff045d032628e8140807b0324272803c82bf0a7c73b415b871a15e200ac01504f9056600a815882a3005428b414b802a0c420a1c0150465033e00a80ce8283005420d40c5802a031209fc015036d045600a843a8217005411f40ff802a105207cc01506e103be00a84a281c7005428640d7802a0712061c015080102fe00a832a817b005416640b788f603aa05ac5ef17b9014601582490061012600e838c8083005415c4031803a01046f6802b1bc600c46ce82671afe00ec82d875b202202dc1308dc0808300c41348d9c806300741078de3006202d46f640319bc60104015905b0ec21c1c1a48db30b3e15b405e84ef041e00c41318d7f00a201241df40bd805637046f18041017a37b42cf8600817b083c05ac05d0d0e4992037c06f0a3202c2048c4e905fe0cf419f836f0a32069a018c245042900360618aa301222eac0068bf1066200c2006c00d01790246598800d16c202745c585d517e2) (ReplayFast.packedGroup 6 0x13c0218a0507ca280a021c041009e01f407280d306020cf418181570b9a12d43098043164e038c08780d50916475c7f0860e8087052c027807d01ca034c0208301096a030c02181028297013c072804100fa034c181803f067a055c047803106660cbc541827f1655030e06183e50305010e02780e503e201f400e8043029610c46268c1a8297013c03e80e50086034c0208303007e055c00e87710a6a0a74542410f807e2cf4071837504fe1f745a140e3807e038c54340e585ee039401f410396520f9459340e58ba20102071c1910381017e2a3809725190106020805f096a2d1a02fc04f00820f945a5404f808225ac25a89670b9a25b40ab805f003a013a02fc46b08ca24ac1ba8964809f000c020896b096a259c0ad804f12d21a540e1895d01c612ac3d186e3221a258c0a3805e81c725a44ae81c30862030c4b1405f8a6e03c2027c95d003a0aba020c0e3008206240fd90d102ad010607181a701c6017c0b185fb094a05bc081815702ca14b403b800305fa0f7c4b084b7015203940ae82bb021e155c01f85db0bba013c020896280bf038c252816f02ae0594348852d04ee05740d5800305fa10d41ef896102962594233879502f6155c3cf86690bba1e343ce8963088e0e3c02f41ab81c6069e1f2816481c712d40b780e3096a06ac0d38a0305fa004c06c41a7834e0f940ad80e3034e1a44296800305fa079c3ea895b2516258a071c1a7096a038c0e1c3df07ca2582071c96707c62ce2066c0cd05fa0bcc07141aba21a069c29684b50bf6137c6fe80971e0e0e14317877110a23aac11a802a834f12d44b48a05168a00341f08b3b034e148c8868b3f189a18620d3c4b5168a1a4c4b483e11676079c5458b2925162cfa0c7c18f035642d20d2ce591cce08e46c941a1881a34c20c9c103021906465a48333150d060e1f08b3a82fb08ec72e416f965e010c4ae410f821e044403e812312d647cc633896510ae06220b2c96900fa28120b1c96d00fa28220aec92b00fa276a0adc1f503e6000a0abc95f166e12d41f28b348223044425a8ad48223044449f415585fe00ba0a9ca2307ca28920a8c0f50197032c17e82f3144902662c581570132026c7a6414f8a5a427209ed09d09a904ee236882880a30ccc02840d781ae15e209ac999027504b610488c68253000c21889c0822b025c1c640cf829e054c06786f682230f9407a410f83da07ac0014105819a1e0c14840f18ba200fa06bc463050500a601f8029021d01361e7804c8117027401f4003800611f2022c0b3077d000e00180f1123e0114485846708d2248487a89268007000c06b89270116443c49040d78c66442a045c045051e248c34a84a50006243c2c6833b020603c448f890b0c4a20740cd8039124a022c01f809d1226177c1bb839f06f61e3c22e92e481171894199808b20f900e600e869f071a0e140a889f70e5a0dac2e882c10072035a001c915008a242c08289270662248c346810301e2247c88789210006022c3274003808a242c19889230b3e00740014105808a242c2ea85cd007e24941968923003a069448640f1a4a602cc078819a81ef175401f40f1815211f2022c04508f9017e1f5836923b6109c340834e808b12dc86b8832807f12d401f805f16a60ce408280450d2617ec3f188030f7625fc0fa80b3142e05bc21a8145015212dc5bc8a8f0f2a485c3d180f10fd5017e08280450d2617ec3f188030f7625fc0fa80b3015212dc9458b79151e2dd4259817b0f2a1eac50b897f028e05f4592404593021a7c00e866d1302285c4bf80f500fa00743f188030f7604140fa8b53008a01ac0a28b2500be03740d380f7017212dc0618771151e2084710410b8c6211e409d4105807e2dea06cc03b0049034e01280938076023a01fc093096a0f943f180d9164603742c6803f1302200c0948b730f7602cc2e680a907762dfc1db8b770d1a189424585b303da05ec24c8b5101a6039418089f7077a0b1a06cc03f13021a7c25a87e310061eec04983e5073603643c887930e7a1c94082810b05d20c0450a8b9916a21fc41698b22820b024c1f284b50fc603643c9872510064a2c59187f105ea2d4206cc4b501260f943f187bb07322ddc1c7803f1302200c2e68b7f21b20442049c03f1302041401f89810d3e00fc08a897d13021eec3f180c312f2005c054897b0b9a260c0498823028e04b417485cf0216136c1cd80c5076e03644ac848b06761cd42d9412d93021eec3f180c312f2005c0548823012617344c1897d02ca07cc22c87a30dc600bc243807700260e32061d2a10992030a094d2dd03c2433208ac03f1302200c082c19312e900fe25a803f10061f8c4be810506d24a2c1c2838712de148c03b81e70125041601f80b30f76200c3f180a912f625f40828467022312dc2d9410581661eec0828489007e25e42ee85fb042e1f8c054897b12fa04442cf81150f461f6c0f241158f760d1413b85b2822302cc7eb4105807e25e42ee85fb042e0414088858d12b1044605987bb0fc602a40b2897b0222122c7eb4111930625f42d981ef06ee0cec4ac4105807e02cc3dd87e3015225ec4c1862502ca25e42ee85fb042e25f4348859f0b3a07941e287df03861e9c22c403f896a1f8c40183e50bf604141b4928b070e2854182803e821b00143974105896a0f945b98093096a))) (q (q (ReplayFast.packedGroup 6 0x1ac128826104e61c9c3d384ab086201d4317814309d20e1421589a080eb36f49468f3f1d82023c8d08771055639a2035c0b304de01e40358e250e7e3c52035c2bd012e18bc60c8389060200ca031c2bd012e18bc60c838b0c51013e027802e808b1294022402f8086029c0178a7100c6174401f82eb144a00744fb4063808600bc53880f1005e010c53885cd14e61a7c0318041014e01ac069846d13d20ccc00e89f720e2198493f406b8b9a29cc347800314ba0c045128221029a179406f81c90e7619ac3da800d00d627a4199884680d712dc23e402f80c6010c020815b014e01ac4ea81291382173403d89d7005e01d41818301127600fc4c980df0e8202dc3d384cd139101ae0318041014e01f403585cd00f6034c1818301007e40e41f0800d01260bec37086e30e421ce43d182d3174e2e4407e882a8127173425284a7086208ac60b8c31173612dc55e8039224a2eca03dc0a705ee03c2035c04100c6010c25280a7185e051c006806b05d200a40a8809d177e01ec56787c70af501ee06e833b02b612940bc84af0d9a052405c807a80d7018c25290b30086029c0068c2f028e010406e807d0166056c0b986e10dca1b8c39086d10f4605242bd80b901d603f413784ab04a2199413a40638126010c02084a5014e018c4dc89d5006601f4945910d02a22e942918145056d018e00684a500c61d0c96e836903160c3c211406380c617ac00e87f880c701ac25283030b9a018c25b820a81271294419819b00d700748864043818611f4252819b106602f42fd804100860ba4075809300d602a425b89e92316064c53940a985fe00fa035c0a7144a0c140358221052e3aec8d08f3a81270ba40598041014e42cc1b4928b25ca443425b80a9070e289418283eb0a4627a45328077044217541268a7304ba1c52021c0c308fa12940cd8833017a17ec25b89e9008600bc04992b92165010e25280c3033620cc00180bd0bf60544021928b013a044451640c3818602f4071800d0a4610d405e85fb094a02cc05380eb01fe01dc1c2835f00d2107c00489c104de0da409989b081ff1ab431e40c38bf602f405380e3001a0bf403e80d301d6010429184350202143c06e84a50166056c061928f0f3e1e9439086d101fd03ae04b85b681871294059846301fa03ac5c8851d0186149c60941018b1219bc05382fd00fa034c28783e1086a1a4c25280b302b603ac94781710f461e9437187db0da205cc243814901720404081803f05fe40e48868b968207048c80384b70e5e2b42080c74317224a2c11540eb894a02cc23180fd1722030c265846b08ce304c60391070d15030e23184a503ee03ac837869b018503f625b84a5016603f4080846b021602a40d84101894a02cc054855481fb1294059810d0985038e21a80a705fa02f43498041094a038c03e8a8b01fa143c006866f0aae183423187df0dce1b4c3c58149023202e40cf81bd0aaa2af49458a9281c702f408089b101c6275c232846b13920dd449d40e3936209dc071893a820310d405382fd02b64a3c3d187db0c1503f605e80a7001a03f402040ff8396052207ec07d01ba10d417e860b0fbe1f5c3f086d30e421c5c0a48275049e02e412880f9841e0ac205ec0410676056c053858d01f20f94001888505fa0f942968693094a041407e8997036202f403090cf251627142ee80ff0aae0464231831302b103f6082843505fa0f9429684a5020203f408184a508c611ac08780f504aa056207ec99d01fa2622087c22b01ea24d2082c435094a02cc38f8463020503e61f28003086a0104053888507be056c2c6833b094a02cc07c8105130e26144c4898b015217544c7899708ca06041bb928f0bb60f748ed879f07d620b2082c0a707ca000c17e80f9086a0552080c4350d26177422d82270c86155a07cc3e5000610d405382fd0bf603e401f83e5000610d405382fd0a5a01042c686930676056c08085dd01fe4a8c22d82270aae048c08e87df0c861e1c20e843f0b5211bc1fc410187ca000c21a80a702b60404081d28f0f461f6c0f141018bee118c25280b3023e08ac4d080a9096e0efc002815881fb26b4945874281f30c1401740f583ee4462053c1af014e1ff203ac2e9060601d401f40f3860a030e87a80b3091a00140fc85c70ba6441c1d5813e811b0ccc55083e5125d021634f8067020101ee07c80b3010a00940798e3b011a0a5c07e80f500f638c48d0860101850236059802501e600fc7178333011a03f600e810281871e24707408d816603d403e808d14e5021607c80410086030c082809d01fa043c09a814b21322eec945803106621754042414b826a027405982fd08fa28ac9458a5b015217740bc86910166065c531862b02da17541dd875314de279416e413598720bf4535410f820a027407e83e5021e0bf4516928b02230f9485981850baa29ca087c105013a29c45df807d00620cc42ea8c3e81f302cc04b803b089e043c07e810501f2010e01f802900860be453883e514d903e6137809d006a46d491884d307b2075c2ad80f8820b05441f28104821f00ec00e85d113ee00fc08780f507ca232a087c2f705d6054a081c02501e61cca072c4b50185038e23184670269030e0538744809f0f94001404381ea000c25a83e513f10106088804f008212d42e68043169a0f945a44043896a) (ReplayFast.packedGroup 6 0x2ec14083190ab2265a00fc03f057a00140478013815e09ba003c0670281001601f82bf007e0af40028263012236f418182ff0002201c9358d9f06b21d843658751000e16bc8da8307071a0cd4006834108a621ba003c001100e49ac6bb809b233e0e8c1a0828510dd0016000803f057a09bc15985cb007a001417f80070026367c6de81d109ae0d742a887570fca1edc698855d076216ba009c4b5026e08bc28c862f0b02267a003c001007e0bfc19f833d057a0acc2e580050baa004c0cb88150102367c6de81d109ae0c242a88007066a1d343e1875d080e36e2009c001007e0af413785d50566172c002803d235605046cf8dbd03a2135c1848007002616bc0b0835c80270c7c2038d31175d001e0008d9f007a0d743ab872b01060a2a002c0011dce3bb404f8ecd00ea42c2000c001003a0012000c01f0001001601f800100ba01e40504001803a000400282970041001600e80a7007e01e4000c001014e004c0138263000200fc0038005102a175419e833f05fe0202002c027000200fc00291ab0281009e00080a7007e083c13780910027004c0134001814e004c1078005052e00cc0bf826f0422001c039829f067a0cfc3b680430c2610b40378005041e013c23e80071b7a201c04983590ec21b2c02481970002467c03e8dca8093013c10781a30995010e00383050bde166c027820f0af2291407f4033800e022400982470e150016002804f00910016002801d00f60086003820f009e00fc054809d015500160028303000a029c17482ff0082003425a80331066010c4d186ab1711001601080d504c600fc05380050b9a00740398175020e01da002c021007e029c10980d504c6001c107854500e601dc25a8305081a102c05a800500fe10ba010c021010e0084003804f041e00fc05480ab003a027693286870162090c04e40b1809e091412380248043083c1378021052e02448d080a70026024a010c013016200fc107826f04a20ba40038041096a10b40538045171200840398a3b04421c8c14f8576816300fc2a2804f000e083c0538305008a01cc2f7829f01621bd48878bdc8163029c2a28007048e04f47c0910f0efd01de00380770e16127c04440ab81560a7c2f940ab800e3db41528f628153013c01882a50049027614f8f688113001c027803105560a7c6c44075855a00c2039c04f00e5009e8d08092800f009c003805d041e01d4084808901c201541374089804e001c03a81090512046c19f805d041e0224220870d00aa029c137831d00ae013c107863d081a102c0d0851d22de40340974093812608e40db4093809e12e2044c9f70e1901d600e80070236009c01f804f041e0224155807524ca0694123849c80eb01d40534089809e083c93580a6804f0acc003c007009e083c830846d014e007433f804f041e13ec3528bdc800f013c107800720c2021c386801d13ee029c33f804f041e0d8405380270d4a18bc8ad822e800f007403d8006810f007403d4007809e00fc15480070556083c0bb407b814e01e6957804f041e04b203bc20f00f5013e02780a680d70f94073404f809e0a5c8d0820f00d6428c027801d057e0f4a035c08700f2083c01b804f052e023c00b801d00ee0f4c43d928100d60acc1b3801d041e49dc85587050dba40ba03bc08f002e083c00e85cb010e01e4027829700ee086438286dd011200ac7528fd31f9e391c0ce80930256034a049c01d056602447bc87651eb10226027808f00f201dc107824501a602441584087a55e013e03c805f003a013c01f8077010e034c122825a810f0074027803f0e5a083c03a856300f701ec15584c480f7057c04f404f807e0844109808f0e5a01e403b820f009e0a94155829f01a60cfc19e805f003a01ec0438289012a0664158804b811e0c7418d80570096141c91281de810f05f4385407b867e023c00b872d089e49c403383910ac6015c7028e7d06b21d6c0638e6b016243e409b90df211203ba02fc08f002e1cb441a807b0ee1013e01f82110426023c00b872d089e01e402790a3106a1b641ae87610d96017c03dd17101b5017e0cb8211041e00ac2d5823b232e467c7888f2f0ad21f4a027c03f011e005c03c820f00f6027c1518087096a0074015823b011218bc2d5805f2512335c2cf800b0942048c0274089870a023a043c08f002e065c038808701b60e0c0768228810f023c396802b007e005c0cc8e2d0d7e33fc0058f7480f7023c07c8079810e023a03ac20f051901ae4308fd280c70544066878307ca02aa022c0a7005e010c25280b3008a0f94031821f00f601ac29185290b3e090411d805f00ea025c13080791b8a1cfc6c140758b3e148c0538dbd1c32217c36c8875098d01ae02180a7008200bc02283e500c601ec252822100d602cc1dd807504da004c08a833d0ee246d401f81b50226025418d801900961d2c105407b86060bfc18c4075894a010c02080a7005e0f94031822100d6022400e811480d700cc180898680c7011423182e9005e1a540ad84a5014e01ac03d8089041e025c00e824b0e2a1e9c255806300ea36ea044c0b304dd01ee022846300d6029c020802f05d2163412882730e461c44126801d00eb01dc0178043094a02cc015838d00660c0c2e6881101d20222035c0a702b6010401783e5009e163434a8043094a02cc29185290b3e)) (q (ReplayFast.packedGroup 5 0x6ca00fc2971831006e14b82ee80330a5c4144015852e3072009c5d7007d00060008ee28023086c01f4009814629aa002c007011e001c002800904ce12d482991d70af1003e8bd905320ce446c00780cf018100160049053001209840028297067e0cf400885cd060a001c00984ff003243d40068489017e0fd44ce401385c20634207810b0b8e142c44540118012414c0048005052e00441808c19096a17ec003806104ce00348bd802d011a007a008c007001200340028261014e0044015814f0061004614b922f02e9002619f833d000a002400885cd052e03ca008c007000a002400880a7067a0cfc1808187002a12d4206863d052e004c40d85b516aa06fc2b54015800e00240308011014e0c0419f833d035202046984011800e00240068015090a001414b8305000e101c8068bdd00210056003800900c245bc2bc80f5067e0cf40028297014e0c1406a826f1a6206ec7f080ad24620a6a004c195001200542e68007001a004424488aa802b00242e68195067a001c002829720be0b843188001014e0c142858bdd1e0e369478292970279002600a840d0002001c030800d000a0a5c004805301d2006a00ac00700c20654002829701ae000477780e91b4d0046000828680170ccc0e78aa0801300046d58f091de6396c1998010800f0e340028297000e1cb4004805500bd002639680b7067a0a5c005800903b201a40d6873717a20052005c44f012e01c437b81bd091a0cf414b826f006a43e4342806c800f0e340028297218a0e340578001071a029c19f833d012e001414b85cb008209bc19d8027006e1afc0898709006612d40c9804500720c0447780212166002c0034039889e0a5c18287cd04be00e404b85cb026600ca005c001012e384404f8ef30246002a01bc72d012a48cc16c804b033100ce00080370e121db41ae875b024211f426590111cb6395414e8c48804f0cfc19e829724e22f4c05290df0536050c18084d303d2422441d4021804214b42b0402198760ccc564401f814e001404f801f008a048200cc4ff08ae0064068401f8062027c210863502ce039a009c00124d6044c26b82a11b0a090472540078a5a29b2002c0a701ee00fc002833d067e001c0098263031e04e401f844f04be134c26d90f92462015c14c91b523ae1eb42764013807e023c15e8012800f00fc0028007011e0cfc00f82630ee200fc15e82ff0606023c1598021004e0e141dd84e7009a1d9c08b85d70189009e000804109960d044378221172614b45c84021800200dc12885cb00820cec7738ef31dda00ac04f8ecd1c223acc1a385b901f6002c102819f044608843ab86a30e56) (ReplayFast.packedGroup 4 0x8097000a001c0128003014e00242e680f100c2007423680c924fe27dc00f4009812e009400680a7213a418405e8130800f000404b80050006029c00382f7003200a42e6801d13be01440304007800a4184053800301e2016400680bd07ca269a000c0050006001c00480190001002600380a70006023c002846d0b9a12d400e868700160182003c0a70006023c00280f10a8a3654000805b20c218bc0b54001801a151405380d3029e0002002c05d003a0012001c01d0ee2005c003800308da029c004803b0e5a14d40328021005500260038003014e07dc2368d2f20c2065c0088047002a14d40da86ad1b2a099c007871b047a006c0048fdf0a520262008c0030026099c00883a70dee001c83086ad004614d43a14013800e1a940534003800e0e3401d80970026000c04280a7046e0a9c30e4003800e0e3401d80970026005c01380e505f21cb400189eb14e200844188237024a01ac1e94021812e437c45d81270e3e0082015c02f01162f4a009c00701e2418407b80a70026025c01d802b005a022c221802f046e1874418816906f60f940dc402f889e025c86f8c5509a600d2016c063014d004e00980f10a1100ae053802f0269002605380cb005e002406c4007802e001a007c297001d00a614b813a804f0a5c0144021852e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27212 : (runProg 6 (evenMask 217) (s27212,get4 s27212 0) p27212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h108 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27212 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3934 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4960 u76 76) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2115 106),(R Z5805 u38 38),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3088,Z6881,Z3088,Z3088⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4336 u38 38) u87 87),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1256,(R Z5072 u84 84),Z1256,Z1256⟩,⟨(R u106 Z2385 106),Z6080,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3257 127),(R Z7108 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4718,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1427 96),(R (R Z5281 u38 38) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2594,(R Z6408 u94 94),Z2594,Z2594⟩,⟨Z3491,(R Z7278 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z634 15),(R Z4824 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R Z5584 u120 120),Z1817,Z1817⟩,⟨(R u86 Z2797 86),Z6728,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3703,(R Z7624 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4038 u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z4985 u76 76),Z922,Z922⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨Z3124,(R Z6927 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z213 1),Z4456,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1294,(R Z5153 u36 36),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7129 u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z470,(R (R Z4747 u72 72) u76 76),Z470,Z470⟩,⟨Z1493,(R Z5312 u84 84),Z1493,Z1493⟩,⟨Z2645,Z6484,Z2645,Z2645⟩,⟨Z3536,(R Z7332 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z690,(R (R Z4862 u36 36) u72 72),Z690,Z690⟩,⟨Z1907,Z5648,Z1907,Z1907⟩,⟨(R u40 Z2873 40),Z6756,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3759,Z7676,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R Z5020 u36 36) u76 76),Z980,Z980⟩,⟨Z2313,Z5886,Z2313,Z2313⟩,⟨Z3177,(R Z6992 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z269 u38 38),(R Z4576 u36 36),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u122 Z1334 122),Z5182,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u49 Z2516 49),Z6212,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3359,Z7186,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4770 u72 72) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5497 u87 87),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6556 u98 98),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3578,(R Z7389 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4891 u72 72) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u122 Z2992 122),(R Z6782 u94 94),(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3813,(R Z7727 u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z113,Z4172,Z113,Z113⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5046 u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2347,Z6000,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7057 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4636,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1389 u95 95),(R Z5231 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,Z7234,Z3432,Z3432⟩⟩,⟨⟨Z576,(R (R Z4805 u72 72) u87 87),Z576,Z576⟩,⟨Z1783,(R (R Z5548 u36 36) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R Z6656 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7567 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4912 u38 38) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2039 40),(R Z5779 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3031 63),Z6827,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3978 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4965 u76 76) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2169 106),(R Z5810 u38 38),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3094 u58 58),(R Z6890 u94 94),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4364 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1267,(R Z5105 u36 36),Z1267,Z1267⟩,⟨(R u106 Z2391 106),Z6096,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3264,(R Z7113 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),(R Z4726 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z5289 u84 84) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2607 49),Z6428,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3498,(R Z7285 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4829 u38 38) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5613 u36 36),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2806,Z6735,Z2806,Z2806⟩,⟨Z3726,(R Z7637 u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,(R Z4990 u76 76),Z939,Z939⟩,⟨(R Z2238 u108 108),Z5856,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3136 63),(R Z6936 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4476 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1302,(R Z5157 u38 38),Z1302,Z1302⟩,⟨(R u40 Z2471 40),Z6160,(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨Z3321,Z7149,Z3321,Z3321⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4751 u72 72) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5440 u87 87) u120 120),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2660,(R Z6504 u94 94),Z2660,Z2660⟩,⟨Z3543,Z7340,Z3543,Z3543⟩⟩,⟨⟨Z702,(R (R Z4867 u36 36) u72 72),Z702,Z702⟩,⟨Z1920,Z5652,Z1920,Z1920⟩,⟨(R u49 Z2929 49),Z6761,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3763,Z7682,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4105 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R (R Z5025 u38 38) u76 76),Z990,Z990⟩,⟨Z2319,Z5930,Z2319,Z2319⟩,⟨(R Z3198 u58 58),(R Z6999 u98 98),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4592 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1357,(R Z5187 u120 120),Z1357,Z1357⟩,⟨(R u113 Z2525 113),Z6224,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z7199,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4775 u38 38) u72 72) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5505 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z6564 u98 98),Z2700,Z2700⟩,⟨Z3595,(R Z7423 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4895 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1984 40),(R (R Z5757 u36 36) u38 38),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z6807 u94 94),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩,⟨Z3823,(R Z7745 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4178 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5050 u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2358,Z6020,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z7066,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4680,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R (R Z5244 u84 84) u120 120),Z1394,Z1394⟩,⟨Z2541,Z6288,Z2541,Z2541⟩,⟨Z3451,(R Z7239 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z581,(R (R (R Z4810 u72 72) u87 87) u120 120),Z581,Z581⟩,⟨Z1796,(R (R Z5556 u38 38) u120 120),Z1796,Z1796⟩,⟨(R u113 Z2745 113),(R Z6676 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,Z7575,Z3651,Z3651⟩⟩,⟨⟨Z758,(R (R Z4918 u76 76) u120 120),Z758,Z758⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5783 u36 36) u120 120),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z3049 127),(R Z6835 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z878,(R Z4973 u76 76),Z878,Z878⟩,⟨Z2189,(R (R Z5814 u38 38) u120 120),Z2189,Z2189⟩,⟨(R u122 Z3099 122),(R Z6906 u94 94),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4386 u38 38),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1285,Z5123,Z1285,Z1285⟩,⟨Z2398,Z6120,Z2398,Z2398⟩,⟨(R u63 Z3269 63),(R (R Z7118 u94 94) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4737 u72 72) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R Z5303 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2622 113),Z6444,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3510,(R Z7296 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z659 79),(R Z4834 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1886,(R (R Z5622 u38 38) u120 120),Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R Z6743 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3737,(R Z7641 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4068 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z965 u84 84) u87 87),(R Z5001 u76 76),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2249,(R Z5861 u120 120),Z2249,Z2249⟩,⟨(R u127 Z3153 127),(R Z6972 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4502 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,(R Z5164 u38 38),Z1317,Z1317⟩,⟨(R Z2503 u108 108),Z6184,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3325,Z7176,Z3325,Z3325⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4759 u38 38) u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1510,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1510,Z1510⟩,⟨(R Z2670 u36 36),(R Z6523 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,(R (R Z7348 u94 94) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z710,(R (R (R Z4873 u38 38) u72 72) u120 120),Z710,Z710⟩,⟨Z1959,Z5683,Z1959,Z1959⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6767,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3773,(R (R Z7693 u94 94) u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4110 u76 76) u120 120),Z88,Z88⟩,⟨Z1023,(R Z5031 u76 76),Z1023,Z1023⟩,⟨Z2338,Z5960,Z2338,Z2338⟩,⟨(R Z3202 u58 58),(R Z7042 u94 94),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z291,(R Z4606 u38 38),Z291,Z291⟩,⟨Z1364,(R Z5191 u120 120),Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z6243,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z7222 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4780 u72 72) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5517,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6588,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3604,Z7430,Z3604,Z3604⟩⟩,⟨⟨(R u15 Z741 15),(R Z4899 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2019,(R Z5764 u36 36),Z2019,Z2019⟩,⟨(R u122 (R u106 Z3007 106) 122),(R Z6818 u94 94),(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,⟨Z3830,(R (R Z7761 u98 98) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4202 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),(R (R Z5054 u76 76) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6040,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R Z7072 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4696,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1402,(R Z5254 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2547 49),(R Z6312 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7245 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z589,(R Z4814 u72 72),Z589,Z589⟩,⟨Z1800,(R Z5563 u120 120),Z1800,Z1800⟩,⟨(R Z2775 u22 22),Z6695,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3666,(R Z7584 u94 94),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4924 u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2102,(R (R Z5787 u36 36) u120 120),Z2102,Z2102⟩,⟨(R u127 Z3057 127),(R Z6845 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u38 38) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z889 u22 22),(R Z4977 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2197,Z5826,Z2197,Z2197⟩,⟨(R u122 Z3110 122),Z6915,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4432 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1289,Z5136,Z1289,Z1289⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6127 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z459,(R (R (R Z4742 u38 38) u72 72) u76 76),Z459,Z459⟩,⟨Z1471,(R Z5308 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2633 113),Z6464,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7322 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z676,(R Z4844 u72 72),Z676,Z676⟩,⟨Z1899,Z5639,Z1899,Z1899⟩,⟨(R (R Z2855 u87 87) u120 120),Z6751,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3745,(R Z7650 u98 98),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4081 u36 36) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R Z5016 u36 36) u76 76),Z973,Z973⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5869 u120 120),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),Z6979,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z247,(R Z4565 u36 36),Z247,Z247⟩,⟨(R u122 Z1324 122),Z5178,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u49 Z2510 49),(R Z6192 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3345,Z7182,Z3345,Z3345⟩⟩,⟨⟨(R u106 Z504 106),(R Z4764 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5484 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,(R Z6536 u98 98),Z2681,Z2681⟩,⟨Z3572,(R Z7354 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R Z720 u94 94),(R Z4881 u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5701,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2953 113),Z6775,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3795,(R Z7709 u94 94),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4122 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z5035 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2342,Z5984,Z2342,Z2342⟩,⟨(R u122 Z3214 122),Z7050,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z300,(R Z4616 u38 38),Z300,Z300⟩,⟨Z1371,(R Z5223 u84 84),Z1371,Z1371⟩,⟨(R u113 Z2533 113),(R Z6252 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3415,Z7229,Z3415,Z3415⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4799 u72 72) u87 87),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5529 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),(R Z6612 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R Z7450 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4904 u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),(R Z5775 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 Z3013 122),Z6823,(R u122 Z3013 122),(R u122 Z3013 122)⟩,⟨Z3859,(R Z7846 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z149,(R Z4234 u84 84),Z149,Z149⟩,⟨Z1235,(R (R Z5063 u36 36) u84 84),Z1235,Z1235⟩,⟨(R u106 Z2380 106),(R Z6060 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R Z7102 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z406,(R Z4710 u120 120),Z406,Z406⟩,⟨Z1409,(R (R Z5273 u36 36) u84 84),Z1409,Z1409⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6336,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3465,(R Z7255 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z4820 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1812,(R Z5578 u120 120),Z1812,Z1812⟩,⟨(R (R Z2779 u22 22) u38 38),Z6714,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3690,(R Z7594 u98 98),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4933 u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2108 u42 42),(R (R Z5793 u38 38) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,(R Z6869 u108 108),Z3068,Z3068⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4962 u76 76) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2116 106),(R Z5806 u38 38),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3091,Z6884,Z3091,Z3091⟩⟩,⟨⟨(R Z165 u36 36),(R Z4354 u87 87),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1259,(R (R Z5092 u36 36) u87 87),Z1259,Z1259⟩,⟨(R u106 Z2386 106),(R Z6084 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3258 127),Z7109,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4720,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1433 96),(R (R (R Z5282 u38 38) u84 84) u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2595 49),(R Z6412 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z7280,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z645 79),(R Z4825 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1854,(R Z5585 u120 120),Z1854,Z1854⟩,⟨(R u86 Z2798 86),Z6729,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3706,(R (R Z7633 u94 94) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R Z4987 u76 76),Z923,Z923⟩,⟨Z2230,(R Z5835 u120 120),Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z6929,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z218,(R Z4458 u120 120),Z218,Z218⟩,⟨Z1296,(R (R Z5154 u36 36) u120 120),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R (R Z7132 u98 98) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z471,(R (R (R Z4748 u72 72) u76 76) u120 120),Z471,Z471⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5427 u87 87),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2647,Z6488,Z2647,Z2647⟩,⟨Z3539,(R Z7333 u98 98),Z3539,Z3539⟩⟩,⟨⟨Z691,(R (R Z4864 u36 36) u72 72),Z691,Z691⟩,⟨Z1911,Z5649,Z1911,Z1911⟩,⟨(R Z2881 u24 24),Z6758,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3760,(R Z7678 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4098 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,(R (R Z5021 u38 38) u76 76),Z984,Z984⟩,⟨Z2316,Z5890,Z2316,Z2316⟩,⟨Z3185,(R Z6993 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4577 u36 36) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1335 u94 94),Z5183,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6216 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3370,Z7190,Z3370,Z3370⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4771 u72 72) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5499 u87 87),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2697 u84 84),(R Z6559 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3579,Z7392,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z729 15),(R Z4892 u72 72),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u40 Z1978 40),(R (R Z5753 u36 36) u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u122 (R u106 Z2994 106) 122),Z6790,(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,⟨Z3814,(R Z7730 u94 94),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4174,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5047 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7058 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4644,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1390 u95 95),(R (R Z5232 u84 84) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2538 113),(R Z6276 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7235,Z3434,Z3434⟩⟩,⟨⟨Z578,(R (R Z4807 u72 72) u87 87),Z578,Z578⟩,⟨(R Z1786 u36 36),(R Z5550 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6660,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7568 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),(R Z4915 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2040 40),(R (R Z5780 u36 36) u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3036 63),(R (R Z6829 u94 94) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3982 u72 72) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4966 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R (R Z5811 u38 38) u120 120),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R Z3095 u58 58),(R Z6891 u98 98),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4370,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1280,(R Z5106 u38 38),Z1280,Z1280⟩,⟨(R u106 Z2392 106),Z6104,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3265 63),Z7114,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4733 u72 72) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1454,(R Z5290 u84 84),Z1454,Z1454⟩,⟨(R u49 Z2610 49),(R Z6432 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7287,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z656 79),(R Z4830 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5614 u36 36) u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2814 63),Z6736,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3729,(R (R Z7638 u94 94) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4054 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z4998 u76 76),Z941,Z941⟩,⟨(R Z2240 u108 108),(R Z5857 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z6959,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4478 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1305,(R Z5160 u38 38),Z1305,Z1305⟩,⟨Z2477,Z6164,Z2477,Z2477⟩,⟨Z3322,(R Z7164 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4753 u72 72) u87 87),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1499 u95 95),(R (R Z5444 u36 36) u87 87),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2662,(R Z6512 u94 94),Z2662,Z2662⟩,⟨Z3553,Z7341,Z3553,Z3553⟩⟩,⟨⟨Z704,(R (R Z4868 u38 38) u72 72),Z704,Z704⟩,⟨Z1922,(R (R Z5669 u36 36) u120 120),Z1922,Z1922⟩,⟨(R u49 Z2932 49),Z6762,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,(R (R Z7688 u94 94) u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4106 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u24 24),(R (R (R Z5026 u38 38) u76 76) u120 120),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2326,Z5938,Z2326,Z2326⟩,⟨(R Z3199 u58 58),Z7037,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4597 u38 38),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1361,Z5188,Z1361,Z1361⟩,⟨(R u113 Z2526 113),Z6227,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7215,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4776 u72 72) u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5506 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6572,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R Z7424 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z734 15),(R Z4896 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2003,(R (R (R Z5758 u36 36) u38 38) u120 120),Z2003,Z2003⟩,⟨(R u122 Z3002 122),Z6810,(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3826,(R (R Z7754 u98 98) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4182,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5051 u76 76) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2364,Z6024,Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z7069,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4682 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1396,(R Z5245 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2542 49),Z6300,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7240 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z585,(R (R Z4811 u72 72) u87 87),Z585,Z585⟩,⟨Z1797,(R Z5557 u38 38),Z1797,Z1797⟩,⟨Z2750,(R Z6680 u108 108),Z2750,Z2750⟩,⟨Z3661,Z7576,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z759 15),(R Z4919 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2083,(R Z5784 u36 36),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6836 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R Z4974 u76 76),Z879,Z879⟩,⟨Z2191,(R (R Z5815 u38 38) u120 120),Z2191,Z2191⟩,⟨(R u122 Z3101 122),(R Z6907 u98 98),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z194,Z4402,Z194,Z194⟩,⟨Z1286,(R Z5124 u120 120),Z1286,Z1286⟩,⟨Z2401,Z6121,Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7119 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4738 u72 72) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R (R Z5304 u84 84) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2623 113),(R Z6452 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3512,Z7304,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4835 u72 72) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),(R Z5623 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6745,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,(R (R Z7647 u98 98) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4070 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5012 u36 36) u38 38) u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2252,Z5862,Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z6973,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4508,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u122 Z1318 122),Z5166,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R Z2504 u104 104),Z6185,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3326,(R Z7177 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z492 106),(R Z4760 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1519,(R (R Z5471 u36 36) u87 87),Z1519,Z1519⟩,⟨(R Z2671 u36 36),(R Z6524 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R Z7349 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z715,(R (R Z4874 u38 38) u72 72),Z715,Z715⟩,⟨Z1960,(R Z5695 u120 120),Z1960,Z1960⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6768 u94 94),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3774,(R (R Z7694 u94 94) u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4112 u76 76) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1037,(R Z5032 u76 76),Z1037,Z1037⟩,⟨Z2339,Z5964,Z2339,Z2339⟩,⟨(R Z3203 u58 58),(R Z7043 u98 98),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4608 u38 38),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1366,Z5192,Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z6244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z7224,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4781 u72 72) u84 84) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5518 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),Z6592,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3613,(R (R Z7434 u94 94) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R Z4900 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2022,(R (R Z5765 u36 36) u120 120),Z2022,Z2022⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z6819 u98 98),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,⟨Z3841,(R Z7766 u98 98),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4216 u36 36) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R (R Z5055 u76 76) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2375 106),Z6044,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4698 u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1403,(R (R Z5255 u84 84) u120 120),Z1403,Z1403⟩,⟨(R u49 Z2548 49),Z6316,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7246 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z590,(R (R Z4816 u36 36) u72 72),Z590,Z590⟩,⟨Z1801,Z5573,Z1801,Z1801⟩,⟨(R (R Z2776 u22 22) u38 38),Z6696,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3668,(R Z7585 u94 94),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2104 u42 42),(R Z5790 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6846 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z907 86),(R Z4978 u76 76),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2198,Z5828,Z2198,Z2198⟩,⟨(R u122 Z3112 122),Z6920,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4434 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1290,Z5137,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7125 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z460,(R (R Z4743 u72 72) u76 76),Z460,Z460⟩,⟨Z1490,(R Z5309 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2634 113),Z6472,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,Z7324,Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z4845 u72 72),Z680,Z680⟩,⟨Z1900,(R Z5640 u120 120),Z1900,Z1900⟩,⟨Z2860,Z6752,Z2860,Z2860⟩,⟨Z3746,(R Z7655 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4084 u36 36) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R (R Z5017 u36 36) u76 76),Z974,Z974⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5870 u120 120),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z6980,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z249,(R Z4566 u36 36),Z249,Z249⟩,⟨Z1328,Z5179,Z1328,Z1328⟩,⟨(R u49 Z2511 49),(R Z6196 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z7183 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4765 u72 72) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5485 u87 87) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2687,(R Z6540 u98 98),Z2687,Z2687⟩,⟨Z3574,(R (R Z7357 u98 98) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z721 u94 94),(R Z4882 u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5703,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2955 113),Z6776,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3799,(R Z7720 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1057 86),(R Z5043 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2343,(R Z5988 u94 94),Z2343,Z2343⟩,⟨(R u122 Z3215 122),Z7051,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4620 u38 38),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,(R (R Z5225 u36 36) u84 84),Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z6256 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,Z7230,Z3417,Z3417⟩⟩,⟨⟨Z567,(R (R Z4800 u72 72) u87 87),Z567,Z567⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5545 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2731 113),Z6616,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,(R Z7451 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4906 u76 76) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),(R (R Z5776 u36 36) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R Z6824 u108 108),Z3018,Z3018⟩,Z3860⟩⟩,⟨⟨⟨Z153,(R Z4238 u84 84),Z153,Z153⟩,⟨Z1236,(R Z5068 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2381 106),(R Z6064 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3253 127),Z7104,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4712 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R (R (R Z5274 u36 36) u84 84) u120 120),Z1410,Z1410⟩,⟨(R u113 Z2571 113),Z6340,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3467,(R Z7260 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z4821 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1813,(R Z5581 u120 120),Z1813,Z1813⟩,⟨Z2787,Z6715,Z2787,Z2787⟩,⟨Z3691,(R Z7595 u98 98),Z3691,Z3691⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4934 u76 76) u84 84) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u106 Z2110 106),(R Z5802 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,(R Z6874 u108 108),Z3071,Z3071⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3974 u72 72) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z5807 u38 38),Z2135,Z2135⟩,⟨(R Z3092 u58 58),Z6888,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4356 u87 87),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1260,(R Z5096 u87 87),Z1260,Z1260⟩,⟨(R u106 Z2387 106),Z6088,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),Z7110,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4722 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5283 u38 38) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),Z6416,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7283 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z646 79),(R Z4826 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5594,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u86 Z2799 86),Z6731,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3716,(R Z7634 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4046 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z4988 u76 76) u120 120),Z924,Z924⟩,⟨(R Z2236 u108 108),(R Z5836 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6930,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4462,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1299,(R Z5155 u36 36),Z1299,Z1299⟩,⟨Z2454,(R Z6152 u108 108),Z2454,Z2454⟩,⟨Z3318,(R Z7134 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z476,(R (R Z4749 u72 72) u76 76),Z476,Z476⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5428 u87 87) u120 120),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2654,(R (R Z6496 u94 94) u98 98),Z2654,Z2654⟩,⟨Z3540,(R Z7338 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z694,(R (R (R Z4865 u36 36) u72 72) u120 120),Z694,Z694⟩,⟨Z1918,(R Z5650 u120 120),Z1918,Z1918⟩,⟨Z2912,(R Z6759 u108 108),Z2912,Z2912⟩,⟨Z3761,(R Z7679 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,(R (R Z5023 u38 38) u76 76),Z985,Z985⟩,⟨Z2317,Z5902,Z2317,Z2317⟩,⟨Z3186,(R (R Z6996 u98 98) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4579 u36 36) u120 120),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,(R Z5184 u120 120),Z1341,Z1341⟩,⟨(R u49 Z2522 49),Z6220,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,(R Z7191 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4772 u72 72) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,(R (R Z5503 u87 87) u120 120),Z1659,Z1659⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6560 u98 98),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3589,Z7395,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z730 15),(R Z4893 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1980 40),(R (R Z5755 u36 36) u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u122 Z2995 122),Z6791,(R u122 Z2995 122),(R u122 Z2995 122)⟩,⟨Z3816,(R (R Z7736 u98 98) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4175,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5048 u76 76) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2351,(R Z6012 u108 108),Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R Z7063 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4674,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1392 u95 95),(R (R Z5237 u36 36) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2539 113),Z6280,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3436,Z7236,Z3436,Z3436⟩⟩,⟨⟨Z579,(R (R Z4808 u72 72) u87 87),Z579,Z579⟩,⟨(R Z1788 u36 36),(R Z5554 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6664,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7573 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z755 79),(R Z4916 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z2050 40),(R Z5781 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3037 63),(R Z6830 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3990 u72 72) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4969 u36 36) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u122 (R u106 Z2181 106) 122),(R Z5812 u38 38),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3096,Z6901,Z3096,Z3096⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4375,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1282,Z5111,Z1282,Z1282⟩,⟨(R u106 Z2393 106),Z6108,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3266 63),Z7115,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4734 u72 72) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1455,(R Z5299 u84 84),Z1455,Z1455⟩,⟨Z2619,Z6436,Z2619,Z2619⟩,⟨Z3506,Z7290,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z657 79),(R Z4832 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5615 u36 36),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z6737 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z7639 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4064 u76 76) u87 87),Z35,Z35⟩,⟨Z963,(R (R Z4999 u76 76) u120 120),Z963,Z963⟩,⟨Z2241,Z5859,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6960 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1310 u58 58),(R Z5161 u38 38),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6172,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨(R Z483 u42 42),(R Z4754 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1506,(R Z5450 u87 87),Z1506,Z1506⟩,⟨Z2665,(R (R Z6516 u94 94) u108 108),Z2665,Z2665⟩,⟨Z3557,(R (R Z7343 u94 94) u98 98),Z3557,Z3557⟩⟩,⟨⟨Z706,(R (R Z4870 u38 38) u72 72),Z706,Z706⟩,⟨Z1923,(R Z5671 u36 36),Z1923,Z1923⟩,⟨(R Z2935 u58 58),Z6764,(R Z2935 u58 58),(R Z2935 u58 58)⟩,⟨Z3765,(R (R Z7689 u94 94) u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4107 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z995 u24 24),(R (R Z5027 u38 38) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2329,Z5942,Z2329,Z2329⟩,⟨(R Z3200 u58 58),Z7040,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4604 u38 38),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1362,Z5189,Z1362,Z1362⟩,⟨(R u113 Z2527 113),Z6228,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z7216 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4778 u72 72) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5507 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z6580,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3602,Z7426,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z735 15),(R Z4897 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,(R (R Z5759 u36 36) u38 38),Z2015,Z2015⟩,⟨(R u122 (R u106 Z3003 106) 122),(R Z6813 u108 108),(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,⟨Z3827,(R (R Z7759 u98 98) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1121 86),(R Z5052 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6032,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3239 63),Z7070,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4688,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1397,(R Z5246 u84 84),Z1397,Z1397⟩,⟨(R u49 Z2544 49),Z6304,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R Z7243 u94 94) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z586,(R (R Z4812 u72 72) u87 87),Z586,Z586⟩,⟨Z1798,Z5560,Z1798,Z1798⟩,⟨Z2753,(R Z6684 u108 108),Z2753,Z2753⟩,⟨Z3663,(R (R Z7578 u94 94) u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z760 15),(R Z4920 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2095,(R Z5785 u36 36),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6837 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4012 u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z4975 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2192,Z5824,Z2192,Z2192⟩,⟨Z3106,(R Z6912 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z195 1),Z4406,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1287,(R Z5128 u36 36),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6124,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7120 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4739 u72 72) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1469,(R Z5306 u84 84),Z1469,Z1469⟩,⟨(R u113 Z2624 113),(R Z6456 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3514,Z7305,Z3514,Z3514⟩⟩,⟨⟨Z669,(R Z4836 u72 72),Z669,Z669⟩,⟨(R Z1894 u38 38),Z5628,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),Z6748,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R Z7648 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R (R Z5013 u36 36) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2261,(R Z5867 u120 120),Z2261,Z2261⟩,⟨(R u127 Z3162 127),(R Z6977 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4554 u36 36) u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,Z5168,Z1322,Z1322⟩,⟨(R (R Z2505 u104 104) u108 108),Z6188,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3327,(R Z7178 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z495 106),(R Z4762 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5477 u38 38) u87 87),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R Z2672 u36 36),(R Z6527 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3563,(R Z7350 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4875 u38 38) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1970,Z5697,Z1970,Z1970⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6769 u98 98),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3792,(R (R Z7695 u94 94) u98 98),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4113 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,(R (R Z5033 u76 76) u120 120),Z1038,Z1038⟩,⟨Z2340,Z5968,Z2340,Z2340⟩,⟨(R u122 Z3208 122),Z7045,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4612 u38 38) u120 120),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1369,(R (R Z5218 u84 84) u87 87),Z1369,Z1369⟩,⟨(R u113 Z2531 113),Z6248,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7227 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4782 u72 72) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5522 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2717 49),Z6596,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3620,(R Z7441 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4901 u72 72) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2024 u104 104),(R Z5766 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R u106 Z3010 106) 122),Z6820,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,⟨Z3854,(R Z7833 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4218 u38 38) u84 84),Z139,Z139⟩,⟨(R Z1153 u24 24),(R Z5056 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2376,Z6052,Z2376,Z2376⟩,⟨(R u127 Z3249 127),(R Z7096 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4704,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1404,(R (R Z5271 u36 36) u84 84),Z1404,Z1404⟩,⟨(R u49 Z2551 49),Z6320,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R (R Z7252 u98 98) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z591,(R (R Z4817 u38 38) u72 72),Z591,Z591⟩,⟨Z1808,(R Z5574 u120 120),Z1808,Z1808⟩,⟨(R (R Z2777 u22 22) u38 38),Z6704,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3670,(R Z7586 u94 94),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2105 u42 42),(R Z5791 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6851 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4030 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z914 u84 84),(R (R Z4981 u36 36) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2212,(R Z5832 u120 120),Z2212,Z2212⟩,⟨Z3115,(R Z6921 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z206 1),(R Z4436 u38 38),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1291,(R Z5151 u36 36),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7126 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z462,(R (R Z4745 u72 72) u76 76),Z462,Z462⟩,⟨Z1491,(R (R Z5310 u84 84) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R Z6476 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7329,Z3524,Z3524⟩⟩,⟨⟨Z688,(R (R (R Z4859 u36 36) u38 38) u72 72),Z688,Z688⟩,⟨Z1901,Z5641,Z1901,Z1901⟩,⟨(R u40 Z2862 40),(R Z6753 u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3756,Z7658,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4086 u38 38) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,(R (R (R Z5018 u36 36) u76 76) u120 120),Z978,Z978⟩,⟨Z2300,Z5871,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R Z6987 u94 94) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z258,(R Z4568 u36 36),Z258,Z258⟩,⟨(R u122 Z1329 122),(R Z5180 u120 120),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u49 Z2514 49),Z6200,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7184,Z3352,Z3352⟩⟩,⟨⟨(R Z506 u76 76),(R Z4767 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5495 u87 87),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2694 u120 120),(R Z6548 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3575,(R Z7359 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R Z722 u94 94),(R Z4889 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1975 u98 98),Z5704,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2956 113),Z6777,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3800,(R (R Z7723 u94 94) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4156 u38 38),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1058 86),(R (R Z5044 u76 76) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2344,(R Z5992 u98 98),Z2344,Z2344⟩,⟨(R u122 Z3220 122),Z7055,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R (R Z5226 u38 38) u84 84),Z1376,Z1376⟩,⟨(R u113 Z2535 113),Z6260,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7232,Z3418,Z3418⟩⟩,⟨⟨Z569,(R (R (R Z4803 u36 36) u72 72) u87 87),Z569,Z569⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5546 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2732 113),Z6620,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R Z7479 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),(R Z4907 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,(R Z5777 u36 36),Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6825,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3861⟩⟩,⟨⟨⟨Z158,(R (R Z4242 u84 84) u120 120),Z158,Z158⟩,⟨Z1247,(R Z5069 u84 84),Z1247,Z1247⟩,⟨Z2383,Z6068,Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z7105,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4714,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,(R (R Z5275 u36 36) u84 84),Z1414,Z1414⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6404,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3488,(R Z7267 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z630 15),(R Z4822 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1814,Z5582,Z1814,Z1814⟩,⟨(R u86 Z2788 86),Z6719,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3697,Z7609,Z3697,Z3697⟩⟩,⟨⟨Z811,(R (R Z4935 u76 76) u84 84),Z811,Z811⟩,⟨(R u106 Z2112 106),(R Z5803 u38 38),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3079,(R Z6875 u108 108),Z3079,Z3079⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3976 u72 72) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4964 u76 76) u87 87),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R (R Z5808 u38 38) u120 120),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R Z3093 u58 58),Z6889,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4358 u87 87) u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1262,(R Z5098 u87 87),Z1262,Z1262⟩,⟨Z2390,Z6092,Z2390,Z2390⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7112,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4724 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5288 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6420,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7284 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4828 u36 36) u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5611 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2800 u120 120),Z6732,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3722,(R Z7635 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,(R Z4989 u76 76),Z925,Z925⟩,⟨(R Z2237 u108 108),Z5853,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6934,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4464,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1300,(R Z5156 u36 36),Z1300,Z1300⟩,⟨(R u40 Z2465 40),Z6156,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3320,(R Z7135 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z480,(R (R Z4750 u72 72) u76 76),Z480,Z480⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5439 u87 87),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2656,(R Z6500 u94 94),Z2656,Z2656⟩,⟨Z3542,Z7339,Z3542,Z3542⟩⟩,⟨⟨Z695,(R (R Z4866 u36 36) u72 72),Z695,Z695⟩,⟨Z1919,(R Z5651 u120 120),Z1919,Z1919⟩,⟨(R u49 Z2926 49),Z6760,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3762,(R Z7680 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4104 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R (R Z5024 u38 38) u76 76),Z986,Z986⟩,⟨Z2318,(R Z5910 u94 94),Z2318,Z2318⟩,⟨Z3197,(R Z6998 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4584 u36 36),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨(R u49 Z2524 49),Z6223,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7197 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4774 u36 36) u72 72) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5504 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6563 u98 98),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3593,Z7411,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z731 15),(R Z4894 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1983 40),(R (R Z5756 u36 36) u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u122 (R u106 Z2997 106) 122),Z6806,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩,⟨Z3817,(R (R Z7743 u98 98) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5049 u76 76),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2352,Z6016,Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z7065,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4678,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1393 u95 95),(R Z5243 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2540 113),Z6284,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R (R Z7238 u94 94) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z580,(R (R Z4809 u72 72) u87 87),Z580,Z580⟩,⟨(R Z1789 u36 36),(R Z5555 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6668,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,Z7574,Z3647,Z3647⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4917 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5782 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z3045 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z4970 u38 38) u76 76),Z864,Z864⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5813 u38 38),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R Z3097 u58 58),Z6905,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4384 u36 36),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1283,(R Z5112 u120 120),Z1283,Z1283⟩,⟨Z2394,Z6112,Z2394,Z2394⟩,⟨(R u63 Z3267 63),Z7116,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4736 u72 72) u76 76) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1456,(R Z5301 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2621 113),Z6440,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3508,Z7294,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z658 79),(R Z4833 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R Z5621 u38 38),Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z6738 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3735,(R Z7640 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4066 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5000 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2248,(R Z5860 u120 120),Z2248,Z2248⟩,⟨(R u127 Z3152 127),(R Z6971 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1311 u58 58),(R (R Z5162 u38 38) u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6176,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3324,Z7175,Z3324,Z3324⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4758 u36 36) u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,(R (R Z5469 u36 36) u87 87),Z1507,Z1507⟩,⟨(R Z2668 u36 36),(R Z6520 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3559,(R Z7345 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z708,(R (R Z4872 u38 38) u72 72),Z708,Z708⟩,⟨Z1958,(R Z5679 u38 38),Z1958,Z1958⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6766,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3767,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4108 u76 76),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z996 u24 24),(R Z5030 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2331,Z5956,Z2331,Z2331⟩,⟨Z3201,Z7041,Z3201,Z3201⟩⟩,⟨⟨(R u86 Z290 86),(R Z4605 u38 38),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1363,(R Z5190 u120 120),Z1363,Z1363⟩,⟨(R u113 Z2528 113),Z6236,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R Z7217 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4779 u72 72) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5511 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6584 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3603,(R Z7429 u108 108),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4898 u72 72) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2016,(R Z5762 u36 36),Z2016,Z2016⟩,⟨(R u122 (R u106 Z3005 106) 122),Z6815,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,⟨Z3828,(R (R Z7760 u98 98) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5053 u76 76),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6036,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R Z7071 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4694,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1398,(R (R Z5248 u36 36) u84 84),Z1398,Z1398⟩,⟨(R u49 Z2545 49),(R Z6308 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R Z7244 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z588,(R Z4813 u72 72),Z588,Z588⟩,⟨Z1799,Z5562,Z1799,Z1799⟩,⟨(R Z2774 u38 38),Z6692,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3665,(R (R Z7583 u94 94) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4923 u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2096,(R (R Z5786 u36 36) u120 120),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R Z6843 u98 98) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u38 38) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,(R (R Z4976 u76 76) u120 120),Z888,Z888⟩,⟨Z2193,(R Z5825 u120 120),Z2193,Z2193⟩,⟨(R u122 Z3108 122),Z6914,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4410 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1288,Z5134,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6125 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7122 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z455,(R (R (R Z4741 u36 36) u72 72) u76 76),Z455,Z455⟩,⟨Z1470,(R (R Z5307 u84 84) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2632 113),Z6460,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3515,(R Z7321 u94 94),Z3515,Z3515⟩⟩,⟨⟨Z671,(R Z4837 u72 72),Z671,Z671⟩,⟨(R Z1896 u38 38),(R Z5629 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),Z6749,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R Z7649 u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4076 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,(R (R Z5015 u36 36) u76 76),Z972,Z972⟩,⟨(R (R Z2264 u36 36) u42 42),Z5868,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),Z6978,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z244,(R (R Z4556 u36 36) u38 38),Z244,Z244⟩,⟨(R u122 Z1323 122),(R Z5169 u120 120),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u49 Z2509 49),(R Z6189 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7180,Z3328,Z3328⟩⟩,⟨⟨(R u106 Z503 106),(R Z4763 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5478 u38 38) u87 87) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u36 36),(R Z6528 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3564,(R Z7351 u94 94),Z3564,Z3564⟩⟩,⟨⟨Z719,(R Z4877 u72 72),Z719,Z719⟩,⟨(R (R Z1971 u98 98) u104 104),Z5700,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2952 113),(R Z6774 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,(R Z7702 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4116 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z5034 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2341,Z5980,Z2341,Z2341⟩,⟨(R u122 Z3209 122),(R Z7048 u108 108),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4614 u38 38),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R Z5222 u84 84),Z1370,Z1370⟩,⟨(R u113 Z2532 113),(R Z6249 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z7228 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4783 u72 72) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5528,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R Z7448 u98 98) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4902 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2025 u104 104),(R Z5774 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R u106 Z3011 106) 122),Z6821,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,⟨Z3858,(R Z7844 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R Z4230 u84 84),Z141,Z141⟩,⟨(R Z1154 u24 24),(R Z5059 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2379 106),Z6056,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3250 127),(R Z7097 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4708,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1408,(R (R Z5272 u36 36) u84 84),Z1408,Z1408⟩,⟨(R u113 Z2568 113),Z6328,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,(R Z7254 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z618,(R Z4818 u72 72),Z618,Z618⟩,⟨Z1810,Z5577,Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),Z6713,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3684,(R (R Z7592 u98 98) u108 108),Z3684,Z3684⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4931 u76 76) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2107 u42 42),(R Z5792 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6858 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4982 u38 38) u76 76),Z917,Z917⟩,⟨Z2214,Z5833,Z2214,Z2214⟩,⟨(R Z3122 u108 108),(R Z6922 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z211 1),Z4454,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1293,(R Z5152 u36 36),Z1293,Z1293⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7128 u98 98),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z465,(R (R Z4746 u72 72) u76 76),Z465,Z465⟩,⟨Z1492,(R (R Z5311 u84 84) u120 120),Z1492,Z1492⟩,⟨(R u113 Z2636 113),Z6480,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7330,Z3525,Z3525⟩⟩,⟨⟨Z689,(R (R Z4860 u36 36) u72 72),Z689,Z689⟩,⟨Z1905,Z5643,Z1905,Z1905⟩,⟨(R u40 Z2871 40),(R Z6754 u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3758,(R Z7662 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4088 u38 38) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R Z5019 u36 36) u76 76),Z979,Z979⟩,⟨Z2301,(R Z5872 u120 120),Z2301,Z2301⟩,⟨Z3175,(R Z6989 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z268 u22 22),(R Z4572 u36 36),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u122 Z1330 122),Z5181,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u49 Z2515 49),Z6204,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,Z7185,Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R (R Z4769 u72 72) u84 84) u87 87),Z512,Z512⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5496 u87 87) u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z6552 u98 98) u108 108),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3577,(R Z7360 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R Z723 u94 94),(R Z4890 u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5705 u120 120),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2958 113),Z6781,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3810,(R (R Z7724 u94 94) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u87 87),(R Z5045 u76 76),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R Z3227 u94 94),Z7056,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4634,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1388 u95 95),(R Z5227 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2536 113),Z6264,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7233 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z575,(R (R (R Z4804 u38 38) u72 72) u87 87),Z575,Z575⟩,⟨Z1765,(R Z5547 u36 36),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6624,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R Z7480 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4911 u36 36) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z2038 40),(R Z5778 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3025 63),Z6826,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3863⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4246 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1248,(R (R Z5070 u84 84) u120 120),Z1248,Z1248⟩,⟨Z2384,Z6072,Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z7107 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4716,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1421 96),(R (R Z5276 u36 36) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6405 u94 94),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3489,Z7269,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4823 u72 72) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨(R u86 Z2789 86),(R Z6720 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3701,(R Z7623 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4936 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2113 106),(R (R Z5804 u38 38) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3081,Z6878,Z3081,Z3081⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27212 ok27212)
