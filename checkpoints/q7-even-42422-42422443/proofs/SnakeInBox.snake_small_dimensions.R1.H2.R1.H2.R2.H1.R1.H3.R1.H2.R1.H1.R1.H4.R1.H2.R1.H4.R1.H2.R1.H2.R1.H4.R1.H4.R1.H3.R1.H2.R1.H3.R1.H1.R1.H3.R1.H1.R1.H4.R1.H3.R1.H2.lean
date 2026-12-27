import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s20413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117661435084824) (lf 90117) (lf 90117)) (node (lf 102816619602099) (lf 1135020364117164104) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 7305712375291212873748) (lf 68725718605853) (lf 68725718605853)) (lf 3260741)) (node (node (lf 1206980094170578948) (lf 1008918477186793500) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 137451705688218) (lf 7785406476) (lf 137451705688218) (lf 137451705688218)) (node (lf 1974503) (lf 101160438956088) (lf 1974503) (lf 1974503)) (lf 864770297587589136)) (node (node (lf 14429642887) (lf 1008919572671741992) (lf 14429642887) (lf 14429642887)) (node (lf 12101460469257547055112) (lf 120952655151184) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1777849) (lf 6641530507245635469328)) (node (node (lf 1237135) (lf 918839889314185270) (lf 1237135) (lf 1237135)) (node (lf 7852499027) (lf 74774575808520) (lf 7852499027) (lf 7852499027)) (lf 17248952545) (lf 9298167898639304491024))) (node (node (node (lf 1409359877) (lf 837755296490520604) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299827) (lf 981902380201885782) (lf 64325524299827) (lf 64325524299827)) (node (lf 1135030266232520860) (lf 81371108704276) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3244369)) (node (node (lf 13892968591) (lf 112161863352360) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 882810541465698342) (lf 516143) (lf 516143)) (node (lf 7584211047) (lf 990893079265935416) (lf 7584211047) (lf 7584211047)) (lf 105557411561507)) (node (node (lf 6107144219) (lf 864786790799114286) (lf 6107144219) (lf 6107144219)) (node (lf 8634004080183119200394) (lf 120954064461916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072701) (lf 1134986279256391696)) (node (node (lf 15100813469) (lf 9298023806540972556346) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038939215151126) (lf 74774039101448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490065) (lf 4832165912))) (node (node (node (lf 10134560903) (lf 918833290499489820) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407757334) (lf 9298167932724164952142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095471648) (lf 972858891157831700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3473761)) (node (node (lf 10403094675) (lf 112162400288808) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 945860937456959544) (lf 581699) (lf 581699)) (node (lf 1657395039200706640) (lf 120952453726268) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 981890277923356707)) (node (node (lf 51131384569869) (lf 864790089333997620) (lf 51131384569869) (lf 51131384569869)) (node (lf 999912930287337614) (lf 8117233999950018412552) (lf 999912930287337614) (lf 999912930287337614)) (lf 1056863) (lf 918836588229115920)) (node (node (lf 127005875298439) (lf 981890277923422272) (lf 127005875298439) (lf 127005875298439)) (node (lf 5973401673) (lf 81369229328396) (lf 5973401673) (lf 5973401673)) (lf 3326247) (lf 927840484519739416))) (node (node (node (lf 79174032212100) (lf 864776895194464284) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737953542169) (lf 882780300131205128) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 828760191998033970) (lf 1990851) (lf 1990851)) (lf 3539313)) (node (node (lf 83417800140907063963435012) (lf 981890277923356712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023109831) (lf 945863680263340100) (lf 127008023109831) (lf 127008023109831)) (node (lf 13724936101522781798452) (lf 945864778902536262) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1008926176385433690)) (node (node (lf 221207) (lf 1008918478797406260) (lf 221207) (lf 221207)) (node (lf 12396716473473078722576) (lf 828737102253850632) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2023615) (lf 927853683088670736)) (node (node (lf 1581231) (lf 8265123235300205346880) (lf 1581231) (lf 1581231)) (node (lf 138003542139083) (lf 108857020432396) (lf 138003542139083) (lf 138003542139083)) (lf 3359031) (lf 1135009369000722456)))) (node (node (node (node (lf 1106053) (lf 138552156323864) (lf 1106053) (lf 1106053)) (node (lf 133603213615283) (lf 1135024762163740744) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389369885) (lf 7969795161945964691476) (lf 8389369885) (lf 8389369885)) (lf 3424585)) (node (node (lf 1140973575) (lf 8043708243428550230044) (lf 1140973575) (lf 1140973575)) (node (lf 33539064504349) (lf 882786897200971796) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315742763) (lf 101162854875192) (lf 7315742763) (lf 7315742763)) (lf 1080971122617221136)) (node (node (lf 48929945346069) (lf 1008923970718318632) (lf 48929945346069) (lf 48929945346069)) (node (lf 12175328513094792527882) (lf 12818743376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8389615675) (lf 918820095554453520)) (node (node (lf 2214830105) (lf 112162400436278) (lf 2214830105) (lf 2214830105)) (node (lf 7852417045) (lf 7969876220142187741192) (lf 7852417045) (lf 7852417045)) (lf 3227907) (lf 837755296490422296))) (node (node (node (lf 4630683653) (lf 927827290380107804) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 1008926176989413466) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 882786896194338836) (lf 794719) (lf 794719)) (lf 3424599)) (node (node (lf 10035389073414974177288) (lf 819754091852234792) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564847) (lf 107764957872170) (lf 1564847) (lf 1564847)) (node (lf 16175194347) (lf 945857084602859576) (lf 16175194347) (lf 16175194347)) (lf 13690535971)) (node (node (lf 12550643867) (lf 9298023799943902789678) (lf 12550643867) (lf 12550643867)) (node (lf 120960038027460) (lf 882780298318807048) (lf 120960038027460) (lf 120960038027460)) (lf 68726792364093) (lf 7084360451406527102992)) (node (node (lf 1008911880453062800) (lf 1135009369000837178) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311441748119) (lf 945830695786921992) (lf 119311441748119) (lf 119311441748119)) (lf 3408153) (lf 119852807553048))) (node (node (node (lf 13355835527) (lf 8855247889082935050268) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 9298140915524447191126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942040) (lf 828753594928267302) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162467)) (node (node (lf 14161207443) (lf 1135007169977434152) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 105015709433912) (lf 1663171) (lf 1663171)) (node (lf 7852679251) (lf 891820483728162884) (lf 7852679251) (lf 7852679251)) (lf 1080971125838446656)) (node (node (lf 85837127663781805736230924) (lf 8043645206227906461748) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 53331750412361) (lf 828737101985300488) (lf 53331750412361) (lf 53331750412361)) (lf 115457138689183988937637950) (lf 918839886764048400)) (node (node (lf 126456052375686) (lf 927853686309896256) (lf 126456052375686) (lf 126456052375686)) (node (lf 6510288921) (lf 91264834125836) (lf 6510288921) (lf 6510288921)) (lf 3506473) (lf 1135006070465789976))) (node (node (node (lf 9664798854) (lf 8265006121918684200988) (lf 9664798854) (lf 9664798854)) (node (lf 12416639157) (lf 990866691188293640) (lf 12416639157) (lf 12416639157)) (node (lf 7852564549) (lf 972875381952970802) (lf 7852564549) (lf 7852564549)) (lf 3342709)) (node (node (lf 85771907383428) (lf 13690798120) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575395639430) (lf 107764958199876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023655) (lf 990910671452045392) (lf 2023655) (lf 2023655)) (lf 810727101253746704)) (node (node (lf 516119) (lf 9298086853637220974644) (lf 516119) (lf 516119)) (node (lf 7718264915) (lf 828737103596027912) (lf 7718264915) (lf 7718264915)) (lf 8658067553) (lf 1080976070419546128)) (node (node (lf 16174669969) (lf 9298167925027583557696) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855771) (lf 7785283596) (lf 138003407855771) (lf 138003407855771)) (lf 3326269) (lf 981890277923356696)))) (node (node (node (node (lf 1138823) (lf 1080977167783411736) (lf 1138823) (lf 1138823)) (node (lf 1089971177462849682) (lf 1080987063388209224) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 139103053766861) (lf 7231952420594004721684) (lf 139103053766861) (lf 139103053766861)) (lf 3244363)) (node (node (lf 9731956875) (lf 8265123215508996046876) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311925) (lf 972882532805312532) (lf 68723839311925) (lf 68723839311925)) (node (lf 137454927306954) (lf 7969876246530466807864) (lf 137454927306954) (lf 137454927306954)) (lf 13086818328)) (node (node (lf 48932092846089) (lf 1080987063388209192) (lf 48932092846089) (lf 48932092846089)) (node (lf 113813212455051) (lf 990907373118521426) (lf 113813212455051) (lf 113813212455051)) (lf 16980599003) (lf 837748699420753936)) (node (node (lf 2214797329) (lf 1135007169977581622) (lf 2214797329) (lf 2214797329)) (node (lf 7852466245) (lf 891787498379329544) (lf 7852466245) (lf 7852466245)) (lf 3211529) (lf 1008892084880637976))) (node (node (node (lf 1220741) (lf 6641611578635998052380) (lf 1220741) (lf 1220741)) (node (lf 11363716799950966136852) (lf 1135030265090900064) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1843423) (lf 882786898073387028) (lf 1843423) (lf 1843423)) (lf 3391835)) (node (node (lf 9731956873) (lf 112162266054696) (lf 9731956873) (lf 9731956873)) (node (lf 11806208975238779568160) (lf 7785406506) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943823) (lf 990893080876646456) (lf 16040943823) (lf 16040943823)) (lf 123151745089571)) (node (node (lf 14698373275) (lf 1135002771931070510) (lf 14698373275) (lf 14698373275)) (node (lf 14765629636) (lf 666607514460258312) (lf 14765629636) (lf 14765629636)) (lf 17181942010) (lf 7896017190651223769104)) (node (node (lf 1482885) (lf 1080976073238118458) (lf 1482885) (lf 1482885)) (node (lf 135804116066455) (lf 972852294088065032) (lf 135804116066455) (lf 135804116066455)) (lf 3522841) (lf 810743593928343576))) (node (node (node (lf 1122313) (lf 918834390011133980) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 9298240000213807661152) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 101159096746026) (lf 876645) (lf 876645)) (lf 3260781)) (node (node (lf 1220629) (lf 927843783054671912) (lf 1220629) (lf 1220629)) (node (lf 11953940559313576148996) (lf 6375997500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7718199347) (lf 107759924805700) (lf 7718199347) (lf 7718199347)) (lf 119859854393416)) (node (node (lf 990879889489084564) (lf 112162266218548) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 53331750412305) (lf 972852292208640008) (lf 53331750412305) (lf 53331750412305)) (lf 2105567) (lf 8265006115321614434320)) (node (node (lf 10994736874783047434250) (lf 1080976073640771648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15034163414) (lf 97864319909900) (lf 15034163414) (lf 15034163414)) (lf 3309867) (lf 112162400288792))) (node (node (node (lf 5033271307) (lf 927827290380369948) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 74774576095240) (lf 1531963) (lf 1531963)) (node (lf 2023655) (lf 882803391284674610) (lf 2023655) (lf 2023655)) (lf 3219847)) (node (node (lf 1237015) (lf 131948912115752) (lf 1237015) (lf 1237015)) (node (lf 48933703852103) (lf 945864779774967878) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577880247) (lf 7785513040) (lf 16577880247) (lf 16577880247)) (lf 112159849906192)) (node (node (lf 1319063) (lf 9298140896832749518900) (lf 1319063) (lf 1319063)) (node (lf 981902380672499858) (lf 828737106011947016) (lf 981902380672499858) (lf 981902380672499858)) (lf 8657838145) (lf 8265069165716397735952)) (node (node (lf 16174817425) (lf 119860458373192) (lf 16174817425) (lf 16174817425)) (node (lf 9224371956933029609626) (lf 81367887331348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440961) (lf 13690798104)))) (node (node (node (node (lf 1597579) (lf 1080987063388209176) (lf 1597579) (lf 1597579)) (node (lf 33538930286643) (lf 981897982155374670) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709890863261) (lf 828743703081713684) (lf 123709890863261) (lf 123709890863261)) (lf 3440975)) (node (node (lf 11745222795) (lf 9298239962830412316700) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 105014500868134) (lf 1564735) (lf 1564735)) (node (lf 1639378441600868458) (lf 7969885253729721565240) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 85764591607836)) (node (node (lf 84628054252196339615170568) (lf 8264952088618760306734) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 129207314800843) (lf 118760074477656) (lf 129207314800843) (lf 129207314800843)) (lf 16846250203) (lf 927820693310341136)) (node (node (lf 6509830161) (lf 918839889582620730) (lf 6509830161) (lf 6509830161)) (node (lf 6241689621) (lf 7969903241739952013320) (lf 6241689621) (lf 6241689621)) (lf 3326221) (lf 98959536488472))) (node (node (node (lf 2617319431) (lf 9297942725255005323292) (lf 2617319431) (lf 2617319431)) (node (lf 101167217918100) (lf 8855401038958056620110) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843297) (lf 7969939277134040809492) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 3422724115) (lf 1135006070465789992) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 97864320278578) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974385) (lf 945863679390810172) (lf 1974385) (lf 1974385)) (lf 107214598111286)) (node (node (lf 18143888187405) (lf 7084387492795500675124) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644900102929432590) (lf 7231790284410349322248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17181941980) (lf 9297969740255699828752)) (node (node (lf 56628003282983) (lf 9298239979323086733370) (lf 56628003282983) (lf 56628003282983)) (node (lf 9076798002144061472918) (lf 801722100888010764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490077) (lf 837768490630152216))) (node (node (node (lf 40133852274697) (lf 918836589034422300) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953558569) (lf 120959097626716) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 107757508788266) (lf 1990887) (lf 1990887)) (lf 3375473)) (node (node (lf 1946361877) (lf 105557948629032) (lf 1946361877) (lf 1946361877)) (node (lf 1630279) (lf 7785406524) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 972885278900027460) (lf 16846315699) (lf 16846315699)) (lf 1008919579315667022)) (node (node (lf 270363) (lf 1080962874132201524) (lf 270363) (lf 270363)) (node (lf 62127843385361) (lf 7231925392399170682888) (lf 62127843385361) (lf 62127843385361)) (lf 2056415) (lf 927820693310603280)) (node (node (lf 61026049810471) (lf 8855365002464456196160) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 101162317971468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162419) (lf 1135007169977434136))) (node (node (node (lf 111061010333835) (lf 1134992876326420508) (lf 111061010333835) (lf 111061010333835)) (node (lf 138001260109979) (lf 115455096930316) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 972875383832248370) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 5838921751) (lf 123158993305640) (lf 5838921751) (lf 5838921751)) (node (lf 44535120437257) (lf 108859436556358) (lf 44535120437257) (lf 44535120437257)) (lf 2023641) (lf 1008885487810838544)) (node (node (lf 1269911) (lf 7084387493895012302902) (lf 1269911) (lf 1269911)) (node (lf 5973368901) (lf 74772159889416) (lf 5973368901) (lf 5973368901)) (lf 17249050817) (lf 8265123208911926280208)) (node (node (lf 92484965266054652776169490) (lf 963883575726948424) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725987057755) (lf 81371645427732) (lf 68725987057755) (lf 68725987057755)) (lf 3547567) (lf 123151745351704))))) (node (node (node (node (node (lf 155659) (lf 119860458373144) (lf 155659) (lf 155659)) (node (lf 100617462112403) (lf 981902372551442504) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389402717) (lf 7453286327881157722132) (lf 8389402717) (lf 8389402717)) (lf 3293509)) (node (node (lf 1206980094371930116) (lf 1080976071224852508) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35738222026805) (lf 860278798225293332) (lf 35738222026805) (lf 35738222026805)) (node (lf 1966310) (lf 972878680487854136) (lf 1966310) (lf 1966310)) (lf 864770297789153296)) (node (node (lf 14429905047) (lf 1080977167783411752) (lf 14429905047) (lf 14429905047)) (node (lf 12101460473106039095304) (lf 122610311200848) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 140753998905528) (lf 6862891436130552741904)) (node (node (lf 1564823) (lf 8265006136212335362102) (lf 1564823) (lf 1564823)) (node (lf 6241804309) (lf 7305793433487435923464) (lf 6241804309) (lf 6241804309)) (lf 17248821441) (lf 85764591550488))) (node (node (node (lf 4630585349) (lf 864776894657396764) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 1008923977966157910) (lf 64324987412501) (lf 64324987412501)) (node (lf 1135028616763637916) (lf 81371645575188) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3342673)) (node (node (lf 1187857) (lf 927837185984806952) (lf 1187857) (lf 1187857)) (node (lf 1581247) (lf 105014501408806) (lf 1581247) (lf 1581247)) (node (lf 7584211023) (lf 101162318168120) (lf 7584211023) (lf 7584211023)) (lf 105557613084712)) (node (node (lf 6107389979) (lf 918839888777314350) (lf 6107389979) (lf 6107389979)) (node (lf 8634058123378647646346) (lf 7785513055) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727329366109) (lf 6641611572038928285712)) (node (node (lf 12953329809) (lf 112162668871738) (lf 12953329809) (lf 12953329809)) (node (lf 103367511432038939215052822) (lf 74774575972360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522833) (lf 13690535960))) (node (node (node (lf 11208302727) (lf 7600869292068403839004) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957911) (lf 9298239990318203011150) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471083827036192) (lf 990873289667346452) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3490145)) (node (node (lf 12013707411) (lf 927841584031383592) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 945857083193573432) (lf 614467) (lf 614467)) (node (lf 1974511) (lf 7785283644) (lf 1974511) (lf 1974511)) (lf 981890277923381312)) (node (node (lf 85837127663781805736280084) (lf 918839889179967540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1071978770998050958) (lf 666607519426314248) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1007735) (lf 8264979093723850162192)) (node (node (lf 100067236438150) (lf 1008911876090298432) (lf 100067236438150) (lf 100067236438150)) (node (lf 5973401625) (lf 945837291111350284) (lf 5973401625) (lf 5973401625)) (lf 3375401) (lf 981883680853491736))) (node (node (node (lf 79174032212100) (lf 918839887569354780) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638497305) (lf 891787499385962504) (lf 31339638497305) (lf 31339638497305)) (node (lf 133056612319426) (lf 828760195756130354) (lf 133056612319426) (lf 133056612319426)) (lf 3178869)) (node (node (lf 99516339626131) (lf 1008911876090232872) (lf 99516339626131) (lf 99516339626131)) (node (lf 1035945575865442498) (lf 972885278027612228) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2023543) (lf 972886377069412422) (lf 2023543) (lf 2023543)) (lf 1080987068958376032)) (node (node (lf 221199) (lf 1080976072835465268) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 7231952413996934955016) (lf 1728595) (lf 1728595)) (lf 1958079) (lf 963882480107700240)) (node (node (lf 1433745) (lf 8855419045659984740416) (lf 1433745) (lf 1433745)) (node (lf 121510733373595) (lf 115454224498700) (lf 121510733373595) (lf 121510733373595)) (lf 3424567) (lf 105557948629016)))) (node (node (node (node (lf 1138821) (lf 963883575726948376) (lf 1138821) (lf 1138821)) (node (lf 133603213631667) (lf 1008926169741606984) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890977997) (lf 8117369114535909539860) (lf 123709890977997) (lf 123709890977997)) (lf 3457353)) (node (node (lf 3154255887) (lf 8265069172313467502620) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860085) (lf 891794096455729172) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181262891) (lf 7305793459875714990136) (lf 7181262891) (lf 7181262891)) (lf 13086556184)) (node (node (lf 31337759285257) (lf 1080981565829988392) (lf 31337759285257) (lf 31337759285257)) (node (lf 12175328519691862294538) (lf 7785406544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8255135803) (lf 8043483056850111528976)) (node (node (lf 2214830097) (lf 963870381587365942) (lf 2214830097) (lf 2214830097)) (node (lf 6241853509) (lf 8117450172732132589576) (lf 6241853509) (lf 6241853509)) (lf 3285391) (lf 864776894657298456))) (node (node (node (lf 10000343173) (lf 1008892084880736284) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299797) (lf 1080983771027472474) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 7748515297854340235284) (lf 778331) (lf 778331)) (lf 3473751)) (node (node (lf 10035389081661512728588) (lf 837768490630152232) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1581121) (lf 6375997482) (lf 1581121) (lf 1581121)) (node (lf 16175194343) (lf 972878681830260792) (lf 16175194343) (lf 16175194343)) (lf 13690757160)) (node (node (lf 14698127515) (lf 112161863565358) (lf 14698127515) (lf 14698127515)) (node (lf 13758972100) (lf 74772159496200) (lf 13758972100) (lf 13758972100)) (lf 114852675792889672658288700) (lf 810727102596153360)) (node (node (lf 319523) (lf 963882482926272570) (lf 319523) (lf 319523)) (node (lf 135804250415303) (lf 945830696323792904) (lf 135804250415303) (lf 135804250415303)) (lf 3424537) (lf 123151745089560))) (node (node (node (lf 11208417415) (lf 9297969746852769595420) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9445746397716005191840) (lf 891803991053746214) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309923)) (node (node (lf 12013756563) (lf 864793387331960872) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 107764957872188) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 7969885260326791331908) (lf 7852679219) (lf 7852679219)) (lf 1135014321366990912)) (node (node (lf 121506572230805) (lf 8265006135112823734324) (lf 121506572230805) (lf 121506572230805)) (node (lf 62127843434569) (lf 74770817564680) (lf 62127843434569) (lf 62127843434569)) (lf 2105595) (lf 7600923328666862616592)) (node (node (lf 31338833174537) (lf 963882483328925760) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973286937) (lf 107756703268876) (lf 5973286937) (lf 5973286937)) (lf 3162411) (lf 837769590141796376))) (node (node (node (lf 9664798852) (lf 8855301932278463594524) (lf 9664798852) (lf 9664798852)) (node (lf 12953526455) (lf 1004423672310235144) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 97864319991858) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 98966516703378) (lf 113254932742184) (lf 98966516703378) (lf 98966516703378)) (node (lf 44535120453701) (lf 107759388057668) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023639) (lf 118755041149008) (lf 2023639) (lf 2023639)) (lf 837748699420622864)) (node (node (lf 778263) (lf 8043744285419708792884) (lf 778263) (lf 778263)) (node (lf 133605361377491) (lf 7748461248061741924360) (lf 133605361377491) (lf 133605361377491)) (lf 8658067521) (lf 1135019265948090384)) (node (node (lf 1581201) (lf 9298239982621621616704) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675210) (lf 115456506216460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935) (lf 1008911876090232856)))) (node (node (node (node (lf 1204359) (lf 981902372551442456) (lf 1204359) (lf 1204359)) (node (lf 1089973376486105234) (lf 1135030259721961544) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 121510733389981) (lf 828743700665794580) (lf 121510733389981) (lf 121510733389981)) (lf 3293515)) (node (node (lf 9731956871) (lf 9298140883638609985564) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311901) (lf 972858889748545556) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930667) (lf 882806689282687032) (lf 68727060930667) (lf 68727060930667)) (lf 113262784528408)) (node (node (lf 84626873552489231146975240) (lf 1135030259721961512) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 129207314784459) (lf 115455969452114) (lf 129207314784459) (lf 129207314784459)) (lf 16980598971) (lf 864770297587630096)) (node (node (lf 4362346521) (lf 7896134305132256542774) (lf 4362346521) (lf 4362346521)) (node (lf 5973254165) (lf 7748524298456525225992) (lf 5973254165) (lf 5973254165)) (lf 3178765) (lf 1080949679992307736))) (node (node (node (lf 13221666949) (lf 6862972507520915324956) (lf 13221666949) (lf 13221666949)) (node (lf 12416622771) (lf 1135039061183922288) (lf 12416622771) (lf 12416622771)) (node (lf 1827035) (lf 882786898610257940) (lf 1827035) (lf 1827035)) (lf 3473755)) (node (node (lf 10805715081) (lf 927840484519739432) (lf 10805715081) (lf 10805715081)) (node (lf 11806492703664705601592) (lf 882810542271004722) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911055) (lf 101162855268408) (lf 16040911055) (lf 16040911055)) (lf 123151745310760)) (node (node (lf 8043618171440365453450) (lf 8265123225404600696878) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1695823) (lf 6567707497755597504520) (lf 1695823) (lf 1695823)) (lf 140754468946140) (lf 8043591143241168617488)) (node (node (lf 1474692) (lf 1135019268766662714) (lf 1474692) (lf 1474692)) (node (lf 9076798002144061571270) (lf 990866692597579784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391773) (lf 864786790262095896))) (node (node (node (lf 13745036271623) (lf 9297978754052024352796) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737953558581) (lf 105013293342740) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 101160438923306) (lf 942187) (lf 942187)) (lf 3309933)) (node (node (lf 15944596496403) (lf 1008908577555300392) (lf 15944596496403) (lf 15944596496403)) (node (lf 13691822274) (lf 115455096930364) (lf 13691822274) (lf 13691822274)) (node (lf 16577880275) (lf 7969939303522319876164) (lf 16577880275) (lf 16577880275)) (lf 123158389325896)) (node (node (lf 120957017759898) (lf 927840484519903284) (lf 120957017759898) (lf 120957017759898)) (node (lf 62127843434513) (lf 74774575661064) (lf 62127843434513) (lf 62127843434513)) (lf 2105535) (lf 8855301925681393827856)) (node (node (lf 10994736881380117200906) (lf 1135019269169315904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 101159096745996) (lf 1794139) (lf 1794139)) (lf 3326251) (lf 981884780365135896))) (node (node (node (lf 5033517067) (lf 981870486714122268) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 105014500835340) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892551) (lf 891810590539431986) (lf 1892551) (lf 1892551)) (lf 3391869)) (node (node (lf 3691192343) (lf 138546787188776) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453641) (lf 972886377539240006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781975) (lf 972892976018292818) (lf 16577781975) (lf 16577781975)) (lf 927820693310210064)) (node (node (lf 1319055) (lf 8855446060660679245876) (lf 1319055) (lf 1319055)) (node (lf 1089988771729391762) (lf 882780298319200264) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105597) (lf 8855364976076177129488)) (node (node (lf 131954281660560) (lf 123158993305672) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956382669815962) (lf 882786895388819476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473729) (lf 113254932742168)))) (node (node (node (node (lf 1597587) (lf 1135030259721961496) (lf 1597587) (lf 1597587)) (node (lf 31339638579221) (lf 1008919579919646798) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218653) (lf 882786895388966932) (lf 139103322218653) (lf 139103322218653)) (lf 3457359)) (node (node (lf 13892706443) (lf 810743593928343592) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 860285396503117862) (lf 532543) (lf 532543)) (node (lf 1639378441399517284) (lf 891813889074315320) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 85766403588124)) (node (node (lf 84628054252200188107210760) (lf 8855247898978539700270) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 120410416439435) (lf 118760074543192) (lf 120410416439435) (lf 120410416439435)) (lf 16846250171) (lf 981863889644093456)) (node (node (lf 6510092321) (lf 7600923351756606799930) (lf 6510092321) (lf 6510092321)) (node (lf 7852498965) (lf 945830694042075144) (lf 7852498965) (lf 7852498965)) (lf 3375377) (lf 100059182333976))) (node (node (node (lf 4764803079) (lf 6862999529118679597084) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 9298122896727891165262) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471084095537232) (lf 945837293393559572) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375457)) (node (node (lf 3422740499) (lf 837769590141796392) (lf 3422740499) (lf 3422740499)) (node (lf 12953526433) (lf 882810542673657912) (lf 12953526433) (lf 12953526433)) (node (lf 1657386792662171728) (lf 972885277557686332) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1080971125167358006)) (node (node (lf 33537050976269) (lf 837768491569725492) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405532717255) (lf 666607517010395144) (lf 131405532717255) (lf 131405532717255)) (lf 1056891) (lf 7084369458605781860368)) (node (node (lf 88859811120682653817520134) (lf 112163071524928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798001593970114710) (lf 828743699054886924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359007) (lf 864790088797028376))) (node (node (node (lf 40134926016521) (lf 8264979100320919928860) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737953558553) (lf 666607518017028104) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 107759924707370) (lf 1892547) (lf 1892547)) (lf 3457393)) (node (node (lf 1677893637) (lf 112163071459368) (lf 1677893637) (lf 1677893637)) (node (lf 47834058006599) (lf 891820484734795844) (lf 47834058006599) (lf 47834058006599)) (node (lf 16309182643) (lf 972885279436898372) (lf 16309182643) (lf 16309182643)) (lf 1080977173353726030)) (node (node (lf 270359) (lf 1135006070465953844) (lf 270359) (lf 270359)) (node (lf 62128917192721) (lf 7748434226463977652232) (lf 62128917192721) (lf 62128917192721)) (lf 2056383) (lf 1008885487811231760)) (node (node (lf 11142328850567594819598) (lf 9298086860234290741312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 107757508788236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227955) (lf 864793387331960856))) (node (node (node (lf 15944059559941) (lf 927853683893977116) (lf 15944059559941) (lf 15944059559941)) (node (lf 104466155454618) (lf 118760074313740) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577781959) (lf 97864320385074) (lf 16577781959) (lf 16577781959)) (lf 3506559)) (node (node (lf 12282159251) (lf 131955086458920) (lf 12282159251) (lf 12282159251)) (node (lf 48933166948361) (lf 111057050402890) (lf 48933166948361) (lf 48933166948361)) (lf 2023609) (lf 1080943082922508304)) (node (node (lf 1269903) (lf 918836590779252790) (lf 1269903) (lf 1269903)) (node (lf 7852466259) (lf 972852292208787464) (lf 7852466259) (lf 7852466259)) (lf 2105585) (lf 8855419019271705673744)) (node (node (lf 92487031319406406334308386) (lf 981897974504865864) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332555816989) (lf 6789203541226405904404) (lf 53332555816989) (lf 53332555816989)) (lf 3178821) (lf 131948912115736))))) (node (node (node (node (node (lf 548883) (lf 123158993305624) (lf 548883) (lf 548883)) (node (lf 133602945179827) (lf 1008923970718318664) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510321693) (lf 801722102901522452) (lf 6510321693) (lf 6510321693)) (lf 3342661)) (node (node (lf 1171471) (lf 1135019266753396764) (lf 1171471) (lf 1171471)) (node (lf 35738222026781) (lf 105013293056020) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925227) (lf 990893079265771576) (lf 1925227) (lf 1925227)) (lf 878307490117713936)) (node (node (lf 963870385950048390) (lf 1135020364117164072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12101460473106039078920) (lf 12818677840) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2056315) (lf 7084252365015470014480)) (node (node (lf 1564815) (lf 8855301946572114755638) (lf 1564815) (lf 1564815)) (node (lf 7852417093) (lf 882780299124572168) (lf 7852417093) (lf 7852417093)) (lf 3162371) (lf 810733698323546136))) (node (node (node (lf 1409392645) (lf 85766739132444) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286613) (lf 1080981572004216918) (lf 33538930286613) (lf 33538930286613)) (node (lf 1135030266232406172) (lf 7305793440084505690132) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3359063)) (node (node (lf 9346855575561) (lf 1008901980485435432) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564859) (lf 105014501474342) (lf 1564859) (lf 1564859)) (node (lf 7584210991) (lf 101162855039032) (lf 7584210991) (lf 7584210991)) (lf 107215269134376)) (node (node (lf 10537361555) (lf 8265006131814288850990) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 666607512983797768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727329366077) (lf 6715425569931664982032)) (node (node (lf 15100813457) (lf 1008908577555415098) (lf 15100813457) (lf 15100813457)) (node (lf 119311441748167) (lf 7969939270536971042824) (lf 119311441748167) (lf 119311441748167)) (lf 3178773) (lf 113254932480024))) (node (node (node (lf 13355786375) (lf 8043591149838238384156) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669491) (lf 8265123247394833252438) (lf 135802102669491) (lf 135802102669491)) (node (lf 141302345474265) (lf 81371645968404) (lf 141302345474265) (lf 141302345474265)) (lf 3514795)) (node (node (lf 14161191059) (lf 1008906378532012072) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 990893079467360312) (lf 1614019) (lf 1614019)) (node (lf 2105585) (lf 115456506216508) (lf 2105585) (lf 2105585)) (lf 981891934036115520)) (node (node (lf 85837127663781805736280076) (lf 7600923348458071916596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1071978770998018190) (lf 6789149491433807593480) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1007727) (lf 9297996761853464100880)) (node (node (lf 126456052433063) (lf 1080969471201968192) (lf 126456052433063) (lf 126456052433063)) (node (lf 48934106505241) (lf 972858889278226444) (lf 48934106505241) (lf 48934106505241)) (lf 3424553) (lf 1008905279020367896))) (node (node (node (lf 79174032212100) (lf 7600923335263932383260) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737953443865) (lf 945830694914506760) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852630117) (lf 882803388063383602) (lf 7852630117) (lf 7852630117)) (lf 3277173)) (node (node (lf 99516339626117) (lf 1080969471201902632) (lf 99516339626117) (lf 99516339626117)) (node (lf 963883583311200390) (lf 990899676537126980) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986667575) (lf 108858899562566) (lf 7986667575) (lf 7986667575)) (lf 702640708586242064)) (node (node (lf 778267) (lf 1135019268364009524) (lf 778267) (lf 778267)) (node (lf 6107619411) (lf 7305739390291907379208) (lf 6107619411) (lf 6107619411)) (lf 9445859000902036996286) (lf 981896878617214992)) (node (node (lf 1974447) (lf 9298140903429819285568) (lf 1974447) (lf 1974447)) (node (lf 138003407855819) (lf 118753162035212) (lf 138003407855819) (lf 138003407855819)) (lf 3359035) (lf 112163071459352)))) (node (node (node (node (lf 1204357) (lf 981897974504865816) (lf 1204357) (lf 1204357)) (node (lf 837769598330101906) (lf 1080983764853276744) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139103322218715) (lf 801722105317441556) (lf 139103322218715) (lf 139103322218715)) (lf 3539273)) (node (node (lf 5301739535) (lf 8855364982673246896156) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 81370236452884) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 882806687403638840) (lf 16040943819) (lf 16040943819)) (lf 107214597963800)) (node (node (lf 48929945329673) (lf 1008926169741606952) (lf 48929945329673) (lf 48929945329673)) (node (lf 120410416455883) (lf 972892981051457618) (lf 120410416455883) (lf 120410416455883)) (lf 16980599027) (lf 9297861653864642740240)) (node (node (lf 4362346525) (lf 1008906378532159542) (lf 4362346525) (lf 4362346525)) (node (lf 7852499033) (lf 882780301003620360) (lf 7852499033) (lf 7852499033)) (lf 3318163) (lf 85766739034136))) (node (node (node (lf 1122437) (lf 1080949679992406044) (lf 1122437) (lf 1122437)) (node (lf 11363464596172608782356) (lf 1135026966556016730) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 778327) (lf 7969876226739257507860) (lf 778327) (lf 778327)) (lf 3539287)) (node (node (lf 10035389081661512728584) (lf 864790088797028392) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222010401) (lf 118760074313770) (lf 35738222010401) (lf 35738222010401)) (node (lf 16175194319) (lf 972878682367131704) (lf 16175194319) (lf 16175194319)) (lf 113262784528424)) (node (node (lf 12550627475) (lf 1008901980485648430) (lf 12550627475) (lf 12550627475)) (node (lf 14765629642) (lf 990866690986311688) (lf 14765629642) (lf 14765629642)) (lf 114852675792889672121417788) (lf 918833289694183440)) (node (node (lf 352291) (lf 981896881435787322) (lf 352291) (lf 352291)) (node (lf 119311441649815) (lf 8117540244724680163336) (lf 119311441649815) (lf 119311441649815)) (lf 3473689) (lf 131948911853592))) (node (node (node (lf 13355901063) (lf 6863008536317934354460) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 8855446081551400173658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 882803388063301674) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178861)) (node (node (lf 14161240211) (lf 102259413696552) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 107758515421244) (lf 1613893) (lf 1613893)) (node (lf 7986896947) (lf 972885277557784644) (lf 7986896947) (lf 7986896947)) (lf 113262784528456)) (node (node (lf 121506840682645) (lf 8855301945472603127860) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535523123217) (lf 882780298319052808) (lf 44535523123217) (lf 44535523123217)) (lf 2105591) (lf 7896071233846752313360)) (node (node (lf 1333096278779019272) (lf 981896881838440512) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 53332287234073) (lf 882803388063301644) (lf 53332287234073) (lf 53332287234073)) (lf 3244331) (lf 864791188308672536))) (node (node (node (lf 1812045835) (lf 9298023790048298139676) (lf 1812045835) (lf 1812045835)) (node (lf 12953526453) (lf 105012488142856) (lf 12953526453) (lf 12953526453)) (node (lf 6912794663) (lf 882803388868755506) (lf 6912794663) (lf 6912794663)) (lf 3449251)) (node (node (lf 98966046916740) (lf 119852807815208) (lf 98966046916740) (lf 98966046916740)) (node (lf 48933166964805) (lf 107764958265412) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023607) (lf 120953527566416) (lf 2023607) (lf 2023607)) (lf 864770297587499024)) (node (node (lf 86441664369572614215221262) (lf 8265123228703135580212) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410953375891) (lf 7969822176946659196936) (lf 120410953375891) (lf 120410953375891)) (lf 8657969249) (lf 7896134284241535614992)) (node (node (lf 1974465) (lf 113263388508232) (lf 1974465) (lf 1974465)) (node (lf 8191345281055680184474) (lf 118755041148940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375425) (lf 1080969471201902616)))) (node (node (node (node (lf 1597575) (lf 1008926169741606936) (lf 1597575) (lf 1597575)) (node (lf 1089973376620322962) (lf 1135039055815114824) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103053766813) (lf 7748461254658811691028) (lf 139103053766813) (lf 139103053766813)) (lf 3342667)) (node (node (lf 11745239183) (lf 8855446047466539712540) (lf 11745239183) (lf 11745239183)) (node (lf 68723570810909) (lf 990873288258060308) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930661) (lf 882806689819557944) (lf 68727060930661) (lf 68727060930661)) (lf 117660831105048)) (node (node (lf 84628054144109948558278664) (lf 1135039055815114792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 120410282221707) (lf 115456506323026) (lf 120410282221707) (lf 120410282221707)) (lf 16846315739) (lf 79169669365776)) (node (node (lf 6509830169) (lf 8265123229802647207990) (lf 6509830169) (lf 6509830169)) (node (lf 7852466197) (lf 7969885227341442498568) (lf 7852466197) (lf 7852466197)) (lf 3244301) (lf 1134992876326060056))) (node (node (node (lf 1613957) (lf 7084333436405832597532) (lf 1613957) (lf 1613957)) (node (lf 12148170901) (lf 8043744299713359953998) (lf 12148170901) (lf 12148170901)) (node (lf 1827031) (lf 972858889278717972) (lf 1827031) (lf 1827031)) (lf 3490139)) (node (node (lf 87970662170760) (lf 1008905279020367912) (lf 87970662170760) (lf 87970662170760)) (node (lf 96718788228421268288241696) (lf 97862910869554) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040714415) (lf 891820483057057852) (lf 16040714415) (lf 16040714415)) (lf 131954482479144)) (node (node (lf 1286173) (lf 7084369478396991160372) (lf 1286173) (lf 1286173)) (node (lf 44535523139655) (lf 6789068426640514777096) (lf 44535523139655) (lf 44535523139655)) (lf 140754468946140) (lf 8264952072126085890064)) (node (node (lf 1368103) (lf 8265069188806141919290) (lf 1368103) (lf 1368103)) (node (lf 8191327264458147414166) (lf 74774576201736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440925) (lf 112161863352344))) (node (node (node (lf 22541129293831) (lf 7084387479601361141788) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772813353) (lf 107764958093380) (lf 31339772813353) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 972878680487821354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342701)) (node (node (lf 1677893651) (lf 1080966172666970152) (lf 1677893651) (lf 1677893651)) (node (lf 13222035588) (lf 118760074313788) (lf 13222035588) (lf 13222035588)) (node (lf 16577880243) (lf 945863681672626244) (lf 16577880243) (lf 16577880243)) (lf 131948912115747)) (node (node (lf 120956816408724) (lf 981883680853655604) (lf 120956816408724) (lf 120956816408724)) (node (lf 62128917192777) (lf 6789203534629336137736) (lf 62128917192777) (lf 62128917192777)) (lf 2056439) (lf 9298023783451228373008)) (node (node (lf 1433647) (lf 7896134310629814681664) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 101160438923276) (lf 51133398278219) (lf 51133398278219)) (lf 3359023) (lf 1008906378532012056))) (node (node (node (lf 13624270987) (lf 1008892084880998428) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665754) (lf 107764957872140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892519) (lf 97864320155698) (lf 1892519) (lf 1892519)) (lf 3416479)) (node (node (lf 5838675991) (lf 113263388508200) (lf 5838675991) (lf 5838675991)) (node (lf 48933166964745) (lf 990900776048754758) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781943) (lf 990910673062690904) (lf 16577781943) (lf 16577781943)) (lf 963849490866044944)) (node (node (lf 1564833) (lf 9298167918430513791028) (lf 1564833) (lf 1564833)) (node (lf 1089990970752647314) (lf 891787497708158984) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17249050865) (lf 8043744265628499492880)) (node (node (lf 1466419) (lf 131955086458952) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 909808493555695636) (lf 1810525) (lf 1810525)) (lf 3506497) (lf 117653516124184)))) (node (node (node (node (lf 873778601320824964) (lf 810733698323644444) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 64325255864371) (lf 1080977173957705806) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053652125) (lf 81369229656084) (lf 139103053652125) (lf 139103053652125)) (lf 3490127)) (node (node (lf 11745222791) (lf 837765192095219752) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 860288695038050342) (lf 516155) (lf 516155)) (node (lf 1639378441600868452) (lf 945857082321141816) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 107214061027368)) (node (node (lf 84628054252200188107194376) (lf 6863008546213539004462) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8634058124478226456770) (lf 118755041206360) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846119099) (lf 1008885487810969616)) (node (node (lf 10805813393) (lf 8265006138411358617658) (lf 10805813393) (lf 10805813393)) (node (lf 7852302357) (lf 972852292208951304) (lf 7852302357) (lf 7852302357)) (lf 3440913) (lf 102258474024984))) (node (node (node (lf 4765048839) (lf 7084360458003596869660) (lf 4765048839) (lf 4765048839)) (node (lf 93694038668630720082395158) (lf 8265123242996786741326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106389051217826615441096736) (lf 8117540251321749930004) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3408225)) (node (node (lf 3422773267) (lf 864791188308672552) (lf 3422773267) (lf 3422773267)) (node (lf 1153027620231119008) (lf 882806688410271800) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132323242064) (lf 107759924707388) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 112163273834560)) (node (node (lf 51129237020685) (lf 918836590645035060) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813078204559) (lf 7748299118475156291592) (lf 113813078204559) (lf 113813078204559)) (lf 1056887) (lf 7084387473004291375120)) (node (node (lf 100617059360903) (lf 927847081589669952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777753) (lf 81367887151116) (lf 1777753) (lf 1777753)) (lf 3408159) (lf 98960878764056))) (node (node (node (lf 40134926082057) (lf 8855274910680699322396) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339772715033) (lf 860288693024784392) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 108857020432426) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 3556974613) (lf 927847081589604392) (lf 3556974613) (lf 3556974613)) (node (lf 98531217821735768226848834) (lf 107758515519556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1126035163082014898) (lf 990899677946413124) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 1008923977362178134)) (node (node (lf 270351) (lf 963882482523619380) (lf 270351) (lf 270351)) (node (lf 12396716473473078771784) (lf 7969795155348894924808) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2023663) (lf 1080943082922901520)) (node (node (lf 16040452263) (lf 8043744292016778559552) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 945863679390810124) (lf 121510733439179) (lf 121510733439179)) (lf 3277107) (lf 102259413696536))) (node (node (node (lf 1206973497100812292) (lf 963882480913006620) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 137451705688242) (lf 120952655151116) (lf 137451705688242) (lf 137451705688242)) (node (lf 16577781927) (lf 882806686598266936) (lf 16577781927) (lf 16577781927)) (lf 107212047581200)) (node (node (lf 14429642899) (lf 138552156323880) (lf 14429642899) (lf 14429642899)) (node (lf 48933703852041) (lf 111058459811914) (lf 48933703852041) (lf 48933703852041)) (lf 2105561) (lf 1134986279256260624)) (node (node (lf 1564827) (lf 9297996782744185028662) (lf 1564827) (lf 1564827)) (node (lf 5973368853) (lf 990866690986704904) (lf 5973368853) (lf 5973368853)) (lf 2105569) (lf 9298140877041540218896)) (node (node (lf 92487031301390908245950482) (lf 1008919572671742024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369947) (lf 801722101559345172) (lf 8389369947) (lf 8389369947)) (lf 3195205) (lf 138546787188760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131955086458904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816485367955) (lf 1080981565829988424) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057693) (lf 7748434233061047418900) (lf 68725987057693) (lf 68725987057693)) (lf 3162439)) (node (node (lf 1140973579) (lf 7896134290838605381660) (lf 1140973579) (lf 1140973579)) (node (lf 68723839311931) (lf 882810540257738772) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742795) (lf 101162318004280) (lf 7315742795) (lf 7315742795)) (lf 107212047974416)) (node (node (lf 13745439023113) (lf 981902372551442472) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663051) (lf 7248535632) (lf 1663051) (lf 1663051)) (lf 8389615707) (lf 702640711539064848)) (node (node (lf 8191210140627507527822) (lf 9298023804341949300790) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5570600981) (lf 7748515291257270468616) (lf 5570600981) (lf 5570600981)) (lf 3187075) (lf 819740897712504856))) (node (node (node (lf 4630618117) (lf 112160655343644) (lf 4630618117) (lf 4630618117)) (node (lf 64325524332597) (lf 1135024767532761174) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 44531361882121) (lf 1080959575597105192) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564855) (lf 105015708942378) (lf 1564855) (lf 1564855)) (node (lf 7449731119) (lf 7969939296925250109496) (lf 7449731119) (lf 7449731119)) (lf 13086818344)) (node (node (lf 10537361547) (lf 8855301942174068244526) (lf 10537361547) (lf 10537361547)) (node (lf 121509793849541) (lf 74770817318920) (lf 121509793849541) (lf 121509793849541)) (lf 68727329235005) (lf 6862999522521609830416)) (node (node (lf 15101075617) (lf 1080966172667084858) (lf 15101075617) (lf 15101075617)) (node (lf 135804250415315) (lf 8117513223126915891208) (lf 135804250415315) (lf 135804250415315)) (lf 3375385) (lf 117653515862040))) (node (node (node (lf 11208351879) (lf 8264952078723155656732) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 8855419057754612645974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890961569) (lf 801732000922091558) (lf 123709890961569) (lf 123709890961569)) (lf 3539297)) (node (node (lf 12013723795) (lf 1080963973643681832) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 105015709368376) (lf 1630403) (lf 1630403)) (node (lf 1990771) (lf 118755041148988) (lf 1990771) (lf 1990771)) (lf 1008913531800387648)) (node (node (lf 85837127663780156267462668) (lf 7896071253637961613364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8781650092016033906830) (lf 747672308961034248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974959) (lf 864770298124697616)) (node (node (lf 126455515504774) (lf 1135012667535720512) (lf 126455515504774) (lf 126455515504774)) (node (lf 6510288969) (lf 81371645247500) (lf 6510288969) (lf 6510288969)) (lf 3457321) (lf 1080962874132037656))) (node (node (node (lf 9195012228) (lf 8043645193033766928412) (lf 9195012228) (lf 9195012228)) (node (lf 106115288719541) (lf 972852292678778888) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693637) (lf 97861904072754) (lf 7315693637) (lf 7315693637)) (lf 3309941)) (node (node (lf 810733704834072708) (lf 1135012667535654952) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1035941177349128326) (lf 1004423676336767044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023667) (lf 108859436433478) (lf 2023667) (lf 2023667)) (lf 783705503086870544)) (node (node (lf 188431) (lf 8855364995867386429492) (lf 188431) (lf 188431)) (node (lf 5839151123) (lf 7453313342881852227592) (lf 5839151123) (lf 5839151123)) (lf 8658067569) (lf 1008918476381487120)) (node (node (lf 16174817455) (lf 8855446067257749012544) (lf 16174817455) (lf 16174817455)) (node (lf 120410684874907) (lf 120952453726220) (lf 120410684874907) (lf 120410684874907)) (lf 3506491) (lf 927847081589604376)))) (node (node (node (node (lf 1597573) (lf 1008919572671741976) (lf 1597573) (lf 1597573)) (node (lf 1089973376620331187) (lf 1135026961187029064) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709890977949) (lf 828743699323617300) (lf 123709890977949) (lf 123709890977949)) (lf 3162443)) (node (node (lf 5301985295) (lf 8043744272225569259548) (lf 5301985295) (lf 5301985295)) (node (lf 35738221977629) (lf 945837291984273428) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250187) (lf 7748515317645549535288) (lf 16846250187) (lf 16846250187)) (lf 107215269134360)) (node (node (lf 48932092846101) (lf 1080983764853276712) (lf 48932092846101) (lf 48932092846101)) (node (lf 129206509478091) (lf 972892974609006674) (lf 129206509478091) (lf 129206509478091)) (lf 16980599019) (lf 810727101253877776)) (node (node (lf 6509830173) (lf 1080963973643829302) (lf 6509830173) (lf 6509830173)) (node (lf 6241853461) (lf 882780301540491272) (lf 6241853461) (lf 6241853461)) (lf 3350935) (lf 112160655245336))) (node (node (node (lf 13221568645) (lf 1134992876326158364) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 1080987069562355808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778319) (lf 8117450179329202356244) (lf 778319) (lf 778319)) (lf 3359067)) (node (node (lf 10035389081661512712200) (lf 98960878764072) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 70922862567481) (lf 122610311200810) (lf 70922862567481) (lf 70922862567481)) (node (lf 16175194287) (lf 990893080339775544) (lf 16175194287) (lf 16175194287)) (lf 117660831105064)) (node (node (lf 12550627467) (lf 1080959575597318190) (lf 12550627467) (lf 12550627467)) (node (lf 120960038027460) (lf 74774575415304) (lf 120960038027460) (lf 120960038027460)) (lf 140754468946140) (lf 7600869285471334072336)) (node (node (lf 417827) (lf 1008918479200059450) (lf 417827) (lf 417827)) (node (lf 135804116164807) (lf 972852293551194120) (lf 135804116164807) (lf 135804116164807)) (lf 3490073) (lf 138546786926616))) (node (node (node (lf 13356032135) (lf 7084369465202851627036) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 9298167939321234718810) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909216) (lf 97864319909930) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244397)) (node (node (lf 14161436819) (lf 112162668757032) (lf 14161436819) (lf 14161436819)) (node (lf 4899512325) (lf 12818448444) (lf 4899512325) (lf 4899512325)) (node (lf 8255332403) (lf 107759387934788) (lf 8255332403) (lf 8255332403)) (lf 117660831105096)) (node (node (lf 87971467575444) (lf 9298023803242437673012) (lf 87971467575444) (lf 87971467575444)) (node (lf 62128917192783) (lf 74772159741960) (lf 62128917192783) (lf 62128917192783)) (lf 2105583) (lf 8043645186436697161744)) (node (node (lf 162731479343112) (lf 1008918479602712640) (lf 162731479343112) (lf 162731479343112)) (node (lf 15101272279) (lf 97861903990796) (lf 15101272279) (lf 15101272279)) (lf 3260715) (lf 100060390408216))) (node (node (node (lf 2885787659) (lf 112160655605788) (lf 2885787659) (lf 2885787659)) (node (lf 105565532897460) (lf 105012488208392) (lf 105565532897460) (lf 105565532897460)) (node (lf 1958119) (lf 882803390747803698) (lf 1958119) (lf 1958119)) (lf 3187075)) (node (node (lf 98966516703364) (lf 123151745351720) (lf 98966516703364) (lf 98966516703364)) (node (lf 40136939708425) (lf 107759924928580) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880279) (lf 120954064437328) (lf 16577880279) (lf 16577880279)) (lf 79169669234704)) (node (node (lf 1319067) (lf 8855419039062914973748) (lf 1319067) (lf 1319067)) (node (lf 1089990970954113218) (lf 828737105475076104) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8657969217) (lf 8043708236831480463376)) (node (node (lf 1974417) (lf 117661435084872) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675162) (lf 828743699055067156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408193) (lf 1135012667535654936)))) (node (node (node (node (lf 1204363) (lf 1080983764853276696) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 963883583645859918) (lf 1482805) (lf 1482805)) (node (lf 139103322218701) (lf 828743702544842772) (lf 139103322218701) (lf 139103322218701)) (lf 3359055)) (node (node (lf 13892722831) (lf 9298167905236374257692) (lf 13892722831) (lf 13892722831)) (node (lf 11658900736126696767540) (lf 81371645861908) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1639371844329750628) (lf 891813886658396216) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 131954482479128)) (node (node (lf 84628054252200188107210772) (lf 7084360467899201519662) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 129206375243915) (lf 990910671653404760) (lf 129206375243915) (lf 129206375243915)) (lf 16846315707) (lf 112159850037264)) (node (node (lf 4362346513) (lf 864793387868880954) (lf 4362346513) (lf 4362346513)) (node (lf 7852499013) (lf 891787500795248648) (lf 7852499013) (lf 7852499013)) (lf 3293453) (lf 95660598951960))) (node (node (node (lf 1543577607) (lf 918829991964557340) (lf 1543577607) (lf 1543577607)) (node (lf 12416622741) (lf 8265105228598277226574) (lf 12416622741) (lf 12416622741)) (node (lf 1827023) (lf 81371645739028) (lf 1827023) (lf 1827023)) (lf 3539291)) (node (node (lf 1543675923) (lf 1080962874132037672) (lf 1543675923) (lf 1543675923)) (node (lf 11806492703664705601568) (lf 972882534818578482) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8855513644349823500462) (lf 107757508788284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107214061240366)) (node (node (lf 15944730714125) (lf 8264961099116549947444) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929465358) (lf 666607515668217864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980590812) (lf 8855247882485865283600)) (node (node (lf 30239724216359) (lf 9298167921729048674362) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798002144061571222) (lf 81366679191564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473693) (lf 819754091852234776))) (node (node (node (lf 22541666230281) (lf 837755297430192156) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772813337) (lf 115461539487826) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 101162854842410) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 29139004497941) (lf 1135009369000722472) (lf 29139004497941) (lf 29139004497941)) (node (lf 112163408068740) (lf 12818743356) (lf 112163408068740) (lf 112163408068740)) (node (lf 16846315731) (lf 8117540277710028996676) (lf 16846315731) (lf 16846315731)) (lf 131954482479176)) (node (node (lf 120957017759892) (lf 1008905279020531764) (lf 120957017759892) (lf 120957017759892)) (node (lf 53331750363153) (lf 801715504489578504) (lf 53331750363153) (lf 53331750363153)) (lf 2056431) (lf 112159850299408)) (node (node (lf 25841409253391) (lf 8265069192104676802624) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961290) (lf 972878680487821324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440943) (lf 1080963973643681816))) (node (node (node (lf 13624369291) (lf 1080949679992668188) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 6375997452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 972875383295377458) (lf 16040911047) (lf 16040911047)) (lf 3539325)) (node (node (lf 5838659603) (lf 119860458373160) (lf 5838659603) (lf 5838659603)) (node (lf 48933703852101) (lf 1004423676470984774) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577650871) (lf 118755041312856) (lf 16577650871) (lf 16577650871)) (lf 981863889643962384)) (node (node (lf 1826977) (lf 9298239976024551850036) (lf 1826977) (lf 1826977)) (node (lf 8929206034056095482002) (lf 909801896486076424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249050849) (lf 8265105194513416765456)) (node (node (lf 32439284441139) (lf 138552156323912) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510321755) (lf 81369229508628) (lf 6510321755) (lf 6510321755)) (lf 3522881) (lf 119852807815192)))) (node (node (node (node (lf 872488965) (lf 819740897712603164) (lf 872488965) (lf 872488965)) (node (lf 33538661834773) (lf 1135020369486250062) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008927827197264028) (lf 972858889278554132) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3211601)) (node (node (lf 13892706439) (lf 864786790262095912) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 105014501015590) (lf 516151) (lf 516151)) (node (lf 7584211051) (lf 972878680488017976) (lf 7584211051) (lf 7584211051)) (lf 107214597963816)) (node (node (lf 3959660571) (lf 7084387489496965791790) (lf 3959660571) (lf 3959660571)) (node (lf 8043708269824413548682) (lf 122610311331932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9298289549712696230074) (lf 1080943082922639376)) (node (node (lf 12953329821) (lf 8855301948771138011194) (lf 12953329821) (lf 12953329821)) (node (lf 1761367) (lf 990866690986868744) (lf 1761367) (lf 1761367)) (lf 3457297) (lf 105557411561496))) (node (node (node (lf 9597689991) (lf 810733699665920028) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 8855446074954330406990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537184) (lf 972858890620960788) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3440993)) (node (node (lf 10134659219) (lf 100060390408232) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 105015709139000) (lf 565315) (lf 565315)) (node (lf 1657395039200723024) (lf 108857020432444) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 927848738507571264)) (node (node (lf 51131384569877) (lf 9297996781644673400884) (lf 51131384569877) (lf 51131384569877)) (node (lf 1071978770998051014) (lf 7969660047360073564168) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1056879) (lf 837748700360425488)) (node (node (lf 127005875364007) (lf 963875879145504832) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510288983) (lf 882786895388639244) (lf 6510288983) (lf 6510288983)) (lf 3490079) (lf 112162266054680))) (node (node (node (lf 79791760605864921497911300) (lf 9297996768450533867548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737953542185) (lf 105012487749640) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 118755041148970) (lf 1925315) (lf 1925315)) (lf 3506545)) (node (node (lf 3557007381) (lf 963875879145439272) (lf 3557007381) (lf 3557007381)) (node (lf 98531217821735768159698950) (lf 945863686705791044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389566517) (lf 107759925035076) (lf 8389566517) (lf 8389566517)) (lf 1080981571400237142)) (node (node (lf 778273) (lf 981896881033134132) (lf 778273) (lf 778273)) (node (lf 12396644407632502259728) (lf 801715508247674888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023647) (lf 1134986279256653840)) (node (node (lf 1071961176664227982) (lf 8855401031261475225664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 107759924707340) (lf 138003542139091) (lf 138003542139091)) (lf 3424565) (lf 112162668757016))) (node (node (node (lf 1206980094371930122) (lf 981896879422521372) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1126004372998078618) (lf 122610311200780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 891813885987225656) (lf 15503777959) (lf 15503777959)) (lf 107212047712272)) (node (node (lf 12282159239) (lf 981897974504865832) (lf 12282159239) (lf 12282159239)) (node (lf 99135164195684672269221896) (lf 115455096930384) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2105529) (lf 702640709391581200)) (node (node (lf 1826971) (lf 864791188845625398) (lf 1826971) (lf 1826971)) (node (lf 6241804357) (lf 74774038937608) (lf 6241804357) (lf 6241804357)) (lf 2105537) (lf 8855446040869469945872)) (node (node (lf 92487031319405306755432466) (lf 1080977167783411784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241869853) (lf 7231925398996240449556) (lf 6241869853) (lf 6241869853)) (lf 3227973) (lf 113263388508184))))))
set_option maxRecDepth 524288 in
private def p20413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34622ddc6030b7519e607a81168ceb00fc02081868a9305b42a446738b461982338c4ad068919be04680ac8cdb15a4203843e8cd7033c26d82128ccb0afc68e465d854e35f21bec8bf06f9196e14d8d2c85af0b2416b4657854235e2322c29b1ab118e615f8d3c8c6b122c6a444418ae234a20fcc1af03f10ae614d82b883a706b40e941d1835a074216ec1971a010b06214844084830b0416e41bb853e09020d5c1ab0375076e15081da86130b0c184423d853e08f20ffc1af03fd07ee0d781fa8bf30a6c67c42b585360ad2159c29b05650ac614d82b085a30afc16842df85820b7a1edc42b07b50cde217833687af10ac1eb45f78bf217da2d8c5f90b61168e2fc85a282db19140b645b98c8a16e230ec6450c3917ae32286348b4319142d045af8c8a16ba2f4c5eb0bd116662f585988b2f18e42cb464b8cba196a30dc65d0c35182e32e860a8b8f19742e345df8cda177a314c66d0c51182633686088c9319d433946318cea18c22c4c6790b1118be33c862e8c4b19e431246178cf2185a2f2c6790bc9178633c85e08c43195c332461f8cd61882308c66b0c21165633585948b7f19c430f44558cde11522c2c66f0b09152633d854888ab192422a45bb8c9611520b6c5bf02d916262dd816c800f162400345858b0a001a13ac29d04e909de14e827687b310ac1ec43a1885a0e821d1c42d07450ce6217833886170b0c185443f885210fa21dc429087510f6214843c965b066c59642d5858a0b52075c43301d5113e218844e857b0a8c15e4d85854a36126c5c2cb1b15355e0cc8d569a4f15c4693437789b60dda692c29d1a4934461528d1083bf0aa40ef4347886e0d1a1f5c43307d50b4e16282d2864b0b24192431f85920c7a18ec2c906390d0621b8340867f10dc19f4345886e0d12124c2a704910936153824c849f0a9c127436f85960dba13ec2a504f909ee152827a86e30b2c1b842e9858e0ba21ddc43507750ee621a83b8876f10d41db4247854e091a125c2a704950b9e16382e685c70b1c17142e5858e0b92190c2c906410c8e164832286eb0b2c1ba43b3886a0eca1dac4350769112e218844a87e710cc1f943ed88660fb21f8c43307e111262188448889b10c422643ef886a0fba307c2a70c1d363608b8d378c7e16ae33685aa8b7b16f40b645c58cda17122f1c66d0bc53356094814e8b8717542e14cd38a26143410a4c39813a026400e4c2b88b600540e34b2d885215c421f4b258ae20f2420280d9027e34dc59248bf917e0dec1ca8391185522fe45f8389070a30b245fcc39073a334a3e7cb2d0f9e1e8412d88be8f9f09943e7478784ca09643c34b2d8fc625fc12e88d886e70b2c1b94b25831a0a14255c11f028512a60cd8d8c888710a422142d5805e0b520a0c4ab0952118a09fc429031e101421f413d827a2cb409f814116492cb65a0813b165904f659b8b27027a2df21becc3319b60df466a437389b60dca6c7c5750a6133166118cc5070e32f21b9c0cf06e536362148571087e34ac15b427f854a09fa2e9c5eb0ba50b5e19382d69b1703141ba4061801e00540304d8988fa11e42b241fd835e07f26c3c2cb018a0dca6c2c51304fd0af62bc82bc9b070b2c1b947cf8f9e09643f14d818d5a1a4c13286be9aff00ac0334d7d849a03fc0334d7b88ea07126bcc08b03b50a0615282809aef0a9428982809aeb04a40a94d739ada35c60d6806f03a5113e2c0844e9adf12240d6806f1aa2074c6b6c5dd0b25039e01880e68c0718e43014d6b806a06ca5d9c4c5098615925d3cba717660e145c54d6988ae116428f4cff88fe33fa6b3c0df028535962ad85570aaa06fc127818103bd358e1518583034e0af26b0c5790a69357e2528d5d8c82356e32e865b097d35662b582b49aaf10a42b6835b0881355615f846705a1354e05387669aa301bc6904d4f88ca149424d4d4d9a6a15cc2b24d438b06350a6a5c4fb09fe15926a4c07303a1176633785d89a8f08dc6a2c0310365350e21881a7089d350604b80b49a7f34fc667846919e134fe232846719a10dde0678376847f0a7c11f45918b2217f2693c29b1a4d34f601182d09a770d6c1a787608bab19e42ea4d3982ea061405a4d378c7a16ce33a85b29a6b143c28684629a670a8c15e4d31894a12fa697c4a5036e076a1a1c43701420d0a696c4290336349c2208d2b8bea190e32286429a530a7c12c8d2783360ae2692c50b024609d20abc4db019e08420aac15502de055a691c26504ba26022c8c6710b21348600f80a700f9347e24484969a3b0b4424d8d1b8bfe193e335864e8c1f13dc081824a87df13dc08183b681df183c337859281d714441f7406b81de0034075406980d600240344d198862113a68bc4f9093b13f42b2449980960722228c49d08a2126268ac0bf01cd344e243849a9a23146c13e40bf818202fc0c34343896a0d0a29cc437096a0d1a29bc5370a9614e22e0c4370685163e2c785c09a1312e424145cb9a12172a303c66f0c1d161e2c386069a1f0b1416b45dd8cde172a2c5c58b0bb9343616282d48b1b16342e84d0b8936183c684c66f0c99184e2b384be8b1b163430945db8bb6173633585cc9a0f19042cfc65d0b3d341607e81010039340e07f80fb0039340604580ac99ff013c0e442b785360ada67ec9f306b61d5a67dc3550696286a67cc19b0569) (ReplayFast.packedGroup 6 0x118a6f4c40b061a37a4226816f02e60fc42ab85c08cb715c432d4583834e160c2254eb980ee0f8c1914eb7833a350275ac19f1a653ace2518e969d63063c0a14eaf8c8e17dc69341fd899607f2756c01706493aae3d583bf0f4d3aa630285991cd9387670e80809d4f066c2b882b91a562cb2308c351011a06646ee80ac897b352425e4007800e184474140ed818600c40764ea59b1a10fa751c34f100d3a862ac85510a653a7e0c78e9d9aba0b0274dc56f0946065c1a98e999ab60ae274bc56d06b635746ab4e958b2a001a159c56f0565356e6ad85f281cf030c0734e93818a0dc21bbc2cb06ed38f628e8131050136ee149828d0fb514b62b585070a5922360278dba90e3223471e88709b7305bc6dc4e918afa36522edc483095a352a0ffc1ff0bb635c2747c47305cd3a3627583b29d17029c0414e8980e201f2743ce850af61592742c4eb07a13a0e038848706113a0628985309cff15542a685309bc713dc6f14d0b80e2121c6858308825f04bc13d4e7d9b8616242f64145831a051256bca85073a2b5a001c00303fd39ee244849a92f721444c0828512f5163e2c786048cc7198c2704e7984663962713c2a5054e08d47134e7783de120a560c385158139d615482a303e539ce03883089ce3002468645d19cca17442cb8e669a730aa41518d3903e539be1398aa89caf0f741b748a99cae22a2736c06f00f92136551884c9cd7122c1844e69842e09ba552c42f011e05b2551c2a7055235ea550c04500cd2a7e7018142953b01141744a9b80e2348254cc07101012a0e15282a714e7033c26d821492fb00cc68646218c421382426c97d150629cc550855b054a154c0ba817d15462a7c0a78a99027639a44268a9d04662a942988a9b0a4a09cc42f4e69953e2a8c2ad855305462a94298852510d9213654f855b054a154c426825910420a1c298882e909b2a7c2ad82a50aa60a9c42682870a62214a4becaa10ab60a942a982a7054608dc11a8aa5153a2a6c54f8aa30a622a64292827312fa235c12c89a0927f0a1449f4e6780de0202732c2731ae312246b84e63907a20ec143884a9cc30e946c34e5f874a397623982e89cb703140764aa19ad62a845528d45073a2a0a72cc2a5054e083400681b29caf395c12c825d0f75395e3cc825b1159395615382a304dd394e7298941050e24ea729c28b0522265a6e4c1971b911d66729875913fa0d4c3ad475986b60d3c3ac4e538eba27fc1a88a1089ab136426a4e518b023652727c4a506b212fa726c17907e5392e03a832a866f06640468337088539260ce81529c8b15f42814df9832a01641ab8df881270244049801c9c1b15f47224d7d8aee3832284cd7d057109d608f850904e9391e2b483f9058139160d0844a9c87069468c4e418ae238fe0cc83570885340e27280f90375080e681801d0406092a446c3550692223271ec34f10ed378e08183ba819b06546f140c9819a03240c34e3b9012101c3c74e3983260a442b58261056938de1528129030d38d609482809c6701646ff4e3188060f242544e2f896a02841a24db3824e026c6d9423f81f208fa6d2c19b1b49371e2858dc69c5b04841ff8d669be7159c1ad84031be538ae1ad856d080a37ca084c199085202b42cd859f0b12190408484429c53016408d422f89be08ba30dc0d70312050a2f3c5e702850cde19b861b0c81389e061820c9c4b040c1dc4e2385960b241f6423f89ca08fa6f4c30d1c4518666f486189c47152c2a783f102f617022f3c5b90bcd388609083d89c3f01f470ec5990c09386e1e48b2c9bd706846f54d7f808a35fa70ccdd70571385e28d82809c2b00ac33a801c9977331c60f839d1975384e0178d0e9c2316ac2f882b89b6b14446da4e0f8256103c0a94e0d882e1132705c6310c7938260d084191bd5381e0c88e0580ae02b20a2c2b7028a380e2dc85f4883715dc20d4e01860e0d0a6ffc0f3023537f609581529bf7016c3394df9888634dc08e4df7893637d62cc86549be7357c6ab44d589aa15926f8c5f50c86110a6f7c027010114d6288840d0a69370e1498dc29bdb101c2b482c09ba30a4c6e84deb8b021132296c2b70a5a19242f74de98c520e8a6f3c059015936860cd8da09b23364425e4de5833201641e68de3888634dc08d4de1860e0cda6efc059079a02bc6eecd070885376e2ea859a9bb30ad46ebc5af02353756681824c9ba7023c19c4dd1831a101c6e64dcf8a3a0fca6e6c35b1b4136762518d9c9b970c1c1964dc9856e35f405542778246142c13b4dc782460f6a021c4750086071a6e2c475038d370e2b582b69b8311cc19f45a98b5204526dfc12b07e136f602d80ac9b7711fc1744db982f602d26dbc1210802141c1ed4db5861a0fc26d9c31100f136c618683429b5f068420c844c9b5b04c428e83f08a7f03640a144c1822a16c431b44bb898214fc25d4dab831a36a62b782b69b4f103c2264d7d8b4217d220dc41b1af936962b882b69b4717bc15b4da18ae20adc6cfcd2b0581367604683369b37167c0564d998ada128c6c884be9b2f17dc3304d95834a11326c9c02d036516a62d985a89b2335242214d7d834211322d7c5af0be935e616d83029ab30d941ec4d498c86197a69ec6170b3534b60f580689a53129c0ed4673815a19cc25f4d1d8a0e0f62680cd5719f3341c056467b8342)) (q (ReplayFast.packedGroup 6 0x3aa675482d09e2f065478b4f95801a004c0334f93839a17142f849b193a226c4142888299f7209c467828511b528be5178cfb069228727c8c46f096d30ee1be88bf07260de461d4f8f9b1610547a04f8d83262012517ccfb145d3e2e2d782b09de33bc44374bdd87122f727c4c1a51a813e1e14289ae88f311e40e24983930609743f54985930a09743f649098786242225ec56d097a0b027c2c8d90cb623ba7c1c7a311b6096c4604f8188ca338a7bfc8db0cb623e26b6cd511ada332a7bec8eb11de0d3c4784095812a02d27bdc05d02353de63f987fa9ed33da44fa4e6b80e639aa7bbc39706fe2eaa7bac1a3057930566088c19070a30527b9c479038d3dc67b8839d070e32a27b8cc950712323a5adc4c909962d6a59ecf7116722cf41c28b429ee33dc41ce838717553dc65c78389170d3dbe1e487e29ecb28141e187f89d3b15b474e4f55937609943f84f3591f60d2c47a4df786f20e445d544db89b63d52671c48900de37dc03e47918f22338a6aec56d1ab9356e2b78d5b1b553bc6441834b10f5338e6718f3486e303241b84eb182420fec7584edf9dbe270c7b289c49dbf3b7c1aa8ef09edb0cd43664f6b8ade0ae27b4c34f13d93d9e0c981149be337c46934f65869e26f26d2c19b0ae2110c6958da49b2f365c6d449b782e2060405a479199c6064c0c6879090b726dc143829310b526de4db8285112d3d8e283812108020f627b0c73d0ea93d7e1a889bc8357108c226403d807a06aa29fc4090a7d1cf63818705051a1cf27aec289051621b2381c28705261c0a7adc19303121c127acc3f910cd3d5e0cd84429eab033c1ba4f5396e20bbc64a4f5199a2339c1778ba29e9f1d9c3ab4f3184023cc413f4f4d86b627427a5c16f08993b2676487509e772e7479d8c9e9e93038c0a74f0b8aae157478547f39e921fcc3fc4f4986aa0d2c4074f478512265a097c201025d2676434899d051a27a27a1cf43110a3d1614388589e873bf414289b29e830314074423d81e608f279fc28710ad3cf604b834099c7066c0c781950f151dce3b98b9d199a0bbc6714f3b821630d279cc21f18c5267e4f5886b051a267a630cc89181e088c6304f3790da0fec4f2498b81ea03cc4c54f0d9e263c3242fc283051e0a4442f4f358fd60624434405f88ce017a77ac48d06411c6638e83490e3108fe0fb823e9a93352477a4f338f22037c3e24d8584023614798c17904953cbe00b80e89e5b036420485691dd70f2477545898b12169a3f9c34f0fe53b4e1048ed29e5710147754e2d851e38b2752c5691d493ca623784828c33101406c83c9032201641ab843d1e3218f40b086189e4f0dac26e4f2583320d442214589824216222f3c45908ba12da15ac0d7051e06242f382b48c8b03640c98293081219142f3c5f10bea16ac2dc85e69e4705c41db4aa5823e2a92790c24b049203fc0e3420b8aae15741058f1d049d3c7e0798d8c9acf047c1448d669d4b06541e480dd08063a9269bcd37087d3c760bc827e9e37080413f4eeb831210fc31f863d0b5616cc2f3ceeb022d09d613a828d023e179a75dc4b31d753c6620280d9087a3c5e69b81149e2b10646ca4101876e0ecc08082e69e270b2c16383b29e2308141254d8d8792065406c8d8d027d3c3e026824e9e1b34141dc4efb87723bec1d94f0b87e605e41dd46198b663ac207cc08f01f20b6c2728618828f03640a34e959d2a0202784c2010c1d3c1e081824e9e0b069c6be4f0381f20e82780c0d901ba212230cc61906713bfe1b283a09dfb101c14980829df703f41ba4d9f81e603322fcc5711b3e17e277cc5af1d853bde2b684429deb15b421d4ef3881a0fc2672cce5174102fe05f81049de30d2c4eb4d918ada364276bc5711dad32c6294852519613bbe081824c9ddb1cdc1a689669c7f0f3471f4ce5999e0bbc6724c5d991a2da41778c9682b7316462e82ef169d056631885ee8293035c0894147828e05640a4411d8aae153c2984119823a056c08c4eeb82c2050a774c7ad11ca096c4634dd983263762773c7ad07922442772c4110a5d3b8e098827e9dc3013c0e34edf93b20d244f34edd809a0eb41744edb87a20dd41dd4ed9801600440334ed7879a033203fc19b00fd3b562728b2d85b60e8a041cb2d1a5617e203fc5711be217e2000c083000201fa02fc02300bd16460228e8e80bf017c2c886389da704a413f4ed1833a053a75ec04505cd163e2c782d09d170d6475e4ddf8322377a332c4670cc938ce00f8e8a9bf30f346fc433786a20cda712c1911c6537961ab8de49c37119c6894aa585422a926e6c1991b9934be1508d2e84eb0a3413a4da78342369a6e1c18d1b85383e0d08e0e9bdb063c6f64db5882236d231ac1ad0c6917e62b885f88ce3025c3384ccb80de12240e84a3f87ee386a3bfc4f71c491dc623784710ac91d663b8875885cb013417247738ee60be41798cca8ee72e541758b888ee31dcc3b8834d06b228fa3b8c7730ee20d2c3bf4ecf891a0c923b9c35706aa0d243b94ecd8092061a3b3cecd0ece0d3450d4ecd86ae0d243b04ecb9d960d5c1aa87689d971d9c1ac8a2e9d93275c1a689c290373b1c50983cb10353b1e1e383c90ff93b1626a82129d87064c08b46958d2a118a760c18d032e064c3724ebf9d7e037c06c87ba9d7f1e2c06e883c9d7b128c6ad4ebb8962) (q (ReplayFast.packedGroup 6 0x39446f58fd5095a16043ba888f05b211340ba88131406016406c81150b5a182c1808385072e2c44269836e84eb10ac214842d148a3a4450183590ee90316215842d0852031413a8aef148a106420b888f1492204c06c842b085a10a4522881314060ef40af816b0a02241c02e81150b5617c46e18d6313b92bbe217842d0852102c1868a3695d70e1453044dd885610b45104275818a10ac216849d04ea288224ec42d0852288a13ac3e107ba127406283f504821114206840f059210bc213842d142e289c43e831909be2574274880101b209d475d8345030a159213ac15f085a13740fa820904ea26aa24ec0c5085610b42148a2314420f8c1ee80c50482109c22382d306ba0cf42398edd030e127452a435d88e60b8a062c35d15f20d74217842b085203141e78a3d149a282c569c3590ef22af604b8ad2818b0314193835d15de0b241e7842f085610a451e84ad0902118c52a842b084e10a448684fd0a02205426a8abd0c1e09744ca4ad39f3a29e67948344818b0f3c1ae8aef15a6031403b832502f629e41ae8aef15a6031403b832502f605e4164824115d60d141d582e102fa109c578839d070a052c5474ad386ba0b24120842f0856109c214817102e605d42238a3d15a62bac1a283ab05c20e741c28a8f029a2bc66a6842095d7157419d83ba95a70d74217842b0852111c51e817314f30e9452bc34514a712b479440c586ba2bbc120842f0856109c2148a57075203141928a3d063a002c03a8419073a3d045298186818b295c1d280c5030a158c1a240c586ba295c1d483a50592090421584270852061c03a83cf073a282c21382eb05f22a2c53180c51c29295e1ae8aef048229e418e83850856109c52b8aeb15e20bac4f84a7995a60d7457782c9048210bc215842708520e1452b8a79079e28f458a831115d60eec682802b136e2994053877895d70eb419e818695a709041c2839d151d0d761e7835c893b0e1452b435d95a60c6c1208aef06ba12741f083dd073a0e14547842914ae109c58e89f300560be45324ad384820d7457e849d87ba10bc214840b08220c34520838516261494569435d848210bc214849d064e102c208830d15d60d745204b218ee2118a24ec3cf09392a260058f2e893b2bf412083dd05a62b841c48a8914aa0f8457782c9084e10a418d8b15163a00ac53089f305e6127456d4b1d85922c5468283bb093b0cec24e4b1588e213bc2314aef95de0c4c18c8afd885e10a41e78a1a95f30f3c215842914512bbe217842b08520f3c51e8ab1861e28a2550c52308a12a5e2be84489503299c1ca8a5a94e32a541ca8b168c470e341cd8a928bfb00b455045bf85c63af453383a514c911ae58883a5162d0e0e00980e886bf3e54074435d8a4a2b32120c24115de0d7416a8a7086bb0e0c217842908d60d741af446b95622a5c01086230b322a040538fe086bb029c540424186ba090458e435d95620e4c54b424195622a5c1208399164109065588a9707060e1c58a842f085610b42148b230bf617f42c385bf06ba12e457e824115f20e94502840b14050906217842d048211ac2414b2395622a5c1c180291fc52bf6216842913e60f3c4f7438395622a5c1c18aef05f20bdc1758a71163a2be42398a9d074a0e1c58a4ad9805a019a1c1cab1152e10bc16a8a7105e60bf40108af9163a11cc686800905d22a041d280a7162a0e0c1698b21064e2c8c7448afc957315f46d74ab19fba2a047ef8a7115620bac6bf8af895633f7c5388027164635542fd85dd1b2608d456c8ab11cca2ae27efc027085e10a47ef80a706be16fc2fe8fe39aaa2c8a7f0ce6d15613f7e17c8fdd92fa2bba185c48706153f6e2b682c08bf3066c2fc4f4f9e9e27cc1a889ec9fb30a9c276856488ff15bc7d8404f809e11fa7ebc48108c53f562c084ad089a05cc1a24fd38e1e01643cc4fd18f7a015c395447f88fe0b9a7e7c05d00b61ba2279c4f307713f3626a820e9f97209402b878c89a7135c26985649f9313bc2b284d70775187e3f8875700ae23a21b0c0a70c720d8430f85fe9b7b065c1a68dbc9f8f038c0728c389a53023c6944eb185263ac27e2c4a7036e195a7e1c1431f8316cc2f782b09be315bc0cd83551be113a627484e708c538960cb825b1c2238927dfc2d91c5d3ef62bf826d1d6914260cb8508994f329c65683851921040e27683cf02063bbc1db824f04d219aa744ce8901de3a0a7ddc19700ae142628480ac9c53064471445af8b5e3daa7dcc53d05713ed62b68fb49f6f0c6c1a34fb583320d6c2214fb389d60ee27d8c4a5011637ea7d5c45708ba0dd400982e69ea711ec2b24eed9ca63eaa64dcf5319351cbe7768faf0e560d2c3974faf86b20d4c4a94eed9dda2562706c4191c193eb60cb82b69f57271c14189a89f53065c2b78e8b056d00fe032803f008a0d127d3c2e9009217027d2c17302f63b447a480e501253e8e251834b097d3e862408d349f3f15f468c4f9d88e6120a74fc56d1d3d208614388208fab099412c87d4933721944cd828d13b5267641188e7051a232a44cc2871131216e42d899c9f3715b42b489ea9f33284c4e1829310e93d6e0c88f5a81cf08d40734ef38a223bca788c4f11e21374e2538dd29da7145c7694eef89ee3bba770c47f1dc1176e21b85da9bf70d646fd4f97883a14da6aecd5d1ded) (ReplayFast.packedGroup 6 0x5ae062842b085a0ee41f3816b149111ae7cf84eb1e450f9e27580c5005e0edc0b88f9e8773031401785770892346420b817109ba09d627583b682d715f46a1842d0856277433d888f052605ac2d985ef1b8505ae215842d102605940af853e805f00bc06282750afa19ec0b58423089105ae2158275018a00bc0b583ab077215f468c817507ce10bc2158a1887cf0b2c21384ad09a60d141b783af05c214521dcc9f10eca0d645154275805e031413a83ab8afa390a13ac02f018a2a5c017816b018a10bc2158427083209d468c817507720eac40688890ede11ac1e580d900b22a4c533802b1e810eae25683aa877300bc0628275082e10640b5842b08d60f9c40b83b9079601a4533446b9a3205d40b8842f0856109c2168a0313f613ac7d983ab1c8a0b842ab85da87cf03146a1842b085a0d643be87750e9e1c2c37b84eb079639141288644877328343bd8059102d0eae16584d3068a17041b782e1061e118a13ac57d005d05ae06281731f3d00be0628241085e10ac2148a3d02d609d404b833d0ef228a419584290856282c686842b085200cc0178a8100b2205213ac42b085228a4217842b085228f413a85c1085a29140b583af05c20b2c213830f08c6135c241857b0aca3f6448682a9109a26540db893284eb10ac214852e82d710a4215842f147a0b2c52b8429085610bc51e842d148a03140c084f307721574277833f1562118a062c42f085610b421480c504ea05ac5228a3d07560e9419f8f3d095a1de4526835914150eae0628275085e10ac214816b147a10b452286e10482109c1f383ab05c2282c2a085c102f605cc0c280970ef20d6452686d908d634d42ba46d9829e10ac2148779141625f440a805900d22bac5324541885610a413a816b0a5f10bc51e84ad148d11ae21584291122293c210840915890f9e19f83410aba06041dd436d82f60fca0b5c27507a20314235816b06da0b1c1f3816b018a11ac1b684ad1f3911ae062827502d60b2c1e883a506d63aec19f4329867e3cf4256877706b2292a0b5c275018a10bc2168429146e1b64275854102d60fac1f6831b02f211cc1dd416b848210b4214842f04ea28dc2978a410a82203c4fe80c5077a0d8c1b5816b05aa296c1cd846b05e629a20b5c42f085236b44da89fd0db205ac4458dbf0a323f5c1948a2e82d710240b54541885e10a413a842d146e14bc520880f13fa1b641de842707ea15041b583df10161d8c209888b02d626d4152888709fa1dc4241488782823a1a0b5c0d902d5202e2a08363085e10a413a842d146e203c4fe82d30826222c06c8a5a8a830fd4217842904ea14bc520880f13fa03141de87630826222c06c8541136a05ac2d4c0351a1915060988dce82d705940af816b051a050c2a085a88ec710a413a842f143514be217842904ea14bc2088a1a8a5f144427e852e84eb03141e7827510161d8c217842d147637a4513480b8afa09d46d383cf018a0ef4217842d120e05bc0b88173088e069c1f883ed0aaa155c1b985010b82092c405888713aa264c12d8644920f09d42be83cf085a11342058801079e15f413a8da7089a102c4b5824109be10b4483876d12b925ae216887c920f09d420582d3079e0ef421689070526272a483c0d902ca057c0b5842d0a7e16d42d5811513de150617c8acc84eb15f41e78241085605940af8541085a204c51082750832111c20b888f1492137c4b5876d13ba0a4c29f85b31b451db61368d328ec715dc2068f4b1de5145669a856487cf0cfc2e083a505c205ec18d83f286db3c2c19f431b8a2a14642314301895a1702062c763079e0c0416980c504821db4483842f08520c0450d842b14520c6c3b180c50592090421383a506da0f9c1b58ebb14f20e5c1a28a9514b229f40b980971aa638545344907870a0e5c588476d848203141808ae508522b34293853714611d8e180842d0852288c3b68301018a0b242158427085a28844f783190afa13e42268d9502ea1d8c1ac8a25095a3f5c28a85648a671444299476d860210bc2168a16860327841868a8b018a241c2168429085e28dc748880b13f21db402c8300920f10b4214842f13c20c345458a37018a0b242be8e911b4e27e43b6888706b2102451c890714752a2e1e789e106260314120842709fa2b0c52c8a8b158b2c441c2838915ca25f454a4a8b85922a2a561c42f0852278418689fd09fa0c4c1648241084e0e5c1c0839b14b629545708a8b87ca0dac5904a79873a0e6c57245758aea1592235c39b071211ac57a4a35812e0d124f0c0c504ea0b24120842f0856109c21483cf102a28f4187850109fa28d44f082a3148e12b47eb890d09a61354307899504ba2b0c1c08ac4948f10a42158a0b085e28f45698a4c946b09040628275085610a41e78501085e28f41878a0b102a0b245238779012e2bbc53c8a35158929e6120839707020e6c52d8ae1074a29e252dc2d512fa296c54782f3074a2a2a577c42b08520f3c505842f147a19c448383ad05c2293c23184df12da10ac2148815077a05ac2a085011e2224343ea805d1bb2149c5624a478852031413a842b079e282c40a82c9077a09040b5854101460d6402c8a4d0602241c52785271bb228d6132890c920f15ec7d0852e860301a45344275877a0904217842b084e057c0b5842d085228d45228275148e)))) (q (q (ReplayFast.packedGroup 6 0x217e54f8fac90bb13b42814855831a04840a148538a0e15ac295483b82fe159241cc4ed049120ce094827a8eeb07b435e476f8eea1dba40bc6af05b61ab240ac2c5058e1dcc40a42478402092412385551e39205640a82c917320b1c5ca845b09061a947b68b9c902b1a9c22d8e770d0e015c348481388ce125c68d8638901f15542a585028f2715cc28146cb832609947b5403d88da00f2364cc41070e33ca363c2c705923cf2362c3bd18751afe0cc80aa8d7b1af416282c906551a9616382c90ef900660f18018897b0d3c25e468f87a23a141dd468582de34ca15ec19f057900660f080188ce709b46b143eb894636421bfc4eb1e2500660f2801886cf103c3c940f781ee0d9c1d042af89d60f3c7894019901a1afc36484a30d0a0d4c04680190d96159c35282af0ce5006603086850d4a1b2440686bf06a602341f580190d8d0abe0c8868e8033006c00a8019001e0abc20b82c505962e145cd837f173d0fae1f586c5033202b42cf864107ee355a1f5c2c9059614441f584110d79203625a82c7059202841a346a58d0a1a3c02b86a490170b1c16484ad068d1e4e0958e228efb12b419f4539814214e23bdc20101791de6276824908ea3c823bbc4d706dd1dd6149853c8edf14f442f893e8ecb09a478447638aca0f942c2470b869e23aa370cccd19d60e7461a46dd84c2095c45e46d9880623f233bcf010f26037c3e343dd87ba1082318c99f0c62217414989b88c630a1444c40cf8b16033c1f740eb882203aa07ec0fd04e9189e3f7828b0fb5188e65d862318360e44611462387260e5465e45ef852a26822bcc5791d01173e647837b19290e36619838d185d172e2e58c3f072231122e5c393073a33da0e9c02705a1000e139800303a516461aa8ef70c7e18242c845bf8afa0f3c721459186aa0c0a2c5c4f71e0d16261ee84da8b0b134c1ba457587ba0dd22a4c2851b55150612d8dfe8a7b398c42f8f5d10a910a6214853d1ad602ea214c5530ac210a45488ad502ea05f453d814f02762c6c56a884d0ab6154c15382a9163214c4292882f10a606dc41c453d96322c6c53d8385161a2b542928a83156e119c5568e7b0b963992297c45d06e90cb62fa861d06a6128c0468de1065902be26a8214815302a40ae80ae8a2b201475187fe828b15ac090840102890f6e1608e0b07b513762bf8eb4848315fc12044cf836e022c25286571bb602b2266c3cd088512ce1ef836e893b3dc460a443788ae11741098f20881b136c6f142af8d7a007214cc1190433064c70840bf817e061a0fdc597000107e60138d5483b306847cf41d78efe3b8477740bd89da092a05dc4371566103452a884d054a0a6415382a3093a2aec11d8a7509662b2c5748aa912f2086473282ad055e07640eb85cf0b1607e40fd80bd0176133c2668548893b10dc5598d47150e02e424e821715da132c21b8ab309662ba455481ff14e912766a38a87086e2acc152817502fa12cc565814f14ea087c09d883a881b12742068e791565103624e8acb1a8e2a1c152817502fa0aa4259840d14e9127624e8437156612ce7378aca893b2aec15282a705520a8c48e891f04b2227221bc2a5054e29cc7138adf15da0e24543442d851a2662206c14f027620ca1f9c193032e1be207cc4a701f10ee658f8a7f0b522b9c1dc80271aaa18142cc83f30b522b9c1dc80271aaa17fc3278467081a2aba214c2370a050ee61dc85a915cd06b60d6806f0b09109e23a8482881b028c5818431086e2c7c1988d1f1a760d4c50d43f39cda2aba1f3ce1f0c710ee621b8b0305d60be457b859114d50ec602c811486770ffc71043298a7a14ec1b283a107b218c431341178b12045a170cd0d00123a3a120c26b1d6905ae1288d6282cb19dc2fb82b682bf12cc1708344818b052c074402f84820314017816b02ca34640b9815f06520ec20afc16b018a059468c8171005e1124206840b0cf6390c0af8d43048213ac7d98e450b220944169842f0ffe287c3b089c910f623d43228057072229820b2c57d02d5057e0b5857d02d603140178449081619ec6a1833b02ca057c21689cb10fa20041498dc31c0614fa19dc16b018a00bc224840d081610b4513432986520c3468780330c4629c41ee833b072a0e24587433b95260dec547432986520e441c6837b15ca0f74570432995c60e141cb8b0f07ba2c5a0b5c0c5085e10a40b589fd06520cec16a83b905e20bf453143b995e60bcc533432988e610a4217816b13fa10b451b80c506520dae275810086530b9c0048ebd018a0d8c68683b90b7e0be4571416b805e03140b582cb06520dac75d83e705c20c6c231831909210f9e75d833f068a0c640c084f308c50cee19d8ae305d62bca19dc2f105ee2b6a194c02f018a10b42148a05093a0c34194833b08e62a741f3433b885a10a4502802f093a0c3419d8329885a10a4194433b88e639c4174416b805e10b4214816b06760c3451143e787722b8c17c8a6687730bf417b8a60867700bc19d83f302f60ec652985c0867700bc216842902d61b742ab8dc1063505ae01780c502d60ec42ae8557067639341db43b1818a05ac17082c7005e0c6c062816b07720ec41708427030615942bd84828773031413a416b876a0ecc0c0855d068900be0b5802f018a09042158429102a282c1e58b0f070a0e24571897d1525) (ReplayFast.packedGroup 6 0x173c40b84310866019c41d83f707fa225a41dc4330862019c44984031121205e1fa817702fe054a3c4c3bf079220022e7c3f51d410fee1fd8a311452100444043fb87f622141fc887e87f70fec2038a2c8a57137c204852a8a9f15742a785028a9715a46f242dd9e7e2182133cdbb0f120a1c3c54083850e020a125c26705ba3cc4125854b0b9d20561e383cb100914ce2b985328eff3b843bf480d81ba08ba405c5111dc91dee27585028a37048428d47758ada12fa3b9c57d0b820cfc0b98d19079e0ba23b6c41302561db23b7c04d1d9904c6098851d1e351db60ce81508ecf027c00e411b82ce046a371c35b03323402099c2c5001e04ca23bc5110a610ac606e8261078603d477c82b0806700cc72d431b88ee3d4a007c00f06351b7e0078b148db7003c7d246d7801e3e82274c00f09d11b4e0078fc68da3003c6ea46cf801e3f5a366c00f1d75024e00780928407003c10146c9801e38520a0c00f02811b1e0078d4c8d8b003c69a46bd801e341200ec00f0039118e00784628d770c342e146b9804a3a2230ec61d06551ade0be883a8d0b0f2434246b5831e247a1e0c4a507811ab6155876e899b065426646a78ece3d3a23fc19708fd1a960468dbc89af09a43bd44b389ae12ca34fc57f0ed90fce0cd83f288d70f3c235469d8ae23e6a017c02f15191a5e0178adc8d2b00bc5804693805e29da348c02f160d1a360178afa8d1700bc57f4689805e2c2a343c00f18711a160c48f188a7f062429f42b584c20ad233fc3571bbd19f61418f5c824b04947a44671831a38b230ec33108260c922ebc051039d170e04b85c08b5b105472445358aee14d22c7c02f155515360178ab48a37100430d44d1805e2b4225ec3c91d4d067e0cf8dfc894f18746e941cd836e34bc2e181cc88c30234284445f880e368222dc19b0979006e0c98265003511060cb8f6a873f102c192437f8afa11321bec2651f75044e0c8805702250d9e0ca83c908850ce60078fa117650b762aa854d0d0a09fa16dc2db0c2e189419c854716590b2e06c80dd10810b2649f8e40807b0bbc23480230476163c01e41f1917e0df436286c883d31dcc0f881e905ee0bb45c842c785222212162c00f0a2e146c7eb42af96b62d7c2688baa83e307a45c182f1170907a617a82fd05f63322033c3ff081210145274065851a253a031c18f031a062c3a8401b8ade3a6200ccdb9029d003e22d8d09001d00561dd83d0801f0b1400d839f059200640328063002a003c033846080c7018c16386b90d0e19c40f486cd0d6e023c25381b703b6175c2ea85e30bda340c22086cf055e1b4a032c6bd00ca07c434340658d7a00541bf800f03e2019422f42c58dae006c34480190d760b24031837f0d2e03cc16286bd0d4a064c371811b055e1b1c2d386df0db6189476a42c5803607ac344401b81460b2400a8019001e019400d84610d71006e0078015014601941cf82c90032116c0e480630b5a1b5c00d8b45036e079435b401b801e006c35e826d0365006e1bf800f002a028c032806300360b1416582dd032e1b4c15786910d9e262c08d84e5167a169c074862506ce22f436845ad8592003c00a80a300ca11861bf845f902a018c16282c70a0211821cfc2c900321ad434f845f0cfe1a9c2d6834d073d16b6353868b00c60dfc0798e29032216b42cf80ad0cde021440586ac88bf0b1c33886ad06fe00540078067102a140444442c9859207bc44742c985921a2c33e869080330064007837f002a019c280881485930b2434380570d4d0b2602e80590cfd01862b888988033223c00c81ef08be2474615880d00c20b1c1658de30eea0b24346805d0cfb016c33e468d80c60b14163846196c61a345b242c98d221b3c07a82c888bf018416382cb1bc6018c230845f08b603c40c0880b0eea0b2434a867d0d261a4402d869c8593064c164805d00ae1a1a164c06306fe0b1416382c916c62d945b3811b0b5a167c34686cd066a19bc343477580c2018c163868b0cfe1a9c40b87749113018c16382c916ca2d9c19a8b688eeb01645b246a580c60b1c16488891dad1a7616d8b648033006435e468d85d62da2031c45f08b6018c23082c705961dd434582590d1a378c34a869d001e0054033895d111e1a940f786930cfa0b6c1a68b9092bb018c22d868b0d3a016c73b867c91133cf4444491f880a359a3bac775111f116c241439f8d4a1ab216ec687032e0dfc447857108860e7c32086cd0b3e203416e86b68d3b1a44031c45b090607bc03141a38afe068c69940198afe006448f45cf82e234ca1cfc08d06a233e4792406388b6018c35e81ed0905018e0318c2b04a20aac12d826503e6173c33f86a70d3a1a7c1cf8059123a06044058d81102e0d346e98d3d05b9018e00a800f00c60b1c40680190556096c1328d810b9e19fc353834d05b601645c8493f9a0e0b72499c29b024239f248fcd3302e230ac48ec4ed0499223e1ab888e920f15a421f41178856036408b489d97b622745f148bd86ca3c0a44ec38517d122667578f5687d70d3c1f5488f8d0e0d441ad86cd0d4a1b5a444c34906aa1b6a357c19919f112ae14684aa8b9f0b1c16586af1bc61a7a0a2c29302890de62e7839106f232a2443c56b0a110f062b784be86ff0dfc1e183c10d210dfe1de837f08c2117c22d869507961b3a267c057099d)) (q (ReplayFast.packedGroup 6 0xa1c5184445888a1f3421142c7858e250c420829312c90b0615c899b05810b1e16389d3052a218a163c28f058d1e263c48a230786201218dcd690635235e0bc8a4c818f031c46b47cd801e1562129c79b04a61e7a36ec2630db9083e525820e863b123418e43e9902a37c2064c3e90191083e3df82651285032e06580c71516083a191c48d06450956131825f04aa1f32579c40b1d21292e131825f0fc912362468a4a95e31084198452f8a5e0c92408c8e911f60d5447c47f39ef21fcc408834910312bbe06b811895db3cd44744adb945e2b6a575c19d19a92ba608c81951a6d2b9e3c489f2822716ac0894ae58de2201c1ad88048fb3099412c87d8882b10540aa49399272261a571c4ed04052b8646788db050e23f256fc45709052b761ee833095b73da44f9439f873e0cc2461c7a51186096c46e4895850e234a445c79d050e1eba438c87110ea222c44a49978526265a4cdc34f13352b5648e89dd93ba3e0a569c175029d1b36366834495a3009c75444f589ea1b42534c56b08c129360b8814e931715ec4c545cf85f2173a295c2950a5510ae0c6842a92070e54526466d879a240a28bc56f1f45082628b82088963063c336431989620c62499c3531b39217e1328fc29027062c42f41178312045a1f3c02307cd10ae215893288b71224409438f8946116a1c5c38b14d10e36568838f07192b4666b8cdb073630b21cfc39f065529a61c88a6885930d5c1644a8195020caa566c00f0845277669189dc95972b143f5894b04c6238a562cac504c2097c3d54ac58f8a099445a4ac38fc6035c43042f585ea322a55bc4d3076d235e065818684fb235c42d4209841209f2530c57b086527763f282590fa10bc61788c8d05da325a4cec9dd0365235e7a18ab69043235c4104987930e1fba49cca610f5d235e4ce8293050a235a410c82f1042208a103c20704f519f629b8477083d0ee61dc88ee80cb019449c45ef8cfa17ba35ec6bd076d17e62fc82dd05262aee14289a892ff06543f2492191b224840db897e956f2664431828d13a52ad641f89410526256a064c0c90b092ace201840511092ac636b8564955f14945d14a45948a149464d4aad8dae363a555c26500c12aa607a8e18954326dc48e4491873a0e2465c435f8aaa124217bc02b06bd0bc617b82f1191519c60da81c5109a19c254fcee108e63c3c1744a1b8af6130c27d898a8eff1dfc2c542b183260ac20e3c1c70022286a54ec1a501692a561b981f0930f239c12e898695271eac471825b11892a460db8d28951f1014201882e931323a44c4892a951b13a44c54a8b854a061a543cb8115072dcc1ce8b3695030c941f1833094ff2e345da8385175126260db898894fb3d544744a7b854e118c27a84d51e4129e646c806111dd29de4898da511cd29d620f847708491e56133879494e31ff43f1878d028a1fda535c1810b810ebe1d7855894d30e3c6214a47948e2dba279c47309e5124624886de85fb0bf45b182f716d10bf617d82fd1919299e2038f588a3b14747714a6589a6360a19ec33d030d298e03382e894c3096c4644a5b873a2fb24f2c3f70806279252cc1950dd929560078f2694a30e1c1ce8bea949f2efc5e3838517850f7621283dd065529361ce839b19ad0e3e1c98395071e337227ac4f509e2118a525c48f0ab1292678b84cc9457172c66c44d989b2147a179ca2b05e62dd41758b7285e70bcc17c8cb4948f324c17c8ca2948b2d8463e82ef18fd28f66408b6105f231f251dc6bd05c928e62898a378ae614c2516cec906921d2a515ccbf16f20bbc65b49dd801a2772514c3571295289e51386e901be1b92513c0d901ba1c02512cd731cd9288607d891c9437003c4da4a198d7a0eea082c0c70209285e294852719e1280e3278aa093f31af41da49e1937a0d4c4e249dd89aa08424eac97d047104ce0098011090204ca4dcc34b06922942445c34b111526d6247832487d30fa435b49a19f260ae24cfc71506a223aa4cacf5f0e8d264e00783f093170a9416285588e331c641a68357120125ae1ab806092bb024c05a493f9c7a136a481c19500ba164201fca35007d1c2e481893f0e2a23bc51a870a927f0d541a5871d146a2402481c8f112221c7c1a48a3512050db636f8f0c86330c6428c836d068d247e1e480dd04c215c41478f2a8497080412549098aee105c22548ff8d0e077a45fc04b008e061a2e7c0230b9d22f610b8d6a91333bbc1b943b985520a9c1dc884c829306341308148912f02342518dfa8edf23fc1fc890480cf019c3b7431b80ce0c6a19cc0670671224e0338fcc8ec7019c3b1458580ce161205fc067017d22460338d16815f019c057437180ce0dc2447c0671f9122260338ec489a7019c269483b80ce3f623fac0671a291dc603387708e07019c5d944d580ce1352364c0671c6d032603380c88d8f019c364467580ce19d2338c0671b1115960338d4a8abf019c363455980ce15920c3c067030d15460c6828f1f8219c221aceab07922422219c4e90a050b9e033876f05cd10c60f786a6877f116424143b9931a06dc496417f9eca0efc1e487f480cf019c2a88431086a157c1e8850282ef1d1c381875e80cf05dc6a3817f029e019c1dc85590aa210c421985310841205e40b826304be1f8a40bc7a104c223622e7c0a707cd0b7616e887880cf) (q (ReplayFast.packedGroup 6 0x287a08bc481001e085c18b83bd155a13e44c583cf0b0210e425c8e090656123c3678a7b098e139c08b80e9148e004c18d8450822f07bc25c82a108b60d8429289310ffa1d7c43c8a0f022e26421b0cb6f1926328c5ec846906c11c661d38762809b01345b6874119211b161758b648b0b28a4394452791c60a4448943b980b2066467c84cc875b32c46598527195d0d261a4826504ba25e21a4c7db04b21f2a19ec7210e260a1c38842e78af6262c444402380b21e7a00ec023132a07940f686c50972007412982e7109a02ec55f8ac714ba2b2423382f90c720ee449085ff14063a9a173c1ed003a094c261802309f212042bd8559001e35140d9800d0b0a127200ec1ed090212e41d9801d0176020c3e782e504fa0be45828b090a4a2b3a13eca5f14de1494536415b86562772041c0bb157e297417c88be803b130c0118481076607b40d8808313ba09f409a82e50f9e07bc27c898b0af60cc4195848d07a21b3c26984e701c60534062801d030e056c1d6834505e61c6467285251ea100760c08e4b003a223a0adc187075a0d14179815b00b629fc2928ba3171e07ee1758b9682b707bc25c874305ce0d2469f8ce502b6347c292865303f62fa2173c74b04ca1bca13ec93513b9020e0d884c3004607bc27c898b09020ecc0f281ed0d8a09f41738485148e28f43c487cd0106016c1ab8b6885cf12042bd84f90ab2003c10b898b09720cc419583f5091a1b3c26384e701a2038c0a680c51336291c2288edd067a0b9a228ca451936114423286518c4219424cdc1ef09720a844cd8a4b0e8e270c3f189c700ae15a4574427d8986008c0f784f9131612041d981e503da1b1449a827d147a12124caceef07a124d6240857b09f21564007855f15e122a659f839d1761228652d8bc48e871d0c3a8407f8e2601fc38e474185de3262041c7490ed61d042948082911726d455a485d8e261bfc14987208f6f26544e147198e321eda40dcd1b05a1139e26a823880cf08841158bfa803b019c00e445b9966315c2738c9485432d8463e8c8708b6314208bc2a1011603cc08b46c5877a0c5a2e3c1e51dc1139e22d8b7087671b146c7437991161e7a18bc5a90427084c01181e506f1084e10980230b0207b468c8171123a1f3c0f4831713b9084e2d4802303ca084c1bccd7b05fb13b472242138046160468c817103ca07bc48e82fd0426121217ec0230b02346422481750986102c1bc82e305f90c5e26183171c890de62c08d1902ea05cc0b884c309d611ac1d982f5091a17047d542fd86f2329a17ac4f308c61b7c55b42e389a60dba109c2fd05c5013e39e876a809b084c17a8b62804707b40f281ef00461204169804f05c6139c2e381e91dc20ba40268ad48b8f07bc01181ed05a6013c53e82e289cf075c4ee404f83ca07b401182d30902130c26284e71dc2171c45482a709da29ec027824d091a29aa2e3c1e500460b4c2738ee10b8d121630f84848f1323e446d871711421e8c02c82c88b8f0bf40f281ef0f12187c0eb848593122d12171cc9116da327c17c861e8047130c26281ed05c625f440d80230b8e07a442e87ce804712e46488b6d1956327c233802305f235542ff864f092e1214530481b85c625f440d84e691531f3c1e383cb15261f543f544e783d205fc7d981830767120426184c509ce0eca40dc4c50986171e2818317890213ac18b84e889cf3ecc0c1845d090213142758fb31df6139c246817913250b8e2d482e289cf13ac7468efb07be1c0a18bc2e906ba012418785c085c7130c26281ed09020cac18b8a61091e0b8c41d85c685c70c3c18982e31f560daa18bc4b903da131426183170366002400688a903d224d440785031b1e139c274881b0c4620ec1088d111ca522a6240877b05d10c5e25c84c5065629841878313062e06c445481e9117e12342758a95047122a61ae8a3b1f5609d2129c25504a622a24c3cfa706b924e664e8ca5070232821d9c4630dbe134c1d9493599222db4655845b18a91e5613387950fde0a143f048bf81762a9c563845b14b91f665b4810d18250b964c387d9127102560d28094809f013c17247b7933e23ba36ec47314c512de2ac8771096d18c623981e8819303240c3447b868a027c6e242e59dde0b8c172847b0499172625a80a103bd0e0e00483828b8f07a43e745639e4235ea24cca370aaa1e4a21bc3f91c8e1b8c31d81630c5e3472129c6dd04a5095612a84370f7609643db443784ca097449a43b5917e3712176cdc5002610da160c88d07de33fc1d983b508fa1262109c2fb05da2d920c2c7a1079223ba063c0c704250116128804502ea154c0c285630ab6351c51b85011a32171c03481ef1f3a0d1470980bb02ea05f40a78ad700d207bc2a981751a321e44152805110b62acc16045c782ea05f40a78791054a158c0c2805100d207bc7ce82d5068a02ec19883f515ae0b0642d863110421a740e785c90b8e190c2f982c0808b140403481ef1f2a2b6402280411f66351c27f82d51e5229940f849b59462271c14a886087170e2c1c643e186620cac1f089b4936726cc4e982851109292e47988d9050e2332518c291051e21e218dc31b05d1288e4e389c307f227024d7ce531dda256a1b8c37103e1266e4cd8ea707ee100c507499b934a0a1c50947818c3a2b723a1c781050e1d0a3e6c9cf135e) (ReplayFast.packedGroup 6 0xac0f78f9c805700ac059803f1f3e010c16a80b103de028c0f58045018200b46558c9f17ae324462a8467145e2b42016c1eb008a00b401580b3007e3e7c02182d503de0bc476c8adf06da2b9a060c54f0689010e015804309da0302021c1e30086094401f802b0a0615fc4ee80e903ae00fc12482d5046a2a52060c1eb13b9010624684b6807f07bc01580c109fa13e428083bf1db23e5416a80b3016207ac0f180431b2600b456c8f290cba00fc02089dd029e085411c82f7019216fc6ca8d83029622fc05d40c983de0f4456d88ab157e03220a7ce3d0d9206ac1fd842515b63282074c20f11b61e8c13088b0818302c4060811d068903060f784f90a022b7c05981e300863e4407488910a6e3e546c9802d15b2197433a8cd3018208e2074c4fd0ab500ae49a802b09fa053c16a832b101603a20a7c02b03de13e456f8ed9126a0b541f0839f0f020f441dd81831e522242015c2d5065600ac49a80e983de0c92015c3710822102c0a780e900560b5405980b103d601146c9802d03c60cac1ee8043062a0c4c1f189f909ea19d40c3810504710e2e03286ac86e30b54198414f805603a416a80b301621db446b8fb306e103a601582d501660a8c0be8553008a390c0a7842901760a942b082a30f260e2c1c98a84805724d401582d503de3e5476c8adf0c3a03a2192ced915be0c9249ac0b1068a07bc79449219b2e0f0247fc8ff1f1a273a47fc19b12fd22ae2758a1891330f146bc427d913209f220ec41d02a91d5e4fa875706a627b2047c9fd011e24b2072c19d02a6038c072809290e728fc439460f91060d544404019833a00622bbc9c510ee28340a28a148127024c0a544cf8aee14c21a0c34111560a3c267437b86f62e1a185c07106151036206860e917f2b0456446df8dbe0eea455cf4710c1228e1c48b9a912b39740f4455b8ab614c2427c3f3109d217e1f9885f03221d42447c401080e243242fc3f3109e1faa42bca671e6d213e0cc8a5890373b043c54125951e049448941c18382080a293c52711691cf64b0840312c9074e39e81d287e3155c1f847d58faa260a3fac8ab11720a1c456438b8f2a0f2442d431d863a25d41fe896c818b0ef41c540c1818203122d6c12b0b591f861348ae28bf30aac2fc455d831a217a1afc55d06bd1f6e72c899c8f9b15ec54647cb879a2922299c4110a65017e17c805e8f73127c25084548e8b10640aa410f821e044459d44f188b213c4790473d804e387201ec1cb00790d861b08ba68e1b2dc45b1838516d502be0578c608d0f1a1c0f9437d80621fd2093cf610e7a1d14142870c822715bc15c837d0be2059c0894079824e01e222dcf4d0e910ea63dc845b12b10cfe1a18ee1067d0e06749812b070103261d483a7019118c631883448f731ee439b835712e51ee61ac83550e691e2617181f08eef134c0f8476b97620e145d246d38da6090a122c76b198e310410f8c788447091460e8cc30446319a3b5c76b0456088c634476b9812088460f476786de07c23b1c00b03651d0e43783ff13e10ebe26983ae8d6f068420c8d748d5b01ac311462782960e0a1a0c93b12820a1441f433f86820cfc04f8f728703361c7498459132509161228c05045631d2122c21f044230da121c17b02e6053a063c243048a031c35b818685bb0b741c0899704e20a3416e45ef938a28541498876894f129c32f453d8c4e0a0c14887e080cb019429e86ad0bdd1d0650a8a13069e2802032c6ad00ca14f236ec71511e20d6c47746d986ae0d5438f463181361d9a273c94310c60a244cc44cf8506215a24ececb19fa27d224bc4a50946228a242c191099d116e395835b12ad11463188482829705340a58186875f362c1ef83af0765111e36d80b484f333a467583971999031e0c38279018d11162888776884723fc0f943b389a6361a1c0cabb138d05de3ca882100ba015c0bb43619eee2e1c1c08b8e85430a840f9431d87ee100c4b8431b8f721f2414387ba862f244c44a88e285d704ac1f642e980ae0a62108cd2d0089032e0658210855f38bc67f85c88543172467f853884fb24fc539426782ae07c2114c9cf1f0e220210ec81b092d020e04182388437130c4c541fb8db223e20adca4f14a22f745ef4125881220aa08bc71706ae23e207dc8fd0812209a05fc755080e1c12057c0af045208745fe40af9846086c635404f880a3a9a00ec04f003a0c5c0f68117015e0a9c4ee40af8b0207ec223848109f2130c07d83b303ca262c1e78703001e111409281b1015e247453d86d102f206042468078815f056c057848d063a0c8c11c8eb90022026c05f41fb889a05c456a411789020c5c0f684f9009e130c00e83b303ca262c1e785811c120cac1988447022e0a9c42680bb0f9e0b9413e81cb05f2208456741178986262c2408703091a045c53d87cf05ca0bcc133882104ca09741a4828d109d04ce099838517360bac5c9413383f62e8a08bc48105d204cc36e40fb84a60a9c41c891d01f60b9a041c3730939013e18b801d079e160425c84c3009e35140d9849d001a020c532404f862e130c0f78aad03ca13e44c5801d079e12040f684b9042e06c40418703001e1ddc08b849d046a1de42428a47147a013c0d08deb0296298c522845111fa1dac02d82ae809f16040f7842301d22a240278cb11272004c191834d0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1a03ec50100fa08dc2d485cb186101f603e80b7046e0c941198217180a06b45fb407d846e0c9410e839108ca01f409c814d0a022cfa03ec217046e0c9405b852500fa11943108600843b16a411b8325016e08cc10b841e80fb08dc1928233099601f42d48bfe80fb114c11b832508ca02dc292823309962ee424d86530c06132460384c700fa009c1cb839105a2302c6048e570aea0e940098c0115b2109203ec237064a02dc2928465046608741f384530996126c5dc8c0317fe194c0388d0b004e165c301807d05a20d34602442585de2cca1f3c237064a02dc1198217084a0f9c6014425884a08dc19280b70a4a119410b86511c35109611b8325016e149410e8465177e309c6148d0b1a260cd43298c250b2e2a6c2fe8b38883f2ffc0d68bf2843b08dc19280b70a4a119410b821d05aa06b420f848716622edc24d86530b2e2a6c5fb441f842e08dc19280b7043a0f9e0d68bf4843b08dc11980b71772300c19284650a4a121c24d86530b2e01c416a8b331a4230120d6c52508ca122473d864d000717742ec800282730be431c40038996000a05bc14d046e02dc09bc5a9183502de11b8bbd17e22cdc192806f08ca173c60e40a5873a2e3201bc06f08ce173c15f8489027204dc00f8665043a18e41f385670bf602942ee8ccb094a12fc32f816d016e00dc0d6441d884a107c2b984768167064c059414b87fe052a103c4030839026e04d8fb6825b04b410344d590be133e21c884e886f0d6c21b42ed85da35ea260c71914c90876233821c896f37dc3b542df88b20b7a22bc473130d0f5e28383f907ad067e209819e8897105c29b442d860e36da20ec1950792241a20ac18903160634376420f841e239c45c828f105d0fee1fd8740882307bc7be43fb9372290c1aa8a408293064c1478f8b02910fce13681f287b31fe4377835b0ff502ae0cc8ddd01550eb64e1835b13890e7e093885b06ae0b721bec37d0ade15ac519437d93a2159c4e943718db21b721b6c52301950c9662285a9186630dc2338325029a2d0c31c86050b322f1c6a88bf8864b0be40a68b4286370f3c7d942f78a7a0c6a16fc4ef14a90b6e6e2801c82df05bc13d42a58a020072124c1ef00d108a61d68c89190a148c643416f854a05bc0bd812906f903b611a80ec843716a400e421589f2086a063c4d5018d08160c48aa481070814278408181060204142821481031f7c124825101060b6c4bd80f3042a020411485711b19020667d80830492085414280811366268c02e8535135a04840228251146e14dc28283f501b20f2c08c82230b4e26ac31783cf07b22ec4169838517110b6e124826905b509260418215050a268c041821503120f2c12482290ae204fc32385f7016633ea124c083042a0a1404089b30a6a26b41e58a37093214141e789ab049233ea041c78f10de020c16f87090f1e21bc1e58863032607bc4d8856f05b60944134885119f603cc059805d1bad0b7e04089b3155a33ec43182df04ca1e3a16fc8631362216404089b305e2110474d82df10f50bc61ac886e85bf15cc2f9864b0bea17ac1e08837068614dc23b830707ea371c43f4083810226cc2b982db10c614dc298849907ea0b4c1de86d7136233ec2b782651d4e017414c888101a20f3c04142db89ce0b6c42c828310810b6e142828f1279085610a89bb010226cc43185350ae6133c28682db05a6272c67d83cf0ef601143f2805d079603645c48b3f1b161daa16dc9bb19f61f944cc80811366218c29a89cd0a160f14124c05d044703d40c483ff029603642604215810226cc2b9867c810302047a2886281030a4c216405f88b2115c484844b0816147a01dc4c30c6100e65e880390076364c5af403b80720b7c1118c7b189e007c73685990caa01bc23383e71a3e12e416d4039849200e46398bd1029a2d7c00f8c7b08ce0bbc31c85ff010231aa01cc21517a205345af803918c600ec62381cb18f631d4053805f13aa31c201dc14d16be2f441788c7a807305345af8bd118f600ec01c8c73188e0bc677081d518ea35b462742db85de120c2398c72810302046274223814e31d210ac14d16be088c16d8d6b18e20bec10a42db9a8e0b6c63542df9ad631c216dcc0d18f62f4409d82db18e2119c0e9806f189d0b6e6b58223844609262d48c70844708dc6068393042b140463c408180de17342ca864f1ae202041468e7a841f083c14a82931159083e40e82911045075e335858a80cf019c79c8c18815702ac35f885e83570fcc15c4183805602d200ac015029b00ac0344015955a05347ce8014829b053455681b3001600347ce8182830f05f456941838ae6060c2aa85308307235c1218415083a061c556841b03060efc76d41838ae6140c72a811d146e0c8c289834711122b6c11181e912a100560a68183046610540c184db11ae106c51b84990aaa00520c1c415030e08e428084fb146e14340c1414d955a106c0188d451a8e038c15e8537029a04742138483077e11cc7c7849907a222ac76c895d0845061e169897d0839060e77d876682d3161c16f414f80b21c5a065ce671bea39ea063c0c70195052e0908d58821327843a340c18ad2152c0608df8819319040b38d9a8183059c0b08169021102ce13282b8816303d41e28f7a808709ac0eb403f811a19bc16d859a805b284475389c48057) (ReplayFast.packedGroup 6 0x86a0b9c1ef00d21314128855509da0794338821a816303d477f403f81ea064402c803e8087073c0b9888300860bc41b94043808610e43c781950162073c0b988830ada3bdc0f08d5f106d073e0b980430872073c307886e839f218c058878f00860184132882682e707b443780b110c607bc384804303ca209c41b805b059102c64378043079a1e3a021c8810f1e02c40f7870910de0164556888502e621ec1a6808d104e010c431856b04ca1422021c17310f607bc384886f069a1e3c02c81910cde1674304889910fa209c2cd85d5039e079c41b80431f8a21420b9c1cf10de1e3c2be844f095a350c0b8817310c60c041a282d9104e099422b887d09d6107c17a41cf8f1e07bc384886f00b206441de83cf10fa03d401f887b0a020b4c08681a7911a07c204fc5c1013e1dca059c6d707c500fe1a6803e816322043c78883034e209c058870900ae220c431856f016617c42e28265039d02c60d388630ade1e3c05985f10b5609940c9886f016216fc43e41a7904e07ac0d3878f0d3e0b2c035870905e2015c0348b3a86e707ac384415786e63bbc0ab43b781b2037c3de438d81b2037441f43238c6a163473543118f3a096c45d42ed9a921dd20ffc1c505da29ea080c1010d7a0c4408083b703020c0201bc2e7001e0c8a017c02f006d05b601785bc827300bc0b640c5818a0e3409c81ff18790ece4d7883311150546207812b034205421cdc0ef153100be349868907661a541cb8697073600ba1d9c6890d220ecc3458465085e13442928d0b0d1a16242a68221035a163a1d9c3850d2e0e24017c97d005d0e9e1da83b31b160e9c1ef82e684ab0f3c2be877a80fb00ac0ce807d03d6111c12a407d891a078c0ce8db900f912361288aa0890f247441c80ed11ad11f63fe8265138d11ee0f7898503de099412c87d688bb059c1614457832603d405883c50b4e16ac31285f11f720e8a229c6df07a110c6395895312823a6c4ac40e59f5222ca052c0a501c9031e05280c68127029404943b3814a0eca214c0a50c4d0ebe05283ae884b029426042f5814a0bd2171c0a505c50c8e0528322883f02942464415814a157a1f9c0a515610ce6052833887cf029444943e3814a22421eec0a511110ed605284d2873f02943b84399814a1c0a1b8c0a50bb50dae05286c6862702942b242e7814a156216fc35b1b490b6e0d98d6b00120b6a168c2d1145a1eda168c7b706ae3b220ffc39903fd0b1605285e709a50b0e0c88de685531b741b8871d06b22442153c1930a81010605284fd0081043e0878f3a838311f40e0421f843e088419242a38fca015c46d427f88622b6a11bc0a509860b9a0cac195031222020c6c18d0fc908ce1ac834b0ec108661c88393064907c62568e2f08f504de09b81f1029a2cda0f8c1f11842119c5de86390c0a166460e8d5117e107fe1cb832483e30be460e41e98f920a4c3c24187895a115c3be4175832216bc714413b84323b0a052c5a90149001e1618071000d038620a8f5b10350296070884d036a04340528d38821b07bc034801c81c30a9c15180b9802609ba052c2a9054600ac0f9407d95460ed203bc4750ac5017e0098d6a8053187c02d805d0de1004e02f8029002601f403b8501072a336202fc187002500a6009807d00ee0e740ba81e900fa004c02f86670b2e085c0d68029179607c462c405f842e05d40f4805f0025000e0018662808b07bc3d640138a02004c02280a505a6336a052c0a5008a07a403e8029004205d40098217021a0b4c05c8bdf027603842d285dd1cca316a0f8c13b1c650296022801305a6337a022c2370b9600a402282fb05f233aa022c07d072608dc03e8175005207a40108c5f008a17ec6aa40458bba39944504029808a004c169802916e6061c5c04029808a01f40098175014a07c41698b8f16a607fc01485d1165d07fe0f8813b165d07c61698217073a132c05c8b4d04e607fc59440a5808a2ed403e801305a602920bbc2d3167905d6009804500fa08cc0ba82d300720e745ac417580260b4c0f8807d004205dc119803918ca05d409d8bcc83e308cc01c8187873a01f20bbc23302ee140463b41778466004c0bb82d318dd05de1c9807c82eb14942328bcd0196313203bc0350026343a02fc4650a4a132c270401383d205dc02f84fb04da14040228233046e16a42398aad00ee004c19540778af607bc529898b06560c3c23180771f3e05d43bb407780ee061c3bb407780ee0b720f4c5a90a0208dc311401388e63a3c1ae801100260dac0f4852e82ef3e7402fc5a900bd02ee5bd8bb10a4a2eba03bc79502ee216c1cf83cd1739017e0228233046e01dc05d805e82b7056c09d8491198907a618982df08c505f625981f0817709b4280817d03d22ab42bd84c3066202ec46b818708263ecc3c4417d858a09fa05dc2dd0c45017e022850102fa0b4411b80771da213fc27d805f00fa078c05d81f102720cac4db83dd00823ecc22242d194a628d20bec26d03620fcc73a8269055e3ca421385650846005c1f0417b83be07ca02fc077046609ec2138f29090614041d584ff1cea0fcc2b281df02e6017a03bc17b00ee0caa0bdc17b02fa117452b8a8082fb05f4198832b07c605ec3668ecf07c2159210ecbdb027632da09cc38d120603141cc8cf4817702ec1c98428808b09b402240b79f96)) (q (ReplayFast.packedGroup 6 0x50c46a825102b63ba209fc915089623ea071c915002a20b40988911080a3b9c022871f0f5a064447882a9087a341c0714131826a19cc45b87ad0262245414a82f482633c1447d4045808a07ac4724045808a0b8c4884045855601142b883c9059209441308ee9116e060c4168b25027e235431f863b1e1218a431781311215060e02282c904c222dc0ce86db03050b261758403080a0fdc16442eb897a0112098c04501ea15c4155891f164a02c46c688b711aa243c0988ee885c706942be8045089a23ec6d78d7d081620b448a890f059f048403942cb823e01ca164c915105a16b448741bd801200440de86d0857b128c2b6833685673b840f842a189f6262a141c28306ae0d6440c42838df60d5437c40af83420f3c7cf406780ce02ba13bc50702f505666e181591b6d08961ad868502ce1b8a111c1670d0902c60a585430161088625b837a83a30e0417541ad844206b2089c2650225073655c806a83570a5428d40b1878602c201fc3c5007d019e112806681830d5c06041138326044a0c6c199086d0526130814882f70f0c11140a5814a3b4208bc11711d105ce07a813a82b739fc6c241438ae204fc32385f7087206aa074c35900b2221c0b3817481c70b0c04581e1114d02d63d6871f00b223c2050c2cb1fa222ba03ec5691c7d01ce6e182931c0614fa034c0a1100a01cc03e8e3b01c61f944048043052601a44038da106aa1fc203ec0a1100a01cc4048403016a067403e80a101c61f944028069100e0e3c1db87fe816b028407187e5100a01cc4048069100e1bc457280b51b9a196c14887bf0286277205ac07310120284201880480fb02844028069100e01cc404807d0ffe145425184030142038c47f880500d23a74403407d81d2025c0ce80e30fca028440287a300fa349c2f885c50bae02d2074c073101201a407187e50142201457280e905220a1c29487bf0fbe196c094827b04022772074c0a100d21bc40398809100e038c3f2880508063732071c1eb00e62024050880500d21bc440381e11be61ed2050c7f101d21f940398809014206940ad8291050e0a4c3df87df00861b6c0948aeb01c62a7476c836a82b701a440380a10f46078c3da84a501d21f940b987ff1f1201440ad41738696145c6ad8661008617dc03e82b282bb14041d5415b829a0b4c03488070142078c3da84a5014603a43f2807310122dcc7c48b2716fe2d2c1678adf077e120c3ff8493144a15f41cf834b04e2356c28f8e0f0085028607487e500d2201c03988090ace1bc40cb87a303e6225c3ff80a1096a109c0bd414380e6202414382930fbe010c091c129040209ea086c9a1014212d40da81de81d301a440380731012159c6b181eb0de20d640f080e90f461ed40ae8d310cb21754697826b0fa103a6034880700e620242b381e10f463ec43da4073821a048c07487bf0f4601a440387f10ae61f9451b8537023a11dc28983f510061f7c14182b30bea17b42f985eb0bca192c6e382770a2e0c1c0398e6b09161ffc30a85d303a211fc2e186f082471fc42b9810d0fca01a44038a370a6e047423b851307ea200c3ef812304a209a40a1808108360fa440241438fca01a440382b30bea17cc2f5864b1b8e145c18387ff0b860a82091c57308ee200c51b85130fbe048c29b83f5023a01a4403810d0fca00541698499008602041de818d0a9212a42fa88050b7209540a182e301a2056a086c7a3021a0944034880704d607ac01487d10de207843da808b039904366b18805057a010c03488071eea1bc471581e10f6901a60f681ef00521fc43f286f100d2201440a83571b4a25ac164817313ba1ed404084ed095e262a034c7e50902043427c80691006003c1cc410d955a12042c082d303de00a43f887a30de21f940cb88090ad60bf415c89a10bea06d42d0810d0d4a1ffc1b88451952e19ec56642fd84a20bf44ee406983de00a403487a30de2065c1e7850110020b4c00e81b5067220242b58507134205cc021814b089f05646e1433989f20ce2223c05708c110d60fd8f7e86f72e241bd8b8e869327141ab89e686230d2418888ca885f17ac7b144299292253c7b1883c87cf28ac2e58c31072a337a1dbc02b1a810dd60cb8164858b0b141ba42338eae08cc50e834d0ed10e3624e877d0d4d05962b5816510a50dce77084790689012673084591dba397c024842883bb11cc76e410f9e76043c3ec407783ba01da192c06b032a06ea113c17f05f10896113822506490be617c814d16d90be65eb8c9f18aa320c65584891aa2166432a8d4f1959053e1e78e0c8053187c014814f0f450bd678082f180d604da165cfcf1fa500860128021164d08de2918cc083ff004c0d940f98f4a1e843cb87a7086a03e43cd41e78526117a0ddcc1303762cd40f382d5182106ee60b8bef0376303c24485990caa353c19241e7982e119c0a68b3505f218e4302859903772eec6a88bee836f06dc32b85470375073e02f8450832b0e341db878c82ef33b42928cee82e7130c2628251090205cc4c5817703ca06540ff84c3131613141f38a21046d065612881ed03ca3c8412941778902094400a81ef098a130c0b982e7001e3ef40ca8487131601a40f285c71e4229ec24782350b521034195837714fa0bcc570802902ed06561288194838b1f54549419583de01a424081e5038a) (q (ReplayFast.packedGroup 6 0x14c098807b0b721b541998de9141a36dc119840110aa034c0034147811a022c4ff892f1bd20d0c2168a0c8263029c2b58521055617bc006875d13ea37240e7808d13fd029e0c9856b0a420aac2f782b70bea16e443b80a70812051a053c877014e0b3c50640a78396064c2b58521055617bc15b85f10b5621dc4fa840b15e61d740538a9702620ef450380d901ea3d9a0e5c521055617bc0e541cf8a420aac2f785771bd2072e7188a1082ef07bc022800d00561f3c1a5835511863e240e24157805607bc7c4821f075504e64ee802b03de26dc05a404189f207bc19583e1008100be0378467005e074a041c27f000501de0f28082800707bc12481e500060b6c2d4801d009211d47708d7b010608d415d800f081a0ddc01482f4809306cc00e400380be000c6a38501046100f609c803d1a8e2f041ce8be8807b2fa409c803d073a2f0201ecbd502720b340a68b2b02ee2f945f4889d072e2f9c0248be100ee2f2401e8bcf046a055a03bcd45046a04e40bb8be517d20e5c5f382cd113a13f427c8077074d05de5f48391027316a45ed40f985060f62073cab912a1011e71780468187104400640518e8e1c5413286ee804b047c09c401b80362e3c59c83951711006e10c88a8801b07bc0128051136e07ac0f1801b02ee072c21384831e5224742388473146a00342be85bf05ce16a425980031a7e030c62e80e6801b07bc02283f500a226dc00680031a7e039c17d849705da23bc452890111c60bbc25383c081871f3c17780c2801b109c48e82cd041a3ca47ce80f909fa0f8c686868f001a0f7c16240f9821e3ecc07c41cb804a01440f7817700360fd40f582510a020eac7c281a38a02073a0bbc01b03de009402881eb1b72032c166842709063ca469f8473146a05dc0ff8d470a0213fc189800b1da20eac1f08a7482ef032c1668051136e247407382ef18ba072c62540e781461f3c14b401b804a078c0f580e701960b34198801b00ba01a2073c5a9004a01440f181eb03de120c29b833108e6006c47e817719c90096073802b1656083459d802501462e8c5d08b4f03463e02073c02b01cd0a5e5ea8ad118a5039e5d1846901462cac01381a3169e338c5d040c399c20e1467340938062039c061809284fb0b3469f427380263bba0cac195026d0196032813684cf2b0c4a042458ec60c7a11bc06b05d606ea115c2e5050e0c4210eca11079200b200dc1ef00d223a449589bb13ea129400d4173937605cc4f740c980b203220bbc177046e330a0bbca1702ed08364be800283671de46bd41a397422abc5bc40cb8b52000e5ed8ccf196e31640018c29004a08746688d3f0a4a032a001cccf18b2122465b803119a234fc29281b3042e08d463684cb0005008e389802311b103f63d782910f31019e53980fd041900e60f081ed007215fc699817100ce02d6213891c80cf00e40f68d7b016a15fc2d48d630346053403382390072358c2bf8d33090611cc56f843302e209f422940678456019c79487da845702841d48b8517460e7459d421f9f220f8a01cc26d04d6140405a85a904ce07ac0a6826d0a0202d42d482ab07ce188c01c80a1043e08ac5d88219171d08ae23285250996138433485e9052e0b8c139839516a1087e5ae821916b100e63118245043e086401c822b17fd02d66a381ed0afe34cc0b884dd1ac600c42418adf08e602d47a0845285eb2e8c4518b3a85d73ccc06c80dd108d089e20f832a809b013411342e396662cc41398136815702341a880aa8593140403ac1e300e90aee6e282b300220f82146cfbf0cd903260cc8357099a03243e5428b80d619dc0dd425784ca0112125c53b0a8a12fa119c1591ec60f54296423184321b820d4c2bb035107f621283e51d59070e76f887105260fea08bc11703de2042002c5d903fa132c002845480eb00542b9811d146e14dc28981c30b52109c19585c903be01d41f041c384660b4c0f0824b1c5e05340e182308497060c1ae423384aa29d2118c081046629f464041c381020bca0c1c88d0b91056e0358a270375050e1e78b9c827f0d4c3374131879e2a5a071c8eb0e2a0d4c47840839af615ec04181411075011e0e1804706e502d62bf8432808b1eb407180b5116e04fc46380f304ae3a94488814301c61eb409f88c701e602d445b82571d4a24440ad88e5026201120adc0e30f5a02d40c188b6827f1eb407180b5116e056c09f88e50307098426f80dd1c7217c42ef8230827f04fc1358d6282b704fc07180b5116e050e14a828b105a235435b88fa827f038c05a88b70f5a244410386470bee38e4472813f052a0904416413f8f5a038c05a88b7040e191c2fb8e3911ca090417a40b581c602d44888143027e20b43d68fbd1c62239205ac143027e0116416815b008a053405a8b7d083223ea0adc0e307fa383c4874143827e20b4071814311ca0a1c46a81230f5a056c1e588f082b71eb4463814301c623942b580450e3e38944784143827e3ef4416413f81c6011438f87ad0322036409f8293051a239446a81310496244477388c7040e03cc31f85ab016a045209fc7ad008a1c7c09f813112221864478413f8f5a038c472813f11aa01cc0908e3d121d04fe07187ad05962392071c0e311ca245400a882d0f5a04fc45b828f05e904fe07188e5122a005441687ad008a04fc4888ee7164a) (ReplayFast.packedGroup 6 0x1cda083c00d0e3903ae00686e68187003439640b5801a1c02052c00d0df1028e00686f4812f00343904095801a1cea049c00d0e09024600686e4811f0034376406f801a1d32029c00d0ea101360068748808300343aa402d801a1cca015c00d0e35009600686f680331d3c006c00d005600640f781a2801b00640f7802d001a057400c400d803207ac128800d03de00943f98edf03263dac2fa864300820d3c006827f03de01341fd81eb1dbe1fcc2998a3f13f501360f7800d040e1fca020c01904a207bc00681eb004a3b7c3f981931ed617b42f285d50bea17c42ef89fd0946030c0f1808f125a2a440ed898d036a01041fd804d140a004c00681ef0fe607ac76f895705220ac2026c01903d6094400681ef1dbe1fcc139858b12ae07d4148880c808300ac006827f03c624b46dc89fd03de1fcc00a8d7710e201044d2820501ea2814139858b03ea19ac69280eb1415010643a81eb138600ac6dc82851f3235dc4d24025808200ac75b88750ff2036400c81eb0f2209444e18f6b0be216ac0298a050bbe15bc6dc81e3004a01343fc80d9003207ac4e1825112ae09bc2a88a0b00de0ad41de877f03ea08b2037c3f5026227ca020c02b1d6e00640f582510ada0094026804110c21f8c13384051dd501060158db91d6e009400c804d04a2349c2fa86430082010c3c6806f10f236d4439406f80563adc718878c80830064128802503c6010477e806f077a00640f5826f0efe05fa037c1eb00563adc3c88025009a0104037833303ea02443f880930a4200641288d270bea17ac2dc81eb01461fdc53881591d621ae4119409383de3ca435d40918032094469385f10bbe035c116406f8032094479687bc809b07ac4458a3906810106020804d123e256c51c893a809b1ff451c87dc8083010459287bc808300641288d270bea16e435a4025802600662d4802b136e07ac00c8041004a013448e84751ced01360bb800d038a0d5423d40259cee07ac00c802b03de003402080a308e611bc012870b0fe601743628b62804b07bc55e4019805626dc0f78019016a1f3a00cc01903de120c23985a9008200ac1e8804c803300ac0f189b703de010400684eb00de00640028c8717a6314421384831e5213cc6b78025189211cc1f1827113121a3c6b485a907ca0caa037c02b136e07bc0208573002a2b7c2418f2909e614c429b84730b521074195868f146a07f200cc02b1b7226dc037819d003202940a98093076501be0158db9001a07bc0e182dd1116025c0af8e170412118a020c5a9020e00ac54e8091012a0eac0378d63008204e2083c02b034a16fc54e8091012a0dfc1d5806f001a07bc083804115be2bb4034815700ba12cc386410780de00ac1d583bd0b7e358c00681ef009e041c4dd80690ade05cc06880d900323bc2083c02b153a024404a83ab008201be0158f888093072427b8202806b1e0c35b8378804b00ac4db824c80430a74012400596fe2e040028d451ad62a0a002cb27006a2d2c0108b8108ca347c32685dd199607542448b57035e085c0098b61009201140d98b47047606e40024049802600d411c897d164e00d45a580211702119468f864d0bba332c0ea80488043008425c806f084e2d1a037c4b916fe2d2c2448b27170225f401a8b57099611940d78b7300de041c2368f9d16e901be7ce82f2806b03b4010ca8702762dfc09b8b79006a2d2c593802100de12e47ce8b7505ae2ddc19a8e890646028c0ea803903e501be03784891702119468f864d0c0e04f416b8b76827b0c24199833505c22dd209dcb7f16fa04dc5c08b4b164e04f4010846506d9041e15f85bb03f103c62bd867b05a60a9206fc1910fc5029e035819480a70f0c33c404f808a27d40538a15005a013c6b189c50ad61fec0c98265057217d42f580df10ee17bc029840901e2102c64240df8ff609940538a150ad6013c2be8f151c1a1d743a283bd01a20ba2053c7fb009e00b420d887701b2029c4e28255140e03d41e1844b0a6a28343a181210652095c09d40a78ff6013c20d802d0ce6256406f828a809f00e40538a110ff60f244e2821d009e100c0a58876814f1fec01c80a681bf098c02240a784ae2712016c02d142a029c20d88770a6a283409083ff0ff6036406f8673146e271402285130aba0a144d340a7805a28543fd80df04a209b40b6402d8ff6037c12880a714220f24201826d0059029e4fa87fb01be094405383bd020e10640a389c5032615ac15c85f10b5609a47488045131e1d7402b82a6828f19cc06f410790ee19140a340a78ff6037c0538a0d1c1a041c0a3c6731389029e2058583138a15ac6f489ff0ff6094470683ab008a029c223875c81bf037c43b89590ff600e44e28189028e28520c4c251083605b629b83f50439051e0c984df052238c40a38a108297005450a41479c1e106c5068a1507fa059206fc95901be0a3c4e28289134e0a542bc8a1481bf256406f813505e1041e083805313fd04c618683f10d7503c643b8a0d1ec60d8c28389ff020e27140a58a0701e20a54339895881e30624090853f0b660f3c1d583ef04ea1d744c780f1011a0a7c0b6410790ee062420081210ad6029c1498dc3001a17d43ae85a1011a204c33781070855014e053800d0eba064c2b58521055617bc15b85f50b4221dc2f586431bda28444fa8147015a)))) (q (q (ReplayFast.packedGroup 6 0x38a022c0030089075e0018238839b000c12b41c7800608c20e1c0030905070600184268367000c10f41ad800608320d4c0030411069e00187f28317000c102418780060efa0c1c0030d3905f60018f288283000c0f741378006078a098c0031091047600189268207000c48d41018006259a07fc00313b103d60018136819f000c09840c1800621aa05ec0030f8d02e600189728167000c4f340b180062742057c00313c5026e00189768107000c3f640778006277a02fc00312c5011e00189ea806f000c4b74029800607aa00ec0031e520c4a007c00304c5002e0d881c108c5000e0f680028013238c3cf80c102ed000e261800f0b52000c1248212800716a4004831300060f8400581fe801f0924280821b001e07947388dc4801f12041f1800f09f2262c28080b3003a13640f281b2803b13e42bd82270005002600e805f00061204256801d0626003c1f98a1b09f60cac18784d900120d140f88181049e02e2004c4ad0af6000c195830f0d9e0ed400e83f314361204189800f09b2140427d82c10b9200a40048101036209ba004ce5d001207fa014c3ef153d00760018249090212b401480b307c6085400785a90656007418781f1008e13640ee80bc805315ec001877b08660c3c0c3401185260012001c003098a130c014848109f60c4c280841508a1000e0018d470051000e01b8029002607b402f8003098600441af8233010614042398301082a090c04d40378022061c0414029800600440a68037067e00a201bc14d019d00460a68011019e171c0f88076802f05dc02e808e802307b403b84c503ca0acc0098077095a09bc058848109f6140405780370016004400b8e5d0c6100a60f68029007601a4026826514fa23d41a6819480ef01dc009824501ea002c19085191dea0c4a07ac1ff00ef09240f2826705a6079400e8475038e01da078c089015902c613782a104160502057c1d707dd026e50d838a81031f240e48057117101f60a6804d809a16a45b1404d96de0b345b88b4900fa01340dd407d873a2d8a026c0ed16aa06b4002403b80d2013446d81910102272c4dd803f139201d401d89d106fa3ec44918183009a02044e589bb007e27240c8803b13a2236c03a837d1f6238bc491403b9376013403a807d0afa02044e5803f139205342568481030e069c07880430136138c27282e7006e107c4c58981001e136400580170b922a7c01d409b809a01d44e98081139600fc4e483c501ea236c02b8191013616c406c8114813701f40408187060e1204256857d139618b431b83a3074236dc16c8363139a0c6404d84e9006d02060a6804d1376236c02d80af016201d400280810eca0b1a057c0af00f9031e1e583b0816302c403483cb137502c64ee80c7002602c403e40cf85a60072063c9dd00fa09bc058c3cf05f101f60be88db00d201344e7819913760d5c1e6807513a615a403e86110c8227242cf80ad0116248c00189bb139e0a344e8409f813e25344a080b10386031c41e818b00ea253c2b388971159031e3dd81c3013e25340588353011a033c4a5856d06ce19042cf80c6819f2ae44a140b1813e02c41418940816325140e189410f76027c4a68075129e159c058860b0c96393c48b81c300b238bc16c83cb060502c60e18941013e253403a894f0ace190431586331c7e252c4a1857d1bd236bc4a48429107a0d8c058846b128d03162d185b10586059c714409f818a070c4a08003069a250c4a284ad089638240e684811d7e027c032830f0f9903160628940818f381c45640c583fa000a053c09310d20d5c430409d84222cfa03ac09d155a00e403a81ea813b004c51b850d0a1e040c367880f0072109c0f5826f018a00540d4814d0a26047473f857300be03fc06383dd013a033c05340ff884e0534127858b01fe029e44a80a682070ce401c82c903d5031629b8417146e143c2868513002a01ac14a880f0d9e00e4169826f084e040c06242958a6e105c1e78a37088a053414a801500d600a459e429588960b4a142c28500310a3e702804481bf065c06f428b800607aa0bec2a3009903160be80c482df03b40b740c180b20302024cdb300910a261ac835500a50a161b2806e8507070c1ac894c837f06fc0f5427f86b61abc7da4275875a051a023ccff008d09ce46b83ba84cf364c16d4263807207aa12bc349026d09363fe810991e6015c09e40a78682029a006c00d021103e600680f8847700343974051801a0142055c00d0155008e00680228143003405040e3801a038a0d4c00d0351056e006815a847300343434233801a0e32118c00d0861038600680e0845b003416840b7801a02da10fc00d0845087600684d484330034267420d801a116a104c00d0751081600682a883fb00342c2407f801a01fa05fc00d017d07e6006885c83e7003419e4029801a00a2093c00d024d018e006806283df00343ac41eb801a07ca0f1c00d0df5076e0068682839f003434041cb801a1c9a0e4c00d0e71070e00687288373003439541af801a1c920d2c00d0e61068e0068734833b00343744195801a1c5a0c4c00d0e1d05fe00686fe82ef00343894173801a1cfa0b6c00d0e21057e00686ea82bb00343914157801a1bca0a9c00d0e95052e00686fc828f00343a3413d801a1d7a09dc00d0ddd04e6006875a826f00343a94131801a) (q (ReplayFast.packedGroup 6 0x238c2b683c900ea239c011818d0c220d9446e800911bd017e02f88230d6e236a040c17700fa011202fc04502ee017c03ec35911b1017e470879f00ea239c28388d9004605341e5817b0286237a004c04500be23640bb807511ce0b64022835b0ada10e43cf8023029a00241e68e3f0192094431f80d10c120bfc08783a5070e2e6a02fc8d902ee0d6c2b6879f0772022c717889e8097024c78f8094806736c401d4025860e00ca00ac069009601d40a58039011e005403e805f004a0244090844f1a39012e025805f004a0d8c1b2846b0145012e01c808f00be009400a8091009614840ac84211b9501f602f8025002a0244200804a80bf017c07c805f00d204dc6f48157069604ea02fc13700ea052c02f80eb002a024401c808f01c20a4c490405f809604dc02f80a500d237a40ab84a300fa00540488039011e0a4c6ad407d826e04ec1a580691b62055a02fc43900be069c6d8806880bf005404881e703c2023a00ac0750296005403e805e802b00540cf8068802b0054025c075029500560128039002a004426f807d014a0fe4047821d0096059200ac081002a052a040c07d1f7a017a03ecab900d1017e025808f014a100c07c8da0809704dc02580a5043a100c02f81a702ae128c74e405f811e0a1c0af8291002200a409182ae8097023c143815f0d6e01a201bc1a1025238f413d82810246136c2aa85570da61b240ef804b19fe041411a82728067054420781d080230044073402d90aa0e2419d4011813600cc55c805f006e01f4008802d013e0392016c081013600dc2b7807d006601d46f4802d0f0a07a43e184091b8604841ba88130bea0e24217402d80fa017c01b802d0ade027c7d685f50b420b0c0b18081002201cc40e409f80220aac03a820e813700444584081802201d445c405f802222ba01bc0450023004402f8037005a01f42b780a10a12059c008806912a20f2c0ba403784ca01a4008c07d032e0aac0198075002209942be80bd0ade00dc0168de91b5e1f243e1828b0f0a38040ac4037817a01f43de88970f810046019857d00ea00446f48daf0142020404d80bd02620b3c01b408180fa065c155802d0ade0434145401180fa0aac01981dd038e016c0a680810ade110474580110f8238341de811a810301f403a809b14d20402008c07d00b601d42b784411d1625a4008884280fb00cc01c809f033a01f40c4826501862ae40ad407d84a200cc03a81c90072027c0ce81b90796191405a8193019e159c0508aa9034a053c06140338102033404f8033017200b403e80750206072432d8da1050e03740e54103806601f405c802d019a027c0cd8fdb0c8e17dc2208dcd010201d406e87f504ca0bda06ec25104a605bc46b81c112390206019807d017200b4066809f03363f6c32385f7010202d46e6807503d21b2c40e40cd81ba020406681e1106103360f0803301ba02e403e815d0f62355c1e486410b3e226c03e80b90ada00b402b8e0702ce137412880cc8067044c03e83f708060204019884b108a14cc021403380fa02e403a873d03920c740198307061a0af44b440dd810201f408183f507ee03740958d610a22257c7cb88448257037403e81030806020439e884b033e0c72089c07d0792100c03a87c88207075401480b9010201f42b6802d020602d426e819d048209441e481af0142367a081c0b9094a3a5c03e408180fa101404080b9094a063c0168e9c8103040c03a81e1013e01f40c780b9005a10147ed86470bee04d40898dcd1b8607a404082248227027c6e181c88207057444d810300ae1ec2081c0b900fa10140ae82250f61015602a80f081cf00e404f40b9835202e404f80cf01ce022c0f0810281cf01f403a809b0ad202f406781990006167c3208366817302f403e83c915560112019c413025605541f68033065d01f601c80b904a201f205cc8b5034602e401680cb01ce04f404f87c50ade015c0898393023504f605c81a3005a1f140f08919090a09ac49b407d813e01f43e240e78f8a08dc26e809f00fb068c45a8ac500ae01f2016c1a9005a00e4073809e805b07740d4819d00ea15f401c80c3039236bc04f8de9016a0b3c01640e781ce0d6403a87bd12a220fc033813d059e2552073c35901cd04f66f48fae823303440aa4109868600a206ec1d50051019e3fe806703da07ac509816b00cf09340f7810904d2256c0f58a130afa04f402780dd138e11042fa85b900ce0ef433d8a9710f2222c1fa814902c2186a084c13d009e03744e384410bea16840c8824d027e280447985ed0baa17c42f1899101e606dc157893081bb019c1de81eb1a86284a033c10900fa019c4d480dd03d6284c35b89f681bb04240f8826d12b604f4027887915de169c2ea81e1126223cc0458d2f04d62642033c1ef03e209b4108895b03de07c408480dd0232169c2f0826b12b609c408481eb142626440fb823f14120f3c0338b5c83e304240f58a13009e271c2b7829901a227dc06c874510f107be084807c83d709340f587fd009e04f41ad81991d8e3bdc13f863f02ce16ac08a80d901ba21e47de895a83d707ac0f6c47d11e507ae09e804f06b6271c76380608237064c15c85f10b56046c28441e59b6200a2001c003051d078e0018274837f000c0df400d80060032027c003009d03e600180f883bb000c11d40e38006) (ReplayFast.packedGroup 6 0x1eac00a804500ea1ebc6e88783078e0b7c1bc80fd001e38d42ab86d3002d00d601c804500ea1ebc2b380150002065c03480351f5a2ae43c18037003e1ea201bc045002a102c6f4832d0f4900d600080750f5e0a4c01a4033806e00a2016c14d0ff204e4477805704ca0132013c1251aad008e2fa85a10be216ac0cb83cb00be008c0744025850e3732011c10b01aa036c05680a901e201f2001cc810006321a00fcdc30bea17ac2dc82930812141c0168164803701d4033401982fa005e0e081de801b0abc482400980b6017400a400397a600a40ea8d6d18a100060008025078e3dba000c0750032006c0128183001a00043c8801f10ae10fc320859f0012005c43680030fdd005e000801f001a00940c1879110ae10fc320859f0012006c00c801710ce000c3f440178032006c0128183001a00043c8801f10ae10fc320859f0012005c0608027060e008c7598864804f141c1ed81631c0e1e2a011c791087e03046af83431069005e0128183001a00043c8801f10ae10fc31d862f1b6e0c1c00c801b0c82167c00480030106357c75987e70f6614e416c87e3002e1642001c057044a088c0014019804a060c00680010f22007c42b843f0c7a19242d9863b0c5e0024020801901263d8c09085070a560a1400880150a7e049c3b2804b04ba025200dc025030600340008791003e215c21f863b0c5e08b4053801b06b601040118018803700341168001014e00940c18791003e215c21f863b0c5e011c01180ae8003007c01289e50066003400d8135003e00940c18009087618fc32086090c52167c00080af00321b04361819900b6225c02a803b1aba09fc2c883050a8e128404380271bde3a542c980f702d100060128219001a006c01981350002003400d803c8077016c0544001804a060c21d86410b3e18fc3048009000203d4023805b0a0e19bc05680ff010a058c04583db023a0c1c25a834705b20c0a000c025030610ec320864b0c7618bc00484bb1aba128c01f81db039e0104000803b0b26181c3dc8e8306d20f5a01fcd5d093e128c21d86410c96092c31f860900b609fc1828163010e0f6c6f780ef1ce500ce006801b026a007c0128183028e037c0f58a231382141c019403b892a12ea019c0cb007a09f40e9806d00e20f6a00fc025001a007c01d80288027004c008401f805200fc0048057004a007c0c1800d0156018a00fc0290066007c01f80250012012402b878b0fde020c3f384071d650126006822d004a03d404980bf02a6128c74f401f807e00940068009003e00ee10e80f5007636c4024401f826a007c1e9818300ae020c029806380661f9a029c19909460cdc1f5839b061500fe012818300a61844014803f006603fa01fc025007e014c0148063030618440cc8fb504fe18fc0b385ab0076104c6d887e702320452031c1830c2200cc4324053805203d4012800d007636c410e8049845a36640a9403f8076009401f80410962190432580f5001a00a46d8822d02a6128c3ba403f801a009401f822d03ca06b201fc0250306184400680630886190401d859f015a022c01f89db1b6224a201fc0250516060c01d86111b6203fc20382250fcd009600689c3004a0f2c3f54025801a009400480b31386014c02d806300ea27a42b3889713ae3ec4492803f0076006c09a80bb05aa09e46d88420807f270c00d8fbf077a014c181860d0b4616c43f5803181b2017a012c025001a1fac1e589c2804b0034059886900ea27a42b380530fd6064400480570036270c0a688971f62275c492802504a2071456580bb09da06f4006803b07a23bbc0df81b10091009602b80c50c1a3efc181401b83c60a240e6400d801a002400b814700ae1f8a00bc00900b6005a006c01b0076003416683308037053401d84190816061c00d836f029a009400682cd167a04cc1c18e5c803700ec205801b0019009601d802515722182012c07500ce102401d8135001a05343f180d9004a102c04789bf00370f3c166801b096e061c6c54025859a2d040188f4106c10036012803f0afa01bc01d80cb08920c9c0148343001a0d2c1ac815280df05340378025003501be012814d030e15f4224803b081625f46c58220804b053401f803b00de01dc0a380df00ea019c1fe8409138221846f489bd027e166c30b83cf004a24ca047c07500ce102c20c89c104ee218203bc06f00ea019c01d8077081610644e088610a0e0f3c3f1817b137d01be03780ca80ef16a45c5406f807601dc01f834b06b2054c00a8de90032141c55c83cf012605ec03740818946184a03bc03f00ea01041ac80ca807f02c401f8083029a0204057840b01ea0024027805b00ea011c1e58bad08120764060403f810202bc6f480ff009e0f3c04180f5007e01da040c04f010601d4023850701ea002402d857d010201dc0bd80c11b5e02c2040c57d009e020c1e5814d00ea011c1fe80f50012016c1e78bad005209542358f9f03b22e740b880c1069a0c6c06c80ff013a12d41d740239b6e0c1c084400991b6002455c88e30012020409a804500ea239c2b381770f3e064435086a3040e19042cf88d9004603241dc867f01e2036c06a807d810e3a52004c177008a01f40bb879f0012232c03a88e71046208408f80d90a7e16d42db85ab0b3e236402fc19108ba031a004ce3d0f3e05dc02288e100be))) (q (ReplayFast.packedGroup 5 0xd40084037842e0c92019c1bd001d00c609680108057003c3698010805317240074027842e3512011c203002100866b2800e802f0264007401583620042006c00104be001a005c009000f00e400a80450002064c003857d0016003409a8027002e36a46d7804511d21aa43558022802f0004013829100220a1c003800d002e00cc46640178002002c022856f002a0d640108017002a000412d80270522004403a88c1006a2b82013c075002e23f2010c0590796046a00bc00d1572001a006c00b000201d40228029002e083c410803500420b9474d800c8043005c03a820f104200a401a800b002a00040228293103e096c1578e9b1051005e00580150002064c03a80451b52008400b869b0d322094011c3590045005e00a80750002001c0058017004201140c98da90052009c1ac80e31bd2007c47640278bea16842f885ab0002009c6f48343060e056401888ec804f17cc32585f50b4217c42d58045006202044754021808a064c6d485f50b4217c42d5882f11e60d64018401780ea23f400080150326005c02180451b5217d42dc802101b2215425588f71c7a233a010c07501f5005e00080170526010a00bc07511f9002e003800b15720652005c015000201d404b817f032601cc00f811f005638f40b6400780ea00540058017122600044158dc30bea16e4149800700222b1406b81ab121a00840358064804317c42ef851d03ea08ba003c017122600044158dc30bea16e414986b1020e064c01388c501e6008471e888f121a05140ac8855085614b403d80d30112023400340219226370c2fa810711a60084046800f055e2402013c0171226000441580350596234a00bc00103260114013826104b6004401b81f9002e34ac6d44037800201140928dcd104200d44648dd1103d00d610084d702f209ea013c001032601147b585f50c86009c00bc207012d002e0008075002a011401a8017020e149c18b800b088217c42f188331c6a04b40fa82010aae06c40d988c5036a08f2005c1291c2e3b4c128800b0389005e000801503160f24030801704c2004200bc18b002e04b401481b103ae006200bc075006a07cc0008015002e018412882610456004427680290da606f402281b10fc236cc03c8315060e0af43b78905004a2342005c12f0016091a01ac18b008a000400a856f006a00dc03f811b00b229e201bc0150796061201ac01500ea00d4088814d000900d60008045032636a409a8da514ee041c35986b1004623ba00bc00100ea011408b8035002223e40ca88fd002e37444ee804302462b840fd8da0806b00540008261002f045c03a8434802b00e43d08001006a) (q (ReplayFast.packedGroup 3 0xe403380010012000c005800705260a1c05b8021003d002601c8001029a004c002804d001601d40338015005a05f40e0800f045200a40d9802b07ea050401885f8800b00140048039102d0026002801b002a001400980091ac61f3c27680330046005c0074009800a004c01c804f000e000402887cf04ca00b4008801c800b001401c800c800b0014015800e800b001c01c814d001200640024021834220cc0768cd4803f1f7402b8172803b1f74201802480330004156800704ca096403a87951c7a00443e982e5003e1e1a009c5a90a0200e46a38013003a070c0078e6908e600840c08fb31529003e00c800e8023) (ReplayFast.packedGroup 1 0x5340098005009a002c03a800300ce000426e8036800322f40a6804d00020a6c1488bd3190e314463e8027005e06ea001c14d00260014026800b00ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20413 : (runProg 6 (evenMask 217) (s20413,get4 s20413 0) p20413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h122 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s20413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5023 u38 38) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1262,(R Z5767 u100 100),Z1262,Z1262⟩,⟨Z2358,Z7098,Z2358,Z2358⟩,Z3637⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5161 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z6099 u70 70) u122 122),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R (R Z7636 u94 94) u104 104),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z4005⟩,⟨⟨(R u79 Z556 79),(R Z5288 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1842 u52 52),(R Z6639 u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u124 (R u116 Z3117 116) 124),Z4754⟩,⟨⟨(R u79 Z751 79),(R Z5599 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2142 42),(R (R Z6838 u94 94) u122 122),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u127 Z3298 127),Z4900⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5061 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1295,(R Z5802 u38 38),Z1295,Z1295⟩,⟨(R Z2397 u106 106),(R (R Z7126 u94 94) u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3691⟩,⟨⟨(R u79 Z346 79),(R (R Z5213 u38 38) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6254,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2811 63),(R Z7669 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z4209 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z5454 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1920,(R Z6699 u122 122),Z1920,Z1920⟩,Z3177,(R Z4783 u84 84)⟩,⟨⟨(R u79 Z788 79),Z5662,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2212,(R (R Z6867 u104 104) u118 118),Z2212,Z2212⟩,Z3397,(R (R (R Z4927 u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5106 u38 38),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1366,Z5834,Z1366,Z1366⟩,⟨Z2478,(R Z7166 u122 122),Z2478,Z2478⟩,Z3761⟩,⟨⟨(R u65 Z437 65),(R (R Z5238 u38 38) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6470,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z7714 u94 94) u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z4533⟩,⟨⟨Z691,(R Z5532 u100 100),Z691,Z691⟩,⟨(R Z2025 u104 104),Z6744,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3235 63),(R Z4840 u38 38)⟩,⟨⟨Z963,(R Z5712 u100 100),Z963,Z963⟩,⟨(R u42 Z2244 42),(R (R Z6894 u70 70) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3506,(R Z4971 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5138 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1406,Z5991,Z1406,Z1406⟩,⟨(R u113 Z2537 113),(R Z7567 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3832⟩,⟨⟨Z480,(R Z5263 u84 84),Z480,Z480⟩,⟨Z1808,Z6547,Z1808,Z1808⟩,⟨(R Z2987 u60 60),(R Z7776 u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4696⟩,⟨⟨(R u15 Z731 15),(R Z5555 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2056 u38 38),(R Z6818 u94 94),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u127 Z3259 127),(R Z4868 u38 38)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5743,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2329,(R (R Z7002 u70 70) u104 104),Z2329,Z2329⟩,Z3572,(R Z5001 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5028 u38 38) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1268,(R Z5778 u100 100),Z1268,Z1268⟩,⟨(R u42 Z2367 42),Z7102,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3654⟩,⟨⟨(R u15 Z305 15),Z5167,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1506,Z6131,Z1506,Z1506⟩,⟨(R u49 Z2707 49),(R (R Z7642 u94 94) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4040⟩,⟨⟨Z569,(R Z5299 u84 84),Z569,Z569⟩,⟨(R Z1894 u38 38),(R (R Z6650 u104 104) u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3128 63),(R Z4759 u38 38)⟩,⟨⟨(R u15 Z759 15),(R (R Z5608 u38 38) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2146 42),Z6843,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3321,(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5065 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R Z5807 u38 38),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7130 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3719⟩,⟨⟨(R Z376 u24 24),(R Z5222 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6310 u85 85),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2834 127),(R Z7677 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4217 u38 38) u84 84)⟩,⟨⟨(R u79 Z647 79),Z5463,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6721 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3197,Z4815⟩,⟨⟨(R Z810 u76 76),(R Z5671 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2219,(R Z6872 u118 118),Z2219,Z2219⟩,Z3433,(R (R Z4932 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5112,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,Z5856,Z1389,Z1389⟩,⟨(R Z2501 u104 104),(R Z7332 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3765⟩,⟨⟨(R u65 Z447 65),(R Z5246 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6490 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2920 49),(R Z7734 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4544⟩,⟨⟨Z697,Z5537,Z697,Z697⟩,⟨Z2035,(R Z6781 u85 85),Z2035,Z2035⟩,(R u63 Z3247 63),(R Z4850 u38 38)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5717 u38 38),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u42 Z2255 42),(R (R Z6925 u70 70) u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3514,(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5144,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u124 Z1424 124),Z6015,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2549 49),(R Z7583 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3849⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5268 u38 38) u84 84) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1815 u100 100),(R Z6562 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7823 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4737 u76 76)⟩,⟨⟨(R u15 Z736 15),Z5565,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u42 Z2089 42),(R Z6822 u104 104),(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u63 Z3267 63),(R Z4873 u38 38)⟩,⟨⟨(R u88 Z1218 88),Z5749,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2340,(R (R (R Z7021 u70 70) u104 104) u122 122),Z2340,Z2340⟩,Z3604,(R Z5007 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5033 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1285 u81 81),(R Z5783 u100 100),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2382,Z7108,Z2382,Z2382⟩,Z3665⟩,⟨⟨(R u79 Z328 79),Z5183,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1513,Z6150,Z1513,Z1513⟩,⟨(R (R Z2750 u85 85) u118 118),Z7647,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z585,(R Z5307 u84 84),Z585,Z585⟩,⟨Z1901,Z6659,Z1901,Z1901⟩,(R u127 Z3153 127),(R Z4772 u84 84)⟩,⟨⟨(R u15 Z763 15),(R Z5616 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2150 42),(R Z6849 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3352,(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5088,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1314 u18 18),(R Z5813 u38 38),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7135 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3735⟩,⟨⟨(R u88 Z385 88),(R (R Z5226 u38 38) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1627 u24 24),(R (R Z6347 u85 85) u122 122),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2846 127),(R Z7684 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4237 u84 84)⟩,⟨⟨(R u79 Z660 79),(R Z5472 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6733 u85 85),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),Z4820⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5677 u38 38),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2235,(R Z6877 u122 122),Z2235,Z2235⟩,Z3439,(R Z4952 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5118 u38 38),Z141,Z141⟩,⟨Z1394,Z5870,Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R (R Z7423 u85 85) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3814⟩,⟨⟨Z459,(R Z5250 u84 84),Z459,Z459⟩,⟨(R Z1735 u38 38),(R (R Z6507 u94 94) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z7753 u104 104) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4572 u100 100)⟩,⟨⟨(R Z719 u70 70),(R (R Z5542 u38 38) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2039,(R Z6788 u85 85),Z2039,Z2039⟩,(R u127 Z3251 127),Z4855⟩,⟨⟨(R Z1046 u22 22),(R Z5722 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z6970 u70 70) u122 122),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3524,(R (R Z4982 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5149 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,(R Z6027 u122 122),Z1447,Z1447⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7596 u122 122),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3868⟩,⟨⟨Z512,(R (R Z5274 u84 84) u100 100),Z512,Z512⟩,⟨Z1823,Z6579,Z1823,Z1823⟩,⟨(R u127 Z3057 127),(R (R (R Z7832 u104 104) u118 118) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4742 u38 38) u76 76)⟩,⟨⟨(R u79 Z743 79),Z5580,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2131 u106 106),(R Z6828 u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3274 63),Z4879⟩,⟨⟨(R u88 Z1228 88),(R (R Z5756 u38 38) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2345,(R (R Z7071 u85 85) u94 94),Z2345,Z2345⟩,Z3616,(R (R (R Z5012 u38 38) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5051 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1289,(R Z5791 u38 38),Z1289,Z1289⟩,⟨Z2389,(R Z7117 u122 122),Z2389,Z2389⟩,Z3683⟩,⟨⟨(R u79 Z340 79),Z5191,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1553,(R Z6234 u85 85),Z1553,Z1553⟩,⟨(R (R Z2777 u22 22) u38 38),Z7655,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,(R Z4121 u84 84)⟩,⟨⟨Z589,Z5427,Z589,Z589⟩,⟨Z1911,(R Z6682 u118 118),Z1911,Z1911⟩,(R u127 Z3164 127),(R Z4776 u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z5654 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2154 42),Z6858,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3380,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5101,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5825,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2454,Z7158,Z2454,Z2454⟩,Z3756⟩,⟨⟨(R u1 Z414 1),(R Z5234 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u24 24),(R Z6447 u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2859,(R Z7691 u94 94),Z2859,Z2859⟩,(R Z4432 u100 100)⟩,⟨⟨Z682,Z5521,Z682,Z682⟩,⟨Z2002,Z6738,Z2002,Z2002⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),Z4825⟩,⟨⟨Z924,Z5706,Z924,Z924⟩,⟨Z2240,(R Z6888 u70 70),Z2240,Z2240⟩,Z3456,(R Z4967 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5129 u38 38),Z159,Z159⟩,⟨Z1399,Z5939,Z1399,Z1399⟩,⟨(R u113 Z2531 113),(R (R Z7446 u85 85) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3826⟩,⟨⟨(R u42 Z472 42),(R (R Z5258 u84 84) u100 100),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1765,(R (R Z6531 u94 94) u122 122),Z1765,Z1765⟩,⟨(R u113 Z2956 113),(R Z7761 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4636⟩,⟨⟨(R u15 Z726 15),(R Z5548 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2049,Z6808,Z2049,Z2049⟩,(R u127 Z3255 127),(R Z4860 u100 100)⟩,⟨⟨Z1142,Z5729,Z1142,Z1142⟩,⟨Z2318,(R (R Z6980 u70 70) u118 118),Z2318,Z2318⟩,Z3553,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5156 u100 100),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1492,(R Z6079 u70 70),Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R Z7626 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3881⟩,⟨⟨(R u15 Z531 15),(R (R Z5281 u38 38) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1831,(R Z6599 u122 122),Z1831,Z1831⟩,(R u124 (R u116 Z3105 116) 124),(R Z4747 u76 76)⟩,⟨⟨(R u79 Z747 79),Z5587,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 Z2138 42),(R (R Z6832 u94 94) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u127 Z3294 127),Z4894⟩,⟨⟨Z1256,(R Z5762 u100 100),Z1256,Z1256⟩,⟨Z2351,(R (R Z7081 u85 85) u122 122),Z2351,Z2351⟩,Z3620,(R (R Z5017 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5024 u38 38) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1264,(R Z5774 u100 100),Z1264,Z1264⟩,⟨(R u42 Z2360 42),Z7099,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3639⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5162 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1501,Z6106,Z1501,Z1501⟩,⟨(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R Z7638 u94 94),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116)⟩,Z4007⟩,⟨⟨(R u79 Z557 79),(R Z5289 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1843 u52 52),(R Z6640 u104 104),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u124 (R Z3120 u122 122) 124),Z4756⟩,⟨⟨(R u79 Z752 79),Z5604,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2143 42),Z6839,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3300 127),(R (R Z4904 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5062 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1298,(R Z5803 u38 38),Z1298,Z1298⟩,⟨(R Z2399 u106 106),(R (R Z7127 u94 94) u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3696⟩,⟨⟨Z353,(R Z5214 u84 84),Z353,Z353⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z7671 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4211 u84 84)⟩,⟨⟨(R u15 Z634 15),(R Z5455 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1922,(R (R Z6711 u118 118) u122 122),Z1922,Z1922⟩,Z3194,Z4799⟩,⟨⟨(R u79 Z792 79),(R (R Z5663 u38 38) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2214,(R (R Z6868 u104 104) u122 122),Z2214,Z2214⟩,Z3399,(R (R (R Z4928 u38 38) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5107,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,Z5836,Z1370,Z1370⟩,⟨Z2479,(R Z7169 u122 122),Z2479,Z2479⟩,Z3762⟩,⟨⟨(R u65 Z440 65),(R Z5239 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R (R Z7717 u94 94) u104 104) u122 122),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z4535⟩,⟨⟨Z694,(R Z5533 u38 38),Z694,Z694⟩,⟨(R Z2027 u104 104),(R Z6747 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3237 63),Z4845⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5713 u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u42 Z2246 42),(R Z6895 u70 70),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3508,(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5139 u38 38),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1408,Z5995,Z1408,Z1408⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7577 u122 122),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3842⟩,⟨⟨Z491,(R Z5264 u84 84),Z491,Z491⟩,⟨(R Z1812 u100 100),Z6551,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z3018,(R Z7777 u104 104),Z3018,Z3018⟩,Z4712⟩,⟨⟨(R u15 Z732 15),(R Z5556 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,Z6819,Z2083,Z2083⟩,(R u127 Z3261 127),(R Z4870 u38 38)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5744,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2330,(R (R Z7016 u70 70) u104 104),Z2330,Z2330⟩,Z3575,(R (R Z5002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5030 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1274,(R Z5779 u100 100),Z1274,Z1274⟩,⟨Z2376,Z7103,Z2376,Z2376⟩,Z3656⟩,⟨⟨(R u15 Z308 15),Z5168,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1507,Z6135,Z1507,Z1507⟩,⟨(R u49 Z2719 49),Z7643,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨Z579,(R Z5300 u84 84),Z579,Z579⟩,⟨(R Z1896 u38 38),(R (R Z6651 u104 104) u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3140 63),Z4763⟩,⟨⟨(R u15 Z760 15),(R Z5611 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2147 42),Z6844,(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3324,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5069 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,(R Z5808 u38 38),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3721⟩,⟨⟨(R Z377 u24 24),(R Z5223 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1606,(R (R Z6323 u85 85) u104 104),Z1606,Z1606⟩,⟨(R u127 Z2837 127),(R Z7680 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z4219 u38 38) u84 84)⟩,⟨⟨(R u79 Z648 79),(R (R Z5464 u38 38) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z6724 u70 70) u104 104),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3200,(R Z4816 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5674 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2223,(R Z6873 u122 122),Z2223,Z2223⟩,Z3434,(R (R Z4933 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,Z5857,Z1390,Z1390⟩,⟨Z2503,(R Z7363 u104 104),Z2503,Z2503⟩,Z3773⟩,⟨⟨(R u65 Z449 65),(R Z5247 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6494 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2921 49),Z7736,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4552⟩,⟨⟨Z704,Z5538,Z704,Z704⟩,⟨Z2036,(R (R Z6782 u85 85) u94 94),Z2036,Z2036⟩,(R u127 Z3248 127),Z4851⟩,⟨⟨Z978,(R Z5719 u38 38),Z978,Z978⟩,⟨(R u42 Z2257 42),(R (R Z6936 u70 70) u85 85),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3517,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5145,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u124 Z1427 124),Z6016,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2594,(R (R Z7587 u94 94) u122 122),Z2594,Z2594⟩,Z3854⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5269 u84 84) u100 100),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1819,(R Z6563 u118 118),Z1819,Z1819⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7826 u104 104) u122 122),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4739 u76 76)⟩,⟨⟨(R u15 Z737 15),Z5572,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2121,Z6823,Z2121,Z2121⟩,(R u63 Z3268 63),(R Z4875 u38 38)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5751,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2342,(R (R Z7026 u70 70) u122 122),Z2342,Z2342⟩,Z3613,(R Z5008 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5042 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1286 u81 81),(R Z5785 u100 100),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2383,(R Z7111 u104 104),Z2383,Z2383⟩,Z3668⟩,⟨⟨(R u79 Z331 79),Z5186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1516,Z6151,Z1516,Z1516⟩,⟨Z2755,(R Z7650 u118 118),Z2755,Z2755⟩,(R Z4092 u76 76)⟩,⟨⟨Z586,(R Z5309 u84 84),Z586,Z586⟩,⟨Z1905,(R Z6667 u118 118),Z1905,Z1905⟩,(R u127 Z3154 127),(R Z4773 u84 84)⟩,⟨⟨(R u15 Z764 15),Z5626,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2151 42),Z6850,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3372,(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5090,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1316 82),(R Z5815 u38 38),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7136 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3738⟩,⟨⟨(R u88 Z396 88),(R Z5227 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1628 u24 24),Z6410,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2849 127),(R (R Z7687 u118 118) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4239 u84 84)⟩,⟨⟨Z669,Z5499,Z669,Z669⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,(R (R Z3226 u94 94) u122 122),Z4821⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R Z5679 u38 38),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114)⟩,⟨Z2236,(R Z6880 u122 122),Z2236,Z2236⟩,Z3452,(R Z4955 u76 76)⟩⟩,⟨⟨⟨Z146,Z5126,Z146,Z146⟩,⟨Z1395,Z5883,Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R (R Z7427 u85 85) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3816⟩,⟨⟨Z460,(R Z5254 u84 84),Z460,Z460⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z6511 u94 94),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2952 113),Z7754,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4576 u100 100)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5543 u100 100),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2040,(R (R Z6792 u85 85) u122 122),Z2040,Z2040⟩,(R u127 Z3252 127),Z4856⟩,⟨⟨(R Z1048 u22 22),(R Z5724 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,(R (R Z6971 u70 70) u94 94),Z2295,Z2295⟩,Z3525,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5152 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,(R Z6038 u70 70),Z1452,Z1452⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7604 u122 122),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3874⟩,⟨⟨(R u15 Z518 15),(R (R Z5276 u84 84) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1825,Z6583,Z1825,Z1825⟩,⟨(R u127 Z3061 127),(R Z7836 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u79 Z744 79),Z5581,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2133 u106 106),(R Z6829 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 (R u124 Z3291 124) 127),Z4880⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5757 u38 38) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2347,(R Z7072 u85 85),Z2347,Z2347⟩,Z3617,(R (R Z5013 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5053 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1291,(R Z5792 u38 38),Z1291,Z1291⟩,⟨Z2390,(R Z7118 u94 94),Z2390,Z2390⟩,Z3684⟩,⟨⟨(R u79 Z341 79),(R Z5208 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6242,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7659 u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,(R Z4123 u84 84)⟩,⟨⟨Z590,Z5428,Z590,Z590⟩,⟨Z1912,(R Z6686 u122 122),Z1912,Z1912⟩,(R u127 Z3165 127),(R Z4779 u84 84)⟩,⟨⟨(R u15 Z768 15),Z5655,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2155 42),(R Z6863 u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3392,(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5103,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,Z5827,Z1343,Z1343⟩,⟨Z2475,(R Z7162 u122 122),Z2475,Z2475⟩,Z3758⟩,⟨⟨(R u1 Z420 1),(R Z5235 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 Z1649 88),Z6454,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7692 u94 94),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z4460⟩,⟨⟨Z688,(R Z5522 u100 100),Z688,Z688⟩,⟨Z2015,(R Z6741 u104 104),Z2015,Z2015⟩,(R u63 Z3232 63),Z4827⟩,⟨⟨Z941,(R (R Z5708 u38 38) u100 100),Z941,Z941⟩,⟨Z2241,(R Z6889 u70 70),Z2241,Z2241⟩,Z3460,(R Z4968 u76 76)⟩⟩,⟨⟨⟨Z160,Z5134,Z160,Z160⟩,⟨Z1400,Z5959,Z1400,Z1400⟩,⟨(R u113 Z2532 113),(R (R Z7452 u85 85) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3829⟩,⟨⟨(R u42 Z474 42),(R (R Z5259 u38 38) u84 84),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1770,Z6535,Z1770,Z1770⟩,⟨(R u113 Z2958 113),(R Z7762 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4640⟩,⟨⟨(R u15 Z727 15),(R Z5550 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2050,Z6812,Z2050,Z2050⟩,(R u127 Z3256 127),(R Z4864 u100 100)⟩,⟨⟨(R Z1154 u24 24),Z5731,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R (R Z6994 u70 70) u104 104),Z2319,Z2319⟩,Z3557,(R Z4991 u76 76)⟩⟩,⟨⟨⟨Z258,(R Z5157 u38 38),Z258,Z258⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6082 u70 70),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2634 113),(R (R Z7632 u118 118) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3885⟩,⟨⟨(R u79 Z550 79),(R (R Z5282 u38 38) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1833,(R Z6603 u104 104),Z1833,Z1833⟩,(R u124 (R u116 Z3106 116) 124),(R Z4748 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z5589 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2139 42),(R Z6834 u94 94),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u127 (R u124 Z3295 124) 127),Z4895⟩,⟨⟨Z1257,(R Z5763 u100 100),Z1257,Z1257⟩,⟨Z2352,Z7095,Z2352,Z2352⟩,Z3632,(R (R Z5018 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5025 u38 38) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1265,(R Z5775 u100 100),Z1265,Z1265⟩,⟨(R u42 Z2361 42),(R Z7100 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3641⟩,⟨⟨Z300,(R Z5164 u38 38),Z300,Z300⟩,⟨Z1503,(R Z6126 u94 94),Z1503,Z1503⟩,⟨Z2700,(R Z7639 u94 94),Z2700,Z2700⟩,Z4008⟩,⟨⟨(R Z562 u76 76),(R Z5291 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1844 u52 52),(R (R Z6646 u104 104) u118 118),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3124,Z4757⟩,⟨⟨(R u79 Z754 79),Z5605,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2144 42),(R Z6841 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3317,(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5063 u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1300,(R Z5804 u38 38),Z1300,Z1300⟩,⟨(R Z2400 u106 106),Z7128,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3716⟩,⟨⟨Z354,(R Z5218 u84 84),Z354,Z354⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6290 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2815 63),(R (R Z7672 u104 104) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4212 u84 84)⟩,⟨⟨(R u79 Z645 79),Z5460,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,(R Z6713 u70 70),Z1923,Z1923⟩,Z3195,Z4813⟩,⟨⟨(R u79 Z793 79),(R Z5668 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2217,Z6869,Z2217,Z2217⟩,Z3412,(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5110,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,Z5853,Z1371,Z1371⟩,⟨Z2492,(R (R Z7172 u118 118) u122 122),Z2492,Z2492⟩,Z3763⟩,⟨⟨(R u65 Z441 65),(R Z5243 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6479,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7722 u94 94) u122 122),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z4536⟩,⟨⟨Z695,Z5534,Z695,Z695⟩,⟨(R Z2028 u104 104),Z6767,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3238 63),Z4848⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5714 u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2251,(R Z6896 u70 70),Z2251,Z2251⟩,Z3510,(R Z4975 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5140,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1411,Z6007,Z1411,Z1411⟩,⟨(R u49 Z2546 49),(R Z7578 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3847⟩,⟨⟨Z502,(R Z5265 u84 84),Z502,Z502⟩,⟨(R Z1813 u100 100),Z6555,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z3037 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4733 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z5558 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u42 Z2084 42),Z6820,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3263 127),(R Z4871 u38 38)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5746,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2338,(R (R Z7017 u70 70) u104 104),Z2338,Z2338⟩,Z3589,(R (R Z5003 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5031 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1282 u81 81),(R Z5780 u100 100),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2377,(R Z7106 u122 122),Z2377,Z2377⟩,Z3660⟩,⟨⟨(R u15 Z309 15),Z5169,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R Z6143 u104 104),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z7645 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4072 u76 76)⟩,⟨⟨Z580,(R Z5303 u84 84),Z580,Z580⟩,⟨Z1899,Z6654,Z1899,Z1899⟩,(R u127 Z3151 127),Z4767⟩,⟨⟨(R u15 Z761 15),(R Z5613 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2148 42),(R Z6846 u118 118),(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3326,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5070 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1309 u18 18),(R Z5810 u38 38),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3724⟩,⟨⟨(R Z378 u24 24),(R Z5224 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1618,(R Z6330 u85 85),Z1618,Z1618⟩,⟨(R u127 Z2840 127),(R Z7681 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4224 u84 84)⟩,⟨⟨(R u79 Z656 79),(R Z5469 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6727 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3201,(R Z4817 u38 38)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5675 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2224,Z6874,Z2224,Z2224⟩,Z3436,(R (R Z4934 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5115,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,Z5863,Z1392,Z1392⟩,⟨(R Z2504 u104 104),(R Z7413 u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3810⟩,⟨⟨(R u65 Z450 65),(R (R Z5248 u84 84) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,(R Z6495 u94 94),Z1712,Z1712⟩,⟨(R u49 Z2927 49),(R Z7749 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4560 u100 100)⟩,⟨⟨Z710,Z5539,Z710,Z710⟩,⟨Z2037,(R Z6783 u85 85),Z2037,Z2037⟩,(R u127 Z3249 127),Z4853⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z5720 u38 38),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2260,(R Z6961 u70 70),Z2260,Z2260⟩,Z3521,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5147,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u124 Z1433 124),(R Z6022 u118 118),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2610 49),(R Z7590 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3861⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5272 u84 84) u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1820,(R Z6566 u122 122),Z1820,Z1820⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7828 u104 104) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u15 Z741 15),Z5577,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2122,Z6824,Z2122,Z2122⟩,(R u63 Z3272 63),Z4877⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5753 u38 38) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2343,(R (R Z7030 u70 70) u122 122),Z2343,Z2343⟩,Z3614,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5047 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1287 u81 81),(R Z5787 u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2384,Z7112,Z2384,Z2384⟩,Z3670⟩,⟨⟨(R u79 Z334 79),Z5187,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1519,Z6155,Z1519,Z1519⟩,⟨Z2764,(R Z7651 u122 122),Z2764,Z2764⟩,(R Z4100 u76 76)⟩,⟨⟨Z587,(R Z5311 u84 84),Z587,Z587⟩,⟨Z1906,(R Z6671 u122 122),Z1906,Z1906⟩,(R u127 Z3162 127),(R (R Z4774 u84 84) u100 100)⟩,⟨⟨(R u15 Z765 15),Z5643,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2152 42),Z6851,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3375,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5091,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1322 82),Z5823,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7153 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3739⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5231 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1629,(R Z6423 u104 104),Z1629,Z1629⟩,⟨(R u127 Z2852 127),(R Z7688 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4244 u84 84)⟩,⟨⟨Z671,Z5510,Z671,Z671⟩,⟨Z1978,Z6736,Z1978,Z1978⟩,(R (R Z3227 u94 94) u118 118),Z4822⟩,⟨⟨Z917,Z5683,Z917,Z917⟩,⟨Z2237,(R (R Z6883 u118 118) u122 122),Z2237,Z2237⟩,Z3454,(R (R Z4957 u38 38) u76 76)⟩⟩,⟨⟨⟨Z147,Z5127,Z147,Z147⟩,⟨Z1396,Z5915,Z1396,Z1396⟩,⟨(R u49 Z2524 49),(R Z7429 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3817⟩,⟨⟨(R u42 Z463 42),(R Z5255 u84 84),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z6514 u94 94),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2953 113),(R Z7758 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4577 u100 100)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5546 u100 100),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2047,Z6806,Z2047,Z2047⟩,(R u127 Z3253 127),Z4858⟩,⟨⟨Z1129,Z5726,Z1129,Z1129⟩,⟨Z2300,(R (R Z6975 u70 70) u104 104),Z2300,Z2300⟩,Z3536,(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5153 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1470,(R Z6062 u70 70),Z1470,Z1470⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7617 u104 104) u122 122),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3875⟩,⟨⟨(R u15 Z519 15),(R (R Z5277 u38 38) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1827,Z6587,Z1827,Z1827⟩,⟨(R u127 Z3062 127),(R Z7845 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u79 Z745 79),Z5583,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2134 u106 106),(R Z6830 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3292 127),Z4889⟩,⟨⟨Z1235,(R (R Z5758 u38 38) u100 100),Z1235,Z1235⟩,⟨Z2348,(R Z7074 u85 85),Z2348,Z2348⟩,Z3618,(R (R Z5015 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5059 u84 84),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1292,(R Z5793 u38 38),Z1292,Z1292⟩,⟨Z2394,(R (R Z7121 u94 94) u104 104),Z2394,Z2394⟩,Z3686⟩,⟨⟨(R u79 Z343 79),(R Z5210 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6246,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7667 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,(R Z4196 u84 84)⟩,⟨⟨Z591,Z5431,Z591,Z591⟩,⟨Z1918,(R Z6687 u122 122),Z1918,Z1918⟩,(R u127 Z3166 127),(R Z4780 u84 84)⟩,⟨⟨(R u79 Z786 79),Z5659,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2156 42),(R Z6864 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3394,(R (R Z4925 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5104,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1362,Z5828,Z1362,Z1362⟩,⟨Z2476,Z7163,Z2476,Z2476⟩,Z3759⟩,⟨⟨(R u1 Z423 1),(R Z5236 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1655 u94 94),Z6455,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2883 u24 24),(R (R Z7696 u94 94) u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z4520 u38 38)⟩,⟨⟨Z689,(R Z5523 u38 38),Z689,Z689⟩,⟨Z2016,Z6742,Z2016,Z2016⟩,(R u63 Z3233 63),Z4838⟩,⟨⟨Z960,(R Z5709 u100 100),Z960,Z960⟩,⟨Z2242,(R (R Z6890 u70 70) u94 94),Z2242,Z2242⟩,Z3462,(R (R Z4969 u76 76) u100 100)⟩⟩,⟨⟨⟨Z161,Z5135,Z161,Z161⟩,⟨Z1402,Z5982,Z1402,Z1402⟩,⟨(R u113 Z2534 113),(R (R Z7454 u85 85) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3830⟩,⟨⟨(R u42 Z475 42),(R Z5260 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1786,(R Z6543 u104 104),Z1786,Z1786⟩,⟨(R Z2961 u122 122),(R Z7765 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4680⟩,⟨⟨(R u15 Z728 15),(R Z5553 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2051 u38 38),Z6813,(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u127 Z3257 127),(R Z4865 u100 100)⟩,⟨⟨(R u88 Z1162 88),Z5738,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2326,(R Z6995 u70 70),Z2326,Z2326⟩,Z3559,(R (R Z4992 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5159 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6087 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2635 113),(R Z7633 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z551 79),(R (R Z5284 u38 38) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1836,(R Z6627 u122 122),Z1836,Z1836⟩,(R u124 (R u116 Z3114 116) 124),(R Z4750 u76 76)⟩,⟨⟨(R u79 Z749 79),Z5597,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2140 42),(R Z6835 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u127 (R u124 Z3296 124) 127),Z4897⟩,⟨⟨Z1259,(R Z5764 u100 100),Z1259,Z1259⟩,⟨(R u42 Z2354 42),(R Z7096 u94 94),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3633,(R (R Z5020 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5026 u38 38) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1267,(R Z5776 u100 100),Z1267,Z1267⟩,⟨Z2364,Z7101,Z2364,Z2364⟩,Z3642⟩,⟨⟨(R u15 Z302 15),Z5166,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1504,Z6130,Z1504,Z1504⟩,⟨(R u49 Z2706 49),(R (R Z7641 u94 94) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4012 u100 100)⟩,⟨⟨Z567,(R Z5298 u84 84),Z567,Z567⟩,⟨Z1871,(R (R Z6647 u104 104) u118 118),Z1871,Z1871⟩,(R u63 Z3127 63),(R Z4758 u100 100)⟩,⟨⟨(R u79 Z757 79),Z5607,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2145 42),Z6842,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3318,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5064 u38 38) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1301,(R Z5806 u38 38),Z1301,Z1301⟩,⟨Z2401,Z7129,Z2401,Z2401⟩,Z3718⟩,⟨⟨Z366,(R Z5219 u84 84),Z366,Z366⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6302 u85 85),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2826 63),Z7673,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u79 Z646 79),Z5461,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1955,(R (R Z6720 u70 70) u94 94),Z1955,Z1955⟩,Z3196,Z4814⟩,⟨⟨(R u79 Z794 79),(R Z5669 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2218,Z6870,Z2218,Z2218⟩,Z3432,(R (R Z4931 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5111,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z5854,Z1388,Z1388⟩,⟨Z2493,(R Z7331 u122 122),Z2493,Z2493⟩,Z3764⟩,⟨⟨(R u65 Z446 65),(R Z5244 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6486 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2912,(R (R Z7726 u94 94) u122 122),Z2912,Z2912⟩,Z4540⟩,⟨⟨Z696,Z5536,Z696,Z696⟩,⟨Z2029,(R Z6768 u94 94),Z2029,Z2029⟩,(R u63 Z3241 63),(R Z4849 u100 100)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5716 u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u42 Z2253 42),(R (R Z6900 u70 70) u122 122),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3512,(R Z4976 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5143,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1421,Z6011,Z1421,Z1421⟩,⟨(R u49 Z2547 49),(R (R Z7581 u94 94) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3848⟩,⟨⟨(R Z506 u76 76),(R Z5267 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1814 u100 100),Z6556,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7781 u104 104) u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u15 Z735 15),Z5563,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u42 Z2087 42),Z6821,(R u42 Z2087 42),(R u42 Z2087 42)⟩,(R u63 Z3266 63),(R Z4872 u38 38)⟩,⟨⟨(R u88 Z1217 88),Z5747,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2339,(R (R Z7018 u70 70) u104 104),Z2339,Z2339⟩,Z3595,(R Z5004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5032 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1283 u81 81),(R Z5782 u100 100),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2378,(R Z7107 u94 94),Z2378,Z2378⟩,Z3661⟩,⟨⟨(R u15 Z320 15),Z5178,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1512,Z6147,Z1512,Z1512⟩,⟨(R u113 Z2743 113),Z7646,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4080 u76 76)⟩,⟨⟨Z581,(R Z5304 u84 84),Z581,Z581⟩,⟨Z1900,Z6655,Z1900,Z1900⟩,(R u127 Z3152 127),(R Z4770 u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z5614 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2149 42),(R Z6847 u122 122),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3328,(R (R Z4912 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5072 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1311,(R Z5811 u38 38),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7133,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3733⟩,⟨⟨(R Z379 u24 24),(R (R Z5225 u84 84) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1619,(R Z6336 u85 85),Z1619,Z1619⟩,⟨(R u127 Z2841 127),(R Z7683 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4232 u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z5470 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6730 u70 70) u122 122),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R (R Z3224 u118 118) u122 122),Z4818⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5676 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2229,(R Z6876 u118 118),Z2229,Z2229⟩,Z3437,(R (R Z4936 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,Z5865,Z1393,Z1393⟩,⟨(R Z2505 u104 104),(R (R Z7422 u85 85) u122 122),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3813⟩,⟨⟨(R u65 Z452 65),(R (R Z5249 u38 38) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u42 Z1727 42),(R (R Z6506 u94 94) u104 104),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u49 Z2930 49),(R (R Z7752 u104 104) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4568 u100 100)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5541,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2038,(R (R Z6786 u85 85) u104 104),Z2038,Z2038⟩,(R u127 Z3250 127),Z4854⟩,⟨⟨(R (R (R Z996 u18 18) u24 24) u52 52),(R Z5721 u38 38),(R (R (R Z996 u18 18) u24 24) u52 52),(R (R (R Z996 u18 18) u24 24) u52 52)⟩,⟨(R u124 Z2274 124),(R (R Z6964 u70 70) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3522,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5148 u38 38) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6026 u122 122),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7595 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3866⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5273 u84 84) u100 100),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1822,(R Z6567 u122 122),Z1822,Z1822⟩,⟨(R u127 Z3056 127),(R (R Z7829 u104 104) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R u79 Z742 79),Z5578,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2130 u106 106),(R Z6827 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3273 63),Z4878⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5755 u38 38) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2344,(R Z7070 u85 85),Z2344,Z2344⟩,Z3615,(R Z5011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5048 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1288,(R Z5790 u38 38),Z1288,Z1288⟩,⟨Z2388,(R Z7116 u118 118),Z2388,Z2388⟩,Z3680⟩,⟨⟨(R u79 Z335 79),Z5189,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1522 u22 22),(R Z6167 u122 122),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7653 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,(R Z4112 u76 76)⟩,⟨⟨Z588,Z5420,Z588,Z588⟩,⟨Z1907,Z6675,Z1907,Z1907⟩,(R u127 Z3163 127),(R (R Z4775 u38 38) u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z5653 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2153 42),(R Z6855 u122 122),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3378,(R (R Z4922 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5093 u38 38),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1328 82),Z5824,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7157 u104 104) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3741⟩,⟨⟨(R u1 Z408 1),(R Z5232 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1630 u24 24),Z6430,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2855,(R (R Z7690 u94 94) u104 104),Z2855,Z2855⟩,(R Z4332 u100 100)⟩,⟨⟨Z676,Z5517,Z676,Z676⟩,⟨Z2001,(R Z6737 u94 94),Z2001,Z2001⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),Z4823⟩,⟨⟨Z922,Z5704,Z922,Z922⟩,⟨Z2238,(R (R Z6886 u70 70) u85 85),Z2238,Z2238⟩,Z3455,(R Z4966 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z5128 u100 100),Z158,Z158⟩,⟨Z1397,Z5931,Z1397,Z1397⟩,⟨(R u113 Z2530 113),(R (R Z7433 u85 85) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3823⟩,⟨⟨Z471,(R Z5257 u84 84),Z471,Z471⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z6530 u94 94) u122 122),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2955 113),Z7759,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4580 u100 100)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5547 u100 100),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2048,(R Z6807 u94 94),Z2048,Z2048⟩,(R u127 Z3254 127),(R (R Z4859 u38 38) u100 100)⟩,⟨⟨Z1141,Z5728,Z1141,Z1141⟩,⟨Z2316,(R Z6977 u70 70),Z2316,Z2316⟩,Z3539,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5154 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1471,(R (R Z6075 u70 70) u104 104),Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R Z7625 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3879⟩,⟨⟨(R u15 Z525 15),(R (R Z5280 u38 38) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1829,Z6588,Z1829,Z1829⟩,⟨(R u127 Z3063 127),(R (R Z7848 u118 118) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u79 Z746 79),Z5585,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2135,(R Z6831 u94 94),Z2135,Z2135⟩,(R u127 Z3293 127),Z4890⟩,⟨⟨Z1236,(R (R Z5760 u38 38) u100 100),Z1236,Z1236⟩,⟨(R u42 Z2349 42),(R (R Z7075 u85 85) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3619,(R (R Z5016 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5060 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1294,(R Z5795 u38 38),Z1294,Z1294⟩,⟨(R Z2396 u106 106),(R Z7123 u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3690⟩,⟨⟨(R u79 Z344 79),(R Z5211 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2808 63),(R Z7668 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u15 Z621 15),Z5443,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1919,(R Z6696 u118 118),Z1919,Z1919⟩,Z3175,(R Z4781 u84 84)⟩,⟨⟨(R u79 Z787 79),Z5660,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2189,(R Z6865 u104 104),Z2189,Z2189⟩,Z3395,(R (R Z4926 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5105 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1364,Z5832,Z1364,Z1364⟩,⟨Z2477,(R Z7165 u118 118),Z2477,Z2477⟩,Z3760⟩,⟨⟨(R u65 Z434 65),(R (R Z5237 u84 84) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6466 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7698 u94 94) u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z4524⟩,⟨⟨Z690,Z5531,Z690,Z690⟩,⟨(R Z2024 u104 104),Z6743,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3234 63),(R Z4839 u100 100)⟩,⟨⟨Z961,(R Z5711 u100 100),Z961,Z961⟩,⟨(R u42 Z2243 42),(R Z6891 u70 70),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3465,(R (R Z4970 u38 38) u76 76)⟩⟩,⟨⟨⟨Z164,Z5137,Z164,Z164⟩,⟨Z1405,(R Z5986 u94 94),Z1405,Z1405⟩,⟨(R u113 Z2535 113),(R (R Z7482 u85 85) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3831⟩,⟨⟨(R u42 Z478 42),(R Z5262 u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1791,Z6546,Z1791,Z1791⟩,⟨(R u42 Z2984 42),(R (R Z7768 u118 118) u122 122),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4684⟩,⟨⟨(R u15 Z730 15),(R Z5554 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2052 u38 38),(R Z6817 u122 122),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u127 Z3258 127),(R Z4867 u100 100)⟩,⟨⟨(R Z1181 u85 85),Z5740,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2327,(R (R Z7000 u70 70) u122 122),Z2327,Z2327⟩,Z3566,(R (R Z4993 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5160 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1496 u94 94),(R Z6088 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),(R Z7634 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R Z3984 u84 84)⟩,⟨⟨(R u79 Z555 79),(R Z5287 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1840,(R Z6631 u104 104),Z1840,Z1840⟩,(R u124 (R u116 Z3115 116) 124),(R Z4751 u84 84)⟩,⟨⟨(R u79 Z750 79),(R Z5598 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2141 42),(R (R Z6837 u94 94) u118 118),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 (R u124 Z3297 124) 127),Z4898⟩,⟨⟨Z1260,(R Z5765 u100 100),Z1260,Z1260⟩,⟨(R u42 Z2355 42),Z7097,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3635,(R (R Z5021 u38 38) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20413 ok20413)
