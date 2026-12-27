import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 828755793682972684) (lf 57349)) (node (lf 1867908) (lf 13422100504) (lf 990907373722501202) (lf 1867908)) (node (lf 8634058124478159274122) (lf 1080959575597105196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 122605479125012) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3440993) (lf 6789167512429386874900) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 927853678659469336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970954113218) (lf 1135026961187029036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541484) (lf 1004411579695415334) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 1080977167783411747) (lf 7748515307749944885286) (lf 10403094675)) (node (lf 66524279119897) (lf 6863008536317934354460) (lf 66524279119897) (lf 66524279119897)) (node (lf 16644776150) (lf 9298023804341949300790) (lf 16644776150) (lf 16644776150)) (node (lf 2056315) (lf 107764958265412) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 8043591143241168617488) (lf 990889782341763122) (lf 14698111123)) (node (lf 1153027620231119008) (lf 837768490630152232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 9150666030031676768320) (lf 876645) (lf 876645)) (node (lf 1056833) (lf 6789167505832317108232) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1204363) (lf 3522871) (lf 882806686598234124) (lf 1204363)) (node (lf 31338833174537) (lf 117653515894808) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755149) (lf 927841584031383596) (lf 6241755149) (lf 6241755149)) (node (lf 62129722466349) (lf 122604674154504) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957921293) (lf 3342697) (lf 801722105317441556) (lf 24740957921293)) (node (lf 64325255864371) (lf 136347495596056) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 1080959575597416494) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867123) (lf 1004413778987139114) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46732801187861) (lf 1080943082922508304) (lf 7231952432688632627242) (lf 46732801187861)) (node (lf 3959840795) (lf 8855301932278463594524) (lf 3959840795) (lf 3959840795)) (node (lf 138003542139091) (lf 9298140897932261146678) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 972892981051457618) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230805) (lf 864770298930003984) (lf 909828286778523704) (lf 121506572230805)) (node (lf 112713432342661) (lf 1116992771199516712) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 131954818023508) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8117396129536604045320) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 107759924707340) (lf 1006706695)) (node (lf 128654538793098) (lf 837769590141796376) (lf 128654538793098) (lf 128654538793098)) (node (lf 5302214727) (lf 927847081589604396) (lf 5302214727) (lf 5302214727)) (node (lf 1135039063399416036) (lf 118760074313740) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 3309941) (lf 882786898610257940) (lf 5301723143)) (node (lf 93696104730989123407855654) (lf 109961632088092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 9150449850652492824628) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 97863514710066) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 864770297587630096) (lf 882798993238163498) (lf 3691192343)) (node (lf 3959857197) (lf 9298077833243826683932) (lf 3959857197) (lf 3959857197)) (node (lf 8389369947) (lf 918836584202731578) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606910172) (lf 122610311397468) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319055) (lf 9298077826646756917264) (lf 1062950674914705464) (lf 1319055)) (node (lf 127008023109831) (lf 1080969471201902632) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1117004865827668044) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 8117540244724680163336) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 120953259130892) (lf 13745036271623)) (node (lf 16040452263) (lf 1135009369000722456) (lf 16040452263) (lf 16040452263)) (node (lf 925773) (lf 963882476215304236) (lf 925773) (lf 925773)) (node (lf 16175194287) (lf 1004413777510744084) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 3408255) (lf 81371645935636) (lf 18143082815497)) (node (lf 1515577) (lf 963856087935975452) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1116991671688134708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 1062972119954849848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846089) (lf 963849490866208784) (lf 8117450195821876772914) (lf 48932092846089)) (node (lf 11658900736126495391788) (lf 105557411594280) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 139103053766813) (lf 7600977398250670227520) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 6124985639985762959368) (lf 2056383) (lf 2056383))) (node (node (lf 270365) (lf 85764859985944) (lf 990899677141106756) (lf 270365)) (node (lf 50033081294923) (lf 1135020364117164072) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282160193960349040680) (lf 9298239990318203011150) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391773) (lf 945837291111350284) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3457327) (lf 945849385739436044) (lf 548869)) (node (lf 30239724216359) (lf 131948911853592) (lf 1062964968565866578) (lf 30239724216359)) (node (lf 7315497035) (lf 864790088797028396) (lf 7315497035) (lf 7315497035)) (node (lf 16846250187) (lf 14966128703) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3539297) (lf 765693307493105684) (lf 5033271307)) (node (lf 102816485367955) (lf 1080976068271767576) (lf 102816485367955) (lf 102816485367955)) (node (lf 8929206034056095482002) (lf 810743596075876398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1004423674323501094) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 79167521751056) (lf 8707755006783841157158) (lf 14161207443)) (node (lf 66524279021593) (lf 9150404801462079504412) (lf 66524279021593) (lf 66524279021593)) (node (lf 1794139) (lf 1080973873946427446) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 1004421477447696454) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 7084369458605781860368) (lf 7453367412465659838520) (lf 8043618171440365453450)) (node (lf 680003) (lf 927840484519739432) (lf 680003) (lf 680003)) (node (lf 942187) (lf 112163608494156) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8117333079141820743688) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 972878680487821324) (lf 1409359877)) (node (lf 1333096278779019272) (lf 138546786959384) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59928551661581) (lf 1116992771199516716) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 122605478772748) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 3260781) (lf 7969822183543728963604) (lf 42334217805837)) (node (lf 3825639445) (lf 1117010363385823256) (lf 3825639445) (lf 3825639445)) (node (lf 64327403610133) (lf 900819993112264756) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 1004423674591936554) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840614172431630340) (lf 702640709660016656) (lf 7969822195638356869162) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 927851484870721564) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 900825491073138746) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067573) (lf 1062972121699680338) (lf 8658067573) (lf 8658067573))) (node (node (lf 990879889489084564) (lf 918844284810657808) (lf 945857083797553208) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 918836583665713192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 1117010368754810966) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 108859436351500) (lf 4764917767)) (node (lf 7315234859) (lf 927841584031383576) (lf 7315234859) (lf 7315234859)) (node (lf 12322920480632667160590) (lf 1080969471201902636) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135039063399366860) (lf 14966128652) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745239183) (lf 3449251) (lf 909808496374530068) (lf 11745239183)) (node (lf 101717107957911) (lf 1080949679992406044) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713690646) (lf 109963243061300) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130775) (lf 105015306780722) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 79170474672144) (lf 909820591002435626) (lf 5838921751)) (node (lf 8389091373) (lf 963856087936303132) (lf 8389091373) (lf 8389091373)) (node (lf 68725718605853) (lf 9150512904345811009594) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 129757338304620) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 8855364976076177129488) (lf 909834883848290372) (lf 1269903)) (node (lf 8486466154191170060422) (lf 113263120072744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 8855419052257054507084) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 8707854069482969071624) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 7785480204) (lf 9739988966106397196292)) (node (lf 16174817455) (lf 105558753935384) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 113255335444524) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1004423673115541524) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 810727101253836816) (lf 765703203097755686) (lf 9731956873)) (node (lf 66524279136309) (lf 1134992876326191132) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 8855419039062914973748) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 1004413780731969604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 1134986279256424464) (lf 8707755013380910923826) (lf 84628054252200188107210760)) (node (lf 516155) (lf 5637505064) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 9298077853035035983936) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 7231790284410349322248) (lf 1958111) (lf 1958111))) (node (node (lf 270353) (lf 918820090991050776) (lf 107759925002308) (lf 270353)) (node (lf 99740291179273090748661770) (lf 136347495596072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1117010363385823316) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 1062930883167813644) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 93466273333260) (lf 286739)) (node (lf 88859811120682653817520134) (lf 98959536521240) (lf 1062968266563846232) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 963869282075574316) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 1004400582565707784) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3260771) (lf 7231925398996240449556) (lf 11476787339)) (node (lf 133603213598867) (lf 963883575726948376) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369429) (lf 918844286823923758) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332403) (lf 105014501474342) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 837748699420622864) (lf 972868786762481702) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 7600896313666168111132) (lf 136902151184565) (lf 136902151184565)) (node (lf 67626206978123) (lf 8855355989767643299894) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 122608835002438) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361947) (lf 7084387473004291375120) (lf 882806689014251576) (lf 6241361947)) (node (lf 1728707) (lf 1135006070465789992) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 113263120121934) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7231925392399170682888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 101162854842380) (lf 4630683653)) (node (lf 1400875) (lf 819754091852234776) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 918836583665713196) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091627) (lf 105015708942348) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000834017453136398098442) (lf 3375473) (lf 828743703081713684) (lf 81000834017453136398098442)) (node (lf 12416622771) (lf 1117024657037197336) (lf 12416622771) (lf 12416622771)) (node (lf 64327135043605) (lf 837768492375031860) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582258228) (lf 1004403883919212594) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99516339626117) (lf 7600761199080276983824) (lf 828755797709619242) (lf 99516339626117)) (node (lf 1126004372998078634) (lf 1117002669220626460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029675210) (lf 8855301948771138011194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566557) (lf 122610042863704) (lf 8389566557) (lf 8389566557))) (node (node (lf 270363) (lf 1080973871396290576) (lf 972878681561825336) (lf 270363)) (node (lf 12027736550504854511682) (lf 1116994970222805032) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693637) (lf 7896134317226884448332) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 882780300735184904) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 1062960569982205964) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 1135007169977434136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999912930287337614) (lf 113263120072748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 860278798225293332) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3187075) (lf 945837293393559572) (lf 11745222791)) (node (lf 100617327796375) (lf 810733698323677212) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 7600977391653600460852) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1004411580903374904) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 810727101253910544) (lf 972870985785737258) (lf 14429642887)) (node (lf 8389140533) (lf 1134992876326518812) (lf 8389140533) (lf 8389140533)) (node (lf 8389369933) (lf 9150666026733141884986) (lf 8389369933) (lf 8389369933)) (node (lf 2105595) (lf 801715503818178568) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 981863889644453904) (lf 8117513256112264724548) (lf 1564823)) (node (lf 119310502125705) (lf 138551887888424) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 963883575726997582) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 1062924286635638792) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499207) (lf 3359067) (lf 6789149498030877360148) (lf 110510650499207)) (node (lf 16107700398) (lf 1135012667535654936) (lf 16107700398) (lf 16107700398)) (node (lf 50033618214931) (lf 117653516222508) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 122605479559188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 918820090991108124) (lf 7231952430489609371686) (lf 1543675923)) (node (lf 31339772715033) (lf 6862999529118679597084) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882073) (lf 9298276004821570879540) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775325369) (lf 1004423676336767044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107144219) (lf 6715425569931664982032) (lf 7969939293626715226162) (lf 6107144219)) (node (lf 1564859) (lf 136347495268392) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 9298086860234290741312) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 666607518621007880) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329809) (lf 1080949679992307736) (lf 1062958371496099910) (lf 12953329809)) (node (lf 113813212455051) (lf 1117024657037197352) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 1117024657037197396) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 882796790993436684) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 909824986230177804) (lf 1204357)) (node (lf 126456052433063) (lf 13422133272) (lf 120954064535644) (lf 126456052433063)) (node (lf 6241755205) (lf 837769590141796396) (lf 6241755205) (lf 6241755205)) (node (lf 68727060930661) (lf 1004413776705437704) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624500363) (lf 3211625) (lf 7969795161945964691476) (lf 13624500363)) (node (lf 1089973376486105234) (lf 1135020364117164056) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158341) (lf 8855355985369596788782) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 860288695306485802) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 927820693310210064) (lf 7453286339975785627690) (lf 29139004497941)) (node (lf 136352328261814) (lf 900825489059872796) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765561280206010400794) (lf 9298086854736732602422) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846250171) (lf 1004423676739420234) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 9297996761853464100880) (lf 891813888269008952) (lf 51129237020685)) (node (lf 11953940561512599404548) (lf 918834384642424872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 1117005970708299854) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 801715508247674888) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1220741) (lf 3195205) (lf 972885277557686284) (lf 1220741)) (node (lf 102816082649227) (lf 98961684070424) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137707210) (lf 1116994970222805036) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823949) (lf 122608700391436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154255887) (lf 3539313) (lf 7969876226739257507860) (lf 3154255887)) (node (lf 101167217918100) (lf 810733698323644444) (lf 101167217918100) (lf 101167217918100)) (node (lf 102762974726248130400518164) (lf 7527136372163099492404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1004413779524010034) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 79167790317584) (lf 7969876238833885413418) (lf 98966046916740)) (node (lf 4362559541) (lf 7896125283639350624284) (lf 4362559541) (lf 4362559541)) (node (lf 9224371956382669815962) (lf 927851486883987514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 118760074543192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 918813494458548240) (lf 8707854095871248138296) (lf 188431)) (node (lf 127007486189767) (lf 927847081589604392) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 9298086866831360507980) (lf 1876165) (lf 1876165)) (node (lf 3195149) (lf 909801899304763400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 990910671452045324) (lf 11208417415)) (node (lf 11745452199) (lf 102260219002904) (lf 11745452199) (lf 11745452199)) (node (lf 647245) (lf 136352864600108) (lf 647245) (lf 647245)) (node (lf 7449731119) (lf 882786895388991508) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3441021) (lf 972858891157831700) (lf 1187857)) (node (lf 9076653869361651925158) (lf 109961632120860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 927840484922605620) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 972882535221231672) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 109960826814480) (lf 7231952437086679138354) (lf 18143619751945)) (node (lf 3557138461) (lf 95660598984744) (lf 3557138461) (lf 3557138461)) (node (lf 68725718556701) (lf 109964048367680) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 990866690986311688) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 8855419019271705673744) (lf 8117540277710028996676) (lf 8191210140627507527822)) (node (lf 972888033719779464) (lf 1117004865827602472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500754985) (lf 1135020364117213262) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473689) (lf 828743699054886924) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900799099506311300) (lf 3244381) (lf 7969741118750436147220) (lf 900799099506311300)) (node (lf 1466419) (lf 117661166649368) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 1080981565829988396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194665) (lf 860288695038050342) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422773267) (lf 1116999922052169780) (lf 828753597881057318) (lf 3422773267)) (node (lf 35737953542169) (lf 810733700471226396) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901657) (lf 7600923349557583544374) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315055288) (lf 1062957271447273535) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361547) (lf 7527082309176361648144) (lf 8707836078174203740210) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 918829986595848232) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1056861) (lf 1116998268757901376) (lf 1056861) (lf 1056861)) (node (lf 1056889) (lf 6789149491433807593480) (lf 1056889) (lf 1056889))) (node (node (lf 417827) (lf 98959536488472) (lf 1062960570519355466) (lf 417827)) (node (lf 8634058124478226456770) (lf 109962840096812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266859) (lf 9150666042126304673878) (lf 8255266859) (lf 8255266859)) (node (lf 3457321) (lf 91266444738572) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 882798990016725004) (lf 90117)) (node (lf 15302295684) (lf 112155286634520) (lf 990907374527807570) (lf 15302295684)) (node (lf 1679437) (lf 1116988373152940076) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 122608700391487) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3473761) (lf 7231889370199221420052) (lf 1006739467)) (node (lf 102816619602099) (lf 112155823800344) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380672499858) (lf 1117024657037197356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 117653516222499) (lf 7969876236634862157862) (lf 12013707411)) (node (lf 35737953443865) (lf 7084369465202851627036) (lf 35737953443865) (lf 35737953443865)) (node (lf 136354006221000) (lf 918844287360794678) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 122608700784708) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 8855247882485865283600) (lf 1062947375842918450) (lf 12550627467)) (node (lf 565315) (lf 864790088797028392) (lf 565315) (lf 565315)) (node (lf 942181) (lf 9298239982621621616704) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 7231889363602151653384) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 873778601320824964) (lf 3178813) (lf 891813885987192844) (lf 873778601320824964)) (node (lf 57728185999399) (lf 119852807585816) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315496973) (lf 100061195714604) (lf 7315496973) (lf 7315496973)) (node (lf 68726792233005) (lf 1062972116733624328) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143965709) (lf 3178861) (lf 7231952420594004721684) (lf 42333143965709)) (node (lf 3557187605) (lf 138546787287064) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076821) (lf 1116988373153251374) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306159701) (lf 1004418177033715754) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 83417800140907063963435012) (lf 1116971880478343184) (lf 7305739408983605051434) (lf 83417800140907063963435012)) (node (lf 8254873651) (lf 9150449837458353291292) (lf 8254873651) (lf 8254873651)) (node (lf 121510733439131) (lf 9150666024534118629430) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 1004421478253002834) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506840682645) (lf 8855301925681393827856) (lf 8707773031077955321912) (lf 121506840682645)) (node (lf 1026932878649893058) (lf 1135007169977434152) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 136352864600148) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 828737105206640648) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 909835981346619404) (lf 2617319431)) (node (lf 128655344099466) (lf 864791188308672536) (lf 128655344099466) (lf 128655344099466)) (node (lf 7449731143) (lf 105558753935404) (lf 7449731143) (lf 7449731143)) (node (lf 1080994218402152652) (lf 122610042732556) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 3252619) (lf 8707754996888236507156) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 918820090991149084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 9298023803242437673012) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 122607492726834) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 109960826781712) (lf 8707755008982864412714) (lf 5838675991)) (node (lf 3959857181) (lf 927827290783072284) (lf 3959857181) (lf 3959857181)) (node (lf 6241869853) (lf 9150503897146556252218) (lf 6241869853) (lf 6241869853)) (node (lf 139105000063196) (lf 129757338239080) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1564833) (lf 927820693713305616) (lf 8707755023276515573828) (lf 1564833)) (node (lf 8486466157489772093634) (lf 1116998268757737512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1135019264605585484) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 972852293282758664) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293831) (lf 3391829) (lf 1062970465587003404) (lf 22541129293831)) (node (lf 131403384971407) (lf 109964048203800) (lf 131403384971407) (lf 131403384971407)) (node (lf 630801) (lf 1080976068271767596) (lf 630801) (lf 630801)) (node (lf 16040943823) (lf 1004418175557320724) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 3441023) (lf 1062930883705405460) (lf 1140957193)) (node (lf 35737953558581) (lf 981870486713892892) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1135006070466052148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 122607895478328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054144109948558278664) (lf 981863889644126224) (lf 882803390479368242) (lf 84628054144109948558278664)) (node (lf 11658900732827557789724) (lf 13422133288) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 139103053652125) (lf 918839882737614912) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 6272559592575707807752) (lf 2023663) (lf 2023663))) (node (node (lf 2214797329) (lf 810733698323546136) (lf 8707854102468317904964) (lf 2214797329)) (node (lf 58829979639883) (lf 117653516222504) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004648) (lf 9298276019115222040654) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359007) (lf 972858889278226444) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 972870983906312204) (lf 90119)) (node (lf 56628003266567) (lf 136347495235608) (lf 990910672257384536) (lf 56628003266567)) (node (lf 5167996941) (lf 109963242799148) (lf 5167996941) (lf 5167996941)) (node (lf 16846250155) (lf 122604673400840) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033385995) (lf 3162467) (lf 8707628896098669903892) (lf 5033385995)) (node (lf 133603213615283) (lf 1117004865827602456) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076883) (lf 819750795330633774) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 105014501376038) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 79167790186512) (lf 945847188998209574) (lf 12013756563)) (node (lf 106115288719541) (lf 7084387479601361141788) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278219) (lf 1117002670965456950) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 7527091316375616405520) (lf 7748515317645549535288) (lf 1286173)) (node (lf 1614019) (lf 98961684070440) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 1080976074177642572) (lf 876611) (lf 876611)) (node (lf 17249018049) (lf 765686710423339016) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 990893079265738764) (lf 4630585349)) (node (lf 1333122668064743462) (lf 819750793317302296) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59929625468941) (lf 1135007169977434156) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630434348) (lf 105014500835340) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 8117396136133673811988) (lf 80999653353768227677749252)) (node (lf 7852204085) (lf 1135024762163740696) (lf 7852204085) (lf 7852204085)) (node (lf 64327672045637) (lf 9150404814656219037748) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 122606955855914) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 6641530507245635469328) (lf 8117396148228301717546) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 109961632448540) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 7527136375461634375738) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067565) (lf 122609640308818) (lf 8658067565) (lf 8658067565))) (node (node (lf 120957017759898) (lf 927851484065415184) (lf 8707809059874974351416) (lf 120957017759898)) (node (lf 1026932878448541828) (lf 927843783054671912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 1117024662405972080) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 7748515291257270468616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 972888576092618764) (lf 4765048839)) (node (lf 59926403964941) (lf 100061195714584) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717255) (lf 1116998268757737516) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 129757338238988) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3473785) (lf 7969939277134040809492) (lf 13892722831)) (node (lf 135802102669491) (lf 1116978477548240924) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 1080973873812209716) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 122607492825138) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 1080943082922639376) (lf 945849388021465130) (lf 12282159251)) (node (lf 8389091357) (lf 981870486714220572) (lf 8389091357) (lf 8389091357)) (node (lf 6241820749) (lf 1080966172667183162) (lf 6241820749) (lf 6241820749)) (node (lf 1007735) (lf 666607512983797768) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 9150512881256066826256) (lf 8707773037675025088580) (lf 1564827)) (node (lf 8486466157489704943750) (lf 13422460968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 9298140910026889052236) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 990866692597579784) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 129750157590540) (lf 9740061023700435124228)) (node (lf 16174669969) (lf 963875879145439256) (lf 16174669969) (lf 16174669969)) (node (lf 50033618231379) (lf 1080977167783411756) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 122605479460884) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715081) (lf 810727102260609040) (lf 8707628905994274553894) (lf 10805715081)) (node (lf 35737953558569) (lf 6862972507520915324956) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603545) (lf 9150566944242804670516) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643491687329514818043960) (lf 945863686705791044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107194376) (lf 7527055287578597376016) (lf 891810590539431986) (lf 84628054252200188107194376)) (node (lf 516151) (lf 117653515894824) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 927847081992372288) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958079) (lf 7748299118475156291592) (lf 1958079) (lf 1958079))) (node (node (lf 532513) (lf 927827290380009496) (lf 1062957271984472132) (lf 532513)) (node (lf 99740291233316286277107722) (lf 138546787287080) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449976939) (lf 1080983764853276756) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 81371645247500) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 828760191729549324) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 100059182366744) (lf 118755041280088) (lf 100617059360903)) (node (lf 59929625469003) (lf 1080962874132037676) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712109) (lf 882810539452432392) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3309923) (lf 7305712375291212873748) (lf 13624270987)) (node (lf 837769598330101906) (lf 981897974504865816) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51132995625029) (lf 109962840408110) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 122606687518758) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 864770297587499024) (lf 1062940778773151782) (lf 1220629)) (node (lf 105565532897460) (lf 8855274910680699322396) (lf 105565532897460) (lf 105565532897460)) (node (lf 51133398212635) (lf 9150503894947532996662) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 1004418179181199434) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830093) (lf 900822189719633936) (lf 8707746009480191049784) (lf 2214830093)) (node (lf 1613893) (lf 837769590141796392) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 963883583377424462) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 7748434226463977652232) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 891820483057057804) (lf 10000343173)) (node (lf 32438747504683) (lf 864790088797028376) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306960629957) (lf 927843783054671916) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 122607894986764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000834017453136196747268) (lf 3457393) (lf 7305793440084505690132) (lf 81000834017453136196747268)) (node (lf 101716973740181) (lf 1135039055815114776) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 9150422829054728552500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434528969722038816768052) (lf 882810542271004722) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 702640712344371216) (lf 7305793452179133595690) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 1135017067730141212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191345281055680184474) (lf 9150449853951027707962) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389501021) (lf 1062968272133914712) (lf 8389501021) (lf 8389501021))) (node (node (lf 270359) (lf 1117002668415320080) (lf 8707836081472738623544) (lf 270359)) (node (lf 12027736546106338197510) (lf 1135009369000722472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564549) (lf 8043708269816829296716) (lf 7852564549) (lf 7852564549)) (node (lf 3391755) (lf 8707745983091911983112) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 111058459639820) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 864793387331960856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998050958) (lf 13422460972) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 1004393986301149204) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3219847) (lf 8117540251321749930004) (lf 13892706439)) (node (lf 135801968418983) (lf 819740897712635932) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 918833285667848244) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 909832140437930040) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 819734300642869264) (lf 990885384295252010) (lf 14429905047)) (node (lf 4362444829) (lf 9298140883638609985564) (lf 4362444829) (lf 4362444829)) (node (lf 6241755165) (lf 9298276008120105762874) (lf 6241755165) (lf 6241755165)) (node (lf 2105591) (lf 828737101985054728) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 1080943082922999824) (lf 945863680867319876) (lf 1826967)) (node (lf 119310502109321) (lf 927853678659469352) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 981897974504915022) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 747678904554258444) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110510650499205) (lf 3391835) (lf 7231871355800711905300) (lf 110510650499205)) (node (lf 16107552912) (lf 112163608428568) (lf 16107552912) (lf 16107552912)) (node (lf 63228026183699) (lf 131948912214060) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584211053) (lf 860280998456541222) (lf 7584211053) (lf 7584211053))) (node (node (lf 1812111379) (lf 918820090991370268) (lf 7748461264554416341030) (lf 1812111379)) (node (lf 66524279136297) (lf 7084360458003596869660) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 900822192269770806) (lf 8120901717) (lf 8120901717)) (node (lf 141303956054201) (lf 107759119401023) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107389979) (lf 6862999522521609830416) (lf 945853785262669874) (lf 6107389979)) (node (lf 1564855) (lf 138546786959400) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 963875879145603136) (lf 1827031) (lf 1827031)) (node (lf 1056893) (lf 8707529810309797806088) (lf 1056893) (lf 1056893))) (node (node (lf 105563922071696) (lf 1116978477548142616) (lf 8707836091368343273546) (lf 105563922071696)) (node (lf 129207314784459) (lf 1135039055815114792) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960523) (lf 1135039055815114836) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 891803990382395404) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 97863514603532) (lf 1597573)) (node (lf 126455515504774) (lf 112155286667288) (lf 1062970466124005468) (lf 126455515504774)) (node (lf 7315497029) (lf 864791188308672556) (lf 7315497029) (lf 7315497029)) (node (lf 62129722662957) (lf 1004418174752014344) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 909820593553129611) (lf 3228009) (lf 8117369114535909539860) (lf 909820593553129611)) (node (lf 1089973376620322962) (lf 117653516222488) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 46734814781461) (lf 927837186387722286) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1004403883382341674) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 79170474541072) (lf 801734199140040746) (lf 46731190542357)) (node (lf 136352328261812) (lf 7527136358968959959068) (lf 136352328261812) (lf 136352328261812)) (node (lf 12765696388745191374874) (lf 1080963973643927606) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846119099) (lf 122609103339594) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361941) (lf 900825488254566416) (lf 8707755016679445807160) (lf 6241361941)) (node (lf 11953940565910645915652) (lf 927841584031383592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 1135020369217814606) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 7231952413996934955016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 990899676335603724) (lf 13221666949)) (node (lf 129204361715851) (lf 1080962874132037656) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 1135009369000722476) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 122608834625548) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5301739535) (lf 3178869) (lf 8117450179329202356244) (lf 5301739535)) (node (lf 1499191) (lf 819740897712603164) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7600923348458071916596) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 1004418177570586674) (lf 8121147507) (lf 8121147507))) (node (node (lf 810733704834072708) (lf 810727101253877776) (lf 8117450191423830261802) (lf 810733704834072708)) (node (lf 4362559533) (lf 8043699236229295472668) (lf 4362559533) (lf 4362559533)) (node (lf 1810525) (lf 109963645714490) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 122610042962008) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10551816850932691550222) (lf 7896125277042280857616) (lf 990893080876646456) (lf 10551816850932691550222)) (node (lf 113812943986823) (lf 105558753935400) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 963882476215369804) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7969939270536971042824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 118754235842572) (lf 13355901063)) (node (lf 11745452175) (lf 963872580610506776) (lf 11745452175) (lf 11745452175)) (node (lf 925775) (lf 138551887888428) (lf 925775) (lf 925775)) (node (lf 16175194347) (lf 882810540257738772) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3506557) (lf 990873288862040084) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 918820090991181852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8855364995867386429492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 1004421476508172344) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759285257) (lf 918813493921415184) (lf 7969822200036403380274) (lf 31337759285257)) (node (lf 8389042221) (lf 98959536521256) (lf 8389042221) (lf 8389042221)) (node (lf 105181121517887267174711324) (lf 1080973874617516096) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056439) (lf 74773770108936) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 9150666003643397701648) (lf 972885278631592004) (lf 2214830105)) (node (lf 118760746303624) (lf 1135019264605519912) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500738601) (lf 8855401038958056620110) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490073) (lf 882786895388639244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 8707610881700160389140) (lf 109960357789828)) (node (lf 32439284441139) (lf 131954818023448) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 1117010363385823276) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 1004403883113906214) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570256915) (lf 112155823800355) (lf 8707691956389057855526) (lf 5570256915)) (node (lf 66524816023605) (lf 8855247889082935050268) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043081) (lf 864791189650931766) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708208312) (lf 1062957277017636932) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12550643867) (lf 7600869285471334072336) (lf 972875383832248370) (lf 12550643867)) (node (lf 12953526433) (lf 927837185984806952) (lf 12953526433) (lf 12953526433)) (node (lf 761889) (lf 1135012667535818816) (lf 761889) (lf 761889)) (node (lf 8658034753) (lf 7969741112153366380552) (lf 8658034753) (lf 8658034753))) (node (node (lf 15369412741) (lf 100059182333976) (lf 8117540285406610391122) (lf 15369412741)) (node (lf 8043708269824413548682) (lf 918829986595848236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 9150666044325327929434) (lf 7181262891) (lf 7181262891)) (node (lf 3506473) (lf 1062940778772611084) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 891806189405683724) (lf 155653)) (node (lf 15302295684) (lf 113254932480024) (lf 1062964968028962898) (lf 15302295684)) (node (lf 5167996997) (lf 1135002771930857516) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 122609103093823) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812045835) (lf 3490145) (lf 7453250299084138692628) (lf 1812045835)) (node (lf 100617462112403) (lf 963882476215304216) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089988771729391762) (lf 1135039055815114796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 1004418176765280294) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 117653516222531) (lf 8707745999584586399782) (lf 14161191059)) (node (lf 66524816023593) (lf 7527091322972686172188) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354006221000) (lf 927851486615552054) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 1004413780866187334) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 9150395787665754980368) (lf 97864320352306) (lf 14698111115)) (node (lf 581699) (lf 109963242799144) (lf 581699) (lf 581699)) (node (lf 876647) (lf 9298276011418640646208) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 7453250292487068925960) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3277117) (lf 909828284765110284) (lf 1089541)) (node (lf 57727112241161) (lf 131948911886360) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 963870381587218476) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 122604674252808) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42334217707533) (lf 3195245) (lf 7305739396888977145876) (lf 42334217707533)) (node (lf 7852171315) (lf 981902372551442456) (lf 7852171315) (lf 7852171315)) (node (lf 64327403610181) (lf 1135002771931168814) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 972882534281707562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 1134986279256260624) (lf 7453313361573549899818) (lf 83418980732527781374738436)) (node (lf 3959775259) (lf 9298023790048298139676) (lf 3959775259) (lf 3959775259)) (node (lf 138003542139083) (lf 9298239977124063477814) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 1004423677276291154) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87971467575444) (lf 9150449830861283524624) (lf 7969939296925250109496) (lf 87971467575444)) (node (lf 918844288368394372) (lf 864793387331960872) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1089999768121016514) (lf 138551887888468) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326211) (lf 8707691939896383438856) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 108858631045132) (lf 4764803079)) (node (lf 1053944579064422538) (lf 109963377033240) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5302181903) (lf 963875879145439276) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399416012) (lf 122610311200780) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9731956875) (lf 3375481) (lf 909808495569223700) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 927827290380107804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617969311018801217558) (lf 918844287226576948) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712130803) (lf 1062947375842582578) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 918813493921382416) (lf 909820590197129258) (lf 3691175955)) (node (lf 8389091381) (lf 7896134290838605381660) (lf 8389091381) (lf 8389091381)) (node (lf 68725718605909) (lf 9298077849736501100602) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754468831452) (lf 14966227048) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1826977) (lf 7896134284241535614992) (lf 7969903274725300846660) (lf 1826977)) (node (lf 7896134315035445444742) (lf 1135012667535654952) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927719) (lf 8855401037858544992332) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 8707836055084459556872) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666164743) (lf 3424597) (lf 120954064437260) (lf 22541666164743)) (node (lf 8781505959233624260750) (lf 918839882200645656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925713) (lf 1117004865827602476) (lf 925713) (lf 925713)) (node (lf 16040943791) (lf 972882532805312532) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731785) (lf 3506559) (lf 6789167522324991524902) (lf 2214731785)) (node (lf 31339772813353) (lf 1080949679992438812) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 8855401024664405458996) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 1004411581708681284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210772) (lf 1080943082922672144) (lf 8707746006181656166450) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 112155286667304) (lf 1564735) (lf 1564735)) (node (lf 138553297944780) (lf 8855355995265201438784) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023647) (lf 6567707497755597504520) (lf 2023647) (lf 2023647))) (node (node (lf 4362346521) (lf 864776894657298456) (lf 990899677946413124) (lf 4362346521)) (node (lf 58829174300683) (lf 119852807913512) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196226605860044840) (lf 981902372551442516) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440927) (lf 990873288056143884) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 93465468026892) (lf 155655)) (node (lf 56628540137479) (lf 138546786926616) (lf 8707854113463434182744) (lf 56628540137479)) (node (lf 51132458688581) (lf 918833285130780716) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 1004384089891045384) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3195235) (lf 765693308298412052) (lf 5033517067)) (node (lf 133603213631667) (lf 1135019264605519896) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369477) (lf 837765193840148526) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896947) (lf 1062954526560845862) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 810727101253746704) (lf 972868785957175334) (lf 14161240211)) (node (lf 136901614297269) (lf 900822190524940316) (lf 136901614297269) (lf 136901614297269)) (node (lf 67626206978131) (lf 7600977392753112088630) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599019) (lf 122608834904134) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378261) (lf 8855256889685120040976) (lf 7969876246530466807864) (lf 1946378261)) (node (lf 1630403) (lf 1080962874132037672) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 1117004871196672076) (lf 876579) (lf 876579)) (node (lf 17248952513) (lf 8707628889501600137224) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 101162049536012) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 918829986595848216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121509793849541) (lf 864793387331960876) (lf 121509793849541) (lf 121509793849541)) (node (lf 110016824868412175078228012) (lf 122606686879756) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000833945388945089052676) (lf 3342701) (lf 828743702276407316) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 1080983764853276696) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 9297978767246163886132) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 1062972119015325738) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371656237060) (lf 900805697044971536) (lf 828755796904312874) (lf 83418980840616371656237060)) (node (lf 138001260044443) (lf 981894680399265820) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 7600923351756606799930) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 1004423677678944344) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120956816408724) (lf 109960827142160) (lf 945857084602859576) (lf 120956816408724)) (node (lf 1630279) (lf 102260219002920) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1135039060915486832) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 7969876220142187741192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 990902974870536204) (lf 9597689991)) (node (lf 7315234829) (lf 1080963973643681816) (lf 7315234829) (lf 7315234829)) (node (lf 113813078204559) (lf 1135012667535654956) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 12818743308) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3506553) (lf 8117513229723985657876) (lf 11745222795)) (node (lf 101717107859607) (lf 1134992876326158364) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 1117002670831239220) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 882810542673657912) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 1116971880478474256) (lf 972870984980430890) (lf 14429642899)) (node (lf 4362510381) (lf 1080949679992766492) (lf 4362510381) (lf 4362510381)) (node (lf 8389369941) (lf 1116994970223018042) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 747672307484426248) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 9298086833846011674640) (lf 909834884653596740) (lf 1826971)) (node (lf 119310502125765) (lf 131954818023464) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 9150666036628746534988) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 1062924286098735112) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061028098481635332) (lf 3424599) (lf 6272640663966070390804) (lf 9740061028098481635332)) (node (lf 16174817425) (lf 1080969471201902616) (lf 16174817425) (lf 16174817425)) (node (lf 63228026200147) (lf 1117005965339246636) (lf 63228026200147) (lf 63228026200147)) (node (lf 8855513644349823500462) (lf 1062972117538930708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170760) (lf 109960826740752) (lf 8707664934791293583398) (lf 87970662170760)) (node (lf 35737953558553) (lf 7527055294175667142684) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901719) (lf 9150666023434607001652) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 1004418178778546244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 8707773027779420438578) (lf 1269787)) (node (lf 516143) (lf 119852807585832) (lf 516143) (lf 516143)) (node (lf 1135028616763637916) (lf 8855365002464456196160) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 7969660047360073564168) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 85767544340504) (lf 8707836089169320017990) (lf 10805813393)) (node (lf 120410416455883) (lf 1080983764853276712) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 1117012562409111636) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 765703198936973324) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 882803388063301644) (lf 1106053)) (node (lf 127005875364007) (lf 102258474057752) (lf 1062968267100749912) (lf 127005875364007)) (node (lf 51132458688525) (lf 1116991671687872556) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478765) (lf 1004410478170505224) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476885643) (lf 3342691) (lf 7453286327881157722132) (lf 11476885643)) (node (lf 1089973376620331187) (lf 1080977167783411736) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327672045651) (lf 7600977388355065577518) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 1004400584847409194) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 109960826650640) (lf 1062940779310055462) (lf 15944596496403)) (node (lf 1116998273120780468) (lf 9150422815860589019164) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 67626072694859) (lf 9298077847537477845046) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 972888583004946506) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521677) (lf 7600896307069098344464) (lf 882806689819557944) (lf 51129505521677)) (node (lf 11953940565911115702338) (lf 864791188308672552) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990885) (lf 981897981886939214) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 801715507442368520) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3547567) (lf 909834881834975244) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 109963242799128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027460) (lf 102260219002924) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104127639757) (lf 107756703440908) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 7453367392674450538516) (lf 81000834017453136398098436)) (node (lf 12148170901) (lf 1135043453861691416) (lf 12148170901) (lf 12148170901)) (node (lf 102762089264516544363790356) (lf 9297996781644673400884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676543674628493180980) (lf 1004410480989077554) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85771907383428) (lf 8855139796094808195088) (lf 7453367404769078444074) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 7600977378459460927516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 9298023806540972556346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1062972122102333528) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 1135017066924834832) (lf 972878682367131704) (lf 221207)) (node (lf 12027736550504384708614) (lf 109964048203816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 8855365009061525962828) (lf 15906676933) (lf 15906676933)) (node (lf 3457291) (lf 882780301540491272) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 1062964968028782604) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 109963645501464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 117661166649388) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 1004396185324437524) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892968591) (lf 3391869) (lf 972858890352525332) (lf 13892968591)) (node (lf 135801968320663) (lf 837755296490553372) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 8855355988668131672116) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 1004413779926663224) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 837748699420786704) (lf 1062942977796407338) (lf 963870385950048390)) (node (lf 8389140525) (lf 9298239962830412316700) (lf 8389140525) (lf 8389140525)) (node (lf 8389369885) (lf 918844288031883328) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 882780298318807048) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 1116971880478834704) (lf 8707809066472044118084) (lf 1564815)) (node (lf 118760746303684) (lf 112155823800360) (lf 118760746303684) (lf 118760746303684)) (node (lf 1108016365720617126) (lf 1080977167783460942) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375385) (lf 765693303332175884) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79174032212100) (lf 3490139) (lf 7305658332095684329492) (lf 79174032212100)) (node (lf 131954281660560) (lf 113263120072728) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222141603906) (lf 136347495596076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211049) (lf 860285396503117862) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 4496654376) (lf 7969822193439333613606) (lf 3422724115)) (node (lf 66524279136281) (lf 900818891990007836) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 900825490804703286) (lf 5973385241) (lf 5973385241)) (node (lf 140754200477912) (lf 107764958167108) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85232590957988797898440714) (lf 7084360451406527102992) (lf 8707809056576439468082) (lf 85232590957988797898440714)) (node (lf 1564847) (lf 837765192095219752) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 981890277923520576) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 666607519426314248) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 1134992876326060056) (lf 972888577971781706) (lf 319523)) (node (lf 120410282221707) (lf 1135043453861691432) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960491) (lf 1135043453861691476) (lf 7449960491) (lf 7449960491)) (node (lf 3375401) (lf 909818389160312844) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 1062947375842476044) (lf 1138823)) (node (lf 126456052375686) (lf 113254932512792) (lf 129750157590632) (lf 126456052375686)) (node (lf 5167947789) (lf 109963377033260) (lf 5167947789) (lf 5167947789)) (node (lf 68727060930637) (lf 1004421473286946824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740152582155) (lf 3260777) (lf 801722104512135188) (lf 24740152582155)) (node (lf 1482805) (lf 119852807913496) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 963865983540953134) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 882810541734133802) (lf 16309182643) (lf 16309182643))) (node (node (lf 46730922074117) (lf 963849490866044944) (lf 8707664936990316838954) (lf 46730922074117)) (node (lf 1531963) (lf 7600923335263932383260) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 1135007169977679926) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9298289549712696230074) (lf 1062972121162809418) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6241361933) (lf 7527136352371890192400) (lf 7969903268128231079992) (lf 6241361933)) (node (lf 97926681115943859833552900) (lf 100061195714600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 117661166649428) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 7748461248061741924360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3260741) (lf 107759119400972) (lf 1613957)) (node (lf 102266259726474) (lf 1116991671687872536) (lf 102266259726474) (lf 102266259726474)) (node (lf 129757137707204) (lf 109964048203820) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104127590605) (lf 122609103093772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239499) (lf 3228021) (lf 882786897804951572) (lf 3154239499)) (node (lf 31339772796967) (lf 837755296490520604) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 864790090139303988) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 972882534818578482) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966516703364) (lf 819734300642836496) (lf 882798992432857130) (lf 98966516703364)) (node (lf 4362559517) (lf 8855355975473992138780) (lf 4362559517) (lf 4362559517)) (node (lf 6241869909) (lf 1080973874214862906) (lf 6241869909) (lf 6241869909)) (node (lf 140754468946156) (lf 122610311299164) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1319067) (lf 8855355968876922372112) (lf 1062950674377801784) (lf 1319067)) (node (lf 127008023060679) (lf 963875879145439272) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 981896874993287244) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 8117513223126915891208) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 1062968266563715084) (lf 13356032135)) (node (lf 16040452267) (lf 1080966172666970136) (lf 16040452267) (lf 16040452267)) (node (lf 647185) (lf 927853678659469356) (lf 647185) (lf 647185)) (node (lf 16175194343) (lf 1004410478975811604) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 3359103) (lf 990873289667346452) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 927827290380140572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9150512901047276126260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122665) (lf 122607895380024) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 48929945329673) (lf 927820693310373904) (lf 828760195756130354) (lf 48929945329673)) (node (lf 8389042205) (lf 100059182366760) (lf 8389042205) (lf 8389042205)) (node (lf 139103053766861) (lf 1117002671636545600) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 1062924286097981448) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 9298239956233342550032) (lf 8707836088069808390212) (lf 2214830097)) (node (lf 118760746287240) (lf 1080977167783411752) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642281) (lf 8855419053356566134862) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 891794094777597964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109960827576454) (lf 3375457) (lf 747678909788897300) (lf 109960827576454)) (node (lf 92487031319406406334308386) (lf 136352864600088) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 120410953375891) (lf 1135024762163740716) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 882810541465698342) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 1135019264605519907) (lf 828753598686363686) (lf 5570453523)) (node (lf 31339638497305) (lf 9150395794262824747036) (lf 31339638497305) (lf 31339638497305)) (node (lf 136354006221000) (lf 8855301946572114755638) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315055288) (lf 1062972120760156228) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698127515) (lf 810727103401459728) (lf 990889781536456754) (lf 14698127515)) (node (lf 17248559289) (lf 95663149137960) (lf 17248559289) (lf 17248559289)) (node (lf 1585337443753328672) (lf 8855401031261475225664) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1056881) (lf 8707610875103090622472) (lf 1056881) (lf 1056881))) (node (node (lf 1474692) (lf 102258474024984) (lf 8707836095766389784658) (lf 1474692)) (node (lf 8634004080183119200394) (lf 95663149137964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 9298276025712291807322) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 91267250044940) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 909820588183601164) (lf 286725)) (node (lf 1368103) (lf 5637472280) (lf 115456506396754) (lf 1368103)) (node (lf 6241755211) (lf 837768490630152236) (lf 6241755211) (lf 6241755211)) (node (lf 16040943787) (lf 122609640030271) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3514795) (lf 7969759133148945661972) (lf 2885787659)) (node (lf 133602945179827) (lf 981896874993221656) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970752647314) (lf 1135043453861691436) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255348851) (lf 1004421475300212774) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 702640708586242064) (lf 882796794214907942) (lf 12013723795)) (node (lf 66524816023577) (lf 819740899725983772) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644776136) (lf 963880283634581558) (lf 16644776136) (lf 16644776136)) (node (lf 8255266907) (lf 1004418178912763974) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698373275) (lf 9297969740255699828752) (lf 1062947376379822130) (lf 14698373275)) (node (lf 614467) (lf 918833285130780712) (lf 614467) (lf 614467)) (node (lf 942183) (lf 927853686846767180) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 7969759126551875895304) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3326269) (lf 945857082320945164) (lf 872488965)) (node (lf 57728185999369) (lf 136347495268376) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 1080963973643681836) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630956) (lf 105013292728332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42334217674757) (lf 3244397) (lf 7748461254658811691028) (lf 42334217674757)) (node (lf 64324987412501) (lf 1080981565829988376) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 7084369478396991160372) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867061) (lf 1004421475568648234) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371656237074) (lf 702640709391581200) (lf 7748461266753439596586) (lf 83418980840616371656237074)) (node (lf 102816351084699) (lf 918844285615964188) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 9298276005921082507318) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558109) (lf 122609640210514) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990879889489084564) (lf 9298023783451228373008) (lf 8117513249515194957880) (lf 990879889489084564)) (node (lf 8412634141899923931268) (lf 109963645501480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1080981571735781462) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 828737106011947016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 1062958370958917644) (lf 4764852231)) (node (lf 3020251149) (lf 918834384642424856) (lf 3020251149) (lf 3020251149)) (node (lf 61028197556295) (lf 981890277923356716) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598604) (lf 12818645004) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956871) (lf 3424633) (lf 8707773011286746021908) (lf 9731956871)) (node (lf 101717107957927) (lf 85767544438812) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788950) (lf 927851486481334324) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 1062972119552196658) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 927820693310341136) (lf 8707773023381373927466) (lf 5838659603)) (node (lf 3959791645) (lf 8855364982673246896156) (lf 3959791645) (lf 3959791645)) (node (lf 51133398294557) (lf 927843783457488954) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 129755190820972) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 8043708236831480463376) (lf 8117477227315245695044) (lf 1269911)) (node (lf 8486430125394151096454) (lf 112163608428584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 9150548943038434689100) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 972852294088065032) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 129749620686860) (lf 22541666230281)) (node (lf 12953444497) (lf 927847081589604376) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052682756112) (lf 1135019264605519916) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16040911055) (lf 1004421474092253204) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 7453250308979743342630) (lf 10035172900632860393480)) (node (lf 31339772813337) (lf 1116978477548273692) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 9150548929844295155764) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 909834889686761540) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252196339615170568) (lf 1116971880478507024) (lf 882803391284674610) (lf 84628054252196339615170568)) (node (lf 532543) (lf 113254932512808) (lf 532543) (lf 532543)) (node (lf 121510666272924) (lf 9150503900445091135552) (lf 121510666272924) (lf 121510666272924)) (node (lf 2023615) (lf 6789068426640514777096) (lf 2023615) (lf 2023615))) (node (node (lf 270361) (lf 109961631989784) (lf 1062957271447568452) (lf 270361)) (node (lf 99739700883462732043010058) (lf 131948912214056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860028456) (lf 1080981565829988436) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3473695) (lf 81370839941132) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 1062942977795899404) (lf 155659)) (node (lf 88859811084653856798556166) (lf 95660598984728) (lf 990910673062690904) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 98961684070444) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1004393985495842824) (lf 1941613) (lf 1941613))) (node (node (lf 80396297311661228071944203) (lf 3228003) (lf 6789203541226405904404) (lf 80396297311661228071944203)) (node (lf 133602945163411) (lf 113255335444504) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610195) (lf 864786791604420654) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255332435) (lf 1062972118746890278) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 819734300642705424) (lf 8707836071577133973542) (lf 14161436819)) (node (lf 136902151184567) (lf 7527109337371195686940) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278171) (lf 918834385179476022) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 1062972120894373958) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378253) (lf 9150404794865009737744) (lf 8117450199120411656248) (lf 1946378253)) (node (lf 1663171) (lf 1116991671687872552) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1135019269706186828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281792) (lf 765686711228645384) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 1062950674377408524) (lf 4630618117)) (node (lf 1333122668064743432) (lf 95663149137944) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 130305886871749) (lf 109963645501484) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623227781164) (lf 122607492284428) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 8707691946493453205524) (lf 81000834017446539126980612)) (node (lf 7852171285) (lf 1135026961187029016) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 7084387492795500675124) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389300) (lf 122606955954218) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626131) (lf 7526974222785304559632) (lf 8707691958588081111082) (lf 99516339626131)) (node (lf 855786745484361882) (lf 1080973872201596956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 138003407790235) (lf 864793388674187322) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389566573) (lf 118760074444888) (lf 8389566573) (lf 8389566573))) (node (node (lf 120957017759892) (lf 981894679593959440) (lf 8117540271112959230008) (lf 120957017759892)) (node (lf 47834057990151) (lf 1080966172666970152) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 927853679062138956) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8117450172732132589576) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 111057654333452) (lf 10134560903)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 112163608428588) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 14966226956) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3539321) (lf 945837292588253204) (lf 13892706443)) (node (lf 135802102669479) (lf 783712100156801052) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1135017069340753972) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 1004410481391730744) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1134986279256391696) (lf 8707836073776157229098) (lf 12282159239)) (node (lf 4362510365) (lf 1116978477548601372) (lf 4362510365) (lf 4362510365)) (node (lf 6241820701) (lf 9298140900131284402234) (lf 6241820701) (lf 6241820701)) (node (lf 14093889000144529899582) (lf 765686706262343688) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1237135) (lf 963849490866536464) (lf 7969939303522319876164) (lf 1237135)) (node (lf 110514274869385) (lf 136352864600104) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 9298276018015710412876) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 74774576168968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098951421956) (lf 3490135) (lf 6567788569145960087572) (lf 9740061028098951421956)) (node (lf 12886327440) (lf 1116998268757737496) (lf 12886327440) (lf 12886327440)) (node (lf 63228026216531) (lf 1135020364117164076) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 105013293514772) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 85764591607836) (lf 801732000922091558) (lf 1204243)) (node (lf 66524816023607) (lf 783712102706954268) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973401625) (lf 9298239976024551850036) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 1004421477313478724) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 783705505637187600) (lf 909824989048946738) (lf 3959660571)) (node (lf 1581247) (lf 131948911886376) (lf 1581247) (lf 1581247)) (node (lf 138553297830044) (lf 9150512907644345892928) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658067577) (lf 8117233999950018412552) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 981870486713761816) (lf 1062958370959196230) (lf 12953329821)) (node (lf 129206509478091) (lf 1117012562409111592) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 1135026961187029076) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 828753594659684364) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 891810587452260364) (lf 1138821)) (node (lf 100067236438150) (lf 105557411594264) (lf 1062970465587101788) (lf 100067236438150)) (node (lf 59928551710733) (lf 1135006070465789996) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564993069) (lf 1004411577682149384) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624369291) (lf 3178857) (lf 7748434233061047418900) (lf 13624369291)) (node (lf 1089971177462849682) (lf 1117005965339246616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51132995624981) (lf 918829987132964910) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 828755794152849450) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074131) (lf 918813493921251344) (lf 7231925411090868355114) (lf 46730922074131)) (node (lf 136351858475188) (lf 9297996768450533867548) (lf 136351858475188) (lf 136351858475188)) (node (lf 12765696388745191374922) (lf 9150512902146787754038) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846250203) (lf 1004421477716131914) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946329101) (lf 837748701165731856) (lf 7969885253729721565240) (lf 1946329101)) (node (lf 11953868503918561476612) (lf 109963377033256) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876163) (lf 1080977173689270350) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 8707664918298619166728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 945863679390810124) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 918833285130780696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129756131049668) (lf 1080966172666970156) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104396091621) (lf 107764957872140) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3506545) (lf 7748515297854340235284) (lf 1171471)) (node (lf 12416622741) (lf 85764860084252) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400632852) (lf 900825490670485556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187076642734132) (lf 1004411580500721714) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966516703378) (lf 9150287701274697891856) (lf 7748515309948968140842) (lf 98966516703378)) (node (lf 9224227823600260169882) (lf 918820091528314908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 918844287629230138) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 118755041148991) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 516123) (lf 7600977371862391160848) (lf 990893080071340088) (lf 516123)) (node (lf 118211393167559) (lf 918839882200645672) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 9150512914241415659596) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 8707773004689676255240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 115456506216460) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 918836583665713176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 131954818023468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960495) (lf 1004400583371014164) (lf 7449960495) (lf 7449960495))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 8707836061681529323540) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 864776894657429532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 9150503893848021368884) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1004418177973239864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 864770297587662864) (lf 1062942978333311018) (lf 13745439023113)) (node (lf 8389140509) (lf 9298275991627431346204) (lf 8389140509) (lf 8389140509)) (node (lf 51132995575837) (lf 927851487286640704) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 972852292208394248) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 1134986279256752144) (lf 945863681672626244) (lf 1826959)) (node (lf 110514207752328) (lf 1080976068271767592) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 1117005965339295822) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 801722100888010764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900799099506311300) (lf 3539291) (lf 7748380189865518874644) (lf 900799099506311300)) (node (lf 16107700368) (lf 13422460952) (lf 16107700368) (lf 16107700368)) (node (lf 102158438002440724053245970) (lf 138546787287084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 1004400584578973734) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 107214463991860) (lf 8117396146029278461990) (lf 5570207763)) (node (lf 35737953542185) (lf 7527082315773431414812) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426865689) (lf 7527136373262611120182) (lf 66526426865689) (lf 66526426865689)) (node (lf 140754200477880) (lf 122608700686404) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361555) (lf 900818891184701456) (lf 945853786067976242) (lf 10537361555)) (node (lf 1581121) (lf 864786790262095912) (lf 1581121) (lf 1581121)) (node (lf 761945) (lf 1080969471202066496) (lf 761945) (lf 761945)) (node (lf 8658034801) (lf 6272640657369000624136) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 2953117720) (lf 8707854105766852788298) (lf 352291)) (node (lf 120410416439435) (lf 864786790262095916) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266891) (lf 9150566962934502342742) (lf 8255266891) (lf 8255266891)) (node (lf 3424553) (lf 972868784883023884) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 97864319909900) (lf 1204359)) (node (lf 1035927981531652230) (lf 5637505048) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315628109) (lf 918834384642424876) (lf 7315628109) (lf 7315628109)) (node (lf 68727060930605) (lf 1004423672310235144) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957888523) (lf 3309929) (lf 8707664924895688933396) (lf 24740957888523)) (node (lf 31339638579221) (lf 131948912214040) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 981880382318870574) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126035163082014898) (lf 1004410480452206634) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 46732801155093) (lf 981863889643962384) (lf 801734199945347114) (lf 46732801155093)) (node (lf 3959840811) (lf 864776895999770652) (lf 3959840811) (lf 3959840811)) (node (lf 121510733439179) (lf 8855401025763917086774) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 122609103437898) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 7600923328666862616592) (lf 8117477220718175928376) (lf 85837127537679366701088780)) (node (lf 125907840344261) (lf 1080963973643681832) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 119860189937748) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 7969822176946659196936) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1062957271447273484) (lf 1105927)) (node (lf 128655344124075) (lf 1135006070465789976) (lf 128655344124075) (lf 128655344124075)) (node (lf 1695823) (lf 918839882200645676) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 122609640030220) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301723147) (lf 3277173) (lf 8707745989688981749780) (lf 5301723147)) (node (lf 65424633258023) (lf 864776894657396764) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 8855301945472603127860) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1004423675128807474) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 837748699420753936) (lf 8707746001783609655338) (lf 1237015)) (node (lf 8389140539) (lf 9150503880653881835548) (lf 8389140539) (lf 8389140539)) (node (lf 6241869901) (lf 1135017069743407162) (lf 6241869901) (lf 6241869901)) (node (lf 140754468946140) (lf 1062972122370768988) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319063) (lf 9150503874056812068880) (lf 101162855235640) (lf 1319063)) (node (lf 118210990497927) (lf 981890277923356712) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1080976068271833164) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 945830696323792904) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3277139) (lf 118755041148940) (lf 1122313)) (node (lf 11745419407) (lf 1116994970222805016) (lf 11745419407) (lf 11745419407)) (node (lf 7583948817) (lf 112155823800364) (lf 7583948817) (lf 7583948817)) (node (lf 16175194319) (lf 1004411578487455764) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973577) (lf 3383707) (lf 1062930883168501780) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 85767544471580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1080962874132299828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 1062954527768805432) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846101) (lf 79170474704912) (lf 7453367409167124955186) (lf 48932092846101)) (node (lf 8388976669) (lf 102258474057768) (lf 8388976669) (lf 8388976669)) (node (lf 121510733389981) (lf 1135017070146060352) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 74774575415304) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 85764591550488) (lf 972885279436898372) (lf 4362346525)) (node (lf 1663051) (lf 1117005965339246632) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 9150666037728258162766) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326235) (lf 909808493555515404) (lf 3326235) (lf 3326235)))) (node (node (node (lf 109960827576452) (lf 3408225) (lf 6567806583544469602324) (lf 109960827576452)) (node (lf 92487031301390908245950482) (lf 138551887888408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 1080983764853276716) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952557) (lf 1004410480183771174) (lf 17248952557) (lf 17248952557))) (node (node (lf 10134659219) (lf 113255335444547) (lf 7453367402570055188518) (lf 10134659219)) (node (lf 66524279119913) (lf 9297969746852769595420) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564376776) (lf 9150449851752004452406) (lf 14564376776) (lf 14564376776)) (node (lf 140754200232120) (lf 107759924707391) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12550627475) (lf 7896017190651223769104) (lf 8707854092572713254962) (lf 12550627475)) (node (lf 17248559265) (lf 819754091852234792) (lf 17248559265) (lf 17248559265)) (node (lf 843877) (lf 8855419045659984740416) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 6567806576947399835656) (lf 8657969217) (lf 8657969217))) (node (node (lf 1867956) (lf 105557411561496) (lf 972892976018292818) (lf 1867956)) (node (lf 8634058123378647646346) (lf 963865983540641836) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 9298276037806919712880) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 801734195516096524) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p38157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104e20992f5a0a241342129034a5e7108420e840b238d48ce92d87b6995748cc97992f5194e0c1c65552f585da0bd466052f3a46628f451882ef14654bc601c8132a5df105420891e2a5db00bc975c5b107391ff621485b10be20e0c0fb8087005e08dc3fe839c907f21ec41f42038b7200f410147d190f61f42974c383084e066493c919d25cf21043e9c8290fa54b963ae87510b6e1a02971c03d04013ef67de8fcb09323eba970c425084e3d7296fc5990b361c7291cc5d324714b76279857ca5b71e1c3a052d98706106c2d88398a5af021c95252d58b5e1cbc31652d3901e1f22968d2990f061db2967c38d0aea15cc1e552cd82ba12a4094480f91a2203a965c2b7259300e410152c7819603b2962c10f09110b0e1b582c2a58700ac1cc806925831eac41c52bf89ce13bc541527b86ce49ea95ec02b07314aee1c6805701aa0f2a95cc05d256f098410d52b5858e48e2959c4e709de2a8a147c023247a0a3c16d52b182fa05e41fd52af88ca116c4db52ad90564aae46f8804a553070c0ea80ec8fc3235c3f052718d8249c294cc70d0e161692947c6050cd94a2e38785610e812ffe4b0826717fd114e2ba80d508a54a264188885910e221293ec36b05d649ee0f58378a4e30dac104865304ae06e416251b586e21c648d7c65b0ed906be2b883710e361db20d6c1ad037a06ba8d2c58f24f618b28cec2a7096203d40954cf786060bc467b48a78b92012c1da47ab91a61eaa3c9c79323612136204862c8adb062c284871f0ad91e4e8da884d1f3e229c3c9919d070e16e48c685a70b6e46cc20785ef0e5e4a7c12690288dff1c443b646fb8dfe1d4c37d48a780564a623c9c79307064a623cdc7850e751e4e94c879b0b2e164c1c98793114e0ffc2db843c914f1e4c8da88a7109a0e4c2db91af236a46cc39683dd0cf236946d087850e1e1cea8cbc16522b721a446f87d48f2f089487a4793a36a229c3cd884d232e20e43cb8859106e1e4c42e839324fa142428f9271234a42a4344847901de03f48ad928907ba362420e9028a513157c01c82b5027549f63cd884d1f3e165c2c983ff0802100c218843f236640a4071867908cd229e25884ab093242a48d791a5020a229a8cbc5a70b2e164c1cc839b080612ac24c928f07fd1e6e4268f9f236a169c0109029004e16e48c683830f3649f41cd9197114e46ba3cdd28910761e6c3dd884d1f3e40a404c91292516020495252a78e5a10ac31652a5804e108c07180aea50f210c41b5197884e40a2453c5970b2a1264943484da512465c2d385b9231a4a4493e883b0f362134453919d013244a4814927f8be2092c940484d8bde465c2dc918d252246d42d38679109a1cbc312484d8706020401085a70b2e165445188a70f261e6c426883b07d60e54284849924fd4a4e2c7927b914623444455197a32e165c01a80230b6e46cc2dc918d236a169c8148429005e4a4c93d838324f20e748548499020a469293dc5b9231a16dc8d9842910761e6c453927aa54717c41258628a4f716dc8d991b524f64a863978580a52716dc33c91b2a4f7165c01a80230b6e46cc2c98ed91db6092489482410486096c0fe929305120ae28cbd1970b7249ec8c65197a05216e48c685b72366014c8cb8385049a169c2db91b308520e6441d879b114e46d439786790b014a7e1cc862d253b20ec94dc8c3114d4a662dc918ca52f164c12052958e5e1ad2941c6790bc11ff694187fca527165c0198023020203ac03a5291885240a2947d1af0a3e46923cfc79f117e1ad2946c6d502a60b6a945c24b251316dc8d95287a34a147c2435285909a4a0e4688836a50319e4314527f890e469293ec383073249ee0179028a4f316cc01884b1073949de24e80f7025549d636a815309bd49ce0f081bb0afa1f8c46f887ca4e3142428f91a507121a2407b84788f9f22bc3e7526f82861afc0b486ed24a31f6c44388cc827b1bb440c88df118904de387853480ff04f400c813680fb01fc00a807c8c5f1024928462b871e49ba2c0c62f0b0218aa937c60d01320ff2935c71906614976003800524d5040608080ff03b11fb692e87ec88a719ac22947458aea19ac22b43a587160e923a1c7430ea21d12936c05b00454946004800324a149ae345827e8fe715d422947a78f4e1fca934c7f1109721ec4255249a4921ff2933c8df11614996468884ca4c70e2c1d548438f26210a000c0070002170c1075261871616e41d5525f908649764688896a4b723443fe5259908a213a42fc79f10bd495e004800124ab17041d9525388660eaa44cc7971131204e3cf8812908b1e5c42252518bde0fa2927c2b703f949361c583a8a49718b4426924991a2228a3f7c8d30fdd21562dc85b723cd1e8e3d18854a48f23443f6524590221ffe46187fea487170c2f152418b7240f291fc8830f8f22d43e34649829a054401146458c92164c322523d829e052c011523b8e1e05f429a523980ba087291bc57107da114a91ac0a101cd48ce919923506020ba45215235a46633fc1738a6ea4670bec17182f9149d48c627a84f309ce2aa2917c3411a5d48b60df81c70355467e916918f0822467a916c415084e46226e3ca8b09de371a915c17902fa0ffa914c5ab0dc21ab2913c1c1039206aa912c4ab092646b2911c7590ea205ec199522188ca26a290fc4631361) (ReplayFast.packedGroup 6 0xde61b3837884ab0db412a423783ee08da11ac1f704690ec61c283b0876b0e141da42c586d60b12108c1f50421083e0fa820e84af0db412b425186da09421f4c38707d10b061b582c084a70db4129428183f20a0213ec1f904f90e661c18398872b0e0c1ca439d87060e7223bc38908ed0ece1c283b288eb0e2423a47df906a1f7a419c8351065208641a8820901b20d440647dd906a1f720ddc8870375219e443886690af221c42b4829910e21d23edc8870fb505d64148174802720a400948279052209a3e0c8290f811ec641487b0902f20a440b47a190f61e823dfc87b0f7d1e9645a87a4916722d44594809916a20223fcc8b50ff12196464886490db2324436408f91ae023a457c8d711a921ce46b887290c7235c431488d91be22323d9c8df0f6521c646f887090d3237c434481991be206244ac8af117d2096457882490f3230c43c485b9186216a428c8c310a11eee46187ba90b3234c42c47e991a21fa23c8c8d10f212176468885c8e9f239c3a7489391c21d3a448c8e50e9d223e471874e911b23743a7458f9122163a445c88f0b1d1fae446858e8fd3222c2c747e7912a163a3f2c8930b1d06ee3f481ba8fc71f9c0dd47df8fd606ea3dac7e503751ece3f181ba82eb1f7c0ba408f8f66023a3d2c7b5011d004e3d280128f431e84009479d8f3a004a3ccc79900251e563ca80128f231e44009539f887a0ffa9cec03b24c50f9e1c383e687d70e1c1f54479871211e2929c38b24a54dbe0f5936ea6b70dc49ad43a987160ea209bc571026d4c4e1b79312a65f0e2c997531786e24c5a995c39126554ad62e992b4a7371e0493d52b1871e4ac2962c69d258949e61c19278914f0e14453526b86e249aa91dc56124754e6601c924e84cb0dd413244578aea115a1d3c38b074d14c62b8853087470e2c1d14401871e10021fdc38f07f50fe61c783f888a315d4228444f8aea113a22ac57508a90b661b982d885bb0dcc16e42df86e60b7a240c39109010cde1b8833686630dc4198432f86e20cba244c3910911120e1c8848287930e341e444e38ae6138a270c57309c1137e2b984de85af0dcc16b42db86e60b6a1e5c38d07950f1e1c683c687870e341e143c5871a0f121fec38f07f90ffe1c783fe890f0e4424344db8ae6136a26ec57309b90e061b78380a72f197c91b45398ae214e229ac5710a6914ce2b885328a6f15c429b522b871e48aa2cbc38d0b2d4c7e1c8931ea4eb15cc93a528d86e64a329cac0f504fe4b4c095539382ca4e4644087d791921f5a95cc5d325714e3e7f790fb049643929c6d10120fa44442539106a71700c41cd538982564e1e973839a8fef23243fb486f910e21ba40dc8c910354e160bd81a4a707065c7ae538186aa30529bfc6b326fb0e6c99fc83f118141de83b933ea6f7096c9bcc09104814dde95587f4a6eb06940be8564a6e71f4446052538b6a494a9b8c6310c6e16922cbc05d0ba60f2a068c0d1019a008a1cdc3830735006e00d859704014dbe3c0857ca55f1184957536d890a1404987d30f091e12a425290b6a61f4c3c24e849921714c3e86584b1239d440e881930f14020bb45cb530f86064c3a9b5c70f0ac21cfa881ca6319ea0bc45da448587221212880d101220612c483c5101895212948395077a6d641dc2589100a6d7127424c9072a6d300d4990859104014d9e24e91d0a6cb12c424e91d2a6c7061406281d8a6bf1de49af846b10e221cc46f88d710fa21ac96e93618366131a9afc1730e124d76235851aa6b71c4419843a9806e0ea29acd079032e3fda9abc65d0cb616929aac881118f2324463535383c2153c2be5351a6a24d4c4ff82ef13f54d4e18382f517294d4618482f3060a290a6bfcd7f1aed4d3e7ad81971ee14d3619e8bac9aff35f42358d7e9edf3dbc0cd819d1e953dbe7b781971eb14d2e0198074a693103c2149052a5c716e49715347901e20da9a2d0c123be12448eb5343a1ba479424d9202a65b0e0c018812925ce0e6a242c69d090933fe67f932ca6374c6c5918b1506762b9a9a0c5730da20ef4270533fa0fa442c24d9106a67b39c4795849b1e0512160878484a6772fa4550806713a94ce65e78a7d00ce26ca99bca6f14be0cec513533582e211ac28c5333871e18342d2531ba636312c19e8c3886670dc41995331806a014403a43ab885a0eaa67fccff06060bb45d04cff97860bc467f532f807a0eaa996ca4f14160bac537532b820a121a994c033026a4c9e00f8074a64b15cc28053238536008c11c818306694c86028821ca63f15c42b98480a63b17442e6876c84ff07e413f531b868e0d4c6994d4d969e353419e8d78a6330e440828484a62f1c4419953158be207dc12491a4a35f1e148d753138f0e0e02988c39109094c3e52282eb14c54c362db8200a617170402285e300da4c2644f87af90f61eba933c03300f5201616e814f00f51a3693388048b8f02e412b42bf8b8e1a3415f858f04221e9c44a530783da158c981433586e20cd2982c3710e220cd2981c17b03554c063068099048502ae04385f1015648cc97d52ff8b5a178a97ec6690cca16921cbc383072d4bee0fb8087046d4be64d48b270142313a3fec24b0ff94bd64f989230142289a0b0d2f502c205747ec52f5a052056c7f14413a5ea104c81d840f20c5104e97a8413081a40fa97bc5ad0735)) (q (ReplayFast.packedGroup 6 0x522674585ad040639f2a3fc37306de0c4ca3f548786e20dcc07780f5052639d2a3fd47f06de39e4a42d48505d60bc4519548593f20bb45c154839d220dcc1b78e8b290223e418a86e11cf152063ac83730ece0dbc18986f6a8ff51e473a837306de3a44a3ec2a128f70c4c73c547986e20dcc14a829328ef165400c8204a8eb0dcc1ba947380a2085aa2fc4f128bd1c161b48705111926aea39846508b626aaa39c9b108ba365aa38c47f09c54fa634d93e8a8df1e443e481288a3b05b428e546d812610daa35c1ed035551a6021802b00da4b041cb526d83b251149365467830e1c6c29a5465818a031c01154638da60b7aa30c6c302920b12a2fc1430d7e131aa2ec45b143920864108888a8b748f4011828505b551666d5845b1b31515e22d8b2ea8ab0bd40a086c10589514ea2991bd0dc64872a29c6df0dca4702a1dd43b14f951460cd819d1fc53206a288c810a862ba2a28c5410aaa2b8aa27d3010a7202540c082430b42008aa26c15309c5512e0f381689b5351246d484f914f1512627684ef14f9511e0f393c0a3ef1afc3744c258282050c612417782ee06928e3c41311aa471c21491f69b8f13e46e35445821a04240ec51f3a3e6417420891dca887188430e8c86a88315442a9853f16a550fe0d5930302f2090aa1ec4f51b4550ee2798a76a87315442a9854b16a1272e2318459139550de1b8817b03b1501e069865f280d50d60bd833487e705f41f98536a7bb052436193dd1059276ea1a89db08ba377aa1ac46508b6272aa19c66b01aa1152a18d33f0d5950be0bc942d819e4ec2678c14919e150ae15a92c8947b28f41cc52ad8c06090212ad2ad04a94f1638493c4a7b315749ec542988b2118c4d5542782f64c5a676cced030e4f1c19a542582921b0c0dd881f0585508e0218210a843073c16f541f8aaa154459f4077806601daa0ec14b05ad504e0818292a7f3054c27053b385864e06410874e99e31b0c1614ced87ea061429b4ceb99ae05a2673c1490d864b5a670c18103b1337629b81c90fe5335e3eb87b49983072429b4cb3805e0e6460ac0af15fb1f044204a3d8bc6261644c883891f32bf451e88f919ae26140f6826d1982305419d8cb299af2bf4a098cf119ae07bc9c04cd795fa28f466b8cb3a60632ca66bc34918292e3e0d6922703562e3c0764ccd89ea4dba47ccced08ca261422d8cdd15fa07b451e88f9199a4b1c0d681ab171f00cc03893fa947b2bf429d8a3d19ae4ecc4c293f904da33045c78cf10ac233ac670845903d61e046668cdd0196197c3f9845507be0eb41db8ce708d6139c2be888110fa21b443884c30e96145aa0dc0cb0cbe0edc22a53f9947a335c2308ceca76728f42318cd6947b14ec57e856319e24fe451e8ced171f09b49c04a3d95fa07b43b98ce108b6333466e857501964ecc9638073147a079c2be888910662e3c660836f182a0d24659817b034a040409c53f995fa158c67893f927034e0466053eb86e24faaa06c03325ba008a9fccafd0ac633c44c2846519da30541a48cb302f607bc3c68381273206929afd2dd00e92bf657e935f281a33043c093f8a8331f5c4168378a7f3338457e940d1982077c9d9857d111220cc5c7d27b27f22e3aa0bc7850c76500a9dac70f2769504e2328ced0f0a504aa0ac3bb08a15036a0a826d19da07c457e877d08b63374963805f147a5034678931305c233849f8c1e109ea046c9f89352a81b503457e5415930a2bf4a0a940d19e150562328ced0f1a504e22e846319ba335ca08c65f281f18ec340540d86be3052a05c03302714f1e120823d0c1a4f1aa04c1fd03fe005c94b540787761152a02c3b707a9500e3a0875d0d01500608d819ea7ff21cc43f53fd8d2e1b5a9fdc17702f2008a9fcc30314794fde0a08168a7eb07641688264a7e705ec98253f1a72205aa9f7c7c111594fb6366876ca7d71c5419993e98d2e1db29f3c65904a94f960f79302a7c700bc05953e18c0608fa9efc88f27bb21b426453db8f821f9a9ecc70f27af05f49da53d5913222929e9d2f702d14f4691e82dca79f1c6c29c53cd8d864f2e0a484c8a7930f7c21c42918e2a05fc1488336a78f061c29b53c582e614729e1c05104354f060a18168a77f16dc0ff53bd82fa14da9ddc5d307914ee60e480eca76f05c42a487030a394ed61f68536a76713d451e53b187e2026a9d7c3ed08a54eb61f693ab830e1c6c29b53a9876e11429d3c3b708aa1d8c27053a582c621de3ee8876a747198434053a188a609ca9cbc03504094d8e0659396a6bf153c67048b9906622e29a8c791106d4d1608981a6a5ef1f6c41848b7910a22da977c65904ad4bb6381851aa5d720fc3f252e9887a10dc1f68568a5bb013402781d8a5af06ec44852cd8cbe1152961c5b326fd4af644a858ea54f197c340529f876e138293ec03503f949c63b9926f8aaa15f292ac10f0d3a0a62147c373051d48d61c1929ea35f1afc9af480586e6201215fc1f5057d46761c192c299ff0bcc93848e789e249ba055c24b01552396987934491c700a496648e18ef24b7246fc5af254d23760ee923491af15c49b148d5882e4bba469c42925d9234601592f687571c348d7438f871e0eaa2e3c36d0b8d23269a88cfe91870e0c97548bf87064af245ac03125d1221e12592d690f70e1492a48758f0249f241ac0312339) (q (ReplayFast.packedGroup 6 0x13b455049ef9cd607140e685710aea39240d2819713d227bc1f089eaaae755942198ef71c924acc2b18e0b032e27b2959d56508623c6c55281d7038a15d454c844108ba3c344928a7f01da0f449598f30aae315cc2b89550aadf109c1ce556d820604e2ab5c12926e74dcc35a55658ebe1d5c39f9564aad34c9479855659e7a559479e8571155e153454e55658a8214f4551555d944615045145559838a07340d553e781864f9aaaac3d12901526e2b98a9aa4f700c49cc8e6a824b4b9c09252438ae615d46e8845d139d09563c0927b0186196412a4e2f8ae615d471789bb08b22712717c5730aea11742318db09c1712c47a247ad8f761eb25c5c7bb0f312a962b9857515222884552845b154d2a9670585750ae62a442b88aa5150a2e2c1f08e491e863c6c125862b1d55382e2b9857515221da43ab868108ba18ec48e8aab04da0d545354b8b8aea15cc5488571154a553454283e11e352276a4d8b8b1c86392472784a50dbe22749644105820a122244ec29d0b5a555415a8e331c5e382c34592430d66225444e549b9716390c72485ad0eae1d947148031094e0e6c41e8839112a226472786f50dbe490c7058e3329360abc47c549ba9360ac47174b8b9c925564aae95651c52557c72782af1715555e2b985712aad559e08192f0aacb4b24aaece492aba558e3ab87652ac31bdc992555f8962393aaaec5ad2aa9556e0d28566aab316b47058e332aaa4efaaabc105090554a62b9952926fd555614e82b7056238a47278e2f006212c4aa9c68b01ea53e61cd8837108220f440787d329f155461c892c49c17089c705954f806a4c3271dc6d9264938b671d85971c594b262db92c8aa9b15c42ba954b8c020fe2a40c0530789490e2d685730aea520471d8597248638b2aa4cb512a8f15045a555458e36061c19a53bb80ba4eeaaa1c54d0d4a23849aa86e8a8af515c59455418f121bf237fc7850dfd4b4e9698280aa7f26142f0553d8dca088c2f153b9837a4ee2a9dc31d048554e6025820ea7671b049d954d781121054a6b52458502491497d553782561f3c3de55358f121bd4a99c7630d0154c623b800d076954be94992808a6311a429d8530aa5b0abc0cb92768a6314c428584151b7954ae3018642aa531b6428055278b360872a92c60107f9548e27c8a82aa4309042cc821aaa3f18341ff528188464a02a8ec42301c602d2a8dc0170481546628395110f121db2a8bc56502fa15baa8ac5650ade544e0be8538a54b002c95255118a0e1b2427f550fa7020b12a53c5ef0cf2529aa81c0890bde540aa86c5c1008a0eca92bc5c124ad537615794dd032e23043e89276909311e4424887aa5f717c412592faaa170b1c10e55098e221cf2a83c5c3284554163f78794aa07105c1f455018eb61d4c39e54ff812e026419a544d8daa5132a7ec3c30796014c1ee524b811217bc20b924b07d153ee28f932aa9f32254a7bc281106a53d61a586b4a9e703f43498478a9e3528444854ef881e17bc31654ed801e0a02a75c6010c8d53a619f8c08919f20cc4674d4f9a9e150c58b48178502205c3f34823901e208a580cb0104122af2a73c8cf10660de2a72c3571875538e0828134a9c31e9c4204e4d8f221f22723ce4d2826391c7189479856251e2a09c37106e60ad4a094e478386072c0d282e106e21d643b3836f1c8e1bdc370931aa9bf17c431454dd893a1a2494a54db8b2a167c32354d98dc21aca43bc87702d109d61ba836f04e9237e2f888dea9af142c1f55257808a495aa6ac5c1250552a603593090bc1496622083e8a4af11041d9462f888218bc92c92569c5752a471554d38b821782a68d25907d1200ea4388030f7e5222a67c08701123a74a578ee6a99b00ac1cd92c100d5532e42587e4a98f089c015884110721ec444c806d05ea4bfaa54c37306ea52a4a6354c98b32191aa63c37306ea085ca62c0150401530e40d87b4a98316442cc8642a97f49440b254bd8a3e1202a42d48516fd52ee00a94b9803e04e218ac37306de0c52a5bc37106e60dd410b801f0536166c10c54b5808a52ce0ad806ca963021c05754af86e20dd4a56c60d01320912a55c86f112152a62c88218a94f102431454a58be21fa21d3c015074d528e1b9836f1191238ea4d937311c5526e2d582a72935212642f8848a943030c0dd549f908a1e52a4ec90f05de244aa4dc68b291d087e2e9805d043d5266029807aa92f1b64283549581c601aaa49c0530791524604492a4a91f1b7c25486b2a91b0d2c616547b903e1f6c0b24e918d0209c2746c37106e63a2e087869d053539f66c082f519f939e63298253101b20343a74e758e5e321a739c23f047a39462c98017040138ae7488e2b1ce6394473c87590ece3a2c37b86e11cea289a739c24d048e39ca73ac37306de312c1768c289ca351ec15882b71d2239d47288e2b1d1a4b8c73e4e8d832e1a2c07a947b053a0e0c25888350f921f3c407883d0502234c18f8e739d1a39cca45c37106ea4f82a44c0870165521e18f85f125f5520e2e08045076952062e092fea8ff1a4c07e8476a8fb041409c43a987a60ea2a3dd4791cea080c73e948928fe0dcc1b78e9128fa3944a43803109625204653868b04fe205440787d1117604a4359830728f55206a3c82a71ce951f6748837106e60dbca09948328fa39d218ad4810629) (ReplayFast.packedGroup 6 0x1d5c2b985711e7e105c34086791b9237142358dbe8f333d0408b84392aae3c9478c81d7038a15d47a28ef1007616d492685791e5a0ea41e680ed0f3115e624785789e8b0e4c21a4f4383f23afc79ec5b728553cc62b985750b861704785ce890b2e3c2a735d265070e0fa43c887e9007e0ebc7354f278c0619022bcc089070e15cc2ba8f270af23c2a793c1d70ae607142b885750b2e560c74480ed1c3e07d402182252486009c071806b13a21ea423887909e371f040564f0d8a16075c0e285710aea374c2bb844108ba3c24ac389d09def3c5c76ec5771e311e6670f87991e153b0e28594f29d5722642ef4e6b8b764b3c7854e4988625532710c6e71b8f231c447444383ce110a6d3c45b1b4d1eb63d6806a90a312f42208850973b13e42b984ef1bd121462b9857509ea37423ccc0e3088227144e14579897a11046e8454997760bb45ce44438fbe110c2bc874e87c3012c2e483b2823b1a249b99276822f045c2018e490816108c78d954d1e85045e2a48ef7022e04743cc8f310eca1d5c37a88511e360f846e3842d0aee3cf26e3c5731b8d2146ac18f0d07c215cc2ba84411bae13c46e847998ae60f4c27f411d9c92152477b81171e8a1d7c0eb8757038a388408e8f1b1c1603b4216842f01c63cf47a1873b0e5a275a08ec11d1c4239242a48ef7022e075c0e280ed01c6110478688510f323cf43b487571372116c219868113a537de2b9857109064c7c00f859b259d1e6629d850b0f323c9a428c5711bee0f344d747999e7a39240e281cd2aae39ac0d38199126504767108e490a923bdc08b81d7038a15d407680e31385045e1c58f4507c215cc2b88eab1cd6047424e84a9095e045c7938f311e7a4b1498f848309fe55e4761859500320f341e98f4303f20e3c7248f0d1c423c6c1c28045011211043cc88512a053aae7a281d70ae60714aab8f27092a123c79e8f3109fe0f341e98e4901da3c3471080e3138a11045528f1a938b15cc2b88575138a11ac4e345499e8a55ec2a48eab24f63b72755ceab1e621d5c3b282e12ac13aae2a480311cd63d142d987570eca139437a8395107a225493d8edd0dc60aac35988f90d160ad476145499e8a16cc1ce883d112a55dc34485491d560abc3594eab87c23d14abb86890b660e7441b885d0a9203dcab484769c13079c4f5c7790afa4d54376454987c2152436c932509f23cc22a4cf452aee1a2470485b3073a20f444a88410f821ab4359854913d61cbc7a149eb9cd61c7c79e89eb053a3aac0c5807e9d5710c47248f1b01120d6c05945498ae215d428585490e5a3c6c7a195650c0210047558e490102091c05955779e8a16cc1ce883d112a20dc40788410ae615c47938391258a3b0cabb868b0fa616cc153883501ea1ad41a582809c133d142d9839d107a225442087d30ae615c47048f2707224b14761868b2afa3cf4aab8e6b054e20d42aa86b4ab2721b43da4df787c21d5c2b987650ae23cc437a84f909de37daabecf45107a225442087d30b6655f438f85730ae20e449628ec32aae15a4735818b106955f67a285730ae20e449628ec30d161ab436c8de50a0255f2704cf450b660e7441e8895106e21741f0868908ea11e407b8e092b2a564c35695698db213c4ab4559587c21d5c3b282e10dee13bcab4559387c256460a181e709de1dccac6d3930af938267a285b3073a20dc42e868908f203dc07d800f07c211d40a1883d112a21043e08e090eae1d942b885751ba655f40f384ef264a1b6437b86ad05c215540b2958d0fa9563e18488e6ab1b1ecc72480bb0159562e2c98242ab13014c967557b89621264abd8e6aab0f03b4ac1c5730aea560aac2c79f107953262c894c8ab07014c1e783c4ab03038c22089c6aaff10cc9cec5b5273955f62b887570eca3cc437a84ed1bd955e62b985710962127477b8f2724a600642415577aaae39aa46fc24b11bd55d62b88b510a8637baab2c5710aea4ace04c860d08012a962168e0a95271c7c2b443e1a5663cc455281d70ae607142b884ff07c23c9c7248a931e3655f478683d101da3884071891f08d6246a549caa507c23c9c54995772aca1da43ab857108621a04aba846b2af155f655283e11e4e1104549c5710aea2a4c2358a8e87c339242b8931f0b3e15d42b984830042100478d83870b36007c9678f0d2aae39ac7a284851d860a9c0fc80ef0b2a55941f0871f0ad2062c9598f312aee100c016808902461f243e78791107a011493c8e2107523bda959c4e50eae1d9437a92b2aaf7555c793557988b62ab2abbc3e10e3e55944f5c5710ac90f864f583e12aca1d7c3ab85710e7a1592705c5710aea0fec1fc80170b26498a557c45908b62a224f7ca8108c22a524f5c3e12aca1da43ab857513de39ac55785630d0255d47058ef7085a392478d9577032e27aaabbc4411e1a2a94273845b1e620f3453d55758aea55ce547845b153d2abe1f0857515321da43ab845b0d022aca060c0bf01821e424f7c3e1154a15c4aab8f2713de2abc2358aa2a5672a942b985011e6248c4aba49ef8ebe1d5c39e43e1aaca27bc1f0840308664acc77b8e490ac600bcaab807f1e8a3c9c14e85b30d12126435a933f07390f862b8857507c22a4c22c8a8687c3553478d89ef154a15d4aab83e108d63c9a4f7ce6b2ae655344f78f1a87c32a0c1f08a8eaaeb)))) (q (q (ReplayFast.packedGroup 6 0x120c0fc859b0b2a03bc00f83a9259e383472f8027088201143ca88452a1900460eb81c50ae215d42bc80112aae010405f8105032a0f341e980ed02663c1c70d844101c6270c29e89c6826715e40088041017e04140ca8133092a051a0cac57309fd051e0eb81c5079a0f4c78880ed1c4a110407189c4826715e400880410a1602fc082875f03ae07142b885750a62374c21c85b5075203b422e89d0820b555c3ab87650dea15dc2b88f3b1e4612546e440bf8af2004402095571c7602fa06dc0e3135d02fe2b98571017e3cec795848b1bc902fe08b86df1e4612547864047808e1b8436f8eda808f3cec3728ee28083010405f804681831b7c9928f16817f3c7caab8f13092a38140eb87570ae607143b285710aea1bd427f83cd07a63c1470c80ed01c6270c48d89d1139e11140a187070a1e12fc22140478ae63b742808f1680833bdcaab8f131e3e1a2408b85ab092a0e2405f803b0ebe1d5c21080410fca212c3d780470b6a1cec78e84390e5a370a023ce0503ae15cc0e28571249a0ea41e68e1901da3c1401380e3139e0114a8684c1097e111403489d10a1e1434221404183f223ec75c8f3d087100462bc81170ebe1d5c082955700220e0c2d6802f084e011c0208f131e3e124c344839d106e02fc3f481f91d723cf439d843b1e3a1cb447e40bf8ae615d42e185c11d06165c7824041884e00bc08b85ad0706555c2b985750112036c7038f2b017e12ac4688041106e210441c8843248e49943d887c111320fac1f480e10a2203040998f070b2e3a142e180432a0e083ca3485e30bc21b0432981410dba1e62099c5c1008a111c09983b481b7109c017849329ae4a141ce40bf822e16b4aab8f2b1c3612ac978839d1e0e20dc9329258808f15e40828011084e00bc08b85ad0706555c27285710aea162405f8e071e263cac04484ab073a20dc420883d0f82225406d8e1b25e23c1c0a38047009210d42208db31502144c2a0857b0f6648a43ea8168828f555c9788f0710863c4c0448f2b0b1a16242c28791076a21ec077814707c64f7a06dc0e301b504ce2f1806d0db61b74a55945e81b7109c255802f0b5a0e7442087c1033a02b2020c5ad0082036ca6680c1844e4e6476b40bf8b1216142bc81050022109c01781170b5a15cc2ba8493073a20dc42e87231c0a3c7c0608e19017e53cc23a8479001e003407d813307623a0c2cb844881c3109c017819501c202b2224c1d7038a038c21a80ed07ae26a21d8c837248e109c01782252a0e083c39394c701865092099c5710aea3b0a05fce05084e00bc2d68493073a20e444c8837248e210c2c285730aea1c1c28780bf2a1a3c142cb8e8300860894a83820f28d2178ca6685e10d82194c0a086dd01b6038496b40bf9c0a19542878707084e00bc2d68493073a20f444a88410f8220dc42e88430b12150435686db0dba224442b80bf08921f742609530817f02fc92740c18e463c7c7028579020a0044213802f022e16b4249839d107a225441b885d108616342c48585070604cc383850f25e23c141d886552a6211c425f84c10182150435686dd11221f762bd81ba8e9f1f743a755318b121614a9843af88e20ebc3c8524f884e00bc2a1924e87634bc4782805f1c0a13942ba83b1076613040238435150215ec66bccd702c54bc62b985752aa904ce213802f0b5a124c1ce883d112a21043e0883710ba15c42ba94f308f23ae400780ef02663b0e21a8db2826700cc97886e11daa0acc09947238af204140088427005e045c2d68493073a20dc42e85ef1d861c8c7a48f3d1d954f7e04484e50ae2017c01992f10db61b8421a8a8702ce11043ea886909914bc6359829d026704cc93dc18b249f117405647238af204140088493084e00bc08b85ad073a20dc42e850b24ca02241f3883911321614391845b0bbd3ac603380ac8e47045c37085890a1611e40778ec3038a073439181ab25e11c8e15a82b71d610046aab81171dd23c0c77685ab0d12125439186e11d9e380c00885ef1dfa214e2db92ca8023142c1c394d710a61e8c42f87e5002211e2701c5730aea170c2e087ad9cfe165c7724727832a03843d680ac8e473c0caab8eed022e13942d5927b1d6a12542858689070e380c927847508f200440a3954d29ae214c3d188950fca1ab42de85bf0b821c8c39393deaa9b17bc79e8efca4f712543448ec3249f217445d8f2d8e621ab2082c579022e1d5c3b286f5020a3ba47818eef0dbe1284743850b2aae3bb2743c5711bd91e66289851125ad04163b287570dea15e408b85ad005e3cb4ab78837108604143cc86e10dbe3b6c743924f1c3a089402180e32999493e019924e9d0f045c2b985751d0e165c1ea8f431d0e3c5c92192571c393d0e2b985751d0e165c7844105822e3cec7968f1f0eca1d5c37a87990dca3b8c7a181050b2a4b2a921c0331e8b014403d4f439e7615cc2b88f2b1bcb142c2768de49e5b12ac24f8f3a9cd715cc2ba8e930b2e3c423ccc7991e3e3cec24f95570ae23cac6e4c50b1bd904162b9857102091e663af87570ae212ac6f685410e7e37d22bccf411e32045caab8f250f3200bc0138ef11c3e16e41d485791e591e667a095571e4a1a2408b85ab1e3202243cc8dc91e864e747788499082215cc2b885751b7636f46d7839d08e20f8c73588369b93555c79281170ed2) (q (ReplayFast.packedGroup 6 0x1a0c79584930d261ff4765831d02060ad414c4511822e170c2e08e6a8a1710a401783830be2092c0fb888b0fd246943dd88372912156446944c18be207dc2d484c1070611d47988f2509321a2497588d2898317c412581f70b523bb470184c11de112fe22181170b525594aab84bf1d3e3bb47018ef11e0607dc12585f109830e24215872d0d12469225fd565088e3abc37093991d35111e2f8824b085200bc2d48399088e20ea23ac3830956237c94e88d28887555cab281170ed21d7c3ab81c5039a15c45528e0b0e76100c3408203053a0ad419a81ab088611d40fb824b0be212fc7928ebb0e5e0c7c6a744bf8b520e2434492d50e5e22a48d288951e62125435a44439d5e3cac765869301fa110a23acea31d521cb424a86791be511c608b84710b563d22238c117000e39b4aab8f292aca3ab423885710aea11d41fc85e90b26382c77e802f097e20dc1cd84991e9112fe1c481f70fd21a4ca158ec688eb001cab28e6d08ea00bc25f44758806045c0038e6d2aca11d41cc84bf9dfa10b479f8ead0ebe1d5c0e281cd0ae2080c7a4873b056a0cd40d58ec7063e1cc46a744759cda555c794883d112a11d421685b91e7e080c9658f49053a3b84344849529b111d67368efd2aae3ca47a48689093211cc14e82b726fe1b847704473807207f2238c5730aea170c2e083e688df21043e094b0888f4a6c94043b18b720ea20cac081028e06521d3c44107c1065604480871d4104ee1a194f482672bf405940418ae211ba008ceab1071001e02081950762001c08b813b0b52555c01c92e3088e04cc008883d1e263c7c44a93990d12126476a86e1074d00460088041032a0ec409d85ef0112555c97184470852001c08b85a90ae204cc237c84110761f0494d80b30c5a11b60c58a92888f045c3af87570eca3c0c9cc8ecf0dee1b8439e8e7488870c7c92243e38b86010c112820e80131cbc98a4007805e001c9718ee8800f00bc09d84170bde002400381170b52555c9718e031dda3c0c344872f234904ee1f1813b005e080c77e413b888e388c2218f1d07c602241c3846d106e21043e0803908de04ec0c580b30406104477e446f81de040c3c881f91d8d11b61f195570072081410185a702663bf2223cf1d00660f8ca5c81170066022403a807b01b2102c05787c11082111c77e84498b5a0e62223d5571e5215cc2ba958307a63c3c79a8851088212f454843e3856e0f8a221c5730aea011402183e79e1e165c74743e38eae1d9437b8ee103a61d5c0e28765056a0e0416d88c8876306540209557022e1d7c3ab81c5039a1d941268f2927323d2477086f707020aac37088f9056a0ccc99293371e6a123c5ce43a78d660e7614e81fc832b051402041478c06090a0a2c039261904ce0a281331e26126478f4145883a0e72099c411073104160f5878106f24a249b7404995fa0e62020c011022e39840448041009239742d6802f08220e6441b884324ca11041f0950307d2394c73685fb1caa096495680e1802e4c3205fc1c5039a15c4aad4049870e045c0a387690eae15cc2b885750816110402484331cda1a042d485ef0cf2540c4808ddd1bb6213c3d188990fca37542ef868308de1a8c98f90d0809315cc2ba8db11b0e012470683d31cce139c6d7404983ae07142ba805f01c603b44db40419cc2004408b81d7038a397c02080491cba560c70680bf1cda16d421980e1079a399c07680e30816245c2778e2e81c315cc2ba83a7078902fe2ba85730b2e394cac18e0d008608940138df71cc607d40448387028e16a42f780bf112e4a0a05fc79108e61fa2024c0111cc201042ba85731cbe165c72981f5070e045c0a385ad005e10441cc883f017e39b42f780e10fca1c7c341931f1cc611b402440bf8b5a00bc1cc88391132051c2ba85730b2e394c05f85e30db239c436f93251ccd038641d929b082216b42f786790c4902fe112954f1c1901260088e61022e104401785ad073a20dc932808907d221043e083930ae2183c21b927b0ad501060e281cd034a397c2b880411cba560c2b38e0d022e1da40eb8757038a15c421980ed1cda1a04071867913b1010608b80411cce045c3ab87650ae239c437a86df094a37b2020c5750ae6397c2cb8e5325e2383405f8e5d082239c42d58043044a009c1cc88410f625252008c1170ae607140e68575002239a47308e01034e39c41c38089082a16ac0208e5d005e12acab78837108220e492392650f621f0444c810509ca051c02483eb0b1a17cc2fb81331cbe165c9788e531c1a010c07082250f224bfc0368211028a1b6c37086dd0e9e0592099ce711cd2397425585ab005e55bc41b9265082a02240e281cd034e1394024844107cd01260a384ab0b5600bcab7883d112a20dc42183871c0215cc2b8850b0a22398c1c892c51cae07e434581330db61b743f485f307c6224443781950986131c02483b2832b15cc2ba85431689051e2b985750b86170472985971cbd04ce3458f2c820b39c47348e5d0956045c3ab87650ae2399c37a86df01b7036c6f640419ce2045c3ab87650082399c37a86df09423a1c06dc543169d01060208e630a1602fe0eb81c50ae202fc0828e5f2b06383407680da820b15c42ba84411b2902fe0eb81c50ae215d41e683d31cbe3834076958080830e2c04483870ae615c49628e57263e) (ReplayFast.packedGroup 6 0x16bca6e4e55804e5472729c5a9250133b638d8cec9c7f13b48d749b783c226da719c5ad27151bfe1b886fe9c5f16a4a6a4e2d8b6253ba714c5a9294d388e1b694a09c370924a434e1989f250f270bc547266908d61258234862b0adc18a4e0f844a541a705c6cd28e10fce2af83f29c0f15749da4e058abe4f5a469c38311a523461c188d09c07032c9664e018ae248ea6fec5ad117d37ee22e8bd2846b021c2f882349bf3147c1ff4df58b46192401183bf09c1333629e8ccc971f07b45c74ded87e2033c2284de580a60f449334ddd8daa4fe26edc4f32a85372636082c29b6705f429a4d4f8ec61d7434f935699c31c4c67043c580b60f12670c17d08f6157c29a4b9d8c0a10025a2c55f090d2aa62e583c6954b015c0ec4a9383da031c0ec4a91895612c486d49d98b86083a4e8d3e90531273e2ba80cb03b1271e0f28164938b0e342e99298936f150c2be484b89da212a4d7c4f50a9e434a47ec8fd135e32f408c8a68935f048408d8a3291fb2794579811f163d23ee33185a491ef025c29383fe91bf1d543ae873a913b1e0c37a488b8ae2338242bc1ed258d21460f7838090971de48fb47fd8b724cba288c5111e3d1e66345827e8e9f116c628472d81ee03d475d4727806a01ea351d2e7025517de22d8ac48be721a4462458d9baa11744e94205a5c6163408985730ae217cc2fb84b1094e4cf47498f3b0906081498f45f78ae615c473f8f031dda12a4241931f1dde081600c801f0b36165439682048be7074c2b987650ae217cc73f8eed07224b14241931f05b6007ca9345f38962129cab18f3a8b1b4b8c24d849d1e05156601494b487cf1cf42b44007800e16ac73543d9855e17ca003c47107ce001c1ec87270f590f6623887fd1e863a043ab85730eca15e43fe8f431cd612742fb931f0b361d3a003d2e307ce11c4003858d0f5a15647a183d902ba29da2acc0070b1a11c401487570ae61d9428086d91cd61bdc2ac829d05624dfc34586a28ab30abc9bf88f70f310f9e7358df70bee11c424e8df70bee0e24003858d08e200a41f38559007a1eb446888410fa654b21f3d30d07ce53742ac43e78ae615d41f347ad8ae615d43d647fd895239aa3ccc5730ae21a2434585f7258a1a8a003c0070e4716442bbc0350401001eac480070d4655c439185f70aee11c473582ad0dc21e649718ee48f331a242d6803109364dfa003d5891d0201440e9876504f2001c16d821c8b0f203c0fc87e9050217a4a9d4007ab123a0499080071cd60a9c73585ab1d021a2c2c38815101e20fc45d948f1e861e6477280310fbb12c41cd4723ab121c8a32ac19713bd11d623885c10b8639ac32a8475053a16ec15386a30fba00540fe47dda59e542c74046a38ae615d4351479987a600dc7a2474f840615cc2b88483003e1cb610e830d0a0117ce0cd8731023911d62f985c10b8611c423a8727896239aa23ac5c10b8611d4735458785760b1c75b80f504fd11d623880310b82170c23a8f430afe161ca9444758e4e17042e18e6b0dbe13943b287570dea11d455047278eca13943ab86f508ea2e72391ce8100a2542a383c83b2536189223ac5c10b8639ac2e085c3091e12a423a85f68cab17042e18655000f001c2ac4475aaae11d2351ceb70b2e39da32ad5630b82170c7a1857702be1d943ab86fd0dca15cc55484e7154117de2b985751d0a165c78345f3a5c6380a2c6c5730aea385c2cb8e0e8af7044c23845798dee14022bbc5730aea3b442cb8e7a8ab315cc2ba8e2c8a63491c3d44513913a38e2238c471000e38a49cc8e330a26392c08b87570eca1bdc33c8e4f022e1b8428987690eae1a04aab8e3f0ae615c46fd8df908d637c2289c89d2afe38e2260c1f70b525292238c75f0eae11c439d84710982144c7a487331e81144e398872f1e7d130623a80071c8a1d5c3b293990dee045c0e281cd0ae2393c71981ab0dc237f42a18b56897f040c15a82990b2a081223ac0071c5111c600381451c51010601c8200800f15c42ba8007008218040708400888f008400b813488871174637439d848e06740594041800e045c238839d0082559472a85a9154a397401784290a2501061ce80411cce001cab28e5508e239a4738847511be397445585b907521efc4438e0c80830e742388007022e1d7c3ab876509ca39c437a86df008239a439d872d094237d2020ce712aca39542d48aa51cba00bc02084a507350e7608b84710b52001cab284432aae14c42ac8117000e11c422184bf0a621304aab9565088e0e742468ea2873b559475785a9005e00e436f839d26fd111e08b844708e114c6aab85a92aca16243418577005e10a41cc883724b614c434486931d963abc08182b525f60c7414c45318b5200bc214839910764a6cab28ea304964a02260d5572aca13042bb85790a623a8a2bcd5650d1214c47574577aaae3bb43448f028983555c2d495650982156674f8e031dda07dc12585f1071254ba260d5650a623a9c71d84c08a6310a401785a90a270e64020c5f10496021c214802f008113062d484c11d5d142e4c292fe8983555c75183830932234c41e88950e5e1ab225fc443022e16a4ab284bf09823aa474f83832aae3a8c24988d3107a225428886890a151446ab28eae8a171cb435644c18886045caab84c11e06045c2219557098214442d48f410a16))) (q (ReplayFast.packedGroup 6 0x116c6c34d059a12116c6824d5788b6355ab03c5632c0b4ee4a3549af823626baa00c1db2801580e459867aac031dfc33d55ff8eaa1d8c37b4de99bd213bc55055fd87da1142afdc353067a30daaf9c4f909e6574aad8d35b2b624c5aa38c1bf039e03b28e3c353067a285246ac3d72bce0f7219bc75d02fe57cc19b48cf8b9651c2209c413238e2354215842723951bae46786eaa4ab4954a2655f9809608429edc6bb0d7a4f6a937c76f09f249ba9a0d3410b4957de1db84e2ab9f202440e463f8bfa18fa457c8af0e69268e4d184611339043e0878486a93b50a44d44721911a1c843734d658506573c199498f88ca118c6b24989931e527418382f51311263e4d2892305da263aafac2870d3d57ce3b58769020e50f2af8c1e7285557beaf78b41067e2c3aaf7c357067a3512af6c5b507ad57ae26583d6abd3172c1e555e7876e1402af2c411217d578e0658450a9bb29341778a6c9cfb537473e4d1f8d7e1b0468f55e183d607840f389e4abbf150c2a78d9eabbb1644aee4d0785464572377c1430282341a1c8c3910ddd35b66b6845b08c23582aeec5930cd916862d88ec28b3b16742d055db8c0a0ff26fdcdfb128e11644a255d98c0e0902aebc55317a9575604a81d8aba713b454d55d185064c5cae7c1c705b55536aa68d54ab9b1dbc27c85510af95706ae087d4ab97181c11f558782861afc27bc4f70602561aa5fc6bf028652fc37655c988b629d275cc28b1d71465e0a086c1232d53f6a7e83d4ab8f4fcc5af55c584125182ac6c7732b19570e21b8c6288f711ec34f55c182e21ecaadfc59b0b3e19b2a9dc1410d8254eaadec2f911f156ee0b78e229047208c1b155b9ab722b4419e8c06ab730d3c19c8ad4829f0b6c16c814f043556de1988e6b9cd60ccaad8c18304815606ad882dea90f5604a438a26ab6b05049c945a18b4219b2ac6c1e709ea047c2a6958cab674e442be55b1838e0cdaad7c1e71bb556b62fe8640ab57172c1eb55a982f6569e1418332ab4b4d5437555a390e6224aad0c76b0ed20684098946503b1567e2fe864291f7199c47d559d85160ccaacdcae506ae3212accc76f0d4a1ba2acbc35d15ad565662c8a1909ee314a948d1b325224632ac3c11f0d5254ea1c8c391071a136aac1c3910d3a1692ac0c4f3290e287aabec28705b555ee17780b4a72713d40f3811b27264d4aabcc70902e6146aabbced11422287c09089e08ddf192427046eb8dde1d24375556f8aba14daab4c20920ed558e2a5854d18cd535e27094d709b555869888538aab7456ca2555558d5623e2aa6c4591aad235e0a988d6aa87314422c8c4ea77b15849de496d88b225b2a9dd4bf0dd1325622e8463192954e60518ad8a76705049d9553185064a32a97c15305bd37ee2318dfaaa5b05242635529aa5a54a457d552d8232046c66f5529823e2d32768d5291da22b42a94c1190236303aa93c7550ec60c4437b550b88ca542aa8ec30f0ded542e22d895caa0f1de45f8538186d61b0c9c09460a9eb1dcc2a6857ca9df11ac26354dd860e0bb469154d9a2b605a2a6bc14d090d53561419316a99b0a0c98b81c705bd37260a08dc89bbf377c22c8dcca9731afc26454b58282059295ed2bd0d694f5e9eb87d4a94f206c16254a587ae13ec2cb54a189de379a76ec0451dba534aa4ac10102a9523e36082f50dd9521e27a84f918e951c61db866ca87b042c0ec543b830e05fc243542b89f21de40b492510dd150960a982dca7f31724a9c413d827a51829efc4f918f54f5e40c82c4a76b5114243537f88b22f5a9b7c75d02d71d5439e416782d606cc0b3535788d212da99bd2ff130a0e5266dccdb08ba260a99ad335266e2434174890ea66f0bd41808970a66b263c47c82e712454cbe29d843ca64b252c22d8946a63f116c5dc5309861229b2967c05904394b165048bc105da2e7a960d25505bd4a2602784e2a507282427a8be6a50336fc30f8dc2a47748ec55884f51be135b66b284591ad949ee0c38336a4cf017410d406fa58201ba92cc0431d85493e2e183e30fda17824e4c9c908b226f2922c6a9023e13dc86c523b89f213cc54f52358d4e47da914c6c11bb546be27c8daa9c333864a1d51978fae206c4638dc902ca0a9c3744f43a17a2a448704f3d823e2682798c2411e5b005c00e807a9e2f014402782de9e270be45b04f1189da2882786c30116b531ee51384ef18f53c1e20788be9e0b0bd41848b5c9def047c0b24ee3a32e1322770cb5d16e20bd44fb4edda61201aa76bc6e124293b56a2284889da3047c56f40b58d821bb2058c0b5000602c2159c2b303493b0e0158ec29d9f11746354ec380d63aee96088be9d7305ec1994eb788b63102756cdc70dd93aae41f8dfc98773aac1a8833918753aae616834518993a8e5b08b73067e2d7a750cc6718620cfc61f4e4d9c9a04aa74dd1eb23f2104483545318056010c1f1853100d53a4e0f681a49d1f093c1f14e8780a60f1a000c5c30bc2225c44f9247107e00041cc4e85901e0a02741d301086d3a0634580f5050139fea9f83989cf737f4a7083e29cef2f141af8abe9ceb03d43cc4e71843639b600e82409cd702541204803837a0cca08ec49d0239168e1268802851f168c1474e638b6248d26fac6cd1be939862d594d887b3125c1ec439d810e0e7272fc5a92505376e3b78dda9caf) (q (ReplayFast.packedGroup 6 0x1e2c1888850ad5f1afc27886ecad5b1b24b55c3b7253e073c22a56a980ce5a9ea2592f7a5ee4e6ab52c1430d7e1dec1bc882d0fae21b446389c728be127437454b9828613c4a5c4c3581aa19ac61a8452ad474bdcb0556a18eb613ec44e54e78ef20beca73884aad3f1e0c39d569d876e50cab4dc30727355a662c093ef01615a5e0f680ecad2b197c3c2868103da032cb49d54f01d921e63c286808ab712bc93c88790ab55a462d988350d164dcab47c13103595a363008400ad17173c3b65689887210d42da924ca45f16e49265207892612ac9034cb1ad0e4d947a14c35a6020992346c68d04ad20361b68659101a095a607d22f1962303c19c8c3499630d3419d8cb0a45f310c9178cbcad0f59848f44ccfad0e32dc1aa8ccead0f0d341ad8d5ea9d316442cc864080f301e4026805308a9301e60394e9182d1bae18286eaacff00ec1d252c18eba1d44340412d82a6377493a92672581049e0968005024d545ea8b8e930add591e3be87731b05395e0168e569c7f14f471f5567856a559aabec6cf2af9372617a8dc89d731c5475c53bd8e1e4ef2a12c6d52849499e2e992669c17053470543f38e2e0fca936c38d24d90ebe1c283ae902f07e440b4e7986da39e29fac37527e94a260299288a7bf19ac32f827099eb17a41214bb5976a4f7c179830519e94f7e68582eb1ab948ce181830515413c462118409204931ee63d93df1e21414691990509acf591cb43967f1acd5a1e182830914c95a16b42841b08464082b42d193083a40bab41c7790af95a0694e839488df11bc1cc567f86062a2a918c019003e01ea6f4d2311bd2574e27c95d2acfb287c2778c70acf7308c1048bfc9443139c27a8a20acf3317422d8c62acef30fcb0a8adaa0a34144205841d2395414681f840520a105ae0b5936eaceb014c554567388b6375c27c8a8eace30edc6ee566f91ca4c3c253848d21a159b660e820917f159ae028963e90f321e441d5669812e14ac0c45667893a40dab32cd632cc70d4c59b5661a40e126c870537f95862ea41a38b6482d7553c0b5537d8b6600c4258937d0d6d3e769bf84611f39167697183dc82d716743ae867d02d5597e3e088ad0b011e5e3cb8f9eacbb173410c48b99172582a6bec4ef1af95286a508a9f09ce2a9aa50c4f5294133f667e82f114d92ed65da8bcf05de2e5ab2dcbb5179e0c1c500565985064d6a7c5d2311eef281c27c8be88b3b16749b7474f8e9e315a7adcf8b04463dda7a6cf5b04463d32b28ca03176e0bb45cc564996c227dc1838b709efb444c7e682231ef9444e11382212225587e7d290fb232614c48de55a1ab422dba9bfd37f17b9568622d8b66a4671024211841b20693e7622d8bd29a07221c91982348b3b1674b2996488ddf0cd4b10459d8ec6594444e86ef03da51c49dc80ed258e3a4c0d580c90b3a5682377c2e11a06099c0f8830b2ca23e743b1947101da4b1cb0f80c715521384ae4945928ae1bbc3bc93931a760d1c6294d038ec651c468183192c030ac416f48b991725802b2bcbb516c60d4c560565597e22f041838a08aca33e74b2895ff0a0d5776aee959eaca359241888f9d0a0d592613880c901da07b43ae825d27720cd47ce9620ab93572453d5609ac12362a7cecf9d2ca25832248c4910946480a866c4a90942123c8664f9d9f3a0f72b22cb131891590e25292c2ab57310c56f833d18694d3625584931f7d43ce22d8adc9f3b340c9dc94710bfa03643ae87632b560b74b2982710cd6032412e930d25c616dc01c80ed066a0054012864303da100c38f829d0eaa1d8c37b83d7119257a4265964321e63e8c7b38f531f4e3e742d59648a1e74d348798225237e42b48169645235143ce7f790fd21e641c4b22c5b32c914d369a696452c7616b4856565383e24c4aad5cd0328e217f43b1930d00364b8c2db82b12c1a006432182df0aba594c13381f1258e56aab29c75d0ec609c497e869f090613ec18c56518866593e2da959eac9b31cc22d8c68ac9736fc22d8daeac93065c08e4d038b9a340c13081f104e1591e5018bd9060e2edab22d34d1d86010c83b5643a32243c48c591951f36428c24e82252699429e85190b10932429ab20c0f709364cb27dbc40508363edab1fc5cd04354ade2e692b6ac7b00ac96155ab8bfa56ac3364531844a14c2b1dd63b0962126c8d6563ba32a12748c54f938d121a2c7c94f6bac763da47b584991ee958eeb1d84b109363efab1dcfb5093a3eaa9a6cac7269a2eeab1cc00d00d158de34486b4ac6b368422d8d908dd7177437556338efa4e4ab18d0f5236208947cf562f979a116c5e44d9788c211646cb5569979e13cc5e54d0384c209c410c830b262532466818d892ad23242b16c2ef149158ae2d485b123b558a6225928eac4f12342528fbe80df22fc015806eac4b00c425892c2821f1a740875621ac422c6461e83471a51588e95593e69b7b150c6de5621ac420d4c19e8c2eac432b6419d8b0cac3f1d7407693b9018a576419a55a1825e5682b0ec2f519f1586e817840b234554ee17a953aac33319427c8a1aac2f2cdc27a89e8ac2b0cf41a98c308dd71dec3758378ac270d1c69555fba88a120a589d5fb15ca0cec589561184664f9a9dac76b0ed24ed20efc1e503be279ab07d0cd093242ea6abcd571ab558363ae87550e7d582e3bf8378ac13) (ReplayFast.packedGroup 6 0x9460f7825107021e342308a9e84a354145518623140e28bc0f782e1299e28e418596b114962a8410486c10ede0d2452c817b03721c6440e880904a208c4159832e8e335184a4d871883731b0410481b901720b1448d881d04da22cc54f86532de9533ea67834114b1533e0f794ceaa0b07bc98995cf123609b454f95052b83158cae055cfab9e118c541963b8c76555aaeac17d0ac206aaae7c465153d57069cc81acaaaf158c3a1550588c22a0a406c23d01225752096caa3143e04b440694d786b628e2406c78d10a20b841348a2f04da246c05c8a07143e07bc2b986d90616292c3608209069229640bd8719103a202412b82510b8e192c1188a8f286a5514197875b021e5ba238cc17b05820b1413c813f06660cbca1b871926f504b63c6885105c22a8c3b78269145e09b448d8a07143e07bc1b786d9025a0c2c52586c1041220341a48a58901b02e40bd880d0eb650d4199823104f20944a53d5cf058120360bd80b90ae646d4406823126f609440ec8807027e529a406ceb9017250d4aa2870129ae203454783b714ed04b618b86d5025a533e9cc9384a92b0c2ca1254798d160c7c13e546f86221bea853d63b214d32466488bc6a88716642cf8299029d4c26984906b08364102a1ec10f289908b62ee822ca833059c0f29418a817108420f903ea613107421191eaa52b107421191e6a4bf419c370906aa3fb1d8cb3582dc9e8318041ff4f3f83ca5a92785d49503b13c0677d9021080a409277dc41d0816462257ec41d005e0e6457e80ac9deb10d4b46843c9cd3106c7344d459a8a319c19f8c309a8b0d5419d8d449dd710747754ef18b6216b42d9921c9dd701240584ecd8846106c81c4ebf860a4c22759cab106063602754c6210c4637ca6ffd4431906188c6ff4e9d88d647f2748d2752471396e6ee9267284938de1b9814b287a384e36582da96eb0a1416b43a5a7f6069218ac03d0749083ea82820e855b0dbc1568eb31c560c5476682bd06e20dcc75f8b93172a0cec5ae4315855a3acc18a8e5b1e022dd43b083710eb2070c0e58e37034a065c580831f1d3a522c9808efb0e7a10dc397824d1d52319a580ce2b06e20dcc5804b778546065c57842ad855a51e47664b758ed61d641ba836f16ea384caa78e9096eb38ac1b8837516ee3bac5ba4b779c560dd41b78ef5044a2ddc19d8b589dd7089477a4ebf9c56088c77a42ad9c560dc41b98e8b1c8e504c77594cf1e02396c1c480f7093a00b41568ef11c26553c75f8efa9de307d4021815b28dd3b9e016819701653afe1b883731d16504c7758f011cae396a754c37126023b9c20b8e369d13170c2f04e69883a10648314e458202502a70fc4f9105a231c43687d7060e11943bc94b902865abc42596a9289616ac022925e91db17c43164211966e15546e141a78b860af411185e3112e491c4078211001a09fa04fc11708e2027c70f927d2a9e0a7479f92e30b523bc4aab8031089239a47a0883d2b82225494a409fa5c6391407181c500be075c07681cd0af6069c23880291e163afc08b85730aea3bc41c195570b5a37f47618837108208943e08e891d52165c1eb88ed125a027c3c85557883a3912917c1f7010e1e42734ce691e813c9601e922e9e330074b614ea9815e52c40448ea92aca3c62734c4b109323c947344c15982a22fa785c5730aea010c0228f0a9e4b555c7924ebf81ee03d475f55c18d161a2475fcebf2ae23c928bbc68908f1425e8bb90a10932425a8bbc4b1093645da3a3c7490e8e11ac263851b10e621aa334d5c102c906161ba86690ed906060c28180add3141c28083b72dd21152b7bc30f10a15bd62ee867a89b70edc26d56f1830e4f3c24296f0ade7061cb78c71b06655bbe1f68438a53f1b2427d929e89bb13741ea56ed837e0692b55c6670782115242dc7550ea65aaa26ec85b24c506060c0802289b7137426d81cf0ec61152b75c44f08a21d8cb74c1cf09c5330622784510eba33029e7c187279d5b9e18883808e2f1c4c38b85a4adcb197c3f956e38e1e1cfab70c0cb08a95b7e265851f1bf2167c24056dd84b2499a42dc03707b5211e42d8846adb719f43b6556d856a55b2b6cc4d107955b5e26584feadab00d4a4c4e61855a3982b69c5850c49213e42c884eada3197cb67c7890d015b363c496cb8d921bd29a0c05326815b2600f8134ad8f19bc13b52a1849a4a82b62c03500a60f4403d56c3802e01d2a63c05307a94d061e7807a87170e2c1cf9340a93b17bc1f554238b86010c41b94c7248e508a313c72f0b5e189aa14d3970b224f0a6c3d49d285211746c356c1ab9652b43f956bf86e61b2c3b6558f83c6019cac7551f8132547ab5dc05d2d755af636486f6aa730294a9c56bb8ba60f1a53fc9b500ce29fab5cc6d109c15ade9f48294ad4f2b0403389e6974f2e9c0338a54aaab1a94aaa54d38d321a543b649a994e626a40338bc6a5df216c41d4edb8e06151439a4ed9825e04c406848498666044438d871509011a3e06192ee8ceb3b6c76c81d88b8f196410485c686cf1e040f58379105a231c35f86ed2d4a050ca6983070d7e1e040f5836708b619d40828379105a20ac3eb886d111a271ca5c945f0d1e143407b80451091534e18396a6a4bf20b443694b908ba534c92f887aad6b1b1c36285a4ad671e040f4941902c95aa618196a8ad63))))) (q (q (q (ReplayFast.packedGroup 6 0x22fa75dcebb00d95c7e0f283032c1557e62e495f8ae3b0ddc13b50d9a1b2126c8ff566f89ca59bab8dc2cf04395c660de8380ae2f07bc989571580ce3dbab89d1fb23b2126490757118cbe113a3a2c0d50e89384e1418e12ae1f1394082570d8d321202b85c4fb2d995c260a187d710da271c24b84c4ae0f079c93788211b915c16184830514e15c0e1869530ae031db429485c4adff1ce439b876cadfb13e451a56fb88621fca977d2ef08cd2f6e561835717b55be6141831a969714fc2a9854b16955bdeb3d8b68adeb13fc37e56e7812e100238ec5210e395b0e2a8854b17d559d632f9674ad830be41738b94ad0317f42ff876cac0710642109038aba713e40a082f528952e0e1808b829eef13cc7bb55cfaa5227c40908a3aab531d4434f559d8a3e15a2580c45316013b3e76789649afb35f453654d988ba2f729e5c6c3028653649e5555b88c6260a76bced7242154f65f88301171954e61ba80cd012e0762a97c6c90daa0c5aa82c7872a1153b68c5848f2329535e86084a12175533ea6790d7094a438aa67c4a709624852a61c241047a182c19954ad813210daa55c5cf0d920f2aa53c41d005e0e62a4dc50929e54a5694a9067252a106c81e54618b120a02a21d6810b01504685e84a923d14fde9fb94112827129425890d4a82343842539212a7ef0adc9fb53ad80620e621c6c0cb018a0ff20a6c38d077a05349d6496d992a25b29fbd1b1094a46fa9f6c68b050100062d68000a75b137c23f85a4a70f00bc92ac5ad0b8639fa924c405083a412a534c12d14d13ce618f94ed046d3cce0188427095a1a8e3518398952b117454a4f2189e2050ca6c94b89e2b13b418481432ab652e275ec7892d9a4a9c1e54ea58cbe57a2748c0cb2dc90a862b1843c834f1a2c15081a69d1b4e1c0934e6596c625640338a189c8f1b54a97450b8a1637f2720c51f021d32d61db96e096ef170ca9e4b019d22165a575d53912b11c9604c860d04811716a69848688f3217423c45158a3e121a20ac141298637221d7d25525190d9611e80cf2d810af617693f6841732d4661833b182d04a609492e3055907563c0941883a302240ce8415016504a60e88ebd0416399472081291e66522c75283710386072c1ba81a5032e0c7c5808aea83a30af40e881d50eb2070c0e583730ece0dbc15886750df2232215ec20b1cca39041c981c30396069415e81971d7a3a3479c930f055e2be215ec1291e66522c752831f0416399472083710386072c0d28b76841704a479992c91c8204a4799948b1d4a091ca098ebd063e38ac0e8837103aa070c0e58373056e19d415e8c18825304a479c4049809202ca094ce4102521264790872f1d1a3af42d88429049a082c78a94af1d4a23b4106d2491c35082e126802f08521cbc2f78e62825316c41c1837106ea082c75294ad1e2a17bc2078e41005e234c0448837108220f493287d3112a0faca818e471cca0abc42e85ef1c5607d41b2820d1d7a3a34790868901ee11dcb1b8515075e1fa435981290d7e52e439285c52955083640781f50d1603d43f48791041a1e62723ce2b03ea504c75e868b1c8d3cbe2cf84868417082c75e868b1e5e234c7204f2f8be216c41c18e2b03ea20dc723c7e90b863cba105c5f10b620e0c71581f528263a347238e651e4200bc04388d301ee1a2441b879124b61fa410582349cf315cc9f64e6d86160872557d3e905352a6e12f821a835307b40d44a59819651c49d349ef9cfa2ac2426c5ef1099218e55789ee903b071c19944b98afa12e438cc86310fd094e36782dd05be0a1c18d412d84a61e1c096891b08ca118c22e8a9f1506504454742c18442089437642538e322a8a119c7152b3904b650f826704a604b44f68a2f0466296473682c106be2a8a160c26d153e194c54d8aa10eee094c11881f10f0e5964388935b2626292c13c82e1140e0824360873d0bba0b043079603103939b609689ed06b228e254dc1f10f165b9c1338a9b1546287c129823103e228bc1198a59260a4d6c989817f061e0a5c54ec59503fd2a6e51c812d06ba27b2404c78b0d1b07c41c04253943e094c3468aa284f708f411f80212885094e1368a9f04a607c4989830b03e2116c547927d258d094e129826d153d094e38c8aa30f0e292c404827b04a61ae43618a9b14ee13ec37a427b8f0e07c4b738a3904f209ec52c8711262e4d6c04a8267255a1cf2129c719154620245038a4b0f0e07c4b738a3905ca094c1338a2e84a7194c10494a704a52026550871915461ddc52586c10f0e099c5178a070ca608242ee8253255639e445887010cf6183c39e4719943e1a36096835f13d906e63c596e6825b04b455096b10371188e10c82170b3239b2128c78b10a104b60968a59143e54141a48aa2825b06e4a828aa30ede05ec09688510ea21e34a1a95a9153e08c452586c10c4628bc12884651506246ca358a070abe082454e87031cf1188e09688510f1a188c54f412d83720c2c525868d04d204b2346c1b9153e0c2c525812d0c47099c232891a8373287ca8294d7154504b6170950515461dbc1288a83145e287c0dc8a9f04da04b4503891b1536574c10481e928c20d2440f8a59110a11742be8a8f0a7615049d68a9c8373287c170950515461dbc517861f0ca6281c10485dd03721a3433d425184a2287a159c78b2ded) (q (ReplayFast.packedGroup 6 0x92c2f8811708ea13044518e5283a7139447741cd81c610748ce41c583ce1afc4f5419589ce13d453c40479b3a13bc53b4007800e15cc0ca81c50af614046f48e671e663cec70e8029022e16ac023822726162a84784849d1bee3c8a0e2c0070eae1d9437b4195800e1d5c2b987650af2001c0eb81d30eae15cc0e281cd0eca1be46f48674800f15ec00383e6817f1a2426040078af611c495f809f0f5a1d7c1c185131c1a07140e681a50b6e15d42b8954b022e02fc2b48403089207fc100883710820ac498b80170fa61cb40ca81471c2a001c7128e11032e20d270ac791245e07e474a47ad807a494a3afc1c5039a06942ba8571257e027caa5811703ae144c70a8ee9032e03b407189271262089422087ac87cf07140e681a5257e027c3af87570ae20f9a757c383070a3b92477c7570ae61d9437a8de8824b57e4bd281252ae23b2a092c1252f4a0a74477820308e200b475881170af63cac7578e251e064cf41c480f703ee021c003935111a13ac614e927c91df5e947274125af4a15ec0e281cd034a045c2388231053a1444727812524fa3892092c1970af60a74003802d01123cac07b838904063c0c99e85ad0822234441b8841024a1e443e08eb111dd5e961578470af47008412155f9854611c2abac0150435397641b82f52bf1383672e80310056383272ece5d00523852799c1d703a607140e69574833306647994e8d80623a32aa8c03102564b9c1cb44bd897a229a794c0e318293b1e2b985711d8e554479457a18d6a162496a5691854e5a4298ac68b262955d633a8e1d02b6399aaa3d4231bf94afe3ab875f0a761cfc95f97a12a8e55d2bd0c53d0ae22d4e2a7854d16a5551e95f85710aaa551ab9ec45d1ad51cb62b9857101de120c3965559802e008409c52bf8a765562542d2bf150a13d46dd4dcb9b962d042a08b3a9b97150c2aa8dca9b7b5cf42a78dbcae7b2cec29e8b369ddb167c2ca8642800f010c02280068d3f1a7c2d24eb58d121a2c77695711d6954b6279935291b3236c41488d910da5cf2361c6c32a595c6618597191aca0b6c3a89744adb719fcb6d579f8c6618e42d2579d8ae205ac3c1870f0e761db431a863d2d695e6e18896529eef3ddc5f484f514155e6613688c8af2f499c6ee4d999b3213e453a57958d1616bc39785f10d6a22ec92d880f1e7111de07b849b08ed59f62af817d03512886510967c954b016c5525793830e1c6ca33848506655e463c3936aaf1f034c011568b8aa60412a65d4cb0765179e387873c8bcb00eca3e457f8bce15fc2f253618b965a2a934d26927f11c5e27486bf0a7a11ac9b088e08037006c38b4181803606021d2c01b07494fee00d93faad6b006cb5a4ed980363b629e8c01b27a123ee00d88fa9a9f006c6a74b8f80362e3aa32c01b28c9516e00d945aa5fb006c97e540d803650329b8c01b26e14c8e00d9322a5a3006c968529980364a6291ec01b2479192600d86488047006c01145a58036169277bc4f51ded552e218954aaf1b105c21490fea7ab4f542ef578b87da5ddabc4c383294e00bc9a8578781ea1a2c40b578582d6503abbed77d086d5e0e36484fb2a815ca60e59728af0314041ed51d189424742924c5b124915bee06596faa8f30a94a3c54238442508ab56c4fb2d59384e1868e12aadf1c3cab74b7582962dd2bbfc6c51139591e3c0964681a3006c068519785d2465a147c6cf051d12462548490a4df076c937557b8ef655eabbec43d0abe1002bbdc5b10c495de62b18438aeef032c3f9577589ea0412a15c1430ee60c2435f942b28961cc4ad957739c8e1402bb8c4f329e9503e3c2940eaedf019c0b3576d85b20b5c3a997448ccb1994132576bae9e1bec3658312aed30c2c428576783c21554b4157198eb61d4cb8c8332aecb046c08f8af6aec71de405a4ddf9b6e116c6ef576189964eea2f9d6af0be652e2b98c4ef2e615d7e12c8270a50f1614383489f8866498a43dc5ad0096227c2f0845b08c221ec9438398913f225c44f8843107e0f8422c8398aebb12b424d91a6a61f1d8c3aa86f4a1b31194230895a824b00c407b81250735239698788e52cde43627c9c22520ed1a4e7c98f990d263efa8e8c4a5091e4742245c4a1093e122c8eb4ce39b860d5c6b145338a7214cc387856e95f32be41a8834f16a12be6671835715f15d6e5638bbb06ae2faabacc5071bb95d5e1368318aeab4ee40d256a383ca5a8c4e357538b660e6aba8c53b02095d3e3c486f4ae9b019c7b557398d865ce2ba5c0b708ad5d26b5e84ff0df55d1e3c186f6ae8b06fc1c057438d960b72ba0c7730af95cfe41b83989d7700ac75d4669823619a2b9ec46b098e06d497655af8d8256ba177c6c105de1ba2b9dd19f205547363ad873e9d373a6c9a491cd082e4102ad7c2f52b5d5ce6235952ca5d716b471985c125d55cde3bc89b6ae6b4e44b41573386021f5c4638165055e1ba2b98c143138d5cbe17e830911f157360f395ccae5b1e3442854f1837a0cd232cc65929e122be457887eae570b94ae254eda9da129424691acae5307343b655f9a48e57e2924c441294e4a14a8151f382f60cba205d249238a102c81c504ba3e6412c8e284172071412e207842920955c9e2f7840f0c51207614182d905ae1d6c40e5725849a3fdab91c0e302c13c1e2d88f06ae4316c41258629253a) (ReplayFast.packedGroup 6 0x54de33083750c6e1122a8ec1e71225205e2e088169daf116c4e14161a8a63b5a0afc1611e96057c7ab447b803611eaa8cc4370abe4acaa6ec51f2565534e08886491bd1415e24d84b120ad532e28893109fc33f6c7f584991fc152a60b08f52a91f40a436f902ca88b579486354419fb63fa42078fdea86f50cc959540d8ade567421b53f5896212bc8ec44a3894e12a425191e4a7d7272c1e353e98da61b3c2d2538b89a2165a9b9c2430b3e0a6a4e4d2af13914d8630483b29393118c4e4535fa99e47729a8c4b1095e478a99ec02102a94cce37886f307654c7626886d6a6170d7c53852ff82d656b2978c9cb26e14b9e59083471a614b760178e7ea5a34dcc0954b0386be2c0a95fc02b0b5a3b72958d5df16554a8e3c4926dad6a1bda928c0a9014a24b2917c12f28c926464c88349134d069e37085ab034d46d640687a30c8d46761eb84d307b9434631590509e933c3c79dc75b2e8d3cd62db8f269e67164410e4f2b8ba25c6a794c4490c813c8e1038e2b0ae60b4c40685a49e3f132c78ec5330acd3c3e3c1873c88eb4c04915847526653c2e10e93fb247a0762784c75b0ea21bda774cf091dd22c62784c35506a62cca781c579035e15926bdcd7b06aa0d4c5a84d7b9af60d7c58f4e779cee0d4c1aa8acc908f211c2334efd82aa0762777d23907ad1126b5a84489dd30d7c6af4e7f8b5a39fa772c5ad2a7e529a76ac0430b8652a2763d3fb03b1130e440887d10da21c426184c50e963b1a765c7032e82220443e886d10e21314763c1b50a353ad600d8e4a9d2b3a544ac4eb1adfa23e2757c64909c53a9e04b81d89cfb041c0aa49ef9cfa53744f74e9f9ade0bb468b4e9588ba314273ac5e90fd504f6360813c9ccf52c491787b69cc300b4a9b80b09c9f15cc14b4e4b8c121002296c52d2e512f264a1845d179139264da845d1b35391600d853687eb06041fa809a9c87332c22d8cc6965b15542a08b2c9c7b060c71dc17f004538e60a58110827b0824179813c9c6f51940764079adc201e266bc36b0282335a719c2832e3138be9998603086d389606882649c3b0964392405980b201540ec4e1583924ac4915866308a91f762d587dc9c2300ac20e8f288ab3089c2ac4e0d81d607626fbc32703b1372e2d9938a9b8b0a9c73a4db7896220d497397529b3b36746db90d1095642da6dbc493092a43026ced60f21b92abe388873e954b03549664a9389f21de4a4792512ba529e604a81d894d71b2ca8e49eb83de4e1237ec6c909f61bf2003c00715492746003935e9397001c9b04901800e5b6a477c0072d6d21de0039538901b001cb4047e5800e5c022e2c0070b891e8e00396fe8edb001c7854769800e20323b2c007155d061600381848ebf001c7224757800e38da396c0072bf51bfe00389d08ceb001ca6945e1800e5afa2bdc007152515e600386fe8aeb001ca8c4573800e4fa22b8c00724d9144e00394368a23001ca2244c1800e503223bc00727e911d600393ea88e3001c96e43ab800e0eaa236c0072639112600392d087d3001c8da4101800e04021d9c0070ed9076600381d8840b001ca698ed483af0c14279810483a7139c5354125800e2a941e34117801e001405740c1a882372a003c00708e1027e2c486b4800f144c0e98031257e027c08b85ad0ae21124420883d10761f4c44a929b01820f7cab28e4903ae088c10284b1000e11b4092420583a616b410241d781824afc04f8e4907be074c01881170ae2112441d929b0b5a075c102cf491c9e49fc28841d7822e081406092bf013e3924ab281d3006215c4224883b253616b428981d7000e1304092c1250bba1b7c79a8ea72546390a0ebc1d30062045c2b88449107a22543708e610d120492003c4e5000e38ec092d2bf013e030472481d30062045c2b88449107222642d68475024a177cb1286790d163b1a003c0c107be074c01881170ae2112441e889510821f4c41b885d0b5a001c02f812501ee1a2493b91772c6e590423b81db276e050c43b40c1822e074c2d68475006215c422488391132075c1d98f1d0cf2177c36c80c11e3d0ece0eb81d30062045c2b88449106e499442184750a2604942b986790bba15d422083b31e92002cb12858907d115d63b487570d02074c1c980070eca15d478792f10dea10dc6ef457383ae1da43ab868103a600c408b8571089220e444c85ad08ea144c1c9800700be15cc2ef85790af610dc78a8dc48af7074c1c98437151115e63b4875703ae1a040e98571072615d422084371b6915c60e9841d080a38f40e9841d08364afc04f8e491c95144e0e980310a26045c2d694a72abe0e6a289c513107222640e9811708ea16b42f08117000e19e4aa78f4886cf0c1c1b34513907222642bc851303a615cc08b847525fe38bc36c86df0a0215c4003457983a616cc00392f12b1216ec08b85e10bc619e436f8571aa9e3cd2289c1d30b6620e444c8007022e11d42f086792a9e3c3a260c1d3093216b47198841107a1f4c44a846d83a612c40188125257e027c2b8927708da58da1f3c9cb1b6e11744df41d3a5c6074c0ebd54f000d074e00381d31dde4bc477281d71dd23abc7818eb51dfa16bc20485ef08821da43ab8575022e1a0423a867912021f94a6587a300160fa20ebc00703a63bbc9788eaf1e063ad495f809f2aca392474f8efd1c72))) (q (ReplayFast.packedGroup 6 0x3a94340875904da0c64bcc933d1cfa05543b697c70ae2534a7f6c5770b22053c029803529320f4475e8f1b24fa09ac933826d2f9e3f7618c97991f1b5f2cbeb4b25812e2c9278dc5770b26164493e814f00a603a407592e304d6499c13687251ce60904748843720a20dc404a8e87079607641e897cf2e161364bab88c90f2653b45dad5231b811bbe16e96f905bd07369dc80ed024a16649bd414f976a1a04136826b0cde053c7f692e307ae405cbee92e307ae405c3ae876301b20734b2e8ff502d65e9437741cda5c63fcc0e68ffb207e3f747ae41cda5c63e340e685ad1dbb091c89f41cd804e01149718edd1daa444c88290eb21f6073420e839903ee021c9cc88412f123c6c83d4f8d848e3e327f9d067048e45527f6c14f176a1a04136826b0cde4b8c1eb875d0ec63fb4b2e8ff52f4a05ac7f94feda02e036412697cd0b523fb41248f4f200a400a7f6c2491fd9405e3929409086e41440b597d4829f4b8c0a7826b176a1a04b35875d0ec609b4337901723de411c88491c3083a00bc2e185ad073220e444c85df24fa1b648a15017829e09ac5da868101d6197432d875d0ec609b4337927d02d6405cbed82e10dee406280bd27d02d659ac3ae80d90e4a10dc8289043202e0b84aff514382d65f7a0a7d2e3029e450c5da868101d61d7413691a324fa00d4bec95fea34709ac5da8681029e450c07480eb0ed61d8c13687252bb210dc82880952faa07641ea84fb267a5e9493e414fa5c609ac1368bb50d021d748a180eb0cba196c93e8035029e4e641588e6b2ae9053e3b180e901d651240a78249049a40020a7c03524fa23240a78283056a468aa24d27d2cd61dac3ae87252bb239cc21b9051003a02546b381d92faa0f54735881d056a39f49c284cf257f429c6bd5143976a1a040b5927ca00b00ac76a4fdd844a4afa5dad2e317693b561128ed49abf28145ef8307177120167a28804976b09ac13687530ea21e143c4866f1abe5f7c1eb86ef208e3f7439291428ddf0f5c9dc9471176a4e647ee87250ddd3c6e08a8f1a976b0f5c8028bb51f4a40bc8de91930b5a529c41b8843290612eca24850523655f7e07585770b22164c9e190430e4a4064bed57dda08e450e1239142afb700d493e90452fb34e6415895758662468e58b8d29209f01c41d25045af9640ba80cd3c3006a49f417088c9029e4f4414182b5003a4062821d27d01b210dc8288d67202e411c8e191f1233600bc9cc82b1218645a40cb8db6a02f49f480b82b11cd60cc46a25017a346211c87d4d5f84d609b43a987510f0a1e246af8ff3a7723fcc39283d728e2093480b97d727321bbe74986eea02f0b845da900585ba0b6c7fa82831a513fd60ff81fd0b2255d27f9c3d71fbb10dc82897d49abf09ac13687891abe3f74392824d049240127eec5770b224f0c2d3927d053a10dc8288d67049a408c8219033208a41247f9939905620e1c2f785c31fba405c0188db7068e5e1a735ce6b1ce5357e075866f04d609b43c287890ea61d447fa8725049a49f42bb8591209e5f5c9cc82b106622f4c12490111ffe3f540188d5f1b6d5f5e1249000a09f4f0c01a927d05c223240a78805056a0a0c0389019874a2c5a7fac0d9086e4144827927d0aee16449e1824d1fea414c81a8d67204a4e641588fdf203200c46db872f06a635a27fac62f108e3fd2beacd5506aa363a827c5770b224f0c1268ff9108e413abe9c4010a4e10f27facff11fea110497757d1812e060420052ef88364bbc96c561b86120c0c5915503a47a0c62704c4f91c11211e1d38441108d534618483031ab94e7e20285fb011a1104a6883a6964b15a49cf4b179abe2c5c585834916492f4e124900296f3464c810824b224109565db8bd304aa2de2427c4412a06213c2334f119e22586ab7ac6cb061a5bd23b4c23d267a1da2be7c6d502a65f3a738ce73273200e440e82010b2239c2be7c2dd0562391abe6c24d04924032a62c59129895f2e1268247225d5f260ff81fd0b26005c1fe4e5187f239441fd57c7a25209248d94e718b2639c2be2c37302a61b540ec832d07655f064fc89ff05f6282a5c8cb91141a0c045fa4ecb8a823b2a58bc33b06aa2c5a6a2cd451a560d246b44d5f86a60d7c1a38d349a535f046af83491a515f0e3c2873caf830d5419d8d3eaf7f0d341ac835b16495ef6318863725325e9abddc6010fe55ee618482f5127952a69f482daa8f70504a3d945482bf057ca544e0ba7d20b7a6fac095048505366fa814d1c155ede3bb86eca1bb128c86e557186e20ecc1f49570af6b5ad437a504d880a4132bd9c80d0c815ec6af081690fae22049388b20a4f71c6c93d533d803a4cf2bd7c00707955eb633a9310ab9f0fc43f95529aa52573c54f57aba0b61b8482f4a6b8f1629aabd4c059042d5e9e9f483b2af4b0c3437b571b80ea00dc1ea571987ae0f7427d95e8ae031b2c1869746adff1e0c2f04f3383fa07fc00a8f32adfb1554ac856db8cc20dd43c496b507655afe1768ba2ad6f11b410e5681876611b49f4821cac1f0b3c1d955fba6a2486aafcc4ad1b3957966ce84b1268504460888022ab1317fcab8c7150b4939e673c86d10b49559628396bd09fd074e0e98a6909de35caaafc93313420d5c4eb554b877a1752a9fc4631ac311746b041d389ea074aa9cd5110b8a239223fc47f0a01) (q (ReplayFast.packedGroup 6 0x4e6c0f58105106214ec44293b12efe1d0c9e5c73f0e1e18ec5a5412981d203ac02f975705c209b4135814f02524f2c701976b142e2fdc6228c4103ce0db40a180c328961f5495587b30d1e4f9c0b68325041208c40ec8c2d18360b24197576b80e203ac3c4814f04da1e049cd81eb020a5e64418853b0eba19f444293b10e825dfa9e5c07100be0b84136814f075a3a94bcc8a17188a079c9e58c1b061a5daabccc07101d6053c1368781273607ac08288310a7622149d8951aaf2f050c0cd8ae0aa37546cbbfc53b19025e4cad5935329ea2ba2babc4e52d9a577ab3dcbfd18d259ec34756f9943a36f450956898d961bdaacac4f516d13bae0178eea9d23053caca42559d2251c4136831b056209ac93383192f9e0954a318b2507964bc600a930c9d2309ac93383b928e23a44136831906e60c6c12a82530eb62c94978979f2cd71804b00c5b70c8d57a697183d4a76b28642778c54a49b4b8c1eb4037806e01ec238803709fe49349448595276a14ac2919688abbf053c51055d7a8e20b72abac6bf18c15536aa59595189e316c2a894d29e7f0c1c79f554baa96312c1818a26aa970c141848a16aa67300c3478c6c9e7f2d845b889f716d63cfc5b4552396c227dc1768b5ca8cf577c56c527ba8ce121493d4e2b840e0864236ce2b08d94bc63c28e0325e24a9aa8dc7852e9e5dfc34086c726e153b6723926728990fa62cc859f0dae0fa2a75cc5b187a0d5c56c43f787ee534e0828c3c973b1a049538b9ca9a35e5c723522f829e31ea697c42f29d5333eac88c4c838b31ec6228c4b038a285a658c45918810b6650d8c3f18c231940f28f20829f053c9868039002e553c135826d255a4ee416c8cb11d264c14b104cb185b2053caa79471277209b46674a63a9a2298c1828a7c85b3053caa792e307ba0f5c6588395196248bc16c4cb1829e4c3400b826b255a553c9dc82d9260a18ec31880391d264b8c1eb926707ba1394954867f04da16dc01280190cfa19bc06c9109089213ec363933305c2166c8da870f169604149888d2f268641dc7b58cb1293316ac76a4d2f9a5e0d1c58f52bfa5e640ea16cc14f261a00e4aa793b91d2609ac97183d7002e4ab413685b703fe006416c8b172a8a0cbc119833505620a0cbcf8f09077a232424492bea893089473f522f829e553c954867f0b6e07fc98680390cfa4dc4bde85732eae0ae216cc26b25c6053caa783d724ce16dc0ff930d002a5324323922f0c025f3c16c531da1e208947cd522fa5c6053caa783d707ba4aa433f930d002a16dca6494db0c8e18044068e9129564c72667cee91a52333c0f68e930a2604c491753b1835606b401993fa96a714f45a94aff838e026c91e4af3af7e2bcc1aa8afea6834fec3b652e5868e2bca94bc1ed171e55fc0d24b0f86760d4c58751ef85060cba8d1c30706aa28328aac48511c9450e195810b05352bc619d835315e1444e1d98e790a01442631b86310cfe49b2875c373247a008c0ec810b05bd411e81482472251411636597a4a0872f141788d00a03351c470950178772380a802c3c11c053fee9dc81a89fe72eb45dd833f17d53fb69dc92a9258e5eba203c421080e106481a4fdd9ac62a140824135820204d277ec4711df936f6104868e96972d2c6de4f8d9f1a2b0c2a58ac69f1b153caeb4ebda33a14021cac3bd0a0100462d68011072929beb978ebd05ee0bfc5374ebd9d7a23e278fc03726811b4636885d49e371b44aa54ebd86120c145194ce3883210748154bdb8cc259aa596cbdb176d2aa62b48ef48eb30dc40ec4007800e5c6409243f7965a577c59943ab8eb21dac34042d99d220f2a12ad6012ead07369a393ec829f053c0e68789254e1a0412a81cd0f121a049538b2504d6053c13682d925c61bdc1d5971915510eae9dc94710ed600542bd81fd056205ac1978b1685b3576400e95e92e162aa212ac0532cea5c2caf441cd964a09ac0a7926704da09540e693992eae0c6c15897cf05be071c02d8e93065e3a943408785162d073612a81cd164a09ac0a7926704da411446482dd05b206fca38805b24fa00d439382b505060e941e881612635095697181cd164a09ac0a7926704da08c43928e731e363a4421b905128e2359c37783191f4a43ec8de822504a90736592814f04da0fdc0e6947125524ee41d58789254e1a043ae865d0dea3af467183ca9d7b1d749dc92a928e213ec1e38ce3802a15ec0fe816b066a2c5a1d5c3f728e22c94135814f24ce09b42b283aa964b1d4ca99456585ba0b7c158831a875707341368fdc839b0fdc971814f04d61c9474881cd07ba15942b883cb09f60eaa2b8c015003a4a5c10045658b221664a8d820087574b8c135872520a209b421b8d6707ee07341ee94091ce64ee4954814f24ce5f3c26884cb06324f3c1d5824126f2005c076820103da4b9478f84470f364afa1d5d2e30b260eac1008565007206a48538ce3166d0736971826b0e4a414421b8e9107ee4aa40a7826d039a07b4aa68353164d0fde971814f01d603a40298577006a16442c98fed1d4a0f2c3408e910eb21e141fb81d927f6060459243f7829e014c7f68ea50d021e142bb859107963a44971803529320f4475e8f1b0b2a03a4075826d038e15c40a5923d27620fdc2448f8d27323a4c4728d7a9f1b4b8c7c68d671bd23b322b8c1c7029e) (ReplayFast.packedGroup 6 0x1dd4a0d8c410fbe1a3c40588852a3615f23efc2070412509460d477584da053c50b81e71896552c62286bf171d19660a7826d0322552c01b865903d64e6c0828a0f105a14ec3eb87751446506c3ef941718062be41a78553180a303257ccc030336154c0b28141183d288e01b81910cb2283c3ba814f04da552c9cd882d10361f5c08281eb0f0209ac57c8a230fbe3014612834f03365cc46084c2595ce2b8456881430d7e5cca602c3730f0a053c0b597850d025ef436995d11806154cb0a4c0395ba116456d47df829e27843ef834f2f0a2842511c53b03d6300c0cd85530a86288c61281649447471c50d8ced1445300e5708acf2b8a2b4a57cc0370322196450787750f0a053c136954b020a14ec70183b9254e18dc50ed2990e7d1dd60a7826d2a964e6c41592ab1062221441688c70fae041429d81eb0f0209ac0948c030eea506c2bd942524ce320450e83af15f233b4ab1457b8af6311c6028c6f1b7a30aa623c3570e620bbc5694c038f025cc40cd8ae715d21cc48fb4a1d84da09ac0a7977f28362874a988c50943b15ec623967a941f053c136954b2f311f7e50d8459143919660a7826d2a9609ac2728c7b1cb6506c9cd882b255615ec27c96f9141d15ee6018c29041254ca0c8c037029e09b4bc18191142e31140a186590af62b5c3ef8c5518991f7e3b99393188519663c482f12d12306a2bdcc5504da053c626978304da053c622814309de079c3c48c4329ea22043eb886d2bfe05a4340805f252e0f5c1d684c90d72333a0c8c037029e09b40c886590af61f7c3c481050a764424a014c55a2123d223efd5e12f061e049cd810510622214bbf46598f120c0c1759689142515eebcc8191806e5e0caef403784da053c0c88c3d029e09b40c88a17006e312c18c831b05c215ec56b8659188a1b540a987df189a05acbc28cb518f91f7e135814f04da2fdc50b8c4b24de0d2c43e8c2d25561bbc10392670d1e315232cc1e70ef209ac0a7826d17ee0db41b981430d7e0634626878502d61a04bde86d3202e15e41d98c41185a1c040b78658831b050c0f3826b029e09b45fb836d24de5bf44408889031a21b43ef94b901860eb462ace03188115ee136814f0322285c01b831b0af6311462a8c4d2f0a5a5463eccb1187d3156136814f18961afc0f382e1171f376c621425594520cfc50a4191806e0954136831903220c6c13585070562534216cc1ed00be03a40ec817d020a14ecaae81ad0226506212ac037032215ec13683190daa0dcc18d82e1029e09543c2816b2f0a15e41d9931b05b21c3c27c8b4b0209095601b81910af62e3c12a924c98a356ac98d8c47aa5a5dc45744255806e09525c7c26b04da0c6418d814f02522e3c0a9837305c203ac074807100e607640c08c8102092e3e27294d1050613e498d457b84da0c640a98373063607b42bd81ed01d201c40398ec68eeb2b841ab8c7c8af751c49dc80ed034a15ec0628741825e04c401146698ef61dd46434191806e48bc136831b05c2053c0c8939b020a19a4416853b0fae286462a96052e62066c56c466985c200dc136831b03225e04170803704da0c6c0c8825485b3471c4f04191a45e053c02f81a91c0604143a0853b171e064450e812908b25e1450d4191a73620b43eb81050f0206420d4c1a907a214120d4c05301d648bc082853b27624e6c418888503d61e047528f1f075a017c136814f2c060b64a07977e83235064bcb944a825328a41ab89e0806f04a4136814f187a0644364866902521e24170826d029e041429d80372c0a06a433e88df29d500de170939b10564aac33481050a76064436481290f12053c136826b01d603a47968c471c065b34aa18c5107561a0401b843c98a3550c29d867d0c7618e41d48ef519da30ec605830d28e659ec368854f0a9a5e7c6708ae8988f0b84082853b0d921e240299675276206a6b1081af28cd064609484ff0cd204a4170826d04d6053c6238e0318a2534c61e8bf91432315429d939b03d6050c41688310fae388cb98816d0322044c0d48ad8988f04a46234ee386a20d3c5744c478f1254d437a86c725e20f223a0d39b105a1f5c50c944718a919a609484e5029e5b349da4129ae1604a4bab878905c209b4135814f0e821bc49e58a1717ee311462181e702863b8c1e68e03188219a496097c3189a5634a7a8c0910fa0c349558dbd183519a6135814f04da2fdc1e68e031882030c1b681e718860b8433e929725522b5c99993930cd21dcc623870f18993b8e136814f188a0f5c1d68ee315ae07b4bb583ab2582272c7f657a588b230fabb5c14f04da19f4667d2a927722e3c749853b0f46044c66753cb85c24e6c41888852eae041429d81eb0f02053c13693cb0e865daa9e5c2e1273620c444281050a7607ac3c0878904da053cbd293cb2efd5e961709799820a546e29d8b8e8e8304a4bab82e1029e09b41ed83dd075a1d0450b8c452a6a310c94b8ee315ad4a5e9dc92969dc7050c0f3939302361d247714741aeae0b843c0939b03d6041441888850a761e240a7826d2a361d7433e87412ed72e3cbbf551b8a76053c1368b8f2a3504a6b85807101d6017cbab878905c209b4135814f02520f44701976b142e2fdc6228c411886079c1b681430186512c3ea87d725561ecc44093e702da0c94a7a8231185a4c14626576b8f02)))) (q (q (ReplayFast.packedGroup 6 0xdccbd354d186060bac52854c7a8663382a62c56f080d519e82c819721a518fe0b5863ea88f05ac3d15439a6222392a15c5610359300e6018c04a837148c24354198d96516a0a7c14f2a4550366249403944a4fd61818b6e9c5f16642c9859f1c5d4f2e280928d1c82513275fc733033a5a62759d6551d7e3aca9dad4330c55053e0a78c1b05e2285a9d8c035298e01d28edd1db21aa12c49094a7582f629d237ac75b0ea21bd286cd0d918c52a4e86e8c6514362a4c60f5367a81a10f29b1c43729ba10f2249c49323fd292e5028b9b05da2ee22a4c549149633ec1788a688fbf1f7cb28534393724c9e2328dbea64b2d2427789ec8387070c0d252ffae8e53a2979c5950c814bc65a3845d12694b7e99294d908ca4c9295fc8fb08a94a5e5eb8465128911be017846e9e2f1c9c28286d51e2d49fe59e845b166949c6531965aa49f47a425791e0a45f2cf42ee8b3e8ddf0a0c199875b0ddd476604c8022a3af4b7c23651c79b822f542ee8dbe88bf17744ea845f1bad450e00c9326a1bb318c5b285dd18c931a622e8c68a1a316a493f504d854a5e5246cc54511b13bde0f38ef69ce310a47384e2383ca388a578caf12b7115eebdf857a95e30d34578501789524fd2802c6312a6d3cfe01b92fe8fbb00c43ee4db7806236da177c77b05dd3bae06280ec8e2b12c4b4844bf807212fa145c71505153b8e0f092709d9b1e1c5574ec78ef254b234dc69b228511b6103846c9d2313b4a15420f83ea083a60ac02b182939e627597089ce317c4b90441586d61052711c4e92d4921260bf88489c075cbca9e4dbd8b5a3baa1b3c4f106cd35c60f594e69ad308949274d6188a6499a695cd61133933de4ad845d18b9338e18c8f19006a4cc4a818564934b0c244d24c4b85b2312a670c40321a1333e76691dd083a417263ed54b2c91127e24f8c7c996336bc22e89b8894732c425194d6996347648ef84af217131f625290dc982f5f4c21b47df99ee305a16dd23d05b5101e20387de98df125cafc91d698a30c1c55f4c478b32007410d4c4597d22eec1838a06987f0c141818a9698570c046bc4c0785f60be4550442199c6301c2109020984b042c0ec428b85160cc22a4c549140d305e53282eb148d292e18182eb149530463c486f6981b3e6c2148fa4944757bc5114c0799c6463a602d04314e1300eb5f8a0c97ef0a241974b8f8e862d662f3856695f3179c0c44a75812a0912511cd2b16360d2c6b44a0fa68657949b38d9c905750e441549af8a221712415c2110a9a153c5a047dfa57e4bcc82647979ae235ac5338b1d0ee64fc23c0c4e514ea36444d78b288eeb39e41d941a9982e06a460446699876301a12ac255142d15ee771959718990fee01c956c86730864a628216864b1984b2e426d812e0fea094c129142d09ae2898242829f0c0c1758a12806f19a40a7826d006e2d844fb877516e61e141358ab7067a0d3c5af8b5b2cb21c44a6a816b037a0724b7f97c516e248bc79f426b806e053c3ba8b7304da2d841358b592d2a2d9c1928b5b06720be45af939b27e615ec4154325829e09b401b8b610eea2dcc3c081e5064a0de4b4d82e118aa2dc2192c037029e1dd45b9816b0f0a09b45b081e50cd20dcc418882b110a4aac192814316d61b541d9870f16da33345b447758cd2053c136803716c209ac1a88357067e2d6c55b8b5f03da05ec141832f1ce24e12334c037029e2d744fb814104da2d8417681e50f024e6c418882b255619a41928ab727262da2192c14f04d600dc5ac969516ce4f9c7118231064a571a334c14f006e2d8c01b814f04da2d845b98357156e2d744fb82ed2b2a5e6232cc7790d525694a96457b8462588a1fbd26707ad0b665738357190d071619e94e483530d5c56841918e225f0a0c6c70f076500de0a7818d04da30f40c6826d029e0644aa58e91038a00dc0d486590f0a09b432f9005254e4dc431b86cd2ae258820d4c037031a0644748814f04da552c0d48e030cb100de13681c52bc206340c88e91029e552c01b826b0cd20b641bc8105105a20ac46392ab07ee15ec2838e5a87ef0634748814f04da552caa6936307ed07160c681911d22053c136954b038a5a5432cc1050a76505caa141c5831a0644748814f04da552c33481050a7607120d4c037029e09b40c8954b031a3a4428291b104d6499c0d487968323063401b814f04da31540c894ea85b304a4181939b106222149da8c5b24e22b620c8c789031a053c0c8830305ee0bac12a8a1114265c0cb7a41918322053c082853b0f020716b02946b245a072c16c4191831a00dc0a784e52a821b249da418d806e09b4135814f0322552c32c8c4b142e2fdc27c81e70eea2b5c0c68c4d141e5a0c0e2887d28361f7c955868f1881283e29d855315f10716136814f188a285c0f38c4b09f209ac5fb9683038a2204620886d1c060eb4a5c418d89f209ac0a7826d17ee0d74bb3834b031a30244408c2d188a206ca9887df28aa306a3bac26d029e196450b81e70322312c3bc84f904d62fdc01b8775189a5a546208a230fbe1a3c4058885141e15f257cd417187d288e0a7826d0cb200dc0c88775189a5a54620826b17ee0714507c53b282e5e920e2ca17188a050c0f38c4b09f2552cb4181c5110221f43eb92ab02d20894347477584da053c50b81e718961de427c826b17ee) (q (ReplayFast.packedGroup 6 0x285e0f680c901d927ee50b8a0b05d227ea50bc301142d329ebcf96ce9487099413942e3a88a0b8a519c25d2bb128c65218ca714660bac5184ca786060bc46534e698d922882671c8fb2eed2e1622d8a48949f1bec5ac86fb149e55a46714a4f8df6293c7588b5919c5293e37d82e7170a338a173c6fb1c310b9652782e705ca0bf45224e3b806e25da5accb592e5e29f417f8a3484e30dbc1384d459cb6085c933821902a25ae2671c79303fd32a633c8bcc94233c34b978a2705fe28425c2d72f05fe29f25acd563179d288e3c58a2285cf28041738b96949f32a451a82f11709288e3c48276940f041c14c42f7a49e0bdc78948779eae091c7c34797ae5e0bfc527426d91f6113a108c465129901e601a954f273215dc971927d04de164c2ca837504da01e418c821100fa3cb43938f45006e03a407580532f9e11c4a198c172645084601a879701d64e6403883a504da4b8c074803700f20c64137927d056215dc2ca954f05c221dc10887432a024dbc67183750ace060438781d90296054c1669311289e0992108c0eb01d209bc1ba82112a2e39a4473cd451d410846b79856b1cd208440a995db29c921de01a879701d64e6403883a52bc209b497183d5075a03a401b8079063209bc1ba927d056215dc2c9954f05c2017c21b843d0a76288ca80936f0aba338c9808265059a21dc01184010a225a744728de92b8a4c6c50388e6944710f45ac95030ad11e5e13692e3276101e6136927d05624e64186954f006a1bd47879369261e09bc1ba85770b264b8c3cb807d1e5a1c9c07480eb00a609942388079298e090c60b817b1fb91e5e37a930f04de1e5c07480eb00e209941d28b590ade38ec1218a232602025429b4e3b866608e471d4b59886e10f4acb93008f2f4c3cb67827684db1e5c07580e904da0c64137837524fa0ac42bb85952a9e3c5c5ac87430a02054ca7281d90a22506a671d6592ebe53325acc0eb2bdd1e5e136954f04ee2c94671426dad8a15dc2ca8593006a49f497193992a9e1bcc18687972ba209bc9d1943304da3cb41fe90512c1109b607580e906ea01c427d83a504da532c828964b141e2d64a8b47978de65b1413783750aee164c971954f2ba250cc07587971e5a1c9c6a6cc1708e11e5e971954f087a14ec21b80350de6574407580e904de4e8cb62943324fa0c3427283750aee164c9cc807109f60e94be88efd03b2008409f96151e1e1e5a473d5e11a9a04143bc8d7311ce29a2991cde92996333c991550383020fd4a814a23874a550c2b58e6914450846108872d11c957be07495ef0a011e5e170805f0f2d45c607a80f722e109c61ba826f84e209ba24fc49f094514ae98084528a47148c2958434ac2b10f421b85251c95581638896fea5e7167c97956039b1e35541ab8b26abb750ec0ec540b820a35629b3d77d26cd39a6734940a933f118c22c899ea817502c8f184232075325634092a72bb525ae64a896aabf318ec13b49dd820a5cf44d049cd93ba116c23289ccabcb00cc0d181a113a135f6364816b0f065a841d9426d8c5609b4af281d9267a0ff23cbc1050f2e35f2136c18104d9540ea8181d8abdf01c401b86d502a65394723878f03b24adc296422d845a17743fc88cb2f6d57962cc93210cc9577e7528680aba309bc9d182769afb35f46c197b114d909c601b8270ab8f245c27789baa6472394b254be3820e4c8a503c5dd140e3c845f155c59bce2a7c7908df0ab7f42ec81d819b1fb542ee0ce8197217556f63c7880cab731e3cbd955ab973a10daacbd6f30ad156561dc83ef0b4954de22e8c40aa47071cb7650eba992191c0a392bb0cc93f766aa8037164e5824a9b83572dc205ac6c74f058cf2211a54ac1810a71246648c846515292dfe36590ea842308447ee4a4ba58a116c525479788b61e5a580cb0124cd27e647c952311f22dfc17a89f89bc350f428046ff853256fc37f49dd93ba11746f04c299e0a0bc4614538980624e22ab6c45918d54b9e0838022984b192426f83d109c5041e0838c2489b3136426783d496272c4c9739644a9cb49d41e8944ca33f00dca2386449b3b0bc46934c6f9e364a62507ca0f1b3a12bc63742e393f60b8c4ff440da33e5ceca72840d2049548e1849522aac72e141808a00aabb2d8c62c85dd18ad511617e96c0a88351049b0d445082e10a485a4cb9947613bc67249afa6c232e21fcc60507f114b629689aeaa9b0c0c51c524f981228441818b5a997328dc1818cb88eb3042c083875905293d0e30283fe949f0b945274a17ae5e0b9c5d042f785fa0bdc50b4a4385fa0bdc1728a429e1b2dc478689f695233d0c548924e999329dc66481191655552e533845b14d94d8617e82f714c906363c3818c8c0b18149b055438ad210f2797cf2f080154f649d8465171925265f38465129154de662834f164d54d630286092665524e28f8482a55f4abc4de845d1b69336e2318461129525ee66d846508b625ea789cf1313ed52060b381e72b65336666c845b19bd2e0ea4094930cce5dda537ca6f2f822e0c18395bc97072e0c5e15533adfe0c4aa96c5e12d6d330e1af835319852466490845b1231548e1798a30aa37245c2328a88a9cf0dcc365880c99ab33542328978a76b4ed439254e5a33e4082a6ed78d1fe12a467a18a91095a4862a6cc78324d9535e3c1873ea9a7) (ReplayFast.packedGroup 6 0x33da46ad519087900067ee8da3049a3c5c81680011fdd0eae1d5803711aa07cc67089a71ace2cb26fbce7d1bed2cb6b4281f3134e2cb467b8d2b18db093478b49a787ba10dc98092b32de60c9c75e81d8847f2c943c6838110a206f40df82dd047e269a633c2a5055e423a4d3d2c1066a4a9c340865b07ae0f749b789a718ce0ff4728801d2bbe132c2b7853498cf100c618803718ce057c6364c6798ce39ac7c38fc5159939aea6692f505e2267c6934c679e9a3e1c7ab4c318cde3c4c6368d2b1e8a3c5c98e85f1263618a494e94a6934f0cd401b9051086e269ca788f12934f2b6c633834b186108fe3c686810cb64a9c428826907ae4b041ee80370e4a08fc67085711cd610dca8295df07f615bc2658a0f17aa2cdc4dc8c5f01423c5a4ccc9a70676266282dc399250e39fa825c1051775411e0f481e1120d3fde46286e69f8b02844a74f8786be0d2455e4f7b868e354a4cfc35f06922c523cbc99f0f2e27e27b6d29d2ef5284e5098b649d6b3ad43ba4f57929e11745f047078b621c1c96c4a7194c229c41a48a52976b2ed427a84f3151534ae7d290fb044a46f2622cc45246629a41848d78946319d424049a594620c0c4d24a3192260c1449149fb987e299a4cfc9fb13f106564cf8d2a808f065402342e394620b8ca424eb7803615a2602c95b16ca019c50d4c03980a53446014e7b9cf602a405289329cf72cdc05089b89287250c0508ac09cd30bcc5234da3a05e464c8de90fb1b463e921e1d6bb078535163c692a69853084c13746b1a95a008a11dc23b04c9019637d80650d6216745b146b18d621fc4032859d185255748d847f18df61fc2636cab716e60d2c5af47f18fe200dc032859d1cca3e7c5b18c2994320c2462c4b6788ba2d9a3f8c0650fe239a4aa04bcb844a43ea527d40d06063ada522d45d1449284e6328309143521de63689668a5b14b40ec47f180ca521a32acc29144e0bcc509415f9852533451340658df64b8c5278065188e35143588877261a00e482383c5044e057c1ee8a0082bf411c0af8876878b416c123914c878750941e183c50b9e0b72032c655149e1ac40328d451cf62f2c3f8930d0b6e00e479f941b2ca607c41c083dd0ea62e5c52282dd038e3a4a3f8cf870c06099c11f83dd1c662e5a32ac06504e6093c13b86b11a8a39ec5e5930d0b6e009401c8f7b2e2e4c4c0e086550f5f54acacf82648cab100c7ab86550f5e3db40cb83dd15811ebe7e2804307c6368c3f890b90f5e52ca7e2d35920f2056c4ef46559f8643540ad86549eaf3d5c82d90392a8e3fda7bdcd450b6e019413986b117963c9c320866501aa4b7a0afc15f02b6091c8434eab815202944934e7b97963e7c8d8902921ea463402185ad1b46093c139826f01b2594c76184030c89368e1f185310fe202947554bcd928611945e64d458d62293c8aa8da301b2293c3588d4525c646cc73d92111f8a4774887905d0b5a3dec127904b0e4a402a73dc6b125c6293c6a28da301b239ec8d94f8787ba49c273dd62b201644a4b928e7b1f0e44341278f7b0e4a412a8d9cf9f23664a448c690f5008658ac7614da3949e1ac40328273049e368c8aacc472015368e35892e31b4644a482ed2111f8a477482e910f0b5a3dec0528530a25358ac73d97251f0e35a41f187f1107e443431088bea21b093481c4f87849a3d5a7bdd423117d39ee126905a9b473e7c8d89291231a39ec87a4d459796311c7c397c7044e4e1cacb4bcbac6257148868f7a948b2f441af8ac0822b19acaa140658df600dc3588a4f25c62914623900b0cfe16dc98683dd002a009401c806524e209a46a2821b042e166408a9745295104568aa8da317960c2453b406587ba3e7c8d89029231a42a489495690b5a10749d681f7010e038c42089150f82019405681152f114e1e82d824b2299291697186b1148a4c340128039270d571611182211f854e1e01b83dd270e19bcae28fc31f5a3d5c7bd85c30446107473f55c5a70e443450097231285443611382212219540e0a392ad04d2207446453879f3e43d48d882252ad129163588a4f0b3a402c33792e3270e00dc938878d04d221447398e33148a2e5e5cb8a00948b3c5c5228d0b85e20c246855387a5224e1aa78d4f12a062f645ccc2f517314e1e7cf90f5236240a48c68225270d565e90882271f89453e13788c91ff20992805d00b049a091c8a7500ba016092482e4f879f8a3d5c1258f86aad33e7c814956381c6250aaa1c0d504c9545e484894d060e25025cbcb9705ea2f3a7fcd425039e4aec36982dc948b291497a4f179e2e3d367a6822704423fe2a81d4f10612344e1788d12a9e353c45454c4784b2188c1378e33047e311c11e4a4585e62912a78d4cd1212117450254cd86120bcc487845d14914c7698e919094c30d5419d8a60a98f4c4c0de93048c4709643114a7d948a0bcc53e548f8766272c36b544f802a5b22a22c80904dd506e1378277019209929d8d43304e54c8e301878b0702539ca788764a63716b42d891bc8d631bec358524f805600c47b34fdda04209348c94f45a25a3e0411290e49e2f40b47a982251fdd3c4ebe597d7205d2c0658083da8d634b8c3584f0d820e0a6a35bc24722591ac61ee8e188b071adc2c186b09ac335842cb4c6d88ba31b277ec26924cd3ac6a479030949f16745274ea184de))) (q (ReplayFast.packedGroup 6 0x1e8a823d3bf057216dc986801904ee54acacf94c10c8a0dbc3c394c726261d940e0904704e5487e26883d6a433005c9564b5b95722d6c1a38b80a423043c24084871c8e097c28850479e461eba14ac1e7208d042e14b829502164c12604caf1195e4b94604492b814a24aa131c26326f1481eb4e85008ecf1d4c3b34133805e04ca901d39d07aa0f74029934a9f7b562419a441581721052249c4931f7947ee95d859704c91fce1dc8667089d026e0bc809a87931fcc2288667079125de4bb8ccaa21b114c933910c91f723ec3f950d3a1a6483c24e91fa86e30dc4ac49332a403072422a97d0a3cb16b499b51d7aa8a0ffa067c0cf08a90a4e1b88292a3a7060429c51d18046033cae751cf8b9e4ff23afc75f0349035e1db89c880af015c06b51cd86e615cca1087f29f773f1c24c8fbaa36704c4324871ca3633b64195445f88be163278ac0671e292bee495846515f545560f783a4a1d743ac230921ea29f04c49a04c6f98de1dd2374c7790dd109162898244a29b511c39c8766a2531b7c35751138e3a513a6cbcd972c114436228844f01a658fa87ec4cb0b2d27264e492ae865707240e081a485930b24165832b2e5207626cdcdad08b6366a87ac44b07ad336e66d9296819f033cbc750eba442362a146c28d26b524c63a991cc8da3116c49843c187821b42874c6530ca22dea4bbc46512ed433eba985b32861423e1b9825f059a1c760d181a103b11a6639b86990e3904f63bb813ca10f026c324507981c636f282ed2392572534a195c1d90656281a82bc70f2e1931be3ae8c6ea0ab475c10d4ff98cea4c62246d2071ff1122e245848c9ff3474c24a91e89eaf48648f084992401124e9a68fab092a3ed2245c48b092612ac7ab44938916124c8ef4331aa8a043c198448dae2647448f2848d24050cc6198832f0d3250ea7f0d77306313f162308bd48d3752dc34d48ef8e2223ba7d3c75b0ec61dd234dc2192f521a6c2364f87821a59a23b3c75b0ec61d9c3ba47598eb20a5a7b6d433247204527adc30b00f11d1608a92390e893d5e24a91ce99ab30fc66a4f4588063d042b384069dc3119427384f5123930fe230955a93e70c144f9452d82a61b54296944c93f730fc6b7830913f518a60af86289d7b4b847d9842b1ea934fe1a3835f1a7d3aaeb439365219e126485e43298c160ca4bd187649cfb0064010958b040114e600d85389cd73f84728d0572cce4102587cb0f2c262c6a372c6e30dca41a24c5cd0d08ba262a4a1c94316c51b9e3bc86e69b47091ca584aeba8661c92550c54f020929e60488a7894732bac97c49f5947227d44f24a3986a64c2a17dcaa114d20bec51c4ce180325eb2618c4d1291d2e665ec8b991405195632a8ee0981b3ba4a754807900e202c3eb81bb02ca05b49a24aeba4a22baa4d2c9a52a2d2cb624c905495ff13fc9f584e293334c44853400180024efc4cc400184e20002554c3b9078213fa000caa9133200043c486fb04de559400087890dee1b1cb5e95ff07ae4aec13286030b6e4a8a457c773115e5d024fac35513e92aa600095ff0f122664784930d0b6e051400c926d26460ae24d3c92908ba2b724a2ceab158602844a2499980022626aff96ce92832b641a58c2e91ab07a4ba047f188523eba389cce11acd11d67b688c287d325044a7833f127d0f8693483e0875730347a9439d81260ffa1cbcbb113fa0bd45c940018002141c3f8415fa53a0e62000c39707ba0eac0af8403072e00041eb867f0cfa16dc1ce83e90c6211d41b997bd27d2534c1dc91b50e1e0fe42034475806e118c4c443e980020f5c1cb815f073a100c2db930d11aa09bc4648017284a43aa1cec5b708060f5c33f867d06de21449868145002e2cb41f4863126e20e741dc83fd080d0fa6201864708061804a62415f82be4efc0004221839e2bfa0afc001072e0f5c33e930d002e540c8a78397000216dc98680172a0619f433f8271028a2cb41eb8037070221440df81c102be088431d9371077237ea110c0370442191cbdd8dfa84430fa41ee415f806e3d34110824702be00dcbcf85a52f7633da0afc3b90b9e0b740af42219eb6089c11090e888432b141af8be087d3140431983d7076e0ef43ba8aa90e265e7a1cbc001072e100c78084210c020e7613883dd0cfe19f4b0086370e6e444a1cbc001277e000413883d70cfe19f41ce863107d209bc23a931d13324c340a2924f002e2cb415c9371077a173c9b687a30af2090c1cb44758c7611d45db8ac306a62d921f4c67d0cfe09c41348381037e4c340a2801700322cb415c92ad26e2531c2e782dd0ec90e7600083d707ba19fc33e89a7073a5324473881d0b6e191cab884d107d1269e138800107ae0f7433f867d0702070498685b7002a0e74a6486470c0220343f996d8873b000433e867f04e2051459683d7134e0f721cbcf451e2e4c741238087072e21043e0839d1dce42aa596c5730571269e1ca979e88eb00dc31886370c7637ec1dc954308ea114a1d5c3ab0f2d26668df90fd044a3e9a4c8c99106aa266246ac8c9103a29ba2eac5d52ae10eaea128500847f10dca7f8c170669000611f83d7258200dcae8826f0eaa1e140008265039207047fc833511925a14789866918623b640d24001847e09bc12780372ba21e141eb83dd04b60eacaf380370cde338446a8d670002) (q (ReplayFast.packedGroup 6 0x15ec8f485af23cd15ee2d485ab23d50a2e935828a835315ec0d4447b88f62b641a78c3c961b588498b8c0c88f70d341ac8b18835311ec0d44941928234fc5998349161925064a08c5a827b31946308c6317f604f460f4855a4822154125913c98df30b41a18ad6987716ccac24b57a01a41a461d901a884f109c81e9067084a4182213cb5723ce109c90b4b57885610a48f04b0b9616302216cc2d906aa0d4c5ab428b85161692634c0ed019209ba5e9c5b52a552eceb3c84612ad90dce0f5837295e7173c1e54a7181c6256a4cfc99f1ef62d5a4eec33b06aa2eca4d0c9a1048e093488e8db7227d268643a8db7129f2f4c81f48759ffe092480e47eda27e021c81f4761844a441a2ffc02f1e9515fe7d98fa9082e3d52221c44312d111ee6618af284db0edc136437383d25472149c2931c9d095615282af20dd094e9df8253062201e41eb83dd09f61bcc23d825504a60c4403c85b725964c34a6b960d035a005c00c87610e1e4a64bd68f4507723bd42ff425584a60c34188807907ba0f5c27d86f308f609dc98680190b6e4b2c0d683ad09ca01e41b982712f5a283c7ab82552abe3dbc0338aa306ae29a223dc30d0de61bc418886d904ee19bc29d923909ca01e417085b725964c341b9801904e209bc8da97ad049e10c4229847b20963dac755907707c61fb42bf447b8a763a944ee43e9a8662722129c17704a64efa1cac2710ee9094e86c82530c6e18c43c282710cfa0e547ad831904d251cc1f4439587ae19f4129847b06320e5474f45ff941e06b459b8a8313725c545ea447b84a61e1433e82710c6218dc13483d724ce0fa6637850086e74c3415880151a9d094eaa7825284ab2c1c58f8b4927ba21d2129d3bf129e0f741eb825504a60c642808fe1077a0a1cbcf4253929e0c6412a86390c664fa412983d707ba4ad42e9979f261a005c28083b708f63bd212ac94f06320f7412a97cf0a0109561b982cf0b6e191c2ff890084a714ec4a7831907ba13941eb82e11a8e376428083bd076e4674265979f04a63ae4933908f04aa3fcc94883e884ab09544c88a7100ce3dac4ee4255a53a09544d08f6b00ce075c4ab49a198d226826ecc94f1a8e0f741eb82b1063218e431993e91fc214042b485d308f65e7a6a3c94f05c214ec1ee84e507ae14041db81050329253e97586390c660f5c185923907ba4c3415892cb002a005c6a78269255a3ad475b850123e60edc265894f1a8e4a445d68b6906922faa6a3cea518d237641a4845d1a8d376622e8dd8929f3e4c752893f129e0d2449c4f93932e257c1a489d69d6b1e341b783dd07ae10d428083bd076e3ad275bc3d707ba18e400a8d4f0c661e341b78501077a3adc3ba4ea59ed63e4c7554d4f9a9e132c75252eb86161e341b783dd07ae536c33e9601186317fc618880c830b1b4c0c24abd86b20d0455e4a67ac5a299a972c49723154b86a0f92e11b9d1cd63b787349eaf0adc7ab49a1932e268419f89d69387116423189c2a5c3507c2a98b569eaf283cbad40ff827251f407f4133a94e1074099448d891a3d5a868c4310a7215a2826c3d724ce000274fc37325c1117e22f8e9e893f139424f463f806e18fa711c30d283134d621190d0987709248264699860e388a303cd351875034e06994148783199c1e0423b8bfe1a620c6c36f03190336066823a84c7181c131476b8ea654e2003c76b000d1c863b78720829b16540a6487b8b9221ea970c7852f79468e18291a2a5471574bce4e9183ce3a4276bc2a72f0d339e1b58ce696a70e14975465989e619620b0c2e102c1193e5a995488c9b193432787e882ef4b8caa7817707b916362c684651dad3e9e335869f8776474222fc3072c390eee1dd80ce82ef16dc22f92a325ca09dc1b780d702ee1e1c4988ecd0e7e063494c827325c64b8222fd2e52a9e16dc13b836f277e035c2198ecf02ee18d43c387370a021dd47d38273028a4b7c12e818504c20f5c265869f0562117c97ad0a71d56088c83b4177a5ca3b3c0bb86d106be2732767d50b1d9d4b962db827701ae4b9495192f10c0219043c3873f25320ee49d852f1886a0f3422752e581ae10c49d052e1886a3bd4980801700423c6471292bb8ba60f5a95cc3092edd4abea4a8500a10f071c0e79086a5475834ad646d1a5e211943685297833a066c7ec46d18da24bc234fc6350c7a1cdc34f41778b6e09dc0f7836f0a02035c0a2820125c6553c0d6832b13d605dc00b84310ac6157c9d4814725e6121c1eb84d12f660df494b92df08be429c7b586b7844e3aaa22fc9db025a117c18486b720594a5e94e92df1d9e17747559296a53b31d45b88a272e9a259a898d031048e44c294bc46512bd2d7e1a18b5ea52339ac0718f6aa50f4fec0d54b0b86b22bc41a08b0a9a6b0d341a0835b1a6949c63aa838081ff03fc2715203a44a4652823d28d0a01035e823920304ee411c9ce93bf0a0249c499480d707ad49c6322878706de3bb40f7813126d609cc9958ed924e224c491681ab09c60efc9fd5271abca467438e40d781ae1402587cb0f2ced49a62328928a4a3028c4af52338c0656c49f0522181462d92823d04725c64366aa783dca08f411c9df94c11dda19142db92e32a9e567c94c83d704ee0dbc3c3830b24421cfa194c3290765268e86c846308c225924c7c98f1345488639c87371862) (ReplayFast.packedGroup 6 0x24a4148921708ca2b6ca078ae489872b642618ade898b0c0c1bc44c3806e2b94148921708b62b6c56e83cf019614f491b8ae2866f1bdc34086c50d8e5e7a0dbc6bf0e0611aca2f886b10da21cc44781b725d90a46148833715c90a4656c9269006e2b94261845b15ba032c1db93a9242e2b6cafe8ae315be14f414844c3a1e62b84325865f0cd62b94567836d0efa485c2328adb1252032c4f084c315ce2adc35f85dd06125abc70485f3119a23141d6886f111a57f4a2f850d15c5130e56f84f503ce1d5456c921715b60cdc572846508b624a456e80cb098605ac5748d1929ea0a4444095e3275221b41d68ae1279a411456944c3866e2b94232892908b62b743be921715b62b643ae8ad10986131429d93bf2d3d131655b82fd019613d40f3857d052222049d487d715c2050c77b44c3956e2b4417e8ed101962ba468c959105224ea45704337806e197c4d3429187da2b8c335872507e20f7c4f081e70196197c572877d09ea15f443e8871278a2b54148807300e203ac19b429187da2b8c32f8ae50efa19ac333866307e243d439283df13c2079c3ae839f07422b7c2d284f50afa21f443893c515aa0a44011807127720cd21e7d21715b613141f68ae3079e3a44572877d08ca24a4b708cb513c20eb457081e709de15f4261846b15bd0f3e90b8adb07de0e84216842f0d3e007c1e783cd08aa5b84a19920126f224a42328ae5281e4a9c574878d15ae0cfc0d48bf715a90f3e90b8adb07421a7c00f8adf13c213d482c920d079e5b8449480e300ea3f021e7c3cf1f82482c071867923c1131690b8adb2eee113c49483ad03d2119456c8ae50fe60edc7488ae1079a0f3c56f940f09ce2ba4ba0888110da4f3456989e1028652e426484c515ce1ae42348789194e2c048e64e91a42e278401b89a715b2490401b89a70cbe24a40f48ad915b6139455b8067251e113c1ef83ed15c63a4457084fb15ce2b7c3bc83090a7a23840829481110221f456b8ed10fae21c4ae993c515a638cc56a4e9195b200dc4d38adb251e197c4948ab700ce4a44573940f1d222ba2948cad915b65b3c31c857707ad4a3e55b84e50cbe00dc49483ad076e0ee457081431e2a5aa45738ad70f16329cb67859f0b2a094c93652819c3e5a6a920d241280a2b82920c3d5156e197c01b8929075a3c5457396cf04a61bea66ec53b0cbe49041f6843519ba1fcc1cf801aa4832b8c29e8adea42f118423191e195ca00dc49451b5820a356a0c6c9310319436601b95a0a11f1df4a83507789f2079cb9a8164a0c300dcb17504b83e213447f64f27ac2a10dc94783b29adb07c49634bb7806e2eca5c3c03710c60c0c6b649af935e2edc50182f9170d3abe853964c846f17c411b4049805e0122740c7a30869293e01b8a4f0dad2aa61bb826e90a7079c0b187d7110215f4ba0877d17e5204e17e944a90231b24757476b8b5e2044409880f2536163c45d86250ddf175c35745d580fa01922bcc6a52b4a53d2244c6750eea12221e4c2a71d010dc612c8c4728110cb617083750b6e180c42993bf25c64c34aa780170032051c1e480370cc2094c377878906220c34bda96b506e25b6c31185790baa0cb49bd86470ed607642cd84e5003207ccb47853b168a2aa4a058ea517911dae269805a8ddf16dc301885325c64efc158930d002e051c1e48375006e094c33096f30cfe09a49bd82590dde1dac31d8579262e1d9c0de8205147239ac6298b2b06a635623b5c853277e4c3400b8147079209a412c876b0ddf548c0bd86ef06311dae1e4826925c600dc1298c0c87934c3400b8019002a4efc15892e310a616dc1e493bf261a005c0a382b10b6e3c9c98b81c9037a5a4a1e4c1471e4e4c5c0e487112a565bcc301837504a609dc12e837d1d9a0ecc3ba84310ed60f242c6500d8ac606b27ffcc5708ca256210cc2cf043107760ee80a3033d3f860828bc09f87141c7e14da78ea656a26c9c7791fc12c466d38d928e3b2c44589460b8c160902097c1ed035604bc098871c9fe75144a334fe18efa320a7ded3172de615aa209c56f08262ed2477c78326de23bc7874fb78c8618046714ea989f63fb21dfc501077e141a19bc33700453616a748f271f792c8e0f6975485b30b646c2835f164505562e5962880b7016c0aa4dcd9d524a02696c6791da931bea918512986737fc6e7861f1b992c76acd8c489623116c6198c0916220cec58e4c09868e0d4c6964b0baade53a4722411187ae0f742808a45077e0442578caf1161631bc6044c4d80525262522c5012bd6141a36bc03714891a56a468c4c8b9f065c81f45338f46159c266853289af135c2e786950dad1c76a32871c9f2711646ea4f7b8ad20fd42b74e479bea0992424ce4728c60f2a247c48f1f5515fe7db857e85130a244244c41812e3104b944f578e223c3a7a2cac116621774597441f883e370a295c52b1ed93ae6a1e928c9a33153c2a68ae896bf01740114b5b9a32116c6924abd96b62af45af8ab69b035514a8285689adf35bc22d8d809d6f35ac22d8d769d6b116c5cd4e4fa31e5d748554dd98b6e54aa6a7cd4f049a40f26a7c24d204241047f881a72029351e04b83fc988314bc1ff4c3398822b7419e8c329a7f46fc24c91a8864f0254083832726e52be6a828af899870984b074c618ece138a62dcb2f08c22c9a61ecef10af7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x329c04d949301d2329c040803701b208042d38b8707ea293c66e8a61165a340442a86791b060d246984d01831600dc06c8afd1a0235fc24c867920d134061249008965b062c6808afd165a41aa680cedd207d338601b954a99bb00dc75b8a61860629825cac43d170d2dfe039807101d603a41708757004609bc01b975f256e3372286c27105c203ac074807100e62dfc95b8cad0a1a2e543ab8022972b2dfc137807104e203ac95b8cad0a1a00dcbaf80e9172a33760c18477065d32b617087831e7654b25cac2e1172a2776137943313b92dfe1708b9516fd300e2ca8576972b0f4437d4b7f85c209bc5ca823500e601c407580e916fe50ccaff85e313bb00dc4ee4be388b628124eecbe313ba3a8a5f1d31f178103362d292fd01992e56137827105c203ac074807100e60b8c286974715761d6c3628be28a1b053c601850d06aa27fa286c2e30a92300c2a68037029e03ac02f84f50a1a2e540a088530692044c08d8ba5270a2afa55dc27101d603a40388073006e05ac6be941b18ce008c08082b88a1b09c407580e900e20bb41a98abb06aa14346be914f111d329e7bd94ad0add320639783628e2710dc3894c67a67a29e210cc75b0ea611b410c42cb8ea60b2c1494c2b8f062e3a5adc14303b6151c261811b2749228667092628f530f9c0ca83051bf5178e0108017047238920d3c1a71f0a451401b954f200e451c33c842325c60934ae141a781b22d6c8738043034e080c89a802b228a170c11285ad00d61ea43d892471142383c2f182bb0db20c5c3cb9124834f2d6c8738c2b056e449415a91192292069c8a24c2ba10a45248a2802916b6439c02180d9044a01ac3d8884125c644d4603c4b11b952d6e80392e3226a2d6c9cc9085032e45246db911917ef0ac41638f3296b7401c9719135224a2d6c842819705524514842815b0b5a3a34258914896b744940a29149228a451c39782270dc209345b98f4916e12c060cb829095d33d6c9904ae18c064de407681f104dd2b5e2da842f0c8520962da83a8846b1b2cba3406f846a20940378ad704a22b84148901f032e01fc8504ad795ae2b8611a93bf203e09348c34ad7846a2094508915c80df461411a927d1f3209bc1019167104a01bc337800104b24efc88f901f1ce2461a037c82522ba08d493e8f99044e080c8b385ad08e64efc13b901f2142461c06c815b084601ba2d0c399016620ea11ac23525c6459a11ac82522ba08d47cc8ae115b6461c80f8423046a3e6456b80e30b412b5e11a8f99203e2b6c8c38045008645ac8779267049e340c623911e846b407c56d9187104a457401a8ae9049a461411a867904022dbc512859104460c0c8778c4904ce4f0a11ad01f15b6461c11a824d15d200d4412933100ea013c16b915d04ee19541289328846b46145808adb230e16a45748035203e108c412915d25c608048b3859115ae20dc92d8b5b21de4f0c1b8824f046a447a5adc2230cf22dba580cadb230e209480f915d04964b8c88f9167188e43bc2e182230cf23b92574c0370cde2b6c8c3901f084620948ae85770b72459c8c2802f266243bc111925495cf038c6964ae5a5c60002571c4cb1ac12b86113918495b720940a282b8904b209480f8adb048e4c3488f8adf802e0cb256dcadb056e4284412901f032e553c56f8b2305212b7e412901f15be4b8c129895895bf553c0718f98865b0cb49564adba77e20969cc90a115b620947cc9187203e108c126819715be459c2d88049117e002c0448087106e45bc88f92471c3a50248779185049e08944ec4adf84062b6e4128f99230e0a7415b90a1203e2b6c8b38ae115be45ea570d01f230e09342118f250ffa0f348c2916b0cf2038c4278ebf22de10b48c04adf832e2b76126802902ba038c72a87bd0f721f3c3d5963902452b6e15b90a1203e065c8c3824d104a3e642d88423117e21043e08e5495b305742538e8c904b461c412824d203d209693e8825230d2b5e9d690a0904b0adc85092e322ce46142d4901f08462094455883f2759209615b90a1006a407c0cb91851d92080414885932a46209456a82431bea1eec78c4ad593d601e2412cd35223d1ffe10b8f5b28511eee0748e0c8167021c3ff87bb25364bec059834b11d920063c6831a86c7386c18f8801104a0d8a2ffc399117e17fa569c03115a300bc7f54acf9e8600842e249e18b6219e4a2149a798ce341c85843afa84a499c1d742fb85f6269c6038c2a934f23e41838cbc92532c8c447c1ed00e6413a0e5c31b29aa0c620e1c1cb038502ae18f80aa8e0f106c383488d9bd214043c9487392ea3cf4489486b9c4a09ca409cf090e751d66a4493ef11d90cde3c483368d8f494462f46b98eaa2142333c1c902f6391a164c2c90eb1198e0d68ff30521137633c8628817f0e2405f43a389ba0e8a286c1ed14a2347427a81e7006e34943be805f00e601c413880e927f62e8c0ec813f0cc64b8c2864663974629446808c0327a61312286ca5109ea079c01b8d250efa118468a850d0fae22042be8b5b0a7614f421a83ed1a411436a258813061232b4b588d26898705c49ae43cf806e01f2148c50d15ca118456d83cf052224a21e7c50d08ca2b92148cad90a1a2b94261829108b62b741e780cb246e3202286c03705222b6490b89a715b633741e744c98d1603d496844c38986) (ReplayFast.packedGroup 6 0xae408981670dad052e404826f0df60f44a19927d26d21b2c7848d65006e5d7c04d954f1e264b8c25f8eae825b08d49b4409b85c2026c404809b05c203ac98981830136099c17080eb00e201cc01b812d1562289c55a834914be38f41c087510eaa0cd4392977708b62a5a096c29b0306026c133836f05c203ac074807100e600dc17f82f3025a2acc5288a3f1c66052c01183a5155628a42ee83810eaa13b4110845b153108861b2845507a20f12096c1830136099c1b782e101d603a40388073006e04b45088655144a38cc0a586d708c20884509412d813603ac17083810eaa1d443b7829b05e6060c133807100e600dc0968a2b149a194c30f85dd069219ec52088b11c7a0cd495582310e4a4f9cbbb8a48825b0a6c04d836f05c203ac074807100e60d7c1a4812d251a0e94973412d813603ac17f818306de03a40388073025a38f471981d913c648f4aac89ea825b026c0c1803714ba296c2ee84ed025a14043529212874b026c133836f05c203ac72d83d10ca10a6e0c1809b04ce03ac0388073141a00dc50489f705c20e043a88755069227f471e83350e4a14320c1c09b05c203ac038807305360c2417a818326260e94133836f05c203ac074803707021d443aa83f5175e2e4c0a584611752116c1108baa87eb00dc71e8e33066a2e7c39297771d690e96075809b05360c24180818306de03a40388073170238f43af829b061203ac170809b06024c4c5c88a1106be2ae20c1c09b053613e4170965307ea0a6c184809b01d603a4038807300be21540c1834916d1060e02f807300e203a4075809b05360c241fa885505c200dc1a483810caa2adc3a98183074a153416e8113027e214a42ac36f006e2b349fd81d9250e0e9409f853b0226214a1fac29b0612026c1709653068e0d2c5b9429b85360fd442a834311f121561fa829b10aa0d1c5b8485585c2026cb29829b07ea0c74133836f01d603a40388073006e0bc442a888b1a4e052c2308dcf0442116c6f1488b85360d2c1fa4855868e320a1fac09b006e0fd47018bf105e227fa1fac29b01360dbc17080eb01d201c403983f511f21e5cb978bb11c7a076409f815310aa4c4c5c848558232076c02f8f8b02c61f5c4408ee287eb026c1b782e101d603a4038807307ea0bc45d88e3d07021d443aa846106662f6422d81070d3e2f7a1fac2e10136594c14d88d707ea0d7c32a43f581360b84b29829b031638cc4cf8c3884430d94110414b80422dd40a5888b28b61d4c82a4221804647441f8822123f90a6e04d82e101d603a402f803705360fd4b9782f110aa27fe6a88e331a45215604d829b00be03a407582e107ea5cbc178836f00e201cc4ff8b0910a20e943a88755020221524ffc09b0536017c07480eb05c20fd4b9782f100e201cc7198b1510a2060c3a8875516ea215246bcd531c66349a42ac02308c2116c42a977723a253fc6a148559a2e38cc6a443f5806e2ec4565971727ca27ac289853b022604fc7bb88528537026c170829b16e22b2cb8b833f86922fd214dc31d01360b84038807303060a6c32a8291067e455214dc2e12ca60c7414d915506920b841788d27067f12fcbb6429b863a267a0c1c09b04ce1c8c9e1417f83b656ea04dc09b07ea05fc42a8309030600dc6b7417f87ea2154039807101d203ac04d829b02fe4adc01b8eb329461154b6e85d311ae4fec785942d067d235e63e83472c3521560c1807300e203a4075809b053605fc42a89e5068e31f242ac0eb013629bc14d807100e64fec46480e929460764623923d006e3acc42a818319c12156a17833e87eb026c1fa807300e203a4075829b02fe31f419d89fe8ca3235c75c43f583ce0a6c01b975f01363acc0c18bc30eee01cc03880e901d605fc1b488c910aa04fc91e815304422ef435f8a531ace0fd41f88bbf177205cc384865125ae224443784452971294e04d8037149f11847594855813601c403980eb01d2528c0ec818114de2324170957d04de215490894e490ab01cc03880e901d6026c14d817f0306528c0ec8181177e1c249fd8abf00be2ef47c58b5b1889060e04d807300e20a6c63e80eb01d20cec0bfc17f03062ec45d2830713f9060e537803711920a0c71e885482ff29bc46494a3060a0a0c0c18023020214440bf8e38830729bc4648283006e060c42ad75f065d0c161828303061234ca182ca5f060a294a14dc09b006e3acc19f829b013609bc01b8eb300e60b844648a6f16ea3e9c3abc45b13f51c4e759833f88c2359a14dc09b119229bc03982e116ea01c4011875705361c4c5fa833f17611d5e3ab826e867f0cfc5e1471380e60b8404d88c914de2dd4038802305361c4c5e288c914de09bc63e875706922e923abc5e304720a0c3b1875d2b011c4e04d829b234631f2286d77717c50a6e04d8a6f02d600dca0d809b14de05ac03982e111922dd4038802301325ddcaa792e30e25026e17080eb01d201c401b827101361e0c11a86fd05c65d1c0b586c5195a2aeca0d81071bee0a6a04dc07300e203a4075850d013609bc42a927d04e20b84aa792e304021bec2ca83d109f6532ca198a4f01321d5a527c2e10046388c08092f50a91215604d82e1006e57fca0d409b81364da23abc437170d026e17080372ebe09bc5bf807300e203ac07487570046143437d83d107a613eca19954f172a)) (q (ReplayFast.packedGroup 6 0x4403c927d00e608042d382b12732099c971809b0e4a02d494a9309025a253c2118edc825b107420d8fe9025a4d1c3ee40b5816a20dc41e880f112a04e4124824d01d6400a09cc12d048e422c8ab8197134104b643a900f1fd241ac18f83c881d709241268fd5202221d44d084b107921a2c09d40b5816a253c9d68fe904923f5205ac24d294e3b7204dc037010a4b8c21b83d12bc63e749719051010a0f44af18437002201e493e83111eb6099c04d805f006e03ac6ef87770bba02d2075cc991b6a3444104822926ee1a3a05ac4e5045e1fe446580b51a1a116c68840e9a1ba04f2060c0371525021600880851eb649f2042c01100f249f41888085290e49f4008807906de03ac074807100e603040968135a29e04d2096d27d010a030400880790622099c97183d524ce0df41b780eb01d201cc01b888f0cc60a449ac812d02aa08042ca948f0a4a081447296f681834b8c0088079010a49f418883d5076e2edc21b9399006e004403c826725c60f540aa83b706fa0dbc07580e92c9a239428884d70fc90216008807924fa0c4497183d506fa099c1b780eb01d201c4039803727320804158888f0b2604e4667900b0e4a02147398241012a10dc46796f32a0a00847de80c10b8a482c24591c68273004403c927d062237a4008807900e608042c9939924fa0c4497183d506de03ac0748071006e0edc09c97d103b21364b379673247504e6971801100f249f4188843720a22ed2096c43720a2307c5fd820916c9041e2b982c8810b1da46338e3d1bee530a008d54f0021008e3008ad680234b8c06c807300e203a4075809b025a5a140428107202604e4810902d205e19e47f783830b8607e42d68e31006e004481883d10d16408c4239025027e400404c8725276a008ca199363020239acb26413f8be24a4ca6f4139a04240b481786791fde07e4718927d053a004481883d10d16408c423902502723f6408091d91e2504e62d693ad09622d4c41e86150f3d021604d808504e25a14083812d01d603a4038807324fa0ae40808023010204e46a79192827349f408382b900e608042d3827101d603a406c802f073221043e080ad031604d2042c09b020e04b4038807301d603a404281390102008c044813f02020ae493e413fa95e3b4a09cd685006e03641169193232208e409c80af0f721f0442c88ad08ce38a47298581087e46242f4871f176e0264392977d04ce2c7209cc2ad2d0a00b485181010d62318a042d68501b20214116919322b244848c8820d1a69021601b80d90006020404480850106021c74c912d21ca3a5c0d39121225e16b42e183991b7a19e426e883925de17a42f685eb1132078421f97d10046177c0ec941d0ef204fc3248d1f25ad041e096809b01d603a4038807301b204e41e88f1f2a9e07dc1108f130462020401181071c62021c74c4231ad0a08c411c822d205a19e48174239a32619e48c84231ad0a0044116919322424644878918d0af6465469a85c30dbe4f52116d31b196500468168fef2052408475890310b86129400841f7827203ac03881f7045a114cbbb927104dd08b639183ca83ef01cc03880e901d6026c1388107004604e478f954f086e0f440969425076e07dc843822d047209bca0482b504024c4c404888f08261e4a116c27101d603a46018f0c83ef076471e81f7284a2bcc16e41f79e1a3a2c2cd869709be0f2a09cc09b01d603a40388073006e04e411081f71e02100c5e98f1083ef04e4096809b00e201ccaa781f6844352bc04c92e683ef03ac07480d904e2080497183fb020e169c0118081013210dc0fb902d204640bc7f78f05204907de01b80d9044207dc8cc919124924682110d193215e065c57e41f78cf209346314139aa9e04e20b3c03716dd04e604d81392d0a100c3fe4139825a026c7898139225a43e48169199237a07dc1c285c90be246fc0b3872f0b5e228c8d288430d12229c8d484bb090904e604d8f1301d203ac096807100e604e48118e31200240bc7f785c1020e16a433c802329be020445188ab114a496c421883f113208dc45385df063a13b425f90291fb20f4c9d690208273026c78980d901d203ac03982211d3244bc89181070cf2213c75f9125225608b409c9080845b026c01b80d90226065c4478dbd167a10b4890422181363c4c06c80e901d604b40398087045a466c76f90fb070a012c0838221015e399c3db8843114e12ec09c90af01ee12148d54139856a04e2110c02f005a464c11090ae845b021c2d486791a6a228c45588a524b6210c3df883f11324bec05794a7063a00b425f9071214a428c2e188a707a6177c27690a884430ad410141838be213720b3d2d51ca646fa096d47501d601c401b812d2ebe0964623952114f2188c1c093c305a20b543a885992b6e09ea096c12d00e203ac95b9475013603a403993692a9e3c4c0b392e3087a10dc103928d18f6060c2cb93cb07a9081e08382d11d4e008a0c1c45507e20fbc1e885d3051e1e4c2d241678136553c789812d00e24adc103805f006e059cb428bb716ca318c6329619196a55d411641678136553c7898071256e03a401b8f1f08aa2eca0a5c21d0b363c32096cc03101203aca3a8207013603a402f803704de5d7c096927d2a9e4da437d8f091e261b2c27283d109f63594a1994cb13ba08a43fd87db0296) (q (ReplayFast.packedGroup 6 0x1b3c8e645258b6218a21ddc0150775148e17a947a8a2f589c7dd45118b5644a2094c9f50251143638185410a2d142e01b80e124d64d6c3204505998e390c22e8e3a89c7079c27a974089bf25141489221127113662308f9289ab118422c8b468783116c69c40e1aa9e03841bacadf261903860708064846700241338f30826b118496240e1826a03840a3413589aa0dd412e8f350e2204d430193330b6e53620a8c45b19f104d626a82671e6a553c9dc81cb0e22096412e8375026a180c2db93bf25c60514ad38233262e23242d281510f46091426c85050782515a26ccf1b0a0105460a88767239e0f5a26acae10c0600247984245a52e40ac0cb90aa82a31d9cb5a8504826b180c0f681512916091453a824127c24de474981d9002e00749839427260655648cf828309aa04d2122c24503da180ca1f424582a2099c39c8a17001201e4ab2415182a207b4301864525e653a4a1f80c903da03b4218800908a63cb4918850709fe3a1c0a38b45102200cc637415183da0544301937b01d9054600492190c0613fc26b81ed003a031c0a8824489af002403d44c1aca609ba25fc9af1ace5c043ef43f5906e529a023c009006e365c02383c500f10f0e31e92990ee905a62fe866c808f011c004827102d20544393416982d20fd402380370012365c3dd86c9001200dc9188f2d0786138c94483c70b324bfc60b43c38a46121c797859b0b3e1654aff8f29086d05a6023800902d20f0c6ee848b8012141a0b4c009006e365c02f83c5006e5164ae48d5711921de40f28379105a1f5c68281411c3205a21fac0091e49011e0238009091600dcae483f51aad122e00480372b92011c170846706122024a2c4467801241821fac3032c5d011e004803707ea355c02f95c903ca2c440238413a5ee4f021fac0370012365c1e2c1f106de00242bb954f0e4e3cb497185931a990e961488d190aaa31da1b2c5b51a5d0cb632f96d104a618e4319842f08665ad4978974e85ab24542328a7a84eb1244869400b85aa4b8c00590e304f609d47ba832d20fa438411283dd19510cb61b8908d0016438c97190c10b623fac125828e85ab43841b2800b21c64b8c860841b09ca09d47ba82d520fa0dc419643658016438c1b290c90bde4b8c860841b074a16c426e90e0874b4b8c56890c086cb438400590e325c6430420d85b104ea3dd445f883b2536139433c82d520fa3874846824929bd0cb6124908c85ab010c01585b11bfa08942e1883724aa3b0c75d850b248e19dc0f1953b1c1d0b469fc94e1117d0b262d682d080173fac87082751eea038c16a92e3218200ac6fe88410f82002c858930d002e0cb41b2400b85aa4b8c86082751eea16b407182272a8e3b0c83e800b06e20b2470843659b46423216ac5b725c6430413d84030822190c30090c885a33b0c0058c1484f70b4487182d5211a17c497190c10b6209d47ba802b0cde106c13d42d5a5c6430413a8f7521c20b44871802b05aa19bc1b8907d24aa10a47f542d5a1c209d47ba822520fa0b4487182751eea19bc9718371218242347388fea85a309d47ba803705a243841138225216241f497183711fd6094c84680e3048e2562168cfeb21c219bc168907d0b863b9497190c085a309d47ba80e3006e0dc449c82c9848e423213ad0e1006a4c34871867904e90a3e56984290b4109d61478035261a438c13a8c57049a3faa13ad2e3218215dc2c9828f21c200d498690e30b5239bc004827304ee106c7f58ad304ea0e64846883910760dc412e8899253641f474485c30446177c85886d906f63c64126914313a2090c86e97270d3e061cb7390c8851f00d498690e325c6430420d90e10cde4b8c86085770b260a3c846837120fa170c14d90b104462b4c73f429b806e3c64120826900f10a3e01a930d21c643842d4866f25c609d4860427b849218a213ac5f11fd62b4c125862884c74d8c3154239808a527ca4142318cbe15d2116d16323d20f2485e4229a51a3c8ca1242218c92318210cc577000108364c889688417082c90191ba8417082c8d38499231d082e9128495231508169428f0683ef314456541cd839a28345d182f517e907360e68d9d1569073618482f314a1069e0d188512e5a1d5443541a384ee09bc3308264834306840d181a7039a00249188f2d04e213020e6c2752bc9069e01b82712bc9060e0cd813f895a00c4351413d9bea069209cc60704161c7c334834906aa32ba060ccf708c611644ae40af889e098c228409ba3aa47ac24e90be810b5b1c2ef40838b6a0f72039c5b30d6901c601b8fb680230b3c10c826706310026aa792e3002201e4133807100e6017c04284e507a21ffc9cc820124fa0ac444785a7053a3d6c188809b05220024392843720a20302004c0d902720024041901d201e3fa4835906701ea0c7c0e687dc8107065c20e846f2115002601b80d9001210a401781970326063c1cc8837108220ec40787c1016602bc08b9089211a41fc04187990cf2335c5124009870604f47eb8fe71fa63f547f5868b0b86106c004413d806204f49849011030641a209ec0310e5e12c4ba98b57107a20ec44a929b0d6a162409dc6790c4d04e60968139202a3f6c8019033207a410407a868b0be20c7c1c288168273065c86090bd20e6420c85990910e5e170c2118385262904b62e790be8137) (ReplayFast.packedGroup 6 0x435c84f90df217e1a2c36f94cf258600bc7f440b3a99e58f2001c2b7001616bc07e8117085200bc39784210006057c2c04003856e002c07e8117005e10a42d78399053a0adc005872f071e03f408b8241005e10a421085af05c220f441d889501661abc36c80030cf20e4c9fb8a451d55000e33c829d056e002c397838f01fa045c12083930006183c1f596c51d561284575826287d7504c00542418b5e1ad499f88d2822f03f415b800b0e5e108420d811713c23f9a08bc003056e0a74005842105623f5c07e841b0ca23f5404c860d07261cbc2d7860f1cd612941318fe3022e1604455883f117e3d2cb6294330481045e15b86791fcd03f615b80fd25c63f6a07ed2e3088213941c78003056e002c39784210b5e183c158829d212242f4211867907d6160404c88a3115622b4454880f0f7e2254357857b0a7603f485996c51ed2009c0718e5508ce526408b81930a461e6207ec5af0cf2160445488950d5e1b6c36e86b5114607e472c83850b8246942f585ed1122219c25a80fd0b0d15ee21e81ad0e8642ec5a04511a6021c94b79943688830adc97190bd056e183c005872f25c6110485c82b121220e3c0018421053a144445d88bd24b6217494d8e1b2106183404c86790b02100c6fc951f216e2394a4d44a18cf24222233c0e3004e1ec43e092a500d111060d68743094642ec5a843a9aa3e5bcc980438f80060adc005872f084216bc158829d0b121a2c7eb84230c5a22ac45487bf107e2254220858311a6424401e85b9071e426436f909c871f0ea41c78f652136067472a44418b12108415b800b0b5e1cbc158868b1fae108c31688ab0f7e000c2209091007a16e4792838f213612840ce90991caa0f4c7b244418b12108415b800b0b5e1cbc158868b1fae108c220862c80070adc005872f084216bc30782b125c6510400185890d1618b47eb9091088322ac017883f0731000e15b860f25c65104005872f084216bc14e80030d6a230445e883f253618b42f78fdf11a642d2001c2b70c1e4b8ca20800b0e5e10842d7844100063f7ca53883b2536160433c90c48007110415b800b0c1e1cbc97194410af60adc005872f084217bc30792e328820a742338e63000600bc7f34441856e002c307872f25c6510421085af05623f6c84890b5249607e41c385ef109a11048d288ab216616ec3df94911ed25b1457491010b8642f22bdc53b095610ec0d687432b7e2d021f5d0910ca2420a001c3830d1607e439785af0bde38b43b591a5114622a42de85bf24ca225435a86af09321b742ec85d70af6000c002925d07d64fb41b583232b4655e2233c2b700161cbc21085af0562425484e909108ce17bc26e84a5005618bc84c8f652d8a424a328c72f0b5e17c447688a30c2f496c407868b1e71119e4f0909088430adc12692e31fb6093415b800b056210843458fd688430adc12682b11fae10841b892e3056e002c397824d0b5e183c14e81f90c2e00ac32884671fa608946b4857b049e1c94a2046698d6a4cfc4684651856e09347f34617849a185c15b8fe68c2f10841b892e3056e002c397824d05620a747a58fd3006a15dc2e185930b2a185c00e84d71e31185e13882432de6185c735943b0902121c32487bb2285185e0fc83830b5e1ad445d88c10fd2161c41f8617000a230a210c2b708411886295827288cf0e0c2d786210c2637f441b883d0fd222543774421849209347ea43c1856e41b4137830b06710e367b98f971fa236dc7d940e9824a4b8c133830b062207c4197808306fa0dbc00483dd09ca0f5c01b80ed018e03141e0859913960ef4b0a838d20a203a21e0c3cb01821344793418d806e1d3a092c0370e9e099c1b781f1010606341e0812505624b8c61e9399080610dc39280b4824b4e64971803703fe49f40fe83170b2216549dc8019024a5d6428394392c690f069cc92e3031a100c041826706220c3c0ff81fd281230f42ca8019052e02d2197d06103e200249cc8b2304ce0f6c01b90d9065e0f0422d865087b7502407693b905620314a6143c188ce07c477592e306fa020c2f395050e7a392c828961526fd0cbe0418037065e0f045f095571f390f06197826716f60db401b8bdd21d22814170877106b60d245c48bab06220c2ca1a91f317be2e6c380827927650cbe562842101060d1ca828baa8107011c04183c127322c8c9dc80e1277e0ac419789408783020c01b874f01c24ee498293991646020c01b9457068e0f0469e418d806e365a041d39903e200241be8267006e0dbc0c694c12bba020c1b78eed25c64efc2db83d707ba0c2c6188642831b002459181f101da03149dc8267006e0dbc97193bf0b6e0f5c1888f3f24ce0f6c21a8ef50c02063432043db9e7e00241eb8615148a140478d84d1288e4342041c00901da031c01b816901061bc427d880d1fda57b4794408381060f6c79494ab1019198e955881919fd1946564835f17e518ce6848e331a79095e0a082090172019c46e87c50f86206c95582c50e9a095a060cbb3006e0302314c0f50d1655aa2a3c561021d05362cf814c898b079426244c38a8e130a311c6cf2be9185600483dc8c1700245c14607801229622fec60b278d138e2a684e285971d8c16545e980aa2a6a2e7c0092d2d16860048eea81c300dc0704597aa222bfa003c5cb000d15ee2d4905a8aeb)))) (q (q (ReplayFast.packedGroup 6 0x3e407e8247052247cc1238087185e0c7c56d8f951f2216ac09940fd9eaa3d446db8f5e81f33e0c7c78db71efd03760cb835f1eaa3d447af84b10d16045a059c2b10006012caa7837525c6065c7aa8f511e9e3d7c18f8c07268e0f22042c271006e3cfc2858b2301f2506c79580851ede467ca2396fb01ba5ecc186878e810b0a440428b170f463e0c7a78f8f1efe22d47c4408585222c5c123871f1eaa3d4438a8f5e80970adc2db804b01664c3400b80fd06560214971825302be1914b728d8682bf0adc2db804b01664c3400a8375038606b4195808502be567c3d18f2b1485057e02582b7035a1ce439b85b701664c3400b80fd277a006400a837503860cac04292e304a618c4480867d1e564fa4b5a87670912099427e8da90816324207ec6011e8250ac32340b3856e012c04292e30b6e000c1588375261a005400c81ad0abe40340e1832b016619f433f85c523e640342018253031603f46948e6481fb0c4407e85071cca386489c8247207103f614e83110a0e386447291712aa102cea74864104e609dc7368664810b012c02f82b71645012e971804b04a60dd401b80b30b6e3bb40388083261a005431f805f056e09c4a0d8f2b233e00dc2db86430c023bb403883d707ba101c87e8a0f2c95012e05992e30b6e0dd4025930d002a0214acf805f04e20494a0d8f2b233e03f2042c5b725c6012c158837505160212025c375016616dc158803704c609040258e6481674b8c059803704a618ec732801106be03a653f8bd081674b8c986801506ea017c2db82b101663cfc07480f92552506c1378f2b0c2a0f5c91c85d3061a057c87e83cb031e169431a95bc831f167c9798da70785057e9038614822f30ecba940e98b6e02cc15883750516017c07c962081bb3cfca0d831901d20874b4692a329d102ce15892e306ea16dc1458253010b399412980b300970d1c008d6a71259000e15882b7053a002c008831100f2000c2db8375010a3f9c84e8f712112009c0258087048e43142fd86170f6e074486d80dd217a00f444f40dd8b663842042c01100060dd42db831100f20c3436c82b700160ac414e85ab010a3d947a58f630d16021c123831f25c63da4017811704a64b0c20e8133094a3dac6598193031e0cc406e8cf319ae295208bc29d05c200dc1458c19185a285461b81412c865a8a042c01100060dd42db82b700160ac40428fd71faa1a2c18f92e31c4e1b64005829d1fb60094b1e8fe5094a39ac7f1833104764ccc79f80b384a60902042c2b7001616ac008800306ea16dc1888079061a1b6402580b3261a005401e826f049e1d14074825304ee39943378d69022e057c20885ff130a02120afc5bb0b8208741e39074822f091c84140e984e200dc79f941b043a3caca608e8129d1012e001804b000616dc0088311061a4c341ba826f01d23db400b95252d1a10c4aa2968f2c4103a61388601062201e412980371e7e3ca495d941a81670adc00192e3001616ac85a837501d24212025c42f0ff9000e97182b70016000c158909f0d16004418880791ee60c3436c829d217e02cc3798fe904de093c85f8f7321be4e8c07182770a624ee4591907b1dde2c32012c5ab022d0046971800300220adc7f4800b21be16ac0258f73056242fc012815f188e41ec2e1822504fa17fc96e88370cde491c747827284fb100c1d4936082bf0adc008804b000642fc7b9800b21be16ac84580e9810e091c7084025856e00440258003217e3fa400590df0b563dcc158909f294e107441b802505760c641bd826707b64b1c05a80e8804b203c9238e0f28f241ec1b8908a8023012c2db930d007a0dd4138801104a600dc79f80f928360c6401282cf288e56e207cc37b258e020a012d30d007a004412982b700962c8c1ee83d70b6e3cfc158803706ea506c1378319042a009421a86010c8216944e28a450c4500962db850b006e3bb4038871c8023012c15b8011164600440c582b700964c3401e8375001600947b88f4b1ed23d8c2d580f8804b00440c582b7261a00f41ba800b004a3f9c85e90890b6603e620e8087048e0122012c2b706ea0ac400891f304fa0dd4158801123e6558c0718225136625644c985dd048e0cec4d883c104d2266a008c2b70562012c2db930d007a0dd4008815f06c20c2c01282731eda03e4732828b04820d1c368428ba6b653a414540f99ee23d2c07c8f62804b100c986803d004a16dc33782690c760ce41c78f711ec23d2c7b48f6324aa091cb36438f9cca250414585bb071e3f9c1239088871f0e3c7ed94491fa50e3e4a18247044a41b21b0d5f91819057e28581252c410046138815f04c60d8401b8f3f233e0044a0d812586f64b1c092436194723d2c13ecfd71faa0c7c1204263a6b653241454241974e264a0afc00b053a03f451c8fdb1e963f5c7f38fe50b5a1a2c08bc731095619a207ec0371e7e190c3009777080e582207cc2472ab9012e97182b7000600d407e930d21be5b1486185c1217e30f4158909f00f20ddc7ad800b053a4da483d804b022e422c7f4831f07061a2c0fc841d294e091c043883710825e240998cb31086203c3f4882701f2064c06e83b504fa17e42fa83610e52339a08bc003056e00d407e930d1eb64da483d90bf2d8a430c61e82b10a22431c1d3884307ea3fa207ec003056e002c158829d2a9e) (q (ReplayFast.packedGroup 6 0x3d7c06e824d04fe5542008c085013e018c00892e31f690046008809f00c63c948f440119e4a012c059809f00c647ac33c8011056e02145918063013e012c8f59041049a038c4ac4011965e00dc008408f86e2441a031cf2501d1018607a86790e5e00a42d580df01ca018c091815700ce0184047889711465b4c72f408f8d1603d40fc872f0b56203c1e48dc506d20c7c19081bb0fc6207c04786251152229444a88990d5e3a24a2a408f8b1617bc3d2879080c7037c34580f503f219e439780290b561f243e687cb0fa2203c94d889911820f2431286af06d20c8c18f83210b0a162c2f785eb0db61b7472f889300c6023c3c840e984621cbc00180f9005203c42d5809f0166021402582b1056e0a7421e853b046e405426484a9045a2ccc59180e8846f1cbc201824d0cf2597c72a40f9846203c404f80b3010a012c00182b11e4a3e443978679046e228c40783c9063a0c7c74180f8846f100c2c0824d1ea908c679280030562027c025916501ea02147d98029046e02cc14e823102561f2440783c90692314a118c0f1046e1cc438f80b3000612a4352823116620c4460642318096027c0428fb3056e2c8c13a827723ba09d415682e125820f04186933304620c945e4822522090f060828d5c84eb0c4499c423781e216ac04f80b3010a012c00182b1056e0a747928fb322ca00a426484af095208b45998b23136a038c81f422d85c24dbcaab88791e8a0c440828b1881e3027c02580f11e4a479a078c09f010a03c47928fb081e3027c059840300060ac415b829d05c203c42548f25207a03ce8b1868b0e5e3bcc2d7824d1caa1edc3de87c1101e2254456822d1b8a1abc96a858106461b043bb86ed0bd6371a078c003005216bc04f80b305620a74078872f099103c67929162813f02cc20180850096000c158829d05c200c47788237096249e4420883d0fa6225441a80f11f2a460c7608ad90e5e1ad42c1809f0d0e1a143bb86ed0ce6371a078c2b1000608dc059840324f221043e9883509620a74018812b01e603c40939277107a225441b884300963bc404282751f2e3b148ba8ad902b245e41e090ed2ec245a4a41950d088a1ed4436945f098e1a143594275800608dc201927910764a6c41e88950962012c778829d0e5e1ad42c486792ef508de00182b100de03d4018829d0166100c0258ef1072602149d688410f8220dc4219389093604fc0fc8383056e08dc1e1838d1e8e09d4a6792092dae47c40229257290654343c891f9097610fc040851f0a0654d420043c3880602cc0258ef100064eb442087c1046e000c9d6883d112a20dc40780310726021402582b1056e0f0c12680eb1ebe0dc433c83a71ff90f0e00182b100de03d4018829d275a20ec94d8839113220dc4079389094e0b8413fc67909ba16042c285890bd617b439585df050209fc360959906d2371a11bc0b3010a012c90e8fcf20d202d61268e54811b092418f808d046d02ce042804b00060ac415b829d1e4a02cc05a43c19bfa21043d88837248e170c112804307c6383c8f29469082a01aa1d3c22524a90e3e6fe883b253620dc40783a6816700c461e8403071e4eb441b8841107a20ec40787d3112a4a6c0cb80b300de41ac07a83a78cf20e9c38385810b120d1c14043a786be0d2ca3084dc816700c425880b305360e6633c872f013f027c38340dd8062065c06e8f5d1ebe12c40b6438fa69e30f445f8837108220f440787d3112a065c80d906906df12c4059436b8e5e1a2c35a88bb06de22f2120c0f511c502d61b5904106d60ac480a804b056e04b41b5838f009630f420182b1056e0a747f88371016a09021c7c0851eaa012c15b812d000640f41bac4030b86089439786791cbe225c44d836f901e4a6c1e483470b010dae0cb800286c3093414840138fa61f04091801300c202b214dc19720390a3e126816c85171a2c9ca4263805a098a13ed1df23d6410456e8fb484eb57ecaa891e284c700a40188f5484831944801423b8b620a3a119c1ef034908be09983d483a3470c8998c812065070e13a8491095e125c8ff41938946405c24f84ad241d063e0cd819720c905b639785af2f41057e0cb802d01ea1a2c18f92d3025502ce2d980f50d1653da042c0b300f20c442458085016601e41b7837d06f65b1427280350402164c9718f5b00be012c15882b705c201f403a8f1913a205b40af818f1a8e32549d8418f81a6414460f8c5d1436256c1b580bb0282078c675415f80f23c641be818f05363254828815e831f0fa4139415f987a02d2059c079026600d4100859325c602cc11983d500f902ce05980790622012c8058e19026657a2059c13325c60f540594133806a014cb6a80fd801201d2042c0350402164c971804b010a02cc004807906de01d478c804d009e0dec0ec80fd280e305a07ec07906f60dbc025803525c608042c980850166002403a804f009a07648a18f1904e63e9c60b40b380fa3d6c60e8b6300be0b8401b8c5700f20c44133955d18b22fe411786630fe902160428009006a08042c9804b25c60ac415b80791e32450c0598a3304861a7cb798ad52a0a4acc2b4843a8167100c02592e3187a0ac415b80b4810b100c01a82010b26012c9718c3d05620adc03c807d046602d2025c04b0b6e000c15882b7261a553c1ba92e3002a005c04282530166) (ReplayFast.packedGroup 6 0x2ac0429309032e41a461e84e501650216001804b0022009402480d9010a0adc15880f5011602ac14e8c3d011a139417080bd20d24e2473584cb00c63a6c05940bd81b2093421480b10f82210445f40ab805247a48208197049a02ac8a0837126121d845b2408d81ea1d0c0c781ad017a1ccc0468b410856410205ec36120c90216042808b09ca004402582b7017a0c441eb93091646580c7ab8b0e817b00dc1eb9309164636345e38d8b017a04946aa40bd83be1baa046c4250305022e045803d010a012c001829d2082065c13e408b8006012401280f500960adc14e839301164854a67815d187a4cb2045c2e1056e000c0428011004a01242d88393070600a407a81f9053a039425393f703263cdc07491f5081e17bc78388371082496c92387b1011a45441b891110b86010c1d3822507c60afc3f487910cee19c405e8691011601b40ac815725ad03a61c988e500c24544198831f07260f7420d8d3681cb16c407a9389265a065c0ae905e816b13b4b41404980960214024801100060ac415b93830ffa0e32024c025002202140258003053a02d4024868b0b5e1cbc06f87fd1eaa065c12680dd06c612bc7c18faf00c215fc0478fa881bf00c42588116809302d4001802501ea004404282b7053a3d7c0cb824d0ffa3ed411d8f8f0b6210a409f80491f9602240308fb8816b00443fe80b481bb00b40cb84c8816b021415886930006009407a804b056e0a7461e8f6b016a1cbc7da803107364e2441b834b1d0902d604282b71ed60ac43498003004a03d4008829d016a3ed47df803107364e2441b883b101e217494d828129e60c7c1a385091f1e38b4a8f8fb8816b021415b8f6b05621a4c001829d0d6a230441f8c071f56395c7aa409f88520a3a030c51f2a3d0096158806f002202140258003053a0b840308743004a027c3fe806f22c212bc398841e813f16bc05a809f22f902d625880310b5e0e6c41e88950731027e21280b4804b460c7cb917f0b5600a40cd83d922ea1ff48b284190049018615880110096018404f87fd22c9027e03082b100de004404280030ffa458c7c88679013e457c204808f2029027e3fe83a9222e09242f8862711561efc443901480e74dbc43c403d807a0044930406180c20ac403780030962004402580731b12107480e407388363622030c2b100de000c258804b1de200c4008829d180e20dc420883d10ba1f4c44a806101ee58dc8bb856d24ed018600182b100de301c41b8843072602141eb83dd09620044025806123063e5c8ba80dd00c645b46b0840521da08945ea4063a9260084b6f406180060ac40378393010a0f741eb8011056e301c41d929b107a22542588031053a1cbc9be86d908360a7439780730d0616240b68475049219bc030867922e5018626591c72622446c08482891cf9004614e82b10006100c031806100963bc4008809f00621cbc25893ad107a2254039858908ea20ec94d816d049a19e480d40b58e5e4df401884b1275a20f444a80730b1211d43bb86850d0e066c74684f90cf219cc7608eac813f100c9d6883d112a21043e98837101e0dba008c4030022012c0308ef100064eb441e889510821f4c41b880f00c60214158829d06de460c7cb829b08064eb441e889510821f4c41b880f06de210c25880312aa22b6493b80ef22f245d4012917f013e02d4b1286d90a02037625d84cb290645a205ac6830d422d1498884fb169d027e3348683168a121c2ae8b50804b12c4aa880ef0e62009404f855a80c34b8c030804b265d027e2848683090d0186030809f0006065c971903c813f01849718003032e02147aa82b1202a027c03185ab0022100c14e837507ba0f5c7f8867924720dac1868a451ca1027e02582b725c604b2030d2e300c1021e41183c880c3000c0428263009630f4031801108060ac415b829d010e405481e8f55207e40ec397811d099240dc2549039086e0f5c265867900c2524ca5e94990032008400f8109021a166c7f8821d061a0442043c003010a018c008804b05620adc14e8087071a478c8b2843701ea098c61e840307ba0f5c07180b50e3e027c0958e610f920d2440783c8813f0ab404d851f09965c3424094930b3e008404f9366816b0ab408e91d50a3e132cb8684812926167c0108401013f112c9998a44810f000c0428263009630f4031840305620adc14e82e10e5e021c7d89163099212a4079408f849a17bc04492d527de3b9a043c24d009630f42018003010a098c031872f0eb2395c1568011086e0f741eb843d046e3eac7c193630a3e132c225970d0902524c999847e80c7100c0258003056201bc031802925c630f404391e923d641040cb85a3228219e40718ed5011d021e02592e3187a000c158806f01ea100c14e81830006012c15b808720ca06b490d818f06c1021e14e800300960ac403781f901ea018c9718c3d080600449d68841013e1f041c18029010a0adc170843707ba0f5c27280b3032e5544009849b010e02d47a3920922ae4d8c28f84cb089a1cb4b868803260102ce9d6883b253620e444c883d112a20dc407802900de03d48358679071e0e9caa88ffd04fe0dc4075409f8f82487483481970169018e0428fcf0096000c158801108060a7417092e307ba13947e885a91f6a4eb441d929b1072226441e8895106e203c018806f01ea))) (q (ReplayFast.packedGroup 6 0xbe41768c8919165c04a388ca51c2632341a5845b15de215c64d43278012074c01b8ca10efe28bc0f28379105a20c43eb8885064e32742779731020a044c29d8ffb15de0d5c4db834f194a327c1078c88864f00dc65084fb0c0e0dba0e9c361006e328419381f103a649f4963836f88b6326a1b0c267064f074c1938c8e86531a9c8df4327997a310c1938359163d0c9e064837483a70d84193836b191e00dc1948eb7006e35dc1c1836f1ab219acb7083ad041e35d401b8d770efa074c064969d0b9e35cc58f89b711025c0443693cd19f50e0e0648d7b06eb173c6ac436f88c2358a194c361064e0dac62141d3806e074c1948d5886d70c44404436186c2099c01b8ca103e2116c64d8c9306c7032c00480ec86c3323c6ac86d906c235cc6228bbb14d200dc6bb87770bba17cc1d69433006e3ada1b0c037065335dcb4e845b1ad50c9e6bc8267194509c6a9b8956838709c40e190cd00150a4ea69829284e3070c869800b092a432a0a5c2710295081e1388206864b09c4450432384e23c9a190c271159d04be138812e863f09c4477410784e2041a18ec2710a650c361388326857f09c466142bd84e20ca215dc27123650ae61388ff8856f09c488942b184e24532156c2710a590a6e1388a30851f09c42cb428b84e25eb2144c271140d0a061388f4284ff09c46be427d84e2532a13ac2710dfd098e1388604848309c4a23423b84e20fe211cc2712a5908de13896b6846309c4bd4422d84e2112202cc27100b1083e13892a283f309c448041df84e21e8a0ecc2710ed907461388764838b09c439641bb84e219d20cdc271139d06661388572831f09c4238410184e204020c1c271076505b613881d882bf24bc0aec45d16690566138968082af271482e41498c9e150c2a785551bdd04fe13c811301d104ee2398003070104b610a826e823b2c5c08e412b83ca0af208ec291038a1a52088c2a3054a002a086d22b2dc904266cb80371b0d03e60ed94b481ef372413c80e881eb27542328df081e70fb422b40f1ab2a23ea075c4a5094e002a074c003057103960019396815f50cc39280ae81bb017c03240bd8b7215da059c47b181632dc1a98af48117022c8ab824720d500ee01d843c81572b240508b6e8137000c9df408f969e27b45638309006e2d342ee8777163e131441688c72d5e2d2427c845b08c2023cbb18b2b16862cdc18d8b07076e032cafe8eb8811f27b418384f9006e2d3422d810516862cac2308cb501964ea459b816b07da193a046c00928e102261809234810f39ec3638290810b3a94040c4d92c9501ae370800a80c7117c5338a9680c31b04374404b8b5a28f2024c5ad294d011607a8122808717c4292403d80a2490c004934a8053000c1014025800649f2009c4b10b66554a008c0371411000e01280130d16000c024802901ea07e4008804b053a00f461e8081010a065c04391e700c2057c095913f0f92210c02191c3070a01142e0950d1c9a1fa421f83e50c56472a021c003032e0124014829d004a03d409587cb0f56004c14582bb009648e488280e30086089403540618096020414e8003002200940248013007a30f404391e7048247740428197005203d40fc82b726a2026c03080892386018c26591cb070e358482880e3220a02b40218b8a81130a7461e8085010e4d4404d8061093a479c1208ef9032e00a407a81f9070a011411c87a10f2a1e7440a88450f9e37141e4950d02461b0c0a48321088a0564ac940618fda022403091ca810f02140cb80f509624e22042c68b005203d481f84b129f10206025803d187a0094009868b0092004400182b7053a1cbc040808501be40e4120903c810b1cbc0cb824d01ba0d8c04387150952064c47291c500c244e2040c0130e5e012c01e8c3d004a004400182b7053a02040428197049a03741b180870e2a4d94548913d00c24722042c72f0d16037c81e408180261cbc025803d187a009434580490022000c14e80850102037c801894f0be2185c451813a81031cbc01480f5032e093472b80dd06c61c5425791372276020489a8087882e023a040c68b03f2147c03181d1010212eca4984810042167c1ff40818b820e1411c94830102211473a83fe80c7132c0314085809600f461e8085053a000c009824d0e5e00940cb8087063a1c543458049005203d40fc801105620ea41b88e73049e023402185c3044a276447a87ef041e1fac0408cf4811b537404790fe810b004c025803d187a00943458003009207e400882b7053a0b8404284af096239ac81d8061206a0e1c2f7808d0fce3b5c3d3831d00920dc47398e8f1fe102362e085c320662b8c7f840858e5e1a2c01480f503f2132431486b50cd256fc0ab88bb117a38d4407929b1b8a0f241918347010a40dc0309035070e17bc31387e90cee19342df85c32a1d021642e868b03f20e248bb947f0a12547c81a85ef0c4e1fa433b864d0b864e02009c0030092009407a81f90022012c14e80850ffa4874835819723d630f400993890332126c90d920900c2455c1239078802747ac1c1906b005247e474d8089002621046fe408b849209348084085807a021404584e500060124008804b05620adc14e82e1261202342d88c05049a02cc834408da0820934538408580221ff402580d90116000c024802500220ac415b829d05c2) (q (ReplayFast.packedGroup 6 0x2c9c12d83db167d0f961f1892f02ba07c45938009258e096a1f1c15d08ca2cf21e4c3c9167e057459e8465101224ba1e4d61707922c6c59f89e902ba2cf412d846518b624bc1edc4fb166e2ce456183d982861df42628303105a0414b518e7910565d941d6816b2dc10f260ae8b3d08ca316c4978365801201920aec9e9167e0d940ae8ac307b20f2459a8b272da2501c88494c9182209a43658aed04362c1417882092a9e3de21ecc037125e019c4f4415d87b200dc497865f02b90f6601b892f167e27a41ec84ef16722c9cb56815c87b32c9c01b892f06ca2cfc56189e900ce0c3c582814105c2512c3ea8819167e0d94561830f160a0c4457b8037125e117459a82692d5a2bb4b958b3886cb2cfc1e48b3507b20f2459a8b1b167e5b44148910906aa2d0211bc7892da2501c1378aa508a60ee460890050df61d6c365836507a208da1eccb2707ab00dcb68825304de2a9422983b9200a0d921e4c03708ba24ba1e2d6b503bd0f0e0f283072c1620c444284f9105615f21e0c9e906122b0a1d9c10511f90ea61b783a58f1655921cdc11b024228d21ccc11b023e2bd21c7d69d04e50e36026804f056d0e2637b8f090d9638aa00dc18300360a0207bc96701ee254a09cc1a9286a04e21c3c78326d5096e26a927e847b096c11e412d825a0b721c2c25d2b950e0e2328b6e8597120ca3b84808207040c165437980b208721bacd870c7626aa1b7c1770a0d0b9e8dc8679236d0b1627282e685833c2411c40f78ef2242c27c81e702820bd407b82c111025a0c162896906de0a449c9895e86df07bcaea89630a7a257a162c6c106dd0b0636082f502821de427c87d71036231ca2582c5058224e207bc77909f2079c07b8957105a5a6a07bc2f502821f5c40d919702ca254408980f686df376c4af418d831a3a5211bc23700010d862d6839a867706ec15c932b099a14840c14319950a5e0c5da42e585ca0c2473442e59a262a2a118c23105ca00240f6803500f6014c0c78e152bc60422172c2e104620b941e281330d725b82172c2310012298c11882e100120b94365803510090b961188009220508c618c82311e9a0cb47be82e5049a053a172d2e303da0b84a3893b9064e1e5c0ff878b2d7a16447f683d705c90cb60a28b2284630c640f68c6904ce4ee41184327825e08ca18ccea104ce51c4170806525c60c64ba182dd0ea61b4c825976907ae2d6218cd2e324ce3fd41eb96b10a0d0be601b8cfd006e0c0c1758a4c83a74b043cd4149849e023a06dc08f12de036c0a48c8f0f161194231845d1926328464b8c9b03a618ec5fe8ca5065a0d7c4288aee8293324c0a48c9d01b6023c4b7846508ba328464d81eb8cbe5ab20e9c0db011e25bc232845d19425b4464d4149811e28bc4b7814309de5aa45be40db811e25bc06d81e3145d036e5178149193a036c6498ca3011e25bc280845d1936501c5be8f15075a5c6cbc04149811e25bc0e988810fae05240338b7c83a7328c64980db09f2023c4b7845d2d06118c64d853b192e197c1db844f07da327c2a094171949052606d8aa9191e1e346498ca3011e25bcae9845d1916326cb3886d50cbe0edcb7481832e2214a475c809b254d036e139808f83a600dc193808f17ce0d545f5835306762b1c5d693071f89023e0e9832706a60d841ba808f06de032406d408f811e0dd41b0832703a60ddc137831903d61dfc1bb969d05f2052218cc77f098a0d545514149801220c4442857d0292215c41541498192173c9d7814885f307d499240db88b6173c5a1408f8632036c04781d3064e0d841ba81eb006e118422d82f906f20e0c1c2943308a619ac1dc83ef045a18f41cf87430c2a14ec272834d2a9a04121c2ccd9069e2d0a1c1c77f06ee083cb8085492c1620c444283831ba22d0c5478dd309de26da1c1cf6d0a5603847ab437988c2598a17cc2f9192d0c66047836109f61b2444e41f583da002463440db83da074c1b0800906ee31a2047c1d306c200241bb8ea103a60ddc6228037064e0d841ba939b105e22cc41688c70e3e002406d8383011e139403283192ce213e4ab9408f83a60c9c1b0800906ea1c7c1bb8c4503d64e6c41688c7105e22cc06d83830bba0de43fb877f0dd65edc047874d0d761af433d860f0c36184c46f8cb503ea116c47f41f583ea1fa445d834f0d6907d60fa822a870717741bb8c4503d61dfcaf985010dd65edc032874d0d7e1aec35e831b0cf6240c482829d0c36184c95e40db83a60ddc622836106ea002465184611b820e0c2808de900ca041418d80db08b605acbc58dd687075a7422d8dd686f3074c1bb8c4506c20dd4004853b18d251c40e0810509ca37a49d3967286eb0c9c0e9803706c2328401b80c90b9e0d9e1a98b4c86c300dc6d081d303d60d841818a7686c300dc0e98327192658d4b05883106aa36941b084611b110d8633588290efe5e2cbbb8d9f06c219acbbb83df2f16367c1bb803728363db41b392b110ae00f48064367820a4f1470c96051a750d8644280e126021c449838b2b136e3c3c70c432783a62ff46298b69006e31cc3bf8a1f098a20b443687d70606032419385cf074a0414510969d2c990c9e50f803718e65934b4e8c71064e0d9c63a43278192287cb4e9433144231c41d69731279a308c2e797012aed0be66498037194228bc0e98009064e) (ReplayFast.packedGroup 6 0x18ec0028276810f1df42be88b70cf5001639c80712aca1bec002860100e218d42cf859319c60422002c5b7000a594c06b9653010e001206bd3e9119101c60388364814f051498680e900320742038d653000a01c431a863d29b21404158817480e3002401b8005026a1ce42b394c100e216d4011964f277214e418e832480e300dca608eed0e6e001409a856700121ce41eb93b9014e14042db926d00e218041e5801f2ac1029e002965309a2021e1208174802709146644005856e1ce400286350c7a49b4009817700261ce400286350c7a49b42b18433056e1cdc004861507ae14041de83b705620e540b4807f049e0ecc04740138e72001431a863d24da141c70c80dc800b004c00282c501b9004e00286fb056e0d9406b40058e72559415b8eed002600140438501046a002439c81172bba24a40ef957f243d021e002801301c24fcc2b09717010e1ce438f95ff2d7a0a6c818902d204e0f94607849d25920b22009c0052e2e0adc13b40058ffa021c818902d0b56029c15b871f2042004c81380df0d121264164810b01ae1b6435690cf0ace22ec002850908f1042e2d5800900fe3d4c14e86688027021c81080a7056e1ce4009810b01ad004e81895ff2d7a0cec24282c92026269c01880128217159c28f80e12ca60cc47808b0e81bf40c48109027055e1a2406f40878e72021cb5e8507056e1ce404396bd02160fac7768235032e093c047814f00124ee41d980232c9e0c721d9ca45214d08d60048071076e57b20cbc10b056e1ce404396bd07d60024aee81df099a13449dc8f1d00460f5a0a7c7370ace1ce403f944f088e05ac65a833b2a4a00e454a410b8e72021cb5e82b7021607b4ab28009022e24a4abf92c707ae577426881de822f55940048a1682170adc1b74087810e1584b8b82b70ffa09dc2db8eed090201c40408145214d021e280823509ca0adc776853b010e01fc08b89a71bb2042a08bc07f0592065c1d9880907d1029e39c9564810f1ce428095ff07ea0cec14e82b7014e021c4d18117013a02942308934822f028405489bb137a245c0a19632814f55fc38f80e12ca6029c0a780a92262091cb3291210932449a053c09d0522029c89882472242449c344811687eb0adc16485b70ffa190c30081971df602721f5c0d714710fa604e892b05210f9614e90310b561a243d6954f20423d4c24c8668856f0adc31886370e6e07e43b391090a010ade06e86310c6e1cdc0fc8767221237a208bc499022d053e0a780371dda57fc0ef86c90f061cdc2f094c101c2130412780c904ca023c11c92cf002a007c15b92531331053eaff87830e6e1784b29814e855755dc03f82c885530aac154800a81bb03747cf87930aed009e01385a915cd0f8e727975d25c90f6e4b6896a82eb05d4537420d86aa239c231820c87ab0df43c743c397c20d245d54315879a0c5211bc40d046d0f06a99831a85b30b6462543a7a9c61214074439b8ea236ca1ccc43720a20272164c2c925c6428a164cfd9215a16b41cd90af2a9e3d9c1cc88bf10821f0492780e3059208941e042c98b5a0b2492c824720e20dc4840439b873619e4856439b9fb242b41c9839b2a9e0e9c857439b809221043e0841d005e3d9c1cd80e3078341c41b88da321010e9e851841b0cf216b47ec94a710764a6c950800a80eb00d42b8807487373d9c92783a6873310747ec432180fe002a171c6ab00150ab60bb950484b713cc2bc424587320e6c4f34237848a02720c2d705141a0c1c5e2412d85c204b462a813482eb08d4171415f828653ba09ac12d05c208d40af9717097e09dc118813482bf057c31e8635025a0b84a6c415f8ac604b43c182e1102504b6170971702be061453785632e2e5a3c498817527f651ac916957d025a09dcbcf9556830b0b84b8b81851ace118c4d2418585c200dcb8b871282eb005400e8c2927a1057e1709717119105761db80d50cd60ab209bc54d150503ee3c2936a81cf19843c28879030a3a7a05bc3d5046d027614889e902ba096c59c84f1078200dc4978ac300ce0c840f193c10faa21a4a2f84690fae22043ec87c71e420eb40a186bf11e223cc0af9683259a2a9429d80b703922bb4073836d013a1ed43bc95f1092a03ecac7850f0d1245dc2ec85db1676218442f813702ea163c5a086570e090f0612d8b3902ba0f0459e832102ba096c59c86bf0db22b0c91797b7119a21bc3bb89e928be079c70494bf092e2cda1e0c4e9166d0c861e0815c84b72c9c0ae825b125e0c8458d89e9060e13e4232810508ba2cf459a83b72e220f6c1e18b0487b70edc32f86d5289a2d2c41585290f0a060a1e1c25b125e0c8458d815d13d25a6c41688c7060e13e4082814105de5acc2578b3686430f0c3c6825b125e057456189e900ce057c32f83b72d3a5c4457683c9160a1b54a2681830a520c821e4c3090d82574c0a0820927ad0f0e59e825b08ca24ba12dc03707861d5465a825a87872b0c01b825b196a1d74325815d13d213e40f38b3d0eee002436c922f06120f24b41853b07b22c6c1e188b90c1e1cea1ecc0091ad90f264f4815d111220ccb4d8d6d16350576b0b89e915860f6c0ae83c905c20f9458d825b164e04141f1892f167e0f6459c96712d5a0c4c0b5882a87b305741f28b1b04b60f8c4978b3d07b22cda1edc3e3125e057459e83e51636))))) (q (q (q (ReplayFast.packedGroup 6 0xbf45b74119852231cc1a78c4909ea0a7403f811905560ac41878c27028203e49c987d50e92206408882c285630a746398c830d520ac2204c10518e613d4512440799e2208405a429398920a4c6098b13163a101c0e38a25060e0bb46418e13184d101ea6a8c2705d62dba202d2b916dd1006aa783d687f3008400b81f1001238da0adc3f90dc23f340ad90de87f3002c0ad8fd082cb37fc0b243eb9b9a31dc30e8c5e87772494485834912210e0e971904c8293080c93e8ff5000103ee1c196c301f61e1c0f7813b0a7606b41c140fb87065b0c2a5853f17ca052407d43018602055a1c1c4031f1908461be807882cf14ec1c1816716ca15741088939006e56849d783ed2bc65e2c0658b6304de4ea430585cb03e23fb2108cb7316d2059c5b2829103c211945b38b6316de0fb410887f32e22197c1d683b716d6139cba0888110da4f341ab8b5d16c21e342ba979f254d059e231846102ce24e21c1c29116da15a41c1893913ee2da401b8b6f0efa13d49a9888110fa21b443883e516d606d4ad08b6327be32d20cbc1f1032d0e0e1dd838287cb130c3a5815e8777159c2b4863b0f0a4a9c5b3434d88d23802197cebd065d0cfe498889c866f145c1f2432f9eb21fc47e442a589da47dc9aa80b485470a8c00582a521390a8e15182af00dd0586a29816101b90c363308e2485af09345804293869e0d34148415f89d6057a0c9c1130325098e15489a6847b098c620414d8d9a05320f5c1eb00f10246048823c826b00dc09a42538392094a145c01f077509fe3c38af884f7157cb7741b78a8a06da097c12f1d25094e0de830c837729bc464828305ad02a633f867d0376121c054828a848757fc19b421187da44320f5c12500f902a629084cd03f1028e0518967015224da0b2cc3318c9055e0ab8bf502ca2b2c1af8b7082af2dc40ab8bf1042205945658353178606d63c381f10d1a065e0928363065d055e01b894d02ae065a0b2c1b517e200dc4a6846317b205940f58bc2836b059433781b504ed05960da821117e20594b96422b84ba090c3868182836b00dc5f8845b179e0fd45ef40fb81f609da0b2c037129a05940cbc46317b10596170816517864e6c4188885006e065c4a64165836a00dc0b2894c836b2dc45d88157067d05960ab878d17ea2fa41708a0b1eee065c44087d702ca23e4aaa811f08e609ea0b2c1e92ed22e840a08165022627aa0cbcf7717d2282c17084e308ca2fd45f88785032e152c29e8bd917de18ec945419788ca2fc40828bc308c62f6431d8563032d067e440887f0fae1f840b281b5033d07ae0ab8bf506aa2dc20abc63b0f0a00dc4a6845d254e2f7a09bcfb508223ee2081c103151a04dc0ab8a64831f063c06f4137826e546c0f8813710c60d8c539410394e604dc54482531436040c53283eb06a60272081ca03026e2a2408185dd151607ac539410385260dec1158a8b0372040a115c103026e2a2414982e10616291c13f8267145a198c10487f504550fae1f583f583da0d8a1f5c13707d507ae0f5827f07ea5e6c08143f594ca02741a98a1a84ff04dca8d41eb825a1e0c09b8a8302065ac4532936b150e14f40828a8504fe546a0c8d3bf0e85040e0f581910f0e28dc50d829306f60d641a0809d14ae1c44a1393850206060a149c1371512594c129c465122d07ae9df936e832328dc50d834d14c904de09b8a1b04d2094c0f58a370f1a0d041ac8a57013a1c44a1a81910cfa18dc318829284a72a340f58a3706b6286a0f5ca83026e07ac54596b10622027450d8c5506be2a320f5c1eb026e1e3401b891707ea0fe41858a03148e29cc129840110fa4aac13492a7145a171c54044018ef207a42be853b032d094e971825287f30fd409b878d006e245c4288381143602740e08269068e117452b8a812dca1c94a6343f5806e245c0f481370f1a2a341fa885114360d7c04e43f585c20c2c9148a46826f299409b8a8d02af0d5450d4137897e29cc01b891703d61174540865f026e21e497186370c62094c06e878504de2a941e88157000104de53281eb026e04120f5cbb5150a29cc01b891708ba07ac5404137826e2a321f5ca8908b62a02149d3e1255a48cc388802105250fa606e84a70591053e2d6814e87cb3eb42478fb4878f4d7ca6790bf095247aa1d9c12500f10e76b708046829305241374395ac7e1a0204bd46d012e05b21b2c8f705020e7499e816c86770f1c27d83ca864b00a41ee431d938632c2162d0eb2e22361a031c06308b627ba15bd3912e810ac6abb8320848b3ffcb4e8ece8483141c06e4125800649f409241df8b36165410d8e0a8333499cb2e8454832f4b0496d41758da2046c48c40fd871a037e07e807a814f00d4998805109ad01660bb827300b21e1c05386030c02539c3a240a78f0e16dc93640598106016431e89c880b3029c02c93130106070413987af0c6a1e1c06f40a7810626aa02cc083014e016431a89c8814f029c1394059939209cc13082590f0e18f42d292990332056400e801f032e0dec39f935b02ea01620cbc78701ae1cfa041c0832ca5029e3c385cd08da1c4410a80a7277d05d62ae8563031105a60d68f6f0139053e5bb898506c1028e05180a50521045e01085e30531042e2328daa81af18ec00280d702160ea42ea410b8c7618f431a80050e72037e936817681af) (q (ReplayFast.packedGroup 6 0xfe005803f07a647ac01883d123e248740539115004a4704111887a807f48740539115242a05148f583c7001600c409991f10b9200d406f804d007e0d840a788372382210c0728079076a12f42ca837b097609f49044145814e4454014812fa43a058437d91c10446055a095c1610df6055a01ec03d222a00cc90e80df071a0ec48358223243603ec2e191eb087a3b945e3866f0012336a05dc11d23de06a2041c45b0785008e2db8009013601940418037004653a405d86410c024b8c0958145086a2c8c2b4412b80124ee452285388107002404d8f090046038440481f527720cd408e4023804602ec038c6350c7a026ca6c402380e2002401181f1258e020a038c0b50175008e04d800900460192031c3a1029a0e2a011c09b00e2140405d86350c7a583465a812f004604ac1e683bd0b4a4a64031862300fe283c17d4063806e018a011c5010176026c0048a4500460e8494694e301d232aa097c12f013601c428080bb0c6a18f4070928d284a008c09583cd077a271410585a5011e0a34311824f075d008e05d8009148a008c087412f81760024070812f148a0cc474583a129c603a4101412f813601c4280960d01c204ac1e6820b011e093c10f8037283504ae05d86350c7a0234630411989f61bea05dc09b0012019404d80370c8a01c405d878312621bda05dc0371dda140411a8f9d006e191404d965300e200dc2db80410ffa190c30080bb0eae3aca05dc1ad046d02d60049606804700dc2da802308664ee4585400592620014a804089816a02ec631808918e6155c0c5811918f228940a1829302562dbc0978c1305fa3bdc15587d5061e20641338c272e563002097c12b0176318c0448c730aae062c149836b016904ae05d89a2816b02ec631808918e6155c512811b03b6046463c814319061a646248d93016a4e4cac3887f05c20bd460987e1184e38cc61b816f06960774642965312c90226512811918f20a440448c8302563124b588c13025e321409697912e2e31fc1878c2718e613bc0a18ef722b65ce2097c2910112320c0958c492d62304c51282b1048a28941488089190604ac62496b1182631cc08f81192b2231e2095d4030176318c177840881130a4408c8c790d7e28940a181e70ef20224642812b184e04bc62487872ed2304c27b8c72825f0224642812d0176318c512811918f25a6c204882d0a7e21b463f834d28bd04ae08c8c79144a13c40978c4925025a6c41687d71036231c095412f811232140968779144a079c05d8c63023231e40a1979118fe14fc83b82a5080e044c13c82a701d2304a044c779144a079c08c8c7909e202ec63181432b9a154444088c70112304c0978c2705ea101c09f9076825f289405d8c632b9a2224419969b1892046463c84f10ef222044638089182621b4a5c83ad10fa21c42a881e7028638ccbb48c370eaa0da40978c7f08b24f140b98c6b07be5d2c3d9412f823231e451284f10ef202ec63195cd1102231c0448c13111220ccb4d8c492ed21d44185886d29720eb4a2f84690db236cca8993cb025e037205dca25023231e40f380bb0d7e1de412d8c8518e6138c34c95af2b0e376c4408c49184e304c170886d1c66517c0af8c3708d231fc1a5829110a2157c1cd425b98e6096c05d8a25023231e434c8c490f0e5b8c51280bb023231e434c8c4904b631fc71f8ecd186d096e08c8c7901761afc51284ef03ce14ec2ae968318e631fc440886d02bd02ee08c8c79144a13bc0a18c8305da1e2c1838291069e321405d8c37155e14ec2ae8c7318fe05c43a39353110221f4436887107c902ee1a78c8519060c1c14882ed0f16046463c8a2509de050c0b780bb06ee31cc3a38c7f0aba5b8a05dcc83060e0a4405d8343182502ee6418307052205bc1b4834f190a0bb43c5811918f2289427781e702865e6c0dc8965037a0ddc2be9273110221f405d886d10e231ac703825b18fd0dde29d85430e7e1c3c63f434f99060c1c14882ed0696046463c8a2509de3b8c44087d70f16050c61b835d18260c44719868d184e25945b782f100ce512a183c2ed2d62304c1288307190a06462b18190860f0b8408c8c79144a050cac68c7285db312451282ed27ea1022176c30705da31fc1c3824519090c1e14882930a9e31ca149cc490526102212dc3e518e503c607892be8233046451242458a9a31ca08cc119048a09ca097c30916dd04660978c8303ce04641838c49069e0494b8b8c8516de5574184825b18e50d3e1bb8c27060e31240978c830232173c639834f2b5e5c5c64243778232054c1838c490b9e072419382670daa0d3c7fa82dc869f4e64195430782320ddc0fa8c5685df152c639412b860e0504abd82ef0256515462689c6825f04bc62b42ed8a7a31ca097c4fb02320bb43c1878b10b632146248ecf0b9e02341a881c9025e304a176c4fb2d95046608c8c8505220bb41ab8c4885db31cc1488119190a138c27a88810fae0d2c61b82ed06ba304a176c291023638cc61380f905e22dba08cc2910232304c1a784050f060bb462483112f361be427d8ffe85db304c63984f515420cf417082ed186e54c4613440599060464609829109f231cc08d8ec7110222243eb88332d3631242058c270616594c202896488170bd407c434f8daa309c364829119060bd40a08d93272631ca08cc1190563) (ReplayFast.packedGroup 6 0x18cb8e41078abe041a085c06313a607a4b4e8de7275e050c6f581630a820ada061c06304e50206024806308c6274a031c0811b420024031804910ae1362040c0c3011202041708b4d2ca6042a040c063024e35dc6d083d90101049e5a680630092049ca50968a824f2d3403180490aa65c3c0318da10c0e0202046c07f2a520b22031c0c3011a018c092965280c7023406180b5169a0224031979b06b2337a031c0c300c637ac04681f1016a2d346f8923b2e6e21f4955812706c63752093c0c300460234044808f2c2254146a5408d811a3682091c309002102366f9812319be2a7c0f380c30012008c0318deb0a82049c6f8923b2d0621f4438812b011a4ee4193412b9bd637cc5a6856927924eda093c0c302460dac66f412386b60222061c0891aee0d9c0fa8da080c7022409181f10112004454f81e700c652842d08de70286023c12780090bfa49ec6a580c3258e3752061c08f06da2a7c0619611101605fc5a68231100d018e04480630247157c2ae8b4d02170d7c6f9406380c6048c0858b4c8247018c5a68023021a01346f9410d8e1e4b6a031c02303da173cb3e83f30b42073c063843d00c61d042f2839f079a3182085c08f049e042c6768d4a82170cf46bb4107876e0fb466040fb820e093c04780fb04ed041e5548d7701f75c5c7198b4d1a960d1c04440ef86060042071c09b00c902e61bd81f2816f2bc438881a8815b049413780c900f25a5a054c80900b23d22043c27707521bea036c78301525c5c1bd830f00da01cc31d867d0c620dd404381ab244e0432054c2772c76042432f80a903a618dc318833f244e08b4b5584fe8153042432f8879010f18dc31883c480db26ac8758563155e1882024cd8900da02a40248c5f010e4e644f583411a8102a60248c5f00da021c054972d268502a601b808107b201b2043c35901390126024806d84de093c047827717aa040c127808f1372358c181939b063a02dcb4e8dc11c3e36ea024cc5f19a6040c5ea80870f0e01b401b82691372036c0248d0f1c665da46a083470139012603383c9009202b2036cdbf17aa1df499389b92f3605ac6e091c700d9021e62f8cd3015236fc1f5808708ca26e2056cdc12d620272043c36b1b7e023c329810303ce2ed48e3845b010e36bc1fa882a81532f5413480db006e26e405c810300ce1e346e18cd3015237041e48d0f1c665da46a0834b013902a6b588311013a20ac18c88dd247e2352052d69d04dd01b69a180812dc2362408183ad076e0c242f98dba80d3114c1374055842e01540cc4045a23a091c80e403194661a02007c10b136500363e98127096200c4022806f00621f4c091800d001e049c25384b10f62044c1c9806903262394720810f23ea1424036954f299e103ca4e9265106e4b62036c1130726129c25880311f8e01945fb91db22220894036406980621f4c091800d024e126c25887b10226041c03480a9072602945fb8ea48153126c2588fbf006201b2052d1ad07261adc7df4069820e00c43e9812301de0034007812701f61f043d8810f0a12121426584b1072601a47af904920ca390482980a520d63a6c09540a59ebe026c818855920d101a62588031026a01a405680a501160dc41268fd1222a01b4112921c814b4c3400b85b701b21214266869d021e02940718521015209cc13b92fd03061e2c1b740e3a756091c0a39152814b39040718fca80d30e4c05280691f96390409b4135883a4f8a095c2052939041e01887d3024603bc006800f024e03ec3e087a7020e12c424284cb2a9e00b4018812b049a121425d85b12092419483485c1076a390442193492e7d04ae34e812b052241945a28e412692040a083c4b12a9e00b424d81352296106c083413587260924728812b88524f8a083c4b10226598424d8393020e093c1b8910b004a4bd44ec410780620e4c72880ad01b201d207dc4ad024d03964f289f313bd02ae1bd810680974b8c21b401196de012c008835b17190046025808900220d541a48bc11c662eba008c0ab02ae004413b808900965ac41af8ac881572e7c0258a092b5e2f9a025c04b14122f9c5f980e51592046c008894b03c64a0c2a780fb037a04ac09a815711c2220443f87d70fc2102c5cf94d5175e05bc0559400826b00441888f49025f0c4402c83a528dd04ae5f980e502562b2207dcbf301ca2b243c3838101f6055c0dc812b971a0d645b740fb85c22fcc0728ac917ce153c9418a09023600444a581e311c202ac0cf40e5802203943c38cdb179a4b7c2b1893104e650cc33583b903064a6431e874281cb4a0c0968be70022252c7f084630a7a2f5c96f93d917d901ee2a088d4809709dc008c04b17e60044564804d86be0222008c04b17e600445e0804d0d1a022403d8349175d01ee4f583fb244501360088bc1024a00249cc8b22809700440da8bc080232f9c008804d15910046008813517e60d545b74011802203ec2a6854f17ae2fcc0258ac880235dd4008404d86a62dba025c011026a07b42b19227036a03b40d68bc100be044c94181d480930bc412b403f849a40c201ec7550d1900b690e803f014e445401a804d00f6014c8f881eb20d647041118a01007a002c0168f25044641ac2e191eb2612012472e804a809b029c88a8025025d00fe01a81fd243a00fc00191c1014e4454111803d0255))) (q (ReplayFast.packedGroup 6 0x516a091c9fb1abd047e00495d680fb002403e40ef8d3a53ea06ec32f02d1023602e92c080ef302c1a18c2e80cf01dc0338063009229ec27a80dd2a220234ba38dac811b018c03b8a7b01de047c0468b2f00921dcc9c9834b028218ca08fc0670f16018c42840ef80ee018c0248a7b09ea0374033814f0a9a36b43c1956480ef29ec03b806700c61e2cba4407781de356a033cdab14f6048c0318a7b235e0902031c00314f6018c6ad80771995018e0318b2f0092019c09281631b5a29ec6659399023d058e036850680cf332c53d80671ab601de03b83511b5901de04d82e100921d0c29d814e80cf01246658a7b00c62cbc04d81251362059ca5d8077033a36b435581630dea4c3c3c580110306019c362952f1e4a4c6419b4163824a26c48d781631f8d0676aab806d1b1659fc8d78cce82cf012408f92451b5a01b46d5406380c6332a0b1c067002105467d286791f4504ce01b8089001256840b392c708c207c45b28b6304de10f41e6943281f30a440ed82d7033a56cc07c40f1806e292c67082f905e20542041c0372b42020c00840c988b6308205dc3232c2a4d9c05b83d7051d02de2688af2800b0014137404780120cb2002c04700124ee4a38824f019203b40f680052c42023c05b8371026606ec7a48ee8816f588400493b9260a3ba2047c03701c216dc9828d84800b02dc004839307ae008c06480ed03da011c9dc9471006e058c01c81fb01d2023c002837124723c4cabe80bb05063acc0348a4f097e116c0788c08811f02dc0b1803901d2008c00480c901da07b4127804707264ee47a481191e1239dc08e8485011e081419a4163816e008c00480c901da07b4127804707264ee40b18f4902323c2473b811d074e023c19983352ace08161b88ea482c702dc004839307ae008c023800506e2098491c8009006e008c7898a4f019203b40f680691d6601949dc80bb208e535425f828508b61a7c60440058012032407681ed049e51c409988c9037615940028b1682670e4c00480d92c3e09347a9902d0a623fba05bc0230012032407681ed277251c40fe81ff0032165405b816303522bc41999501066a0a5c1b88564808f002404d8003018631a40f68162807b0014ba3400980120ecc0238133007a0e720fccb971a1629f2023c04704de04cca1941e784ce079a0b1c1630351079e1fb812483ab24b42328b2e832b1e240ac405380a65cb405381e7284a0774464405380a6029c0f383cf2e5a00dc02e80dd07a60f449608b25006a15dc2c9859504de450c78c86612d3a0c3461286672efa4ed424381952ea214da029c03703ce139478c805d006a037c324805303a907de02e8b7883eb0174b4241e783ba02f428081e3845e0f3a0eec05d1311075659284e083a7017459241b9a1123f9c12590de836b0174b67417f80ba4a9c084417780ba4a9a0acc03700ba574207ec05d00e50396001880080d30394b0d81f6806700cc07e405d82ee0564034817f00ba06d441283a2836b01a402e840083334b8c200417780d20174926415980d201742da840080d305dc04d867f2ac90176034815902fe01740c9809b07a20f3400080c1006e06642b7972d032a4e2c33e867f1e0608320ccc15902fe026c0c9806907a20f3400090fd006e0c74249848d0416089c6fd4159813601a4b5d954f15c901a6aa780690cbe026c33f81590ba64eec91c85b70451056604d8ae480d3026c0c983cd000201740bf8efd2cd601a202ec193013618dc31d87850c620c540cc865f2a9e000402e89c502b106660c9863b062a026c0cc954f000106660c98637271627140fc4193aa9e038a0bfc63903fe4b8c31c809b04324b8c200867f0cfa18e42e992391e4601040744177806e026c2ea416b9c5e5df202ad43300a9049e0889097024d03ae8ed80eb2821058e05b8f0e829f13d48da414d9bca053c0f68c69029e05340e481cf064e11ca0a7cde5029e09dc9cc81630002017491c826f02d605be28083fb251905ae3308a230581058e18a83cd0486141a0a7d3992e5a05341398ed908e505360f7814f0f1605340b6817908e60efc3a0414f83de04ea0a6c4d30a01051e31d802301360164afc4145858e0dec1be869a80631e34018413fabfe5af415c4137804605da09ac09b2da104be01b808916aa0d4c6c1411f823e0b8a095c033289e037a093c11100de0abc848410b84ba0af203dc07b25bd03ee00e801701bd036e1728b988187000c18d40a98b3e0fbc136408187c60b2203dc9190612276a026c04d12be01ec499808106be275a040c0810e2202a40978f0e815301ec499897d06b2257a040c07b1266265c0408311015226b2040c34312f901ee02696b112fa257c3c58251013601ec1ad89d680f725f4a848341132d0136232804980922d340268cdf00c70d64044404d80c65c746bb807b1be60134024812b169901ee0268df10022018c4e98a9f2e3a019c6bb807b1a3616341e48da101b60ab4295407b861603ea026c1271aee0c440268df301523682026c049009a2d32024c06300925c746bb40499b4201246f9806313a6030c0088081153e019c2c6969d08a64ebca5083df1bd601ec08585410e0621f408988710a3a08ca024c06313a6118c09a80492b825c5a09ac1271aed04ae54f8df124760d2c9378d4b110238cc3eb8d1b2e0e0bd409f80f8824f) (q (ReplayFast.packedGroup 6 0x21a036c00500d90b6600283ba858b001416240a3800a028a02cc00500b109c60028270858f00141b742bd800a574215cc005144503d600280f4856f001426f42b1800a3ffa156c0050f51068e00281a2834f00140d342ab800a21ca153c0050ba90a5e0028372852b001418e4293800a263a147c00515f50a36002897685070014875427d800a335213bc005123109d60028c3e84e70014770426f800a2f32136c0050529099e00283da84b700141f34257800a57e2123c0051351091600289a4848300144e64237800a252211ac005139108ce002897a84630014a9e422d800a571a115c0050da108a60029142843f00142c64217800a336a107c0052f71083600292de841700147674205800a39920fcc0051bf507ce002933483e300144d541ed800a276a0f3c0052675079600282768397001413941c9800a23aa0ddc00511d106a600281f2833b001448d419b800a24820cbc00512f906160028972830700144c3416b800a25d20b4c00512e1059e002897e82c700144864155800a24e20a8c0051275053e002893c82830014493413b800a257a099c00512d104be0028950825300144854125800a259a08fc00512a504760028954822f001449f40f9800a2442078c005132903b6002894681c300144ae40d9800a2492065c005136903260028958818f00144df40c5800a260a05dc005121102de00289ba816b00144b040b3800a25e2056c0051239027e002890e81230014491408f800a24d2042c005120d020e002898c80c700144894055800a2672023c00512b500de00289c0804700144c04009923e0016002939900122c8c0028003001200140239471013600dc02a83d5063607c41338125032e0fe496380ed018e018c014813b03fe0f7401185910b263fb405d84cb0109018e002808300ab011c0d48005024a07c4004802903fe008c1ee85911d51011e0318055008e0024002802903ce2bc2041c31b04ce3fd2031c04700aa018c0048005006e020c0f8826706fa4b1c0478275003207f2047c00900aa011c031808303e203b406392c7000a0494a38802903fe008c1ee859110920cec18b4083800a026c01b831b28361d747874063801251c4002803701220e1407681f104de5d7c18983c10eb61d4438582df022e08aa02ac0030009011e00493b9000a026c38895051e1e072a011c00907ae001401b8063000a04941708037004657246ab81e50efe582c418888508b600dc0238b2900aa36649a9963480ab042401b80551b36011c00281251aae57240418d95199a3642041cb29000a0b842ae820f1b2201fc3c08aa080ab00dcae484e32c69011e056800480570f7c2864023800a000c0048857000a04940594005808e00dc002801108b600240158065004604cc02a826f01065a74002800900ca00ac01181331cee3d2428040838bee0d4c5dc4055a5c6001401b800928e24ee40f8819b1f3a05b406280c704ce008c03283d7086e585405b81550e4a060c3c383350105011e0028b6300562b041af96572ca62f42015c00903da03b40f68005001207240e78c69064e11cc015403da4462142015c03701963e74b1780b5001207b463489eb0105001601e802b000a08c400492e307ae015406580c50212011c0b58f1280ab07b400480ec807b0014004803d00c900ae002800900ca4b8c01583d7007b0534591402b8012215c0c64005806e0014015803d0112023c91c80550dae0bc4064408f811e00f40028009013e099c17b97012032047204fd445011f00f40158005001231f432a8a1104ce594c719926725c60f5c4a040698282140201ec02b000a00f440480690d96023cba381a8811f0024b809019162d01a691c8055029e03c201ec02b000a01a401e8267067200140158069007a07c41c087550012099c93396e1006e023cb9795c910c60f5cbc083a1289a3ae423e8e36811f00140158069007a07c41c087550012099c93396e1006e38cc4cf8309249a5722034c00900ca594c53788c900d20d1c8238283060900ae002802b011e594c63e8a6f119201a440e83470609023e0158005007a07c41c08753011e047c32a408f800a0024015803d03e20e043a9811f011e3df401181f8811f09347a6403d98fa0b64034835f030900ae002803d101206a4094811d06060bc440e90431606306a002c0050056008c01e8809181900160158009000a4b8c01e88090352303408e83d724721b2c7848d64800b00ac01b803d10120014044812f06be0d5459040058056002401e880925c64c740d4816301b209bc127961f006e591c08e881d02520194272845b1e2e4ba400280f9184100ae0b3808f01c205440158679179500ae0b3800925c64c7404780e102a200ac8de92d9107a20ec44a929b1e2e0b5c16484730072538c14e91bf1a7e027a070c1670012023c01b808902d2038463691bc82d300240b380370112023c7d2824d1ea5038601b808900124b8c98e931b01b200ac76a8c6d21f5023e0048037277e008c07085b727723cfc047941b03e24c4c4a04167801201940b380230a0d059e0b383711e25059e971803701b202240b3919326360dc4897846108de40ba0b3c03701124b8c06c867923220dc498d841b225a11bc8164151801205420b1c009006e20ac2b78fa121ee0b9c8db82250021053e18182eb170a0be20a0c21d0daa) (ReplayFast.packedGroup 6 0x30c9718047006e0174021843d086e15a42938053045e000401a812680a700dc02180a505c2090c05f4007806e017402192e3087a10dc02380a5036a090c2b481a900f2149c00383d6808f4b8c01b805d008610f42af8437014a011c3c481b504ae007407d9718808f00dc021805507ba014c023805d086e029421e855f256614048ce807528da025c1bd81a280eb00dc02e843d008e157c072814680ab011c01b805d087a157c07d8211028d014e023805317b608440cf40538086011c1eb8efd0185011e0218053000201940b5904d04d20202021c0430006011a021c04302b1011e0468203006e01740ff81fd01fa164c00b80470f1a00c40bb823f2efa2502023c0470086030a023c08d040601f40008371029203f4134813880870654021878902ee0c4407e850505ca0d6c0c64043832a09a41e7878925c60e24000403781ee017401b90510052010a01bc0fd008e00dc22e8054808f010c023800300ea02ca023c29d06b6011c03ac45d00ea0d6c66880a5198901d662780a518b901566c780a51b71010e07b805d00864b8c8284043821202940fc804303ba096c184810280874b8c02a810904d2413402e80f725c6014c1cc805f008602dc02a8109014a09a407e878d033e19745ed80c129fa0f4405090251fde408c03a939f20010286050835f006d02de971805502120294134826703f21e3402e978304b641340cf8bdb0182509417582f3041201d49c740558212029407b805d026a4b8c02a80d700be014c1cc815f016e5e0c12d877b02064fc414a40b782be04d408180d700a6578402f805501ce08b420980b681cf057c09a810301ae014caf0805f00aa0424052939b08ba20b46d887d709de4f0206bd2e302122b940af806507ae413406b80e7045d05ae05294a482bf04d40ee8d66826b03dc02e87fd20a1042607b8135221a042209ac07d00ca03dc03e8001062a0b1207bc135014a03dc6278463019104d607b80c0824f06a40c740f7826a03dcbe4815f002e0074100859101f6000c0ee92e300ba000410d8269024d057e07b97c9026a0ff42cc85930402005497180030432086c134805d03ba049e1568f1281ef197c07b8177036a039207bc0a500fa197c971805d024e06d407b802f2d0a091a09ad2e30c561c94052826900fa04d412c8000826b000c09a831a82470fa402140e38d5204440374081814a02fc04040d7879a48e400040bf848a117409140578126015a021c043005e553c8c980d7224200d403e82012322169c8ca867902be014c0fa80a503ba07dca6f80e305ce030445185d9087a10dc05f918b01fa56720afd54f2326464433c80d72242092404440d7806a01f4810954f232601d42bb825d232219e406b8fdd0111035e0e981b5014a035c12680c081af10dc9b18099184a2232021c0bd005f00bc9718f9a805f00bc0388fa4805f3d4c1c9860f07563e8c33c802f00023d4c1268088805f3e6c01783711f02092c021405180e25254185812701ae1e34134839500a20e0a098c30b251a0a14a4a81530daa07bc09885e902da05e40be8b5f1bc20e42093c1270505056628382a6824f1e340bf40d785060b7c11a40878ede1afc0af80d711b23b6c43486711fed015602a8d552a7e02941494073996e05ac22e84651976029465f40278266004e0ed809b00261e0c18882bc802701c47878f090052056407e8013009a01c47878f0906f629acb5090572a021c343a187830bce009c0398365036e01fc11880251dde3a92039c07100e610dc6154073804e01b607e81b704f9009e009807102b229ac18f80fd009a3c3cb5090572a0222743a1812700fe06840a683d68027021c1528a6b063e01b4039807f14d60a3403e8f33002604447b2909d213e41bc0138fd6854b0794039c08700e505663c1815885431de415241498292072a12bc05d1739077e03882a081cf023407341db80e23d220dbc0712aad067e02e8680805b00b47e8419980e21d0a0c9c07125d1051e02e95aa826f076c0cf405980b22e3a08cc59f03bd038e5b3815481af1dbc0db407181c604dc02e81d500e2035c02e806706be0bda038c0710326051c02e8118828f01741584137a77e0bb4b58954f00ba026c1638064823313ec16340e380e2026c08c813681af016412b809b2626070402c87870c7a035c0388a1d2d56051a038c05d00e23cd42db95ad29d2190430080e30396114c8fd40e38332553c27f80e2826f017409b407180e214040c9407180e2016209fc13f0a690bde23280ca828f017402c814703e10bd68109023205a3d4c7f785ad05a1021e02e809b010d0bbe3bb867a818f3db40f840a39d621b94bd5409d8146027463280a1018d016602e828300ba191402e809b00b20792176c05d03c905660ac81e485c70f44a194271a8660832035c06b059108be11780a707ad08be0408efd00ba029411796dd1e2508be171827106ae0a42040c05d014a014c00083dd07ae139487e8efd2dba0534040853b1e2604141384081887a020414a40a5814a4b8c11783dc814b01746a296d1014a140207bcd6708c60912002c00501ed075600281d485d700144c542d5800a0b52173c00510ed0b960028e4885c700142214175800a05d203ac00500e9003e002800e80f7001403d4057800a015a026c00500990b7e002838e8173001405c4087800a)))) (q (q (ReplayFast.packedGroup 6 0x14c0cc8547284d014e011803b025a11a400584f3053a01cc029846500c20aac28481050086152c0814053825a13cc052805308c60414081853d008501cebc8806103d2119402a80a10a7a55e49ff88e080c303e400481730a7a1c2428d887110fa01cc470403b80920232011c04900c2008c2328078804704d403081770046041c23181028047008c0058113007501860248085014a008c0058113026a05dc2308103020e00ee08780e280471b640058113009213cc354802300760ba403088cd110a01f406c8085068a48a407c89eb052d01f60f484652ee2011a01dc09f08ca0202011d44d24ea141c1db81348017002c03e8023012601f4005802306a21194029402381b20d44031400b8d521b6403e807109e6008c05280d90016140490a861f0251002e03e802301b20a7435486d9001601fc279803b013e07cc1a286c100c248a407c88c5036620641618279062e00f201dc0a5053a054c36a94bb00e204d40bb84612d3a0edcafb810301fe179401d843729f603bc08c40238d5213cc04a81e911c22204463802308ca020443284b708d20a74005807f014649d40a6944c814711940f480950d52020c150809785fe004204ac07d0a9a0364049c465008d01f6024807d0a7a152c0818043011b01e42328084808704d49ec8042810f5e44021407d8d520a7403884f30ef201cc25c8393001601fc0ef9309020501ce0f4826d014a06dc02ec46102050126354829d0316048419040438012119402a402385d20182006c03701ce00340088097028e008ca19969d00860eb4046804911f23c5404a4049801a023404b81e9002601740728ecb08d60122036c0212779008e9d781388003000403e400d88ca065c00688f90046004c0c1402380da008c0a3800d11f204e407383ed00e64a7c0e793a880e704e4036802301ce0fb403996f1030901ce1a4812e80db039c3818147001a23e40b184e309ea220443e886d10e201b4015816709865ce40a482b302d100ae27d929f09b60edc0e7846900561142036c16309c6222441980732e3e0542006c465028e04e43bb86d9032e13cc04980230a7a00341c983a1073e01b40c187032aaa021c0b386bf08d62364259873510ce19e446686e6810f039c0a38139076e02a46f6822108d2058c259871909c501b603680e70db2065c0a48ec710fa21c405183df02fd00360a38465014e02f40068021030500360068465032e024c011853d09e6039c0a386d92aaa058c04384e32b5e059c4408169076e21949ab944c801b02f41ef80a7031611940498023032e13cc093813900e207240dd87770db2077c0c187032aaa034433c86730c3e1864308800d1dfe410471093db016100360898ad309364b64286884110e2003443e84e281a31c0c29e91eb0e6a126c46d88290a1902f60bf80e6814f11940cb8093004604e403887770db20524763887d10e2028c1ef8436814705c429e80e7028e385c28c816708d20edca26816313f256d40b4409388ca065c073813900e20fb421b814701ce04e41f680d30fe613cc03886d907260e841cf818104f639148e9956f029214ec23481831d8e55544408865096501ae1d685f280bf19e43398720809f29ac0e84025804a01f201ac44701d100ce2ee8328804b00d40128001009e01c40b0812b00660b5c051404f80d6000401286fb017a017c01a8157014e04ac09180eb04464e3201ac025006a08042c980a701f608a406f8031006e03440d3804f03de09aa035c001004a1bec07a40338592002c03586e321a90006000954f004a024c1e883d3006e50cc01985770b2a10dc21e80a70452145497a80c48067553c019843c80030f440008036819f093c01b409381ee0b8c01b402180e200c40f787872f2206dca80936f047608f4140828b002e00840499155019e55641db976903b105d60ba80c4833f50cc01b419ba1f6464c168919a832b000c799418f81b2187c05240678196187c033416382c6119404a40cb81961194033418d802211940a0417f88a600da0bac07b02ea0b220bec465011100060008270818f0004063417980020752033c00100cd05de00082d482eb00040ba400f8002003a03dc00100f50136000804c809300040244011800200420b2c00102c90226000808881eb000407a416b80020ac20afc001211d0566000955c82930004147414780020a3209cc00104f904d60008276824f000413a41098002090207ec001046d03de000823481cf000411940e5800232e206bc00104550316000821e8187000410b40c18002083205fc001041502de00081f0816700040f640a58002066a050c00114b9025e00080c4811f00040474095800228ea046c00119c9020e0008aa6810300045264079800227c203ac001010501760008cee80af00045a3405580022ab2029c00114d9011e0008ab28087000467440378002072a018c00103c9001e137800181fa001c012803700860004003837b0f1a067c32d865d04d20234052805d006200a4001843707ae08fc0fe81ff00ae005400b85952e320f2c9b3828929da0c5a018c037008600043c6819f0cb61974134808d008e017401887252b96025421c843706660e7cac193cf0ad1001e021800104d20e0c9718001006e010c02e878d033e196c05280fb26ce078c00382430a01001e07d804303a600d46124001800e) (q (ReplayFast.packedGroup 6 0x119407e95b5029d00fe00380310022010c00d803e808700940324041806201c4a828191157900fe2328154807b00ec0044039804a003c00f859c806b5ac4006402d876e01440798eb8804338647e1401f803600c200ec37d0155006e00d85010042004c026878b003600540058a6b006a15bc2b4801d003e5bccb78802d090a10b437883fb25ea030201ac021009a006c00a9793006a0c4403f82cb0052283a01ac02100365e4c3c595ff05361e2c1c081bd1e120ccc02683fb25c6283a016d5452de65bc408587248043006c2808013002a00dc022810900420d7c047845d00ad00861a4845b08ca03c200ec0710ad2360439296f08037005400d804301ad006e00d80372d3a04d200dc1e109f6139401b801d003600b43bc811b0a9e238444088830fae231c459840b004211940a7820f0bba04dc376824d0e9a0bba010c011257201d200dc01b006d0076005949506b2003200dd69d0165005601a96b10a0e00d400188510eaa1d44b5881ef0042002c01c8047002a06ac0d2816d0a020ad4a1282bb1e36134c267803d0132369ca8a8403006e0094005824f019a4b8c2d3801d00e2002c00d81cd0e5e0d247be81570d4a2eb200dc071001600bc01f824d0036066a01fcf1705e90076038801d007e470200ec071039a0074834824d243900761a4801d044e0e5a00ec0710039005601a800310a21d4c00581c702f637d416e859304a6010400a4047807200d400188510eaa002c0234039806a46c401b4035801a07bc03881ff08e6164c2ca89eb065604f414480390115003e0078036804300dc007802108a603dc0388034808b002c61a403580425de2016d69d0189007ea1983cd0325003e018800f003e01c400580b7022a114ca829300803f007c065400f854e525c007401d805a09347af401584c60052007c00f0026032c00e801f80060d6c006401d804a019c003801b80e2002c7be8d2a8017006c038800b0095006e005910d01ed002e01b92e3004a002c70e804500ca007c3a982b9003a006c10a816f00e23c4c012806500f60fc41f78035001a516c0fd85a5050e411a022c0711c3a2fdc9cc80030116003401cc111055e01141268fd6803f01c470e801f001a11cc01ac2a91e25007e005807125c600dc13080311c3a21441c08f13037e0074012801b042a55f400f803903f6169430483ef047205d200fc02500ca0b0403d83f100d100760128213003748e41eb80c6802b03a4006400b802a07f400182010b26013c01b8261006201c470e8f1300360e040de800b00263c241608335003a007c02483ff01d215bc09f400b801601c4045803500b20274038899f02ca4b84aa2856b20c500d603886e106125f3415b925e803700c400a81fd000638740388f13011608042c98591009e00dc12f875306fe006c1098207006a0b6a00dc0310f0e0ae41bf92e300e2387410e8379003a23dc1ff954501b6109c370899e802b013c01b825f04c200c497180251c3a005400b80190072006c1be837f0572014c799821d01d216648eb814a80a701c478980370062002c02a829d01d238cc23b8f870312149c02980dd141e079a02ac05d0019006e01c8019002e005401b825f04c200c40388e1d0016015410a801b03fe164c02f82cd057e0ffc1bd852f02d9017e006803704c23c4c160805dae5e0c0200dc039002e03a40fd82d300350156799821d01d216642e881d1035e0ffa027c025009e019401881ef04a2015423980410b22164c280922b02620de202ac04f006207bcb8b93750359014e0458c3d0dc206e4be6920523ce056cb20404f806207bc01b826106fa06541679399047a0692024c78b2a4e013a005c00b0205011e132803680771194008402b81120d742328132804738cc006400b88c60026004802300c6002c0428357005500260ce80910046018c00481d70175008e01d81288013008c004800b0a86021201dc0710016021401d80d9068e541407c4043ad3a00da01dc00b06be0212011c0a500ba008c0388129001602142ae810d06a6018a011c0a508c204d40bb810307da0b640c3871b066a5bc41db80ae801705dc005806d01b201c401d800d014a04a40c7819d0d56153490d855f00b9002e00580230057004c06c402380561c7c011402b8012067409a85410e06002c0bb80a50efa00ec00686ab1db6236c414802b015a09cc23588af03624bb2005c03b001a0244005819c807700c401b803b036e04a40c796b103de000c428875100e202440ce84f3026a05dcb4e8e0501aa02b428081c51d3a002201dc05d0149008e0c7812880171aa4005802300760124234848500aa014c02184650105010e354802300760124234800b090a015402981e90d7e0a842318ddb08ca14f40818043008d014e02980ac80ab0a7c03740538d7e029427986e9119a1184442886f02061c5c26380430366376c06c4049807613cc3bc804900a607a403e84650afa380429e805480a7008c35480ad00a635c40314053804602b4052804900761b64280800b022601c427987790d52014c8fb88cd10de1c5c004808701b248540e1861d0abe040a029c2ff0175012601d86d90046140403884f30d52220443e88c70092119405686bf109604b406c92151e6e017a024c0230d52020c04b884a80470124046802300a604d40bb83b700425baa029c0230076) (ReplayFast.packedGroup 4 0x5540648031011204942ee877d00120014184845b01c2002c00a800d033e01ac05a4021801a1402008c011040a316450c8309005d00760be8133006200d4148855502aa00240b584fb009a02d408d834b2b2204741788023023d0036016800c80334abc006401581aa00da005c66b006d000e00581eb0016003c0018013040a05640104003802a002c007803100060a74065847313d60d1461740158016003c0188003053a0054148950500ed0056005800301960d740bc400b804a00640058003053a11cc018837b065627ac0088015153a0a2200cc00b00060a74192803100520df41bd8f330566140400f83f702ba02fa00bc261006d002e001800b00620a7419284730022005400f829d03fe07f4148859500320a64a82802a802b0a8c088806f055e09541128f648017000c14e8473017200c400a82a300523ccc166830f07ee0044005829d04be05b40fe80890522005c00c85dd04fe0d746434015828a097c130801c8007000c00640118072010401e8071000e00c4008803b028205540f780150016187c01b824f06b60034b58815709f2116c1a4910f01da0f8408b80d523da27ac719851302020edc02d4039807e00e2020c03f008200e601c8b72808300ec1af8154807f030c0db8031007e010401e818d0622057c18582e10022))) (q (ReplayFast.packedGroup 2 0x1e018817d02aa033c000878b000e1bf45ff8009009a050c17e958c800f002c03880890002001c62c8003001b0bfc019400b806201c4000800304a20d7414840018002001604d800280030004007801f0085000602180310112002c0099313000200440e0817d000a116c00c80e1002e0082005c01d02fa) (q (ReplayFast.packedGroup 1 0x10a001c00f000301c4001803102fa05540448001000e04ccb8b82910012049417f85dd0cb204ea004c17d004e001e0be815501120004003800d0249) (ReplayFast.packedGroup 0 0xa00c400080030036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38157 : (runProg 6 (evenMask 217) (s38157,get4 s38157 0) p38157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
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
  intro h30 h36 h40 h48 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R Z6934 u70 70),(R u1 Z3 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R Z4927 u36 36) u76 76) u84 84),(R Z7837 u116 116),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1923,(R Z5324 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z5882,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3760,Z7070,Z194⟩,⟨Z1260,(R Z5021 u76 76),Z1260,Z1260⟩,⟨(R Z2130 u106 106),(R Z5411 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6260,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4637,Z7356,(R u65 Z437 65)⟩,⟨Z1410,Z5115,Z1410,Z1410⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5607,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3124,(R Z6566 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4821,(R Z7629 u122 122),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),(R Z5223 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2510 49),Z5750,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6781,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z6972 u70 70),(R u65 Z28 65)⟩,⟨Z978,(R (R Z4946 u76 76) u86 86),Z978,Z978⟩,⟨(R u40 Z1939 40),(R Z5344 u86 86),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2769,(R Z6020 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z261,Z3800,(R Z7106 u122 122),Z261⟩,⟨Z1292,(R (R Z5040 u76 76) u106 106),Z1292,Z1292⟩,⟨Z2148,(R Z5491 u106 106),Z2148,Z2148⟩,⟨Z2966,Z6320,Z2966,Z2966⟩⟩,⟨⟨Z478,(R Z4748 u76 76),Z7424,Z478⟩,⟨(R u30 Z1453 30),Z5145,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2327,Z5646,Z2327,Z2327⟩,⟨Z3182,Z6654,Z3182,Z3182⟩⟩,⟨⟨Z704,(R Z4852 u106 106),(R Z7664 u116 116),Z704⟩,⟨Z1751,(R Z5245 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2535 113),(R (R Z5771 u36 36) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z6825,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R (R Z7000 u70 70) u122 122),(R u1 Z89 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4979 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 Z1978 40),(R Z5365 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2801 u86 86),(R Z6082 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7136 u122 122),(R u15 Z318 15)⟩,⟨Z1363,(R (R Z5063 u36 36) u84 84),Z1363,Z1363⟩,⟨Z2204,Z5540,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z6437 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4773 u84 84),(R Z7452 u122 122),(R u15 Z518 15)⟩,⟨(R u30 Z1505 30),Z5164,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u48 Z2351 48),(R Z5673 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3227 u94 94),(R Z6700 u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4875,(R Z7687 u122 122),(R u79 Z744 79)⟩,⟨Z1808,(R Z5265 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z5800 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z6874,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3706,(R (R Z7031 u70 70) u116 116),Z146⟩,⟨(R u88 Z1162 88),(R Z5001 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5384 u86 86),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z2841 127),Z6140,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3882,(R (R Z7171 u116 116) u122 122),Z364⟩,⟨Z1394,(R Z5082 u86 86),Z1394,Z1394⟩,⟨Z2240,(R Z5570 u106 106),Z2240,Z2240⟩,⟨Z3086,Z6488,Z3086,Z3086⟩⟩,⟨⟨Z585,(R Z4793 u86 86),Z7593,Z585⟩,⟨(R u30 Z1522 30),(R (R Z5197 u84 84) u86 86),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2384,Z5717,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z6732,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4905 u76 76) u86 86),(R Z7763 u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1873,(R Z5291 u84 84),Z1873,Z1873⟩,⟨(R Z2670 u36 36),Z5836,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3452,(R Z6895 u70 70),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R Z6940 u70 70),(R u1 Z7 1)⟩,⟨Z922,(R (R Z4934 u76 76) u84 84),(R Z7842 u122 122),Z922⟩,⟨(R u40 Z1927 40),(R Z5329 u86 86),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2743 113),(R Z5942 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R Z7079 u116 116),(R u1 Z201 1)⟩,⟨Z1267,(R Z5026 u76 76),Z1267,Z1267⟩,⟨Z2135,(R Z5424 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6280,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4734 u76 76) u84 84),Z7368,(R u65 Z447 65)⟩,⟨Z1414,Z5125,Z1414,Z1414⟩,⟨Z2295,(R Z5614 u36 36),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6584,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,Z4827,Z7644,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5227 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z5754 u36 36) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z6789,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z6977 u70 70),(R u1 Z37 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4951 u76 76) u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1943,(R Z5350 u86 86),Z1943,Z1943⟩,⟨Z2776,(R Z6032 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z267,Z3814,Z7113,Z267⟩,⟨(R u30 Z1300 30),(R Z5045 u76 76),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2152,(R Z5511 u36 36),Z2152,Z2152⟩,⟨Z2981,Z6336,Z2981,Z2981⟩⟩,⟨⟨Z483,(R Z4752 u86 86),Z7429,Z483⟩,⟨Z1491,(R Z5149 u36 36),Z1491,Z1491⟩,⟨Z2338,(R Z5653 u36 36),Z2338,Z2338⟩,⟨(R u30 Z3190 30),Z6668,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4859 u36 36),(R Z7675 u116 116),(R Z720 u94 94)⟩,⟨(R Z1762 u106 106),(R Z5249 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2542 49),(R Z5777 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R (R Z7008 u70 70) u122 122),(R u1 Z103 1)⟩,⟨(R u30 Z1085 30),(R Z4983 u76 76),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R Z2003 u47 47),(R Z5370 u86 86),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2805 u86 86),(R (R Z6092 u70 70) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R Z7151 u122 122),(R u79 Z334 79)⟩,⟨Z1370,(R Z5070 u84 84),Z1370,Z1370⟩,⟨(R Z2214 u47 47),(R (R Z5544 u36 36) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3050 127),(R Z6446 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4777 u84 84) u106 106),(R Z7467 u122 122),(R u15 Z531 15)⟩,⟨(R u30 Z1509 30),(R Z5172 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2358,Z5685,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6712 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4880,(R Z7745 u116 116),(R u79 Z748 79)⟩,⟨Z1815,(R (R Z5269 u36 36) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2610 49),Z5808,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z6879,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,(R (R (R Z7035 u70 70) u116 116) u122 122),(R Z163 u36 36)⟩,⟨(R u88 Z1217 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,(R (R Z5390 u86 86) u106 106),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6156,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3993,(R Z7304 u116 116),(R u88 Z385 88)⟩,⟨Z1398,(R Z5087 u86 86),Z1398,Z1398⟩,⟨Z2245,Z5578,Z2245,Z2245⟩,⟨Z3094,Z6540,Z3094,Z3094⟩⟩,⟨⟨Z590,(R Z4798 u86 86),Z7603,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5724,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z6738,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4912 u76 76),(R (R Z7767 u116 116) u122 122),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1894,(R (R Z5296 u84 84) u106 106),Z1894,Z1894⟩,⟨Z2700,(R Z5841 u106 106),Z2700,Z2700⟩,⟨Z3465,(R Z6899 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,(R (R Z6945 u70 70) u122 122),(R u1 Z15 1)⟩,⟨Z941,(R (R Z4938 u76 76) u86 86),(R Z7846 u116 116),Z941⟩,⟨Z1931,(R Z5334 u86 86),Z1931,Z1931⟩,⟨Z2755,Z5980,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7097,(R u65 Z232 65)⟩,⟨Z1280,(R Z5030 u76 76),Z1280,Z1280⟩,⟨Z2140,(R Z5464 u36 36),Z2140,Z2140⟩,⟨(R u49 Z2930 49),(R Z6290 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,(R Z4739 u76 76),(R Z7391 u122 122),Z455⟩,⟨Z1433,Z5130,Z1433,Z1433⟩,⟨Z2303,Z5622,Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R Z6600 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u30 Z681 30),Z4838,(R Z7649 u116 116),(R u30 Z681 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z5761 u36 36) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6808,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z6981 u70 70) u122 122),(R u1 Z44 1)⟩,⟨Z1023,(R Z4966 u76 76),Z1023,Z1023⟩,⟨Z1958,(R Z5354 u86 86),Z1958,Z1958⟩,⟨Z2781,(R Z6054 u70 70),Z2781,Z2781⟩⟩,⟨⟨Z271,Z3826,(R Z7117 u122 122),Z271⟩,⟨(R u82 Z1316 82),(R Z5054 u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2156,(R Z5525 u106 106),Z2156,Z2156⟩,⟨Z2988,Z6404,Z2988,Z2988⟩⟩,⟨⟨Z502,Z4760,(R Z7433 u122 122),Z502⟩,⟨(R Z1495 u94 94),(R Z5155 u36 36),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2342,Z5660,Z2342,Z2342⟩,⟨(R u30 Z3196 30),(R Z6680 u116 116),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4865 u36 36),(R Z7679 u116 116),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),(R Z5256 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2547 49),Z5790,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z6845 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7014 u70 70),(R u65 Z117 65)⟩,⟨(R Z1150 u24 24),(R Z4990 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z5374 u36 36) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6106,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7162 u122 122),(R u79 Z343 79)⟩,⟨Z1381,(R Z5074 u86 86),Z1381,Z1381⟩,⟨Z2223,Z5551,Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z6460,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4785 u86 86),(R Z7482 u122 122),(R u79 Z556 79)⟩,⟨(R u30 Z1513 30),(R Z5177 u106 106),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u48 Z2362 48),Z5705,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3248 127),(R Z6718 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4884 u106 106),Z7755,(R u79 Z752 79)⟩,⟨Z1853,(R (R Z5276 u36 36) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R Z5817 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6883 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z174,Z3733,Z7056,Z174⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5011 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2096,(R (R Z5397 u86 86) u106 106),Z2096,Z2096⟩,⟨Z2860,(R Z6168 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),Z4153,Z7333,(R u1 Z408 1)⟩,⟨Z1402,Z5103,Z1402,Z1402⟩,⟨Z2252,Z5586,Z2252,Z2252⟩,⟨Z3107,Z6556,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z622 15),Z4813,Z7618,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5206 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5731,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6745 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4918 u76 76),(R Z7796 u122 122),(R u79 Z792 79)⟩,⟨Z1901,(R Z5310 u84 84),Z1901,Z1901⟩,⟨(R u49 Z2707 49),(R Z5850 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z6922 u70 70),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z6963 u70 70),(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R Z4942 u36 36) u76 76) u86 86),(R (R Z7850 u116 116) u122 122),(R (R Z965 u81 81) u84 84)⟩,⟨(R u40 Z1935 40),(R Z5340 u86 86),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2764,Z6000,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z7102,(R u65 Z239 65)⟩,⟨(R Z1286 u81 81),(R Z5035 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2144,Z5478,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6302,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,(R Z4743 u76 76),Z7415,Z471⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5138 u36 36),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2317 u47 47),Z5631,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3165 127),Z6616,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4848,(R Z7657 u116 116),Z689⟩,⟨(R Z1735 u36 36),(R Z5238 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2530 113),(R Z5766 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z6817 u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3633,(R Z6996 u70 70),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1063,(R (R Z4972 u76 76) u106 106),Z1063,Z1063⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5361 u86 86),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2791,(R Z6064 u70 70),Z2791,Z2791⟩⟩,⟨⟨(R u15 Z308 15),Z3832,Z7132,(R u15 Z308 15)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5059 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2162,Z5533,Z2162,Z2162⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4768 u84 84) u86 86),Z7448,(R (R Z509 u76 76) u106 106)⟩,⟨(R u30 Z1501 30),Z5159,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2347,(R Z5664 u36 36),Z2347,Z2347⟩,⟨Z3217,(R Z6686 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),(R Z4869 u106 106),Z7683,(R u15 Z735 15)⟩,⟨Z1797,(R Z5260 u84 84),Z1797,Z1797⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5795,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3373,(R Z6862 u122 122),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7027 u70 70),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5380 u36 36) u86 86),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z2826 63),Z6129,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3876,(R Z7166 u122 122),Z353⟩,⟨Z1389,(R (R Z5078 u36 36) u86 86),Z1389,Z1389⟩,⟨Z2230,(R Z5559 u106 106),Z2230,Z2230⟩,⟨Z3071,Z6474,Z3071,Z3071⟩⟩,⟨⟨Z576,(R (R Z4789 u36 36) u86 86),Z7568,Z576⟩,⟨(R u30 Z1517 30),(R (R Z5193 u84 84) u86 86),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2367,(R (R Z5710 u36 36) u106 106),Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R Z6727 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4895,Z7759,(R u79 Z757 79)⟩,⟨(R Z1868 u116 116),(R Z5283 u84 84),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2656,(R Z5822 u106 106),Z2656,Z2656⟩,⟨Z3436,(R Z6889 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3745,Z7063,(R Z190 u84 84)⟩,⟨Z1235,(R (R Z5015 u36 36) u76 76),Z1235,Z1235⟩,⟨Z2108,(R Z5405 u86 86),Z2108,Z2108⟩,⟨(R u40 Z2871 40),Z6246,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z423 1),Z4416,(R Z7340 u116 116),(R u1 Z423 1)⟩,⟨Z1406,(R Z5108 u106 106),Z1406,Z1406⟩,⟨(R u48 Z2261 48),Z5600,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3120 u122 122),Z6561,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4817,Z7625,(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R Z5213 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z5736 u106 106),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6767,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4923 u76 76) u84 84),(R Z7817 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R (R Z5317 u36 36) u86 86),Z1918,Z1918⟩,⟨(R u49 Z2718 49),Z5860,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3512,(R (R Z6929 u70 70) u116 116),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R Z6936 u70 70),(R u1 Z4 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z4928 u76 76) u84 84),(R Z7839 u122 122),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1924,(R Z5325 u86 86),Z1924,Z1924⟩,⟨(R u113 Z2733 113),Z5914,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,Z7072,(R u1 Z195 1)⟩,⟨Z1262,(R (R Z5022 u76 76) u106 106),Z1262,Z1262⟩,⟨(R Z2131 u106 106),(R Z5415 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R Z4649 u106 106),Z7357,(R u65 Z440 65)⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5608 u36 36),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R Z6568 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4823,(R Z7630 u116 116),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5224 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z5751,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z6783,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3598,(R Z6973 u70 70),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R (R Z4947 u76 76) u86 86),Z979,Z979⟩,⟨(R u40 Z1940 40),(R (R Z5345 u86 86) u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2773,Z6024,Z2773,Z2773⟩⟩,⟨⟨Z262,Z3810,Z7108,Z262⟩,⟨(R u30 Z1294 30),(R (R Z5041 u76 76) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2149,(R Z5492 u106 106),Z2149,Z2149⟩,⟨Z2968,Z6328,Z2968,Z2968⟩⟩,⟨⟨Z480,(R Z4749 u76 76),Z7425,Z480⟩,⟨(R u30 Z1454 30),Z5146,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2328,Z5650,Z2328,Z2328⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩,⟨⟨Z710,Z4856,Z7665,Z710⟩,⟨(R Z1759 u106 106),(R Z5246 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2537 113),(R (R Z5772 u36 36) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6826 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7001 u70 70),(R u1 Z91 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4980 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u40 Z1983 40),(R (R Z5366 u86 86) u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2802 u86 86),(R Z6084 u70 70),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7143,(R u15 Z320 15)⟩,⟨Z1364,(R Z5064 u84 84),Z1364,Z1364⟩,⟨(R Z2210 u47 47),Z5541,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3037 63),(R Z6440 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4774 u36 36) u84 84),Z7459,(R u15 Z519 15)⟩,⟨(R u30 Z1506 30),(R Z5165 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u48 Z2352 48),Z5678,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6704 u116 116),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4876 u106 106),Z7739,(R u79 Z745 79)⟩,⟨Z1812,(R Z5266 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R Z5801 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z6875 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z147,Z3708,(R Z7032 u70 70),Z147⟩,⟨Z1171,(R (R Z5002 u36 36) u76 76),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5387 u86 86),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z2846 127),Z6148,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3883,(R Z7172 u122 122),(R u40 Z366 40)⟩,⟨Z1395,(R Z5083 u86 86),Z1395,Z1395⟩,⟨Z2241,(R Z5571 u106 106),Z2241,Z2241⟩,⟨Z3087,(R Z6492 u122 122),Z3087,Z3087⟩⟩,⟨⟨Z587,(R Z4794 u86 86),(R Z7594 u116 116),Z587⟩,⟨(R u30 Z1525 30),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2394,(R Z5718 u106 106),Z2394,Z2394⟩,⟨(R u127 Z3257 127),Z6733,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4907 u76 76),Z7764,(R u15 Z763 15)⟩,⟨Z1885,(R (R Z5292 u84 84) u106 106),Z1885,Z1885⟩,⟨(R Z2671 u36 36),Z5837,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3460,(R Z6896 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R Z6941 u70 70),(R u1 Z8 1)⟩,⟨Z936,(R (R Z4935 u76 76) u84 84),(R Z7843 u116 116),Z936⟩,⟨(R u40 Z1928 40),(R (R Z5330 u36 36) u86 86),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2744 113),(R Z5956 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3765,Z7080,(R u1 Z212 1)⟩,⟨Z1268,(R Z5027 u76 76),Z1268,Z1268⟩,⟨Z2137,(R Z5436 u106 106),Z2137,Z2137⟩,⟨(R u49 Z2921 49),(R Z6282 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4735 u76 76) u86 86),(R Z7387 u122 122),(R u65 Z449 65)⟩,⟨Z1421,Z5127,Z1421,Z1421⟩,⟨Z2300,(R Z5615 u36 36),Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4829,Z7646,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5228 u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2519 49),(R Z5758 u36 36),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3297 127),(R Z6790 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z6978 u70 70),(R u1 Z39 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4953 u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1944,(R Z5351 u86 86),Z1944,Z1944⟩,⟨Z2777,(R Z6038 u70 70),Z2777,Z2777⟩⟩,⟨⟨Z268,Z3816,Z7114,Z268⟩,⟨(R u30 Z1301 30),(R Z5046 u76 76),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2153,Z5519,Z2153,Z2153⟩,⟨Z2984,(R Z6340 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z484,Z4754,Z7430,Z484⟩,⟨Z1492,(R (R Z5150 u36 36) u106 106),Z1492,Z1492⟩,⟨Z2339,Z5654,Z2339,Z2339⟩,⟨(R u30 Z3192 30),(R Z6672 u122 122),(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4860 u36 36),Z7676,(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1763 u106 106),(R Z5250 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2543 49),(R Z5786 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7011 u70 70),(R u1 Z104 1)⟩,⟨Z1086,(R (R Z4984 u76 76) u106 106),Z1086,Z1086⟩,⟨Z2015,(R Z5371 u86 86),Z2015,Z2015⟩,⟨Z2806,(R Z6096 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3862,Z7158,(R u79 Z335 79)⟩,⟨Z1371,(R Z5071 u84 84),Z1371,Z1371⟩,⟨Z2217,(R Z5548 u36 36),Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z6448 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4781 u84 84),(R Z7478 u122 122),(R u79 Z550 79)⟩,⟨(R u30 Z1510 30),(R Z5173 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u48 Z2359 48),(R Z5690 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3237 63),(R Z6713 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4881,Z7746,(R u79 Z749 79)⟩,⟨Z1817,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5810,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R Z6880 u122 122),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3718,(R (R Z7036 u70 70) u122 122),(R Z164 u36 36)⟩,⟨(R u88 Z1218 88),(R Z5006 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2084,(R Z5394 u86 86),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z6160 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3995,Z7305,(R u88 Z396 88)⟩,⟨Z1399,Z5090,Z1399,Z1399⟩,⟨Z2246,Z5579,Z2246,Z2246⟩,⟨Z3095,Z6546,Z3095,Z3095⟩⟩,⟨⟨Z591,Z4804,(R Z7604 u122 122),Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5202 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u112 112),(R Z5725 u106 106),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3261 127),Z6742,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4913 u76 76),(R Z7768 u122 122),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1896,(R (R Z5297 u84 84) u106 106),Z1896,Z1896⟩,⟨(R u49 Z2701 49),(R Z5844 u106 106),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R (R Z6900 u70 70) u122 122),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z6959 u70 70),(R u1 Z18 1)⟩,⟨Z960,(R (R Z4939 u76 76) u86 86),(R (R Z7847 u116 116) u122 122),Z960⟩,⟨Z1932,(R Z5337 u86 86),Z1932,Z1932⟩,⟨Z2757,Z5990,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7098,(R u65 Z233 65)⟩,⟨(R Z1282 u81 81),(R Z5031 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2141,(R (R Z5466 u36 36) u106 106),Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R Z6292 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R Z4740 u76 76),(R Z7395 u116 116),Z459⟩,⟨(R (R Z1441 u76 76) u84 84),Z5135,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2304,Z5623,Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z6608,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u30 Z685 30),(R Z4839 u36 36),Z7650,(R u30 Z685 30)⟩,⟨Z1712,(R Z5235 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R Z5762 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z6992 u70 70),(R u65 Z63 65)⟩,⟨Z1025,(R Z4968 u76 76),Z1025,Z1025⟩,⟨Z1967,(R Z5355 u86 86),Z1967,Z1967⟩,⟨Z2782,(R Z6056 u70 70),Z2782,Z2782⟩⟩,⟨⟨Z272,Z3829,Z7128,Z272⟩,⟨Z1317,(R Z5055 u76 76),Z1317,Z1317⟩,⟨Z2157,Z5530,Z2157,Z2157⟩,⟨Z2989,Z6410,Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),(R Z4761 u106 106),Z7444,(R Z506 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5156 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2343,Z5661,Z2343,Z2343⟩,⟨(R u30 Z3197 30),Z6682,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4866 u36 36),Z7680,(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),(R Z5257 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2549 49),Z5791,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3363,Z6846,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R (R Z7015 u70 70) u122 122),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),(R Z4991 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2027 u104 104),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6108,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,Z7163,(R u79 Z344 79)⟩,⟨Z1382,(R Z5075 u86 86),Z1382,Z1382⟩,⟨Z2224,(R Z5552 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6462,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4786 u86 86),(R Z7485 u122 122),(R u79 Z557 79)⟩,⟨(R u30 Z1514 30),Z5186,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u48 Z2363 48),Z5707,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3249 127),(R Z6719 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4886 u106 106),(R Z7756 u116 116),(R u79 Z753 79)⟩,⟨Z1859,(R Z5277 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2636 113),(R Z5818 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z6885 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z180,Z3735,Z7058,Z180⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5012 u36 36) u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2102,(R (R Z5400 u86 86) u106 106),Z2102,Z2102⟩,⟨(R u40 Z2862 40),Z6234,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z411 1),Z4155,Z7337,(R u1 Z411 1)⟩,⟨Z1403,Z5104,Z1403,Z1403⟩,⟨(R u48 Z2254 48),(R Z5588 u36 36),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3116,(R Z6557 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z634 15),Z4814,(R Z7620 u116 116),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5207 u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5732 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6746,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4919 u76 76),Z7810,(R (R Z810 u76 76) u112 112)⟩,⟨Z1905,(R Z5311 u84 84),Z1905,Z1905⟩,⟨(R u49 Z2712 49),(R Z5851 u106 106),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,(R Z6923 u70 70),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z6968 u70 70) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4943 u76 76) u86 86),(R Z7851 u122 122),(R (R Z966 u81 81) u84 84)⟩,⟨(R u40 Z1936 40),(R Z5341 u86 86),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2766,Z6008,Z2766,Z2766⟩⟩,⟨⟨(R Z244 u70 70),Z3795,Z7103,(R Z244 u70 70)⟩,⟨(R Z1287 u81 81),(R (R Z5036 u76 76) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2145,(R Z5481 u106 106),Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6304,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,(R (R Z4744 u76 76) u106 106),(R Z7420 u116 116),Z472⟩,⟨(R (R Z1446 u76 76) u84 84),Z5139,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2318 u47 47),(R Z5635 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3166 127),(R Z6620 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4849 u36 36),Z7658,(R u30 Z690 30)⟩,⟨(R Z1736 u36 36),(R Z5239 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2531 113),(R Z5767 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,Z6819,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z6997 u70 70),(R u65 Z70 65)⟩,⟨Z1065,(R Z4976 u76 76),Z1065,Z1065⟩,⟨(R Z1975 u70 70),(R Z5362 u86 86),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2793,(R Z6068 u70 70),Z2793,Z2793⟩⟩,⟨⟨(R u15 Z309 15),Z3842,Z7133,(R u15 Z309 15)⟩,⟨Z1341,(R Z5060 u84 84),Z1341,Z1341⟩,⟨Z2189,Z5534,Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6428,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4770 u84 84),Z7449,(R Z510 u106 106)⟩,⟨(R u30 Z1502 30),Z5160,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2348,(R (R Z5665 u36 36) u106 106),Z2348,Z2348⟩,⟨(R Z3224 u122 122),(R Z6688 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4870,(R Z7684 u122 122),(R (R u15 Z741 15) u47 47)⟩,⟨Z1798,(R (R Z5261 u84 84) u106 106),Z1798,Z1798⟩,⟨Z2594,(R Z5796 u106 106),Z2594,Z2594⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R (R Z7028 u70 70) u116 116),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R Z4996 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5381 u36 36) u86 86),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z2834 127),Z6130,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3878,(R Z7167 u116 116),Z354⟩,⟨Z1390,(R Z5079 u86 86),Z1390,Z1390⟩,⟨Z2236,Z5563,Z2236,Z2236⟩,⟨Z3073,Z6476,Z3073,Z3073⟩⟩,⟨⟨Z579,(R Z4790 u86 86),Z7573,Z579⟩,⟨(R u30 Z1518 30),(R (R Z5194 u84 84) u86 86),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2373,(R Z5714 u36 36),Z2373,Z2373⟩,⟨(R u127 Z3253 127),(R (R Z6728 u70 70) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4901,(R Z7760 u116 116),(R u15 Z759 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5284 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2662,Z5825,Z2662,Z2662⟩,⟨Z3437,(R Z6891 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3756,Z7066,(R (R Z191 u76 76) u84 84)⟩,⟨Z1236,(R (R Z5018 u36 36) u76 76),Z1236,Z1236⟩,⟨Z2121,(R Z5406 u86 86),Z2121,Z2121⟩,⟨(R Z2881 u24 24),Z6248,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4593 u106 106),Z7341,(R u1 Z424 1)⟩,⟨Z1407,Z5112,Z1407,Z1407⟩,⟨Z2276,(R Z5601 u106 106),Z2276,Z2276⟩,⟨(R (R Z3121 u116 116) u122 122),Z6562,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4818,(R Z7626 u122 122),(R u79 Z647 79)⟩,⟨(R u88 Z1649 88),(R Z5214 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5737 u106 106),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 Z3271 63),Z6774,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4924 u76 76) u84 84),Z7833,(R u82 Z910 82)⟩,⟨Z1919,(R Z5318 u86 86),Z1919,Z1919⟩,⟨(R u49 Z2719 49),Z5866,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3514,(R Z6930 u70 70),Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z6937 u70 70),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z4929 u76 76) u84 84),(R Z7840 u116 116),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u40 Z1925 40),(R Z5326 u86 86),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2738 113),Z5922,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3762,Z7074,(R u1 Z199 1)⟩,⟨Z1264,(R Z5023 u76 76),Z1264,Z1264⟩,⟨(R Z2133 u106 106),(R Z5416 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2914 49),Z6272,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4651 u106 106),Z7360,(R u65 Z441 65)⟩,⟨Z1412,Z5118,Z1412,Z1412⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5609 u36 36),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3128 63),Z6572,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4824,(R (R Z7631 u116 116) u122 122),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5225 u36 36) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),Z5752,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),Z6785,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R Z6974 u70 70),Z35⟩,⟨Z980,(R (R Z4949 u76 76) u86 86),Z980,Z980⟩,⟨Z1941,(R Z5346 u86 86),Z1941,Z1941⟩,⟨Z2774,(R Z6028 u122 122),Z2774,Z2774⟩⟩,⟨⟨Z263,Z3811,Z7109,Z263⟩,⟨(R u30 Z1295 30),(R Z5042 u76 76),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2150,(R Z5493 u106 106),Z2150,Z2150⟩,⟨Z2977,Z6330,Z2977,Z2977⟩⟩,⟨⟨Z481,(R Z4750 u76 76),Z7426,Z481⟩,⟨(R u30 Z1455 30),Z5147,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2329,Z5651,Z2329,Z2329⟩,⟨Z3188,Z6660,Z3188,Z3188⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4857,Z7673,(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1760 u106 106),(R Z5247 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5773 u36 36) u106 106),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3327,Z6827,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z7006 u70 70) u116 116),(R u1 Z92 1)⟩,⟨(R Z1075 u81 81),(R (R Z4981 u36 36) u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z1984 40),(R Z5367 u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2803 u86 86),(R Z6088 u70 70),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R Z7149 u116 116),(R u79 Z328 79)⟩,⟨Z1366,(R Z5065 u84 84),Z1366,Z1366⟩,⟨(R Z2211 u47 47),(R Z5542 u36 36),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3045 127),Z6441,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4775 u84 84),(R Z7465 u116 116),(R u15 Z524 15)⟩,⟨(R u30 Z1507 30),Z5166,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2354,Z5679,Z2354,Z2354⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6708 u116 116) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z746 79),Z4877,Z7743,(R u79 Z746 79)⟩,⟨Z1813,(R Z5267 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2607 49),Z5804,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3394,Z6876,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z149,Z3710,(R (R Z7033 u70 70) u122 122),Z149⟩,⟨Z1181,(R Z5003 u76 76),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5388 u86 86),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z2847 127),Z6150,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u40 Z371 40),Z3885,Z7295,(R u40 Z371 40)⟩,⟨Z1396,(R Z5085 u86 86),Z1396,Z1396⟩,⟨Z2242,Z5574,Z2242,Z2242⟩,⟨Z3091,Z6536,Z3091,Z3091⟩⟩,⟨⟨Z588,(R Z4796 u86 86),Z7595,Z588⟩,⟨Z1553,(R (R Z5199 u84 84) u86 86),Z1553,Z1553⟩,⟨(R (R Z2395 u106 106) u112 112),Z5722,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z6735,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4910 u76 76),(R Z7765 u122 122),(R u15 Z764 15)⟩,⟨Z1887,(R (R Z5293 u84 84) u106 106),Z1887,Z1887⟩,⟨(R Z2672 u36 36),(R Z5838 u106 106),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3463,(R Z6897 u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R (R Z6943 u70 70) u116 116),(R u1 Z9 1)⟩,⟨Z937,(R (R Z4936 u76 76) u84 84),Z7844,Z937⟩,⟨Z1929,(R Z5331 u86 86),Z1929,Z1929⟩,⟨(R u113 Z2745 113),Z5960,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3767,(R Z7081 u122 122),(R u1 Z213 1)⟩,⟨Z1274,(R Z5028 u76 76),Z1274,Z1274⟩,⟨Z2138,(R Z5447 u106 106),Z2138,Z2138⟩,⟨(R u49 Z2927 49),Z6286,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4737 u76 76),(R Z7389 u116 116),(R u65 Z450 65)⟩,⟨Z1424,(R Z5128 u36 36),Z1424,Z1424⟩,⟨Z2301,Z5617,Z2301,Z2301⟩,⟨(R u127 Z3152 127),(R Z6592 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u30 Z677 30),Z4835,Z7647,(R u30 Z677 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5232 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),(R Z5759 u36 36),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3299 127),Z6791,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z6979 u70 70) u116 116),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),(R Z4957 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1955,(R Z5352 u86 86),Z1955,Z1955⟩,⟨Z2778,(R Z6040 u70 70),Z2778,Z2778⟩⟩,⟨⟨Z269,Z3817,(R Z7115 u116 116),Z269⟩,⟨Z1304,(R Z5048 u76 76),Z1304,Z1304⟩,⟨Z2154,Z5520,Z2154,Z2154⟩,⟨Z2986,Z6344,Z2986,Z2986⟩⟩,⟨⟨Z485,(R Z4758 u36 36),(R Z7431 u116 116),Z485⟩,⟨Z1493,(R Z5152 u36 36),Z1493,Z1493⟩,⟨Z2340,Z5655,Z2340,Z2340⟩,⟨Z3194,Z6676,Z3194,Z3194⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4861 u36 36) u106 106),(R Z7677 u122 122),(R (R Z722 u70 70) u94 94)⟩,⟨Z1765,(R (R Z5251 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2544 49),(R Z5787 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,Z6843,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7012 u70 70),(R u65 Z115 65)⟩,⟨(R u30 Z1096 30),(R Z4988 u76 76),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2016,(R Z5372 u86 86),Z2016,Z2016⟩,⟨(R u63 Z2808 63),(R (R Z6098 u70 70) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,Z7159,(R u79 Z340 79)⟩,⟨Z1375,(R Z5072 u84 84),Z1375,Z1375⟩,⟨Z2218,(R Z5549 u36 36),Z2218,Z2218⟩,⟨(R u127 Z3056 127),Z6454,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4782 u84 84),(R Z7480 u116 116),(R u79 Z551 79)⟩,⟨(R u30 Z1511 30),(R Z5175 u106 106),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u48 Z2360 48),(R Z5691 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3241 63),(R Z6715 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4882,(R Z7747 u122 122),(R u79 Z750 79)⟩,⟨Z1846,(R (R Z5274 u36 36) u84 84),Z1846,Z1846⟩,⟨(R u113 Z2633 113),Z5814,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R Z6881 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3719,Z7053,(R Z165 u36 36)⟩,⟨(R u88 Z1228 88),(R Z5009 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2089,(R Z5395 u86 86),Z2089,Z2089⟩,⟨Z2855,Z6164,Z2855,Z2855⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4009 u36 36),Z7330,(R (R Z401 u70 70) u104 104)⟩,⟨Z1400,Z5093,Z1400,Z1400⟩,⟨(R u48 Z2248 48),Z5584,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3096,Z6548,Z3096,Z3096⟩⟩,⟨⟨Z618,Z4805,Z7610,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5203 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u106 106),Z5729,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3263 127),Z6743,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4914 u76 76) u106 106),Z7789,(R u79 Z786 79)⟩,⟨Z1899,(R Z5304 u84 84),Z1899,Z1899⟩,⟨(R u49 Z2705 49),(R Z5845 u106 106),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3498,(R Z6917 u70 70),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z6961 u70 70),(R u65 Z19 65)⟩,⟨Z961,(R (R Z4940 u76 76) u86 86),(R Z7848 u122 122),Z961⟩,⟨Z1933,(R Z5338 u86 86),Z1933,Z1933⟩,⟨Z2762,Z5992,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7099,(R u65 Z237 65)⟩,⟨(R Z1283 u81 81),(R Z5033 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2142,Z5473,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6300,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z460,(R (R Z4741 u36 36) u76 76),(R Z7397 u122 122),Z460⟩,⟨(R Z1442 u84 84),Z5136,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2312,Z5624,Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6610,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z686,Z4841,(R Z7651 u122 122),Z686⟩,⟨(R Z1733 u36 36),(R Z5236 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2527 113),(R Z5763 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z6815 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3620,(R Z6993 u70 70),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1046,(R (R Z4969 u36 36) u76 76),Z1046,Z1046⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5356 u86 86) u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2787,(R Z6061 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z273,Z3830,Z7129,Z273⟩,⟨(R u82 Z1322 82),(R Z5056 u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2158,Z5531,Z2158,Z2158⟩,⟨Z2990,Z6412,Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4765,Z7445,(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),Z5157,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,Z5662,Z2344,Z2344⟩,⟨Z3198,Z6684,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),(R Z4867 u36 36),(R Z7681 u122 122),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),(R (R Z5258 u36 36) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2573 113),Z5793,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3366,(R Z6847 u122 122),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R Z7025 u70 70),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R Z4992 u36 36) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5376 u36 36) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),Z6112,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R Z7164 u116 116),(R u79 Z346 79)⟩,⟨Z1387,(R Z5076 u86 86),Z1387,Z1387⟩,⟨Z2225,Z5556,Z2225,Z2225⟩,⟨(R u127 Z3063 127),Z6464,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4787 u86 86),(R Z7486 u116 116),(R Z562 u76 76)⟩,⟨(R u30 Z1515 30),Z5191,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u48 Z2364 48),(R Z5708 u36 36),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),(R Z6721 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4887 u106 106),Z7757,(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5278 u84 84) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2645 u116 116),(R Z5820 u106 106),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3432,(R Z6886 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3739,Z7059,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5013 u36 36) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2104,(R (R Z5401 u86 86) u106 106),Z2104,Z2104⟩,⟨(R u40 Z2865 40),Z6242,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4191 u84 84) u86 86),Z7338,(R u1 Z414 1)⟩,⟨Z1404,(R Z5105 u36 36),Z1404,Z1404⟩,⟨(R u48 Z2255 48),(R Z5598 u36 36),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6558 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z643,Z4815,Z7621,Z643⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5210 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6747 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R Z7811 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,(R Z5312 u84 84),Z1906,Z1906⟩,⟨(R u49 Z2713 49),(R Z5852 u106 106),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3508,(R Z6924 u70 70),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z6969 u70 70),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4944 u76 76) u86 86),(R (R Z7852 u116 116) u122 122),(R (R Z967 u81 81) u84 84)⟩,⟨(R u40 Z1937 40),(R (R Z5342 u36 36) u86 86),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2767,Z6012,Z2767,Z2767⟩⟩,⟨⟨Z250,Z3797,(R Z7104 u116 116),Z250⟩,⟨Z1288,(R (R Z5037 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2146,(R Z5488 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6310,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z474,(R Z4745 u76 76),Z7421,Z474⟩,⟨Z1447,Z5140,Z1447,Z1447⟩,⟨(R Z2319 u47 47),(R Z5637 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3175,Z6624,Z3175,Z3175⟩⟩,⟨⟨(R u30 Z691 30),Z4850,Z7662,(R u30 Z691 30)⟩,⟨Z1737,(R (R Z5240 u84 84) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R (R Z5768 u36 36) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,Z6823,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3637,(R (R Z6998 u70 70) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4977 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5363 u36 36) u86 86),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2796,(R Z6072 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u15 Z314 15),Z3845,(R Z7134 u116 116),(R u15 Z314 15)⟩,⟨Z1343,(R Z5061 u84 84),Z1343,Z1343⟩,⟨Z2191,(R Z5535 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3023 63),Z6430,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4771 u84 84),(R Z7450 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R u30 Z1503 30),Z5162,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u48 Z2349 48),(R Z5669 u36 36),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6692 u116 116),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4873,(R Z7685 u116 116),(R u79 Z742 79)⟩,⟨Z1799,(R Z5262 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2595 49),(R Z5797 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,Z6870,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R Z7029 u70 70),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R Z4999 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5382 u86 86),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z2837 127),Z6132,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u40 Z357 40),Z3880,(R Z7169 u122 122),(R u40 Z357 40)⟩,⟨Z1392,(R Z5080 u86 86),Z1392,Z1392⟩,⟨Z2237,Z5564,Z2237,Z2237⟩,⟨Z3082,(R Z6484 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z580,(R Z4791 u86 86),(R Z7577 u122 122),Z580⟩,⟨(R u30 Z1519 30),(R (R Z5195 u84 84) u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2382,(R Z5715 u36 36),Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R Z6729 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4902,Z7761,(R u15 Z760 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5289 u84 84),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2665,Z5829,Z2665,Z2665⟩,⟨Z3439,(R Z6892 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3758,(R Z7067 u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨Z1257,(R (R Z5019 u36 36) u76 76),Z1257,Z1257⟩,⟨Z2122,(R Z5407 u86 86),Z2122,Z2122⟩,⟨(R u88 Z2889 88),Z6254,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4617,(R Z7342 u122 122),(R u1 Z426 1)⟩,⟨Z1408,Z5113,Z1408,Z1408⟩,⟨(R (R Z2289 u106 106) u112 112),Z5605,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3122 u116 116),Z6564,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4819 u106 106),(R Z7627 u116 116),(R u79 Z648 79)⟩,⟨(R u88 Z1650 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5740,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6777,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z4925 u76 76) u84 84),Z7835,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1920,(R (R Z5320 u86 86) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2727 113),Z5868,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R (R Z6931 u70 70) u122 122),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R Z6938 u70 70),(R u1 Z6 1)⟩,⟨Z917,(R (R (R Z4930 u76 76) u84 84) u106 106),(R (R Z7841 u116 116) u122 122),Z917⟩,⟨(R u40 Z1926 40),(R Z5328 u86 86),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2739 113),Z5930,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7077,(R u1 Z200 1)⟩,⟨Z1265,(R Z5024 u76 76),Z1265,Z1265⟩,⟨(R Z2134 u106 106),(R Z5417 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2917 49),Z6276,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u76 76),(R Z7361 u122 122),(R u65 Z446 65)⟩,⟨Z1413,(R Z5120 u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5611 u36 36),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3138 63),Z6580,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4825,(R Z7632 u122 122),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5226 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R Z5753 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z6788,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,(R Z6976 u70 70),(R u1 Z36 1)⟩,⟨Z990,(R (R Z4950 u76 76) u86 86),Z990,Z990⟩,⟨Z1942,(R Z5349 u86 86),Z1942,Z1942⟩,⟨Z2775,(R Z6030 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z266,Z3813,Z7112,Z266⟩,⟨Z1298,(R Z5044 u76 76),Z1298,Z1298⟩,⟨Z2151,Z5510,Z2151,Z2151⟩,⟨Z2978,Z6332,Z2978,Z2978⟩⟩,⟨⟨Z482,(R Z4751 u84 84),Z7428,Z482⟩,⟨Z1490,(R Z5148 u36 36),Z1490,Z1490⟩,⟨Z2330,Z5652,Z2330,Z2330⟩,⟨Z3189,(R Z6664 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R Z719 u70 70),Z4858,Z7674,(R Z719 u70 70)⟩,⟨Z1761,(R (R Z5248 u36 36) u84 84),Z1761,Z1761⟩,⟨Z2541,(R Z5776 u36 36),Z2541,Z2541⟩,⟨Z3328,(R Z6828 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R Z7007 u70 70),(R u1 Z101 1)⟩,⟨(R u30 Z1084 30),(R Z4982 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1989,(R Z5368 u86 86),Z1989,Z1989⟩,⟨(R Z2804 u86 86),(R (R Z6090 u70 70) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,Z7150,(R u79 Z331 79)⟩,⟨Z1369,(R (R Z5066 u84 84) u106 106),Z1369,Z1369⟩,⟨(R Z2212 u47 47),(R Z5543 u36 36),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3049 127),Z6444,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4776 u84 84),Z7466,(R u15 Z525 15)⟩,⟨(R u30 Z1508 30),Z5169,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2355,(R Z5680 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z6710 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4878,Z7744,(R u79 Z747 79)⟩,⟨Z1814,(R (R Z5268 u36 36) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2609 49),Z5805,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,(R Z6877 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3713,(R (R Z7034 u70 70) u116 116),Z158⟩,⟨(R u88 Z1216 88),(R Z5004 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5389 u86 86),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u127 Z2849 127),Z6152,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3886,Z7299,(R Z374 u24 24)⟩,⟨Z1397,(R Z5086 u86 86),Z1397,Z1397⟩,⟨(R u48 Z2243 48),Z5575,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3092,Z6538,Z3092,Z3092⟩⟩,⟨⟨Z589,(R Z4797 u86 86),(R Z7596 u122 122),Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5200 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),Z5723,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z6736,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4911 u36 36) u76 76),(R Z7766 u116 116),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1893,(R (R Z5295 u84 84) u106 106),Z1893,Z1893⟩,⟨(R Z2673 u36 36),(R Z5840 u106 106),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3464,(R (R Z6898 u70 70) u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z6944 u70 70),(R u1 Z12 1)⟩,⟨Z940,(R (R Z4937 u76 76) u86 86),(R Z7845 u122 122),Z940⟩,⟨Z1930,(R (R Z5333 u86 86) u106 106),Z1930,Z1930⟩,⟨Z2753,Z5968,Z2753,Z2753⟩⟩,⟨⟨Z218,Z3769,Z7095,Z218⟩,⟨Z1277,(R (R Z5029 u76 76) u106 106),Z1277,Z1277⟩,⟨Z2139,(R Z5457 u106 106),Z2139,Z2139⟩,⟨(R u49 Z2929 49),Z6288,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4738 u76 76),Z7390,(R u65 Z452 65)⟩,⟨Z1427,Z5129,Z1427,Z1427⟩,⟨Z2302,(R Z5618 u106 106),Z2302,Z2302⟩,⟨(R u127 Z3153 127),Z6596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u30 Z679 30),Z4836,Z7648,(R u30 Z679 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5233 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5760 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u112 112),(R Z6792 u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z6980 u70 70),(R u1 Z42 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4959 u76 76) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1956,(R (R Z5353 u36 36) u86 86),Z1956,Z1956⟩,⟨Z2779,(R Z6052 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z270,Z3823,Z7116,Z270⟩,⟨(R u30 Z1307 30),(R Z5050 u76 76),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2155,Z5521,Z2155,Z2155⟩,⟨Z2987,(R Z6348 u122 122),Z2987,Z2987⟩⟩,⟨⟨Z491,Z4759,Z7432,Z491⟩,⟨(R Z1494 u94 94),(R Z5154 u36 36),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2341,(R Z5656 u106 106),Z2341,Z2341⟩,⟨(R u30 Z3195 30),(R Z6678 u116 116),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4863 u36 36),Z7678,(R (R Z723 u70 70) u94 94)⟩,⟨Z1783,(R Z5255 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2546 49),(R Z5789 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z6844,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R (R Z7013 u70 70) u116 116),(R u65 Z116 65)⟩,⟨Z1129,(R Z4989 u76 76),Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R (R Z5373 u36 36) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z6100 u70 70) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R Z7160 u116 116),(R u79 Z341 79)⟩,⟨Z1376,(R Z5073 u86 86),Z1376,Z1376⟩,⟨Z2219,(R Z5550 u36 36),Z2219,Z2219⟩,⟨(R u127 Z3057 127),Z6456,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4783 u84 84),Z7481,(R u79 Z555 79)⟩,⟨(R u30 Z1512 30),(R Z5176 u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u48 Z2361 48),Z5701,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6716 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4883 u106 106),Z7754,(R u79 Z751 79)⟩,⟨Z1848,(R (R Z5275 u36 36) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2634 113),Z5816,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R Z6882 u116 116) u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3722,Z7055,(R Z167 u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5010 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2095,(R Z5396 u86 86),Z2095,Z2095⟩,⟨Z2859,(R Z6166 u122 122),Z2859,Z2859⟩⟩,⟨⟨Z406,(R Z4121 u84 84),(R Z7331 u122 122),Z406⟩,⟨Z1401,(R Z5095 u106 106),Z1401,Z1401⟩,⟨(R u48 Z2249 48),Z5585,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3097,Z6552,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4806 u106 106),(R Z7611 u122 122),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5205 u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),Z5730,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z6744,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4916 u76 76),(R Z7794 u116 116),(R u79 Z787 79)⟩,⟨Z1900,(R Z5305 u84 84),Z1900,Z1900⟩,⟨(R u49 Z2706 49),(R Z5846 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R Z6920 u70 70),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R Z6962 u70 70),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4941 u76 76) u86 86),(R Z7849 u116 116),(R (R Z964 u81 81) u84 84)⟩,⟨Z1934,(R Z5339 u86 86),Z1934,Z1934⟩,⟨Z2763,Z5996,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z238 65),Z3793,Z7101,(R u65 Z238 65)⟩,⟨(R Z1285 u81 81),(R Z5034 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2143,(R Z5474 u106 106),Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z6301,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z463,(R Z4742 u76 76),Z7413,Z463⟩,⟨(R (R Z1444 u76 76) u84 84),Z5137,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2316 u47 47),Z5630,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3164 127),Z6612,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4842 u106 106),Z7655,(R u30 Z688 30)⟩,⟨(R Z1734 u36 36),(R (R Z5237 u36 36) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2528 113),(R Z5765 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z6816,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z6995 u70 70),(R u65 Z65 65)⟩,⟨Z1048,(R Z4970 u76 76),Z1048,Z1048⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5360 u86 86),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2790,(R Z6062 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z300,Z3831,Z7131,Z300⟩,⟨(R u82 Z1328 82),(R (R Z5057 u84 84) u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2159,(R Z5532 u36 36),Z2159,Z2159⟩,⟨Z2991,Z6416,Z2991,Z2991⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4766,Z7447,(R (R Z508 u76 76) u106 106)⟩,⟨Z1499,(R Z5158 u106 106),Z1499,Z1499⟩,⟨Z2345,(R Z5663 u36 36),Z2345,Z2345⟩,⟨Z3211,(R Z6685 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z733 15),Z4868,(R Z7682 u116 116),(R u15 Z733 15)⟩,⟨Z1796,(R Z5259 u84 84),Z1796,Z1796⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5794,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3372,Z6861,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R (R Z7026 u70 70) u122 122),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z4993 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,(R (R Z5379 u36 36) u86 86),Z2029,Z2029⟩,⟨(R u63 Z2821 63),Z6120,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z349,Z3875,Z7165,Z349⟩,⟨Z1388,(R Z5077 u86 86),Z1388,Z1388⟩,⟨Z2229,Z5557,Z2229,Z2229⟩,⟨Z3068,Z6472,Z3068,Z3068⟩⟩,⟨⟨Z567,(R Z4788 u86 86),(R Z7488 u122 122),Z567⟩,⟨(R u30 Z1516 30),Z5192,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2366,(R Z5709 u36 36),Z2366,Z2366⟩,⟨(R u127 Z3251 127),(R Z6726 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4888 u106 106),(R Z7758 u122 122),(R u79 Z755 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5282 u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2652,(R Z5821 u106 106),Z2652,Z2652⟩,⟨Z3434,(R Z6888 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3741,Z7062,(R Z189 u76 76)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2107,(R (R Z5402 u86 86) u106 106),Z2107,Z2107⟩,⟨Z2870,Z6244,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),(R Z4396 u106 106),Z7339,(R u1 Z415 1)⟩,⟨Z1405,Z5106,Z1405,Z1405⟩,⟨Z2258,Z5599,Z2258,Z2258⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6560 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4816 u36 36),(R Z7622 u122 122),(R u79 Z645 79)⟩,⟨Z1606,(R Z5211 u84 84),Z1606,Z1606⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z5735 u106 106),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3269 63),Z6764,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4921 u76 76) u84 84) u86 86),Z7813,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5316 u86 86),Z1912,Z1912⟩,⟨(R u49 Z2717 49),Z5855,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3510,(R Z6927 u70 70),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R (R Z6970 u70 70) u122 122),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u40 Z1938 40),(R Z5343 u86 86),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2768,Z6016,Z2768,Z2768⟩⟩,⟨⟨Z255,Z3799,Z7105,Z255⟩,⟨Z1291,(R (R Z5039 u76 76) u106 106),Z1291,Z1291⟩,⟨Z2147,(R Z5489 u106 106),Z2147,Z2147⟩,⟨(R Z2961 u122 122),Z6312,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z475,(R Z4746 u76 76),(R Z7422 u122 122),Z475⟩,⟨(R u30 Z1452 30),(R Z5141 u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2326,Z5640,Z2326,Z2326⟩,⟨Z3177,(R Z6628 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z693,Z4851,Z7663,Z693⟩,⟨Z1750,(R Z5244 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2534 113),(R (R Z5769 u36 36) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z6824,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z6999 u70 70),Z88⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4978 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1977,(R Z5364 u86 86),Z1977,Z1977⟩,⟨Z2800,(R Z6080 u70 70),Z2800,Z2800⟩⟩,⟨⟨(R u15 Z315 15),Z3847,Z7135,(R u15 Z315 15)⟩,⟨Z1356,(R Z5062 u84 84),Z1356,Z1356⟩,⟨Z2203,Z5539,Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6436,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4772 u84 84),Z7451,Z512⟩,⟨(R u30 Z1504 30),Z5163,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u48 Z2350 48),(R Z5671 u36 36),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3226 u94 94) u122 122),Z6696,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4874,(R (R Z7686 u116 116) u122 122),(R u79 Z743 79)⟩,⟨Z1800,(R Z5263 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2596 49),(R Z5799 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z6873 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7030 u70 70) u122 122),Z141⟩,⟨(R u88 Z1161 88),(R Z5000 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2040 40),(R (R Z5383 u86 86) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2840 127),Z6136,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u40 Z360 40),Z3881,(R Z7170 u116 116),(R u40 Z360 40)⟩,⟨Z1393,(R (R Z5081 u86 86) u106 106),Z1393,Z1393⟩,⟨Z2238,(R Z5569 u106 106),Z2238,Z2238⟩,⟨Z3085,Z6486,Z3085,Z3085⟩⟩,⟨⟨Z581,(R (R Z4792 u86 86) u106 106),Z7589,Z581⟩,⟨(R u30 Z1520 30),(R (R Z5196 u84 84) u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2383,(R Z5716 u36 36),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R (R Z6730 u70 70) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4904 u76 76) u84 84),(R Z7762 u122 122),(R u15 Z761 15)⟩,⟨Z1871,(R Z5290 u84 84),Z1871,Z1871⟩,⟨(R Z2668 u36 36),Z5835,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3449,(R Z6893 u70 70),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3759,Z7069,(R (R Z193 u76 76) u84 84)⟩,⟨Z1259,(R (R Z5020 u36 36) u76 76),Z1259,Z1259⟩,⟨Z2125,(R Z5409 u86 86),Z2125,Z2125⟩,⟨(R u88 Z2900 88),Z6256,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4623 u106 106),Z7354,(R u65 Z434 65)⟩,⟨Z1409,Z5114,Z1409,Z1409⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5606,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6565 u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4820,Z7628,(R u79 Z656 79)⟩,⟨(R u88 Z1652 88),(R Z5222 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2509 49),Z5744,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z6780,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z4926 u76 76) u84 84),(R Z7836 u122 122),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1922,(R Z5321 u86 86),Z1922,Z1922⟩,⟨(R u113 Z2731 113),Z5872,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,(R Z6933 u70 70),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38157 ok38157)
