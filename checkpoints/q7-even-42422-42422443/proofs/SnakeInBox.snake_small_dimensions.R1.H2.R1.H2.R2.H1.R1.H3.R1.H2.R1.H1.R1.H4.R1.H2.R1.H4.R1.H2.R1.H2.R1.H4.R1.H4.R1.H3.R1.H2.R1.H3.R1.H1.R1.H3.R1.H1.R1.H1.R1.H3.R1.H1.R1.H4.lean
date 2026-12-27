import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 108857020432444) (lf 57349)) (node (lf 15101075617) (lf 105563585773596) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929465358) (lf 122604673597448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 8117396129536604045320) (lf 1974385) (lf 1974385))) (node (node (lf 109960827576454) (lf 1008913529384468508) (lf 1098999263142838352) (lf 109960827576454)) (node (lf 1089971177462849682) (lf 900818887158333492) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12618104422856248573974) (lf 105015306240036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 945832893065330700) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 8264843985735028801552) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639513) (lf 9298059838636526469184) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 115455096930364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952513) (lf 118758664650788) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 864791188308672536) (lf 14698373275) (lf 14698373275)) (node (lf 125907571875973) (lf 16912449620) (lf 125907571875973) (lf 125907571875973)) (node (lf 1958119) (lf 122610312216668) (lf 1958119) (lf 1958119)) (node (lf 3375425) (lf 8117450191423830261802) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3457393) (lf 134154915053628) (lf 1204363)) (node (lf 303113) (lf 123155772080156) (lf 303113) (lf 303113)) (node (lf 53331750412305) (lf 122610043125768) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 8117450172732132589576) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 1135006070466052148) (lf 64325524332597) (lf 64325524332597)) (node (lf 123159866687688) (lf 115461539381284) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419772) (lf 765693304540315668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 864770301345923088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 1080969471202066496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600452128) (lf 118760409915460) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293453) (lf 107756703416356) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 109956800512024) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 963883575726997582) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605658701896) (lf 7305541231908302716936) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3260743) (lf 891810588123512882) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 8117513256112264724548) (lf 10000343173)) (node (lf 1941645) (lf 9298167905236374257692) (lf 1941645) (lf 1941645)) (node (lf 50033618214931) (lf 945832893937762316) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434528969722038816768052) (lf 1098953083654373384) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (node (lf 134152768102548) (lf 12214796342) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733439131) (lf 122610043404330) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 8707691946493453205524) (lf 1056863) (lf 1056863))) (node (node (lf 98966516703364) (lf 8043708236831480463376) (lf 98966516703364) (lf 98966516703364)) (node (lf 11658900734477227950108) (lf 131954818023496) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876579) (lf 1062958370959122502) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 108857020432420) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 123151745450008) (lf 778255) (lf 778255)) (node (lf 4899528713) (lf 1008926169741606996) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 8117233999950018412552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342673) (lf 7748515317645549535288) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 981891930814890000) (lf 118760812445770) (lf 1237127)) (node (lf 1581201) (lf 7084387492795500675124) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 909808494965243924) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 76971182948364) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 123158389522528) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 122607895019576) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 7748542319452104507412) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598996) (lf 10469212184) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559289) (lf 9298167929425630068808) (lf 17248559289) (lf 17248559289)) (node (lf 958565) (lf 14967046224) (lf 958565) (lf 958565)) (node (lf 3359023) (lf 1062964968028782628) (lf 3359023) (lf 3359023))) (node (node (lf 8191210140627507527822) (lf 7896017197248293535772) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 9298239996915272777818) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 765686708812726280) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 1062950674377605176) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548869) (lf 3342691) (lf 1098989367538040892) (lf 548869)) (node (lf 417827) (lf 864776898415689756) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 122604673794056) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 891787497708158984) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033271307) (lf 13087703092) (lf 9003002015344788996178) (lf 5033271307)) (node (lf 33538930286643) (lf 113261777895476) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 14965768228) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 828743699055018004) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570224147) (lf 7084360451406527102992) (lf 5570224147) (lf 5570224147)) (node (lf 12416630964) (lf 119859653066816) (lf 12416630964) (lf 12416630964)) (node (lf 1826911) (lf 122610311200828) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 97861903990820) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521677) (lf 864793387331960856) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026930679425286276) (lf 14362280022) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098343) (lf 134155385634932) (lf 8121098343) (lf 8121098343)) (node (lf 3506497) (lf 828760191998033970) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3178869) (lf 972886384317087812) (lf 1089541)) (node (lf 10994736881380318601250) (lf 7896134290838605381660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843385361) (lf 1062972116733624328) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 972886380290555912) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206973497100812292) (lf 109964249694280) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538661720085) (lf 8265123228703135580212) (lf 33538661720085) (lf 33538661720085)) (node (lf 15034163400) (lf 14967046180) (lf 15034163400) (lf 15034163400)) (node (lf 139105067245789) (lf 801722101559345172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46731190542357) (lf 8043681215233716191248) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 8265123235300205346880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 1062957271447494724) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490065) (lf 115454224334884) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084564) (lf 688152) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044231) (lf 8043744299713359953998) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 8117197971152999383048) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 9003001997752602951730) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 9003002007648207601732) (lf 13221666949)) (node (lf 1360147564766552078) (lf 810743596075876398) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 102158438020455122562727954) (lf 1062926485121916940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908754148) (lf 9002956938666584981512) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 1597560) (lf 5301739535) (lf 5301739535)) (node (lf 12416639155) (lf 7379562422871689527354) (lf 12416639155) (lf 12416639155)) (node (lf 120410684874907) (lf 882803389875388466) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 945837291111677972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 1008885487811330064) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 8043708267617806041160) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 122609103142986) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1098987168514752548) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 119854821228568) (lf 1319055) (lf 1319055)) (node (lf 5436416009) (lf 1135030259721961556) (lf 5436416009) (lf 5436416009)) (node (lf 1639371844329750628) (lf 828737101985251336) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277139) (lf 9002893914660080746552) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1140924423) (lf 109964249595928) (lf 8707809069770579001418) (lf 1140924423)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1004418175557320724) (lf 51132995510293) (lf 51132995510293)) (node (lf 1112522164304265398) (lf 828739301277106188) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143082815497) (lf 864770297587499024) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825655833) (lf 8043744288718243676218) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 101161445752888) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 1062930883168305172) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 1134992876326060056) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 13825114190) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 134148203995216) (lf 7315693637) (lf 7315693637)) (node (lf 3227955) (lf 134154915053604) (lf 3227955) (lf 3227955))) (node (node (lf 4362346525) (lf 9297969746852769595420) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 14965792804) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 801715504489578504) (lf 7449927727) (lf 7449927727)) (node (lf 3277149) (lf 8707809059874974351416) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 129749620490300) (lf 77978150488493595035746308)) (node (lf 15503646855) (lf 900805693018800156) (lf 15503646855) (lf 15503646855)) (node (lf 999912930287337614) (lf 1004411577682149384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 118756383096840) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 123157382692916) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 108864469516324) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 909808493555646484) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 8264952072126085890064) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 138551351017536) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 891820484734795844) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 101159096746020) (lf 3252619) (lf 3252619))) (node (node (lf 51131384569869) (lf 927847081589604376) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834057990151) (lf 14630715482) (lf 47834057990151) (lf 47834057990151)) (node (lf 991335) (lf 1099000919389798492) (lf 991335) (lf 991335)) (node (lf 3195205) (lf 882803388063383602) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8117477227315245695044) (lf 4630585349)) (node (lf 11745452171) (lf 1080949679992766492) (lf 11745452171) (lf 11745452171)) (node (lf 12396716465226540187664) (lf 1004384090159480844) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 66528306159669) (lf 972888579313844232) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 86321394720907) (lf 109964249989192) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740181) (lf 9298239976024551850036) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278171) (lf 129757338239012) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653533) (lf 9002812830075578630164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371454885892) (lf 117657408552976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 1080969471739166784) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564942040) (lf 108858027147334) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326229) (lf 134148203708452) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 16107044888) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 981897976518230094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 6272559592575707807752) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 945857082320977976) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 945864778902536262) (lf 4764852231)) (node (lf 1433743) (lf 113261375242286) (lf 1433743) (lf 1433743)) (node (lf 1089990970954113218) (lf 122605478903828) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135041812513980596) (lf 9003074032256896827400) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956875) (lf 117660831105108) (lf 9731956875) (lf 9731956875)) (node (lf 16577405111) (lf 864793391090106426) (lf 16577405111) (lf 16577405111)) (node (lf 8191345281055680184474) (lf 1004418177570586674) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 1098959680723976212) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 8855446040869469945872) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 981894675970031688) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 122610043666506) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 1098989367538040868) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 1135030259721961496) (lf 1269903) (lf 1269903)) (node (lf 119310502109321) (lf 8855419057754612645974) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091627) (lf 909801896485879816) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424597) (lf 909828285167910968) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 878301993364799516) (lf 9003002010946742485066) (lf 4899086345)) (node (lf 102816619602099) (lf 7600923348458071916596) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262509879316) (lf 1004423673115541524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 828739302619283468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389081661512728588) (lf 1008885487810838544) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953542169) (lf 9298239979323086733370) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839366271999406669852) (lf 1099000916973879352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034753) (lf 9002956945263654748180) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 864790088797028376) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 990907373118521426) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 7231952432688632627242) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 7379535384781250838556) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 122609640030271) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 9002812823478508863496) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 1098997068683182136) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1062964968028782652) (lf 1597573)) (node (lf 15436529798) (lf 113260167282716) (lf 15436529798) (lf 15436529798)) (node (lf 53331750412361) (lf 122604673957896) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 7305793433487435923464) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 900827140743299136) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 927840484922605620) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 111057050353700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 990873288056274964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 102264245534736) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 927847084408291392) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 107758515519556) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 118759604289572) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 1080969471201902616) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 138553498501216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098313) (lf 630578717038575624) (lf 8121098313) (lf 8121098313)) (node (lf 3342661) (lf 882803388868755506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 990899676335702084) (lf 2483200005)) (node (lf 1053944579064422538) (lf 8265123215508996046876) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618231379) (lf 882782499154460684) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 945830694042075144) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940485) (lf 1597524) (lf 9731940485) (lf 9731940485)) (node (lf 101167217918100) (lf 109963377180726) (lf 101167217918100) (lf 101167217918100)) (node (lf 104576584825608357357961242) (lf 882798991828877354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 828743700665794580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771907383428) (lf 9664659472) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311925) (lf 13422461000) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564909216) (lf 118760544133190) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490073) (lf 118760409694244) (lf 3490073) (lf 3490073))) (node (node (lf 516123) (lf 1008919572671741976) (lf 516123) (lf 516123)) (node (lf 4899528773) (lf 9298239990318203011150) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 1098979471933276216) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 3539327) (lf 8707809067571555745862) (lf 1122439)) (node (lf 16040452239) (lf 11677925422) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 882786897200971796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 666609716033650700) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 9298059835337991585850) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1062947375842844722) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 8117450179329202356244) (lf 2056415) (lf 2056415))) (node (node (lf 963870385950048390) (lf 810733698323546136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 1135017065582329928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 1099000918181838922) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 129749620490276) (lf 3424553) (lf 3424553))) (node (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 972888033719779464) (lf 8855446081551400173658) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 1062924286098178056) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 8707773031077955321912) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174032212100) (lf 13087506460) (lf 1098993765584617552) (lf 79174032212100)) (node (lf 102816619585683) (lf 864790092555223092) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834326425623) (lf 1099000914557960212) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332443) (lf 76971183144972) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956873) (lf 6862891436130552741904) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119897) (lf 900825484228100160) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 111057050353724) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 828755793682972708) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 1008905279020367896) (lf 12550627475) (lf 12550627475)) (node (lf 11953868501719538221060) (lf 14630469716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134156258156740) (lf 1098993765584617535) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244349) (lf 8117396148228301717546) (lf 3244349) (lf 3244349))) (node (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 666607518017028104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7453313342881852227592) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 107757508788284) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 1098987168514752572) (lf 90117)) (node (lf 1008911880453062800) (lf 864776895999770652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100949364644900102929432590) (lf 860288693024784392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211025) (lf 8707691939896383438856) (lf 7584211025) (lf 7584211025))) (node (node (lf 109960827576452) (lf 13087653934) (lf 1099008059235991632) (lf 109960827576452)) (node (lf 1089973376486105234) (lf 8265042163909842763828) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 119311441748167) (lf 122607492284452) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 118756651696140) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 9297861653864642740240) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 113262583201856) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232520860) (lf 122609640030268) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248821441) (lf 990885382684229668) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 12214255640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357748953282) (lf 119861129461846) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 129756868477023) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 7748542331546732412970) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1098999263142838332) (lf 1597579)) (node (lf 466953) (lf 131951865233436) (lf 466953) (lf 466953)) (node (lf 62127843434513) (lf 990866691188293640) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 13422362659) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638464533) (lf 8043744285419708792884) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034163414) (lf 115455096930340) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672658288700) (lf 765693305882492948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 9298023783451228373008) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 105561170018368) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450695200) (lf 122610043617348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 108856349261860) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 981894675969933336) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 981897974504915022) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 1098976173398556722) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 9002956971651933814852) (lf 13221568645)) (node (lf 15839084684) (lf 9298239962830412316700) (lf 15839084684) (lf 15839084684)) (node (lf 102158438020456222141603906) (lf 118756651819020) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 972892977360420872) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973579) (lf 15033983072) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 1099000916034355242) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 9002839851673342902292) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 8855364976076177129488) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696718364) (lf 13422755912) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942147) (lf 1098987168514957382) (lf 942147) (lf 942147)) (node (lf 3522845) (lf 945864778902454308) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 981902372551442456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436416069) (lf 119854821228628) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 8707529810309797806088) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 972885284000137272) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 990902974870585418) (lf 13355901063)) (node (lf 1974465) (lf 7379535397975390371892) (lf 1974465) (lf 1974465)) (node (lf 46734814781461) (lf 1004413777510744084) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 945832893064970252) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 131954482544752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543159) (lf 12483231802) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 882806688410271800) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 945837291111841812) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428896601853558792) (lf 981870486713761816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 1080973869785677896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827461) (lf 120952655151184) (lf 827461) (lf 827461)) (node (lf 3440943) (lf 1098993765584617508) (lf 3440943) (lf 3440943))) (node (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 1080987063925211232) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 7748398197666958622728) (lf 7584211023) (lf 7584211023)) (node (lf 3490139) (lf 1098979471933440056) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 115454224498748) (lf 90119)) (node (lf 10773348927598900822020) (lf 9298023790048298139676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532717199) (lf 882780300131205128) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952557) (lf 909801896486076424) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033517067) (lf 1080962874132037667) (lf 1098999269853921372) (lf 5033517067)) (node (lf 31339638579237) (lf 12080283700) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 107764957872164) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 81367887282196) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 7379508356586416799760) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 123158187999296) (lf 12886417590) (lf 12886417590)) (node (lf 794719) (lf 129749620613180) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 118759201587236) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 12482723864) (lf 33537050976269) (lf 33537050976269)) (node (lf 125357547602052) (lf 138552827412566) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584145481) (lf 1062970465587028060) (lf 7584145481) (lf 7584145481)) (node (lf 3522881) (lf 828760193340211250) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3277173) (lf 9002902928456405270596) (lf 872488965)) (node (lf 10994736874783047434250) (lf 8265069172313467502620) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 1098953083654496264) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 8707754990291166740488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206980094371930122) (lf 963880284506996808) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64325524299813) (lf 9298140896832749518900) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 120952655151140) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 7231925398996240449556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801155093) (lf 900799098364952592) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026805) (lf 8855446067257749012544) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890961569) (lf 1098986069003329604) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 14496006180) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 14362001432) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489772093634) (lf 8265105228598277226574) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960523) (lf 8707493781512778776584) (lf 7449960523) (lf 7449960523)) (node (lf 3244363) (lf 882806686598266936) (lf 3244363) (lf 3244363)))) (node (node (node (lf 882786900221427845) (lf 3506557) (lf 9003074065242245660740) (lf 882786900221427845)) (node (lf 1433771) (lf 8264952088618760306734) (lf 1433771) (lf 1433771)) (node (lf 102158438020456222074355730) (lf 1099000914021089292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980596) (lf 990910674404868104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301723147) (lf 16913031292) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 105565599039546) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 1004410480989077554) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 118757188403220) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 1080943082922999824) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 927851482454802504) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 945866978798223434) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 111056043720740) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 1135026961187029016) (lf 1564833) (lf 1564833)) (node (lf 119310502125765) (lf 1135039055815114836) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868458) (lf 74770817515528) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293523) (lf 891813886658396216) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1677795335) (lf 1597464) (lf 9002956974950468698186) (lf 1677795335)) (node (lf 92487031319406406334308386) (lf 9297996781644673400884) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045589) (lf 118757188689940) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147509) (lf 7231952416195958210572) (lf 8121147509) (lf 8121147509))) (node (node (lf 44531361882121) (lf 9663873040) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 8265123232001670463546) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 118760075100216) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 1098959680724140052) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 810743593928343576) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 134155384815696) (lf 7315693605) (lf 7315693605)) (node (lf 3277107) (lf 1098999263142838308) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 100066027552796) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 12818571324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 801715505831755784) (lf 7449731119) (lf 7449731119)) (node (lf 3293533) (lf 9002956965054864048184) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 134148203872316) (lf 1106053)) (node (lf 12215238790) (lf 8265042150715703230492) (lf 12215238790) (lf 12215238790)) (node (lf 1071978770998050958) (lf 909801897895477256) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 990866690986704904) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 107214598209590) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 131953475846196) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571270) (lf 108858027065380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 81369229459476) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 8855247882485865283600) (lf 12013707411) (lf 12013707411)) (node (lf 94902964506261946789871642) (lf 7896134310629814681664) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 1004411581708681284) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 882806686598234148) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 105558753935384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 138553095848026) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121098341) (lf 1099008059235991647) (lf 8121098341) (lf 8121098341)) (node (lf 3227973) (lf 97861904072754) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 9002920942854914785348) (lf 1409392645)) (node (lf 15772016811) (lf 85769960718364) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771728) (lf 76972189581324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727329415253) (lf 8117477194329896861704) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940491) (lf 1135017070347386952) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025331) (lf 105565330604086) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626206978123) (lf 134153237332004) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527069) (lf 828743699323617300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516339626131) (lf 119856431841296) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 9298239982621621616704) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976714764448) (lf 122608834707526) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375385) (lf 891820483057057828) (lf 3375385) (lf 3375385))) (node (node (lf 270351) (lf 983064) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 1008919574282502222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 6567707497755597504520) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 118759604322360) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 118760544010310) (lf 4764917767)) (node (lf 1958063) (lf 11677630510) (lf 1958063) (lf 1958063)) (node (lf 981902380672499858) (lf 1004396185324437524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908639412) (lf 666609713080860684) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9731956871) (lf 119859854393428) (lf 9731956871) (lf 9731956871)) (node (lf 12282388631) (lf 9298023806540972556346) (lf 12282388631) (lf 12282388631)) (node (lf 9224371956933029675162) (lf 118759201955890) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 882786896194338836) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 1008885489422041104) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1008916274136907848) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 990902975072010314) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 115454224498724) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 131949449314328) (lf 1564827) (lf 1564827)) (node (lf 118760746303684) (lf 981902374564741206) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175177963) (lf 74772159692808) (lf 16175177963) (lf 16175177963)) (node (lf 3539285) (lf 7748542339243313807416) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899151881) (lf 900827138327379996) (lf 118761349333072) (lf 4899151881)) (node (lf 100617462112403) (lf 864790090139303988) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262509764628) (lf 1062930883168428052) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 972878683977482252) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728584) (lf 1080943082922508304) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524816023605) (lf 1135009369001230394) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441861148) (lf 107758515421244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969249) (lf 1098997066267262996) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 900818886352863256) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 13825409102) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1004423677276291154) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 7453313361573549899818) (lf 3506487) (lf 3506487))) (node (node (lf 4362346513) (lf 102265050841116) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 134153237332063) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 828737102253850632) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 8707854095871248138296) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1098993765584617532) (lf 1138823)) (node (lf 126456052433030) (lf 10469670940) (lf 126456052433030) (lf 126456052433030)) (node (lf 62127843434569) (lf 945830694914506760) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 882780299124572168) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 12885426211) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 981883680853753908) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 122609103093796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 1062930883167944724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 9297996761853464100880) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 963875879145603136) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 122608700489796) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 990893079265738788) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 105561169854488) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 16107110512) (lf 118211393167559) (lf 118211393167559)) (node (lf 991345) (lf 6789032397843495747592) (lf 991345) (lf 991345)) (node (lf 3162439) (lf 972885283597484082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 1062957271447371844) (lf 4630683653)) (node (lf 1400973) (lf 8855419025868775440412) (lf 1400973) (lf 1400973)) (node (lf 63227757764691) (lf 891789698409218060) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329169461) (lf 118756383260680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537279629) (lf 14362894422) (lf 10537279629) (lf 10537279629)) (node (lf 134152768102578) (lf 12214501430) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357895706) (lf 1004410480452206634) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 7748461254658811691028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98966516703378) (lf 138548129792016) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311901) (lf 117661166649416) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 122610043633734) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 990899676335603748) (lf 3522841) (lf 3522841))) (node (node (lf 778267) (lf 1080977167783411736) (lf 778267) (lf 778267)) (node (lf 40136939708425) (lf 981902372551442516) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 7453151213295266594824) (lf 16846250187) (lf 16846250187)) (node (lf 3244369) (lf 7305793459875714990136) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 9002956972751445442630) (lf 13355786375)) (node (lf 1581231) (lf 8265123225404600696878) (lf 1581231) (lf 1581231)) (node (lf 51132995625029) (lf 1004410478975811604) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 828739301008506892) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1080983764853276707) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558581) (lf 12482936890) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 1062972119552196658) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023663) (lf 9002893894868871446548) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 837755296490422296) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 8265123239698251857992) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1089999768121016514) (lf 115455096930384) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162411) (lf 134148203872292) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 7379508363183486566428) (lf 1826967) (lf 1826967)) (node (lf 118760746303624) (lf 1008926171352268890) (lf 118760746303624) (lf 118760746303624)) (node (lf 16980517101) (lf 1098953083654012936) (lf 16980517101) (lf 16980517101)) (node (lf 3490135) (lf 945857082321141816) (lf 3490135) (lf 3490135)))) (node (node (node (lf 900799099506311300) (lf 107212853379100) (lf 120960775323728) (lf 900799099506311300)) (node (lf 133603213631667) (lf 9298023803242437673012) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 105014769303588) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255266907) (lf 882782498147827724) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731940489) (lf 7084252365015470014480) (lf 9731940489) (lf 9731940489)) (node (lf 4362543129) (lf 8043681241621995257920) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 122609103093820) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 93462515236900) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 1080962874132037656) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 15033172052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1098993765584724050) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 8707691958588081111082) (lf 3277117) (lf 3277117))) (node (node (lf 12953329821) (lf 837755300651417628) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1004384089891045384) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 828737103596027912) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 118760409694268) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 111056043720764) (lf 155653)) (node (lf 303139) (lf 8265006121918684200988) (lf 303139) (lf 303139)) (node (lf 100949364644899552838074382) (lf 1004403881100640264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194641) (lf 9002839845076273135624) (lf 7584194641) (lf 7584194641))) (node (node (lf 1138699) (lf 107214061338670) (lf 990910679370924114) (lf 1138699)) (node (lf 1089973376620322962) (lf 8855337974269622157364) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804250415315) (lf 105015708942372) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 990868890010124300) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 95667175669776) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897460) (lf 12885590080) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297944732) (lf 14496292924) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157563658807279808) (lf 828760191729549348) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1286173) (lf 981884780365135896) (lf 1286173) (lf 1286173)) (node (lf 109964384813188) (lf 123159664394326) (lf 109964384813188) (lf 109964384813188)) (node (lf 2023655) (lf 129757339123820) (lf 2023655) (lf 2023655)) (node (lf 3440961) (lf 1098971775352045610) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3506545) (lf 1099008059235991612) (lf 1597587)) (node (lf 162731479302152) (lf 10469965852) (lf 162731479302152) (lf 162731479302152)) (node (lf 62128917192777) (lf 1004423672310235144) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 891787498379329544) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 13423370312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 8855401024664405458996) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564376776) (lf 122609640030244) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672121417788) (lf 9002776801278559600660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46730922074131) (lf 109960827043856) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078618) (lf 1135012667535818816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095471648) (lf 990899676537126980) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408145) (lf 111055640952868) (lf 3408145) (lf 3408145))) (node (node (lf 720662262378037388) (lf 109959216431128) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 1008919572671791182) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939)) (node (lf 3342663) (lf 8117513246216660074546) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 990910678431400004) (lf 10000375941)) (node (lf 1433647) (lf 1134992876326813724) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 122610043158540) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576181) (lf 8117513223126915891208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973575) (lf 16107044931) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 8265123229802647207990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 860288695843356722) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 882786895388966932) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 927820696129224720) (lf 1677910035) (lf 1677910035)) (node (lf 532543) (lf 138551887888456) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1099000917913403462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 118760543928356) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 1008926169741606936) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 1080987063388209236) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314408036) (lf 9002677715489687502856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195219) (lf 8117450199120411656248) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1630343) (lf 107214597963800) (lf 1098989367538090058) (lf 1630343)) (node (lf 1974417) (lf 102266661453876) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 81370236452884) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 118756651335692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 702640708586242064) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 1004413779926663224) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 118757188567060) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598984) (lf 1008892084880637976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 9298239987019668127816) (lf 565315) (lf 565315)) (node (lf 827429) (lf 122610311200848) (lf 827429) (lf 827429)) (node (lf 3506479) (lf 120960775323684) (lf 3506479) (lf 3506479))) (node (node (lf 2214830105) (lf 8264952078723155656732) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 9298240000213807661152) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 8117333079141820743688) (lf 7584210991) (lf 7584210991)) (node (lf 3539291) (lf 972892980581646392) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 14496170044) (lf 155655)) (node (lf 12282355847) (lf 109961632350236) (lf 12282355847) (lf 12282355847)) (node (lf 131405532684431) (lf 1004410478170505224) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 74772159889416) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9597722763) (lf 1080962874132160564) (lf 9003074078436385194076) (lf 9597722763)) (node (lf 31339638579221) (lf 117659824472116) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 107758515421220) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 882786895388770324) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 98965710602256) (lf 5570453523) (lf 5570453523)) (node (lf 12886417588) (lf 131954281152576) (lf 12886417588) (lf 12886417588)) (node (lf 778331) (lf 134148203995196) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 990889780730806308) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 1135009369000722456) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 925799) (lf 1062972122370768988) (lf 925799) (lf 925799)) (node (lf 3547567) (lf 972878686527619122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 909834882237677636) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 8855364982673246896156) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716473473078771784) (lf 1099000913752653832) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157))) (node (node (lf 1206980094170578948) (lf 981894683016511560) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299797) (lf 8855446060660679245876) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 122610311200804) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 801722102901522452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801187861) (lf 113259361976336) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026781) (lf 1008911877701107776) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474209) (lf 1099000917779185732) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277077) (lf 120952453562404) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 14630469656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7896134315035445444742) (lf 963883578008715342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266891) (lf 9002641686692668473352) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 909828284765143096) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 3539325) (lf 909835981749305414) (lf 1105927)) (node (lf 11745452175) (lf 8855247898978539700270) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 105013292859412) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754100) (lf 1062968268442927112) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5301723143) (lf 113262784577614) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 8265006138411358617658) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 1004413779524010034) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 990873288056471572) (lf 2105591) (lf 2105591))) (node (node (lf 5838659603) (lf 8265123208911926280208) (lf 5838659603) (lf 5838659603)) (node (lf 1581247) (lf 9298086864632337252424) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 118760812396580) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 1080987063388209176) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 138546787582036) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399517284) (lf 882780298319003656) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342675) (lf 7748524324844804292664) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1677860873) (lf 13086916632) (lf 1098997069891141706) (lf 1677860873)) (node (lf 92487031301390908245950482) (lf 7379562419573154644020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 122610043224084) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658034805) (lf 7305739392490930634764) (lf 8658034805) (lf 8658034805))) (node (node (lf 10035172900632860393480) (lf 927820693310210064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 981886981401952314) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 122610043519032) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 972892978165727252) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 11677319192) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 119860592590926) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 118761349439570) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 1099008059235991588) (lf 3309875) (lf 3309875))) (node (node (lf 2214797329) (lf 8043600157037493141532) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 107764958093380) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 972875385174114312) (lf 16175194347) (lf 16175194347)) (node (lf 3342685) (lf 990910677626093624) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 118761349333052) (lf 1138821)) (node (lf 15436529838) (lf 8855337961075482624028) (lf 15436529838) (lf 15436529838)) (node (lf 1071978770998018190) (lf 1004413776705437704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 1062924286098374664) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476787339) (lf 900827140340645946) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 12080578612) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191327264458147414166) (lf 122608834625572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558109) (lf 945837291111481364) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161191059) (lf 9297969740255699828752) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 8265069192104676802624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 909834883244310596) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 101160438923300) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 981890277923356696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 131956428636256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121000009) (lf 1099008066416705644) (lf 8121000009) (lf 8121000009)) (node (lf 3260741) (lf 118759201669170) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 945863679390908484) (lf 2483134469)) (node (lf 12550758539) (lf 1134992876326518812) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298454544) (lf 122604942032908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 68727597867093) (lf 8707773004689676255240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 13826023502) (lf 10537246859) (lf 10537246859)) (node (lf 134702322573461) (lf 8043645207327418089526) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398212635) (lf 134148203995172) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131228) (lf 7231952420594004721684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626117) (lf 123154966773776) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860061) (lf 1135012667536113728) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 945864779774967878) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408153) (lf 107757508788260) (lf 3408153) (lf 3408153))) (node (node (lf 778273) (lf 16912449560) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 9298167932724164952142) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 6789068426640514777096) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 990893079265771576) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 1062958370958999622) (lf 9597689991)) (node (lf 11745452175) (lf 123156980039726) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 1004400583371014164) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 6789068428839538032652) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 123158389325908) (lf 11745239183) (lf 11745239183)) (node (lf 16577388723) (lf 109963645616186) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956933029609626) (lf 122610043469874) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 7748515297854340235284) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 9298167898639304491024) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 1080973869248577608) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1004423676739420234) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 14496170020) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 972888033719779464) (lf 9298140915524447191126) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484331) (lf 945830694041714696) (lf 16980484331) (lf 16980484331)) (node (lf 3359063) (lf 972888582535069752) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499207) (lf 10469269532) (lf 990907372917112912) (lf 110510650499207)) (node (lf 133602945179827) (lf 8265006135112823734324) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 1062972117538930708) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8117396131735627300876) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512712200) (lf 79172890460176) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 3825639449) (lf 109964048269376) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 122608700391484) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 9003001981259928535060) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 12080021528) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 138552290541646) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1062964968028889170) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 828755795293700138) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 837755298235498524) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 630578720997998600) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 7231952413996934955016) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 9003002001051137835064) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 120960775323708) (lf 1204359)) (node (lf 3825508361) (lf 117658213859356) (lf 3825508361) (lf 3825508361)) (node (lf 44535523123217) (lf 1004418174752014344) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 7748515291257270468616) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 1008905279020630068) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509769) (lf 6375997476) (lf 123709622509769) (lf 123709622509769)) (node (lf 68726792364093) (lf 1098959680723779604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 105562780467216) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 981890277923520576) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555735073) (lf 945863680263340100) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 1062950674377408548) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 1135012667535654936) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 138554572243056) (lf 127007486189767) (lf 127007486189767)) (node (lf 925769) (lf 630578718649188360) (lf 925769) (lf 925769)) (node (lf 3211591) (lf 8117450195821876772914) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 1098986069003206724) (lf 4630814725)) (node (lf 1941675) (lf 9298140883638609985564) (lf 1941675) (lf 1941675)) (node (lf 50033483997203) (lf 909804096918732812) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434676557187077582389332) (lf 990866690986868744) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 14630469667) (lf 10537246853) (lf 10537246853)) (node (lf 1098979476296319124) (lf 123157516910646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 93464864358442) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054703836) (lf 972878684514353172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966046916740) (lf 927820693713305616) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810909) (lf 119860189937736) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 990900776048754758) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 1062957271447273508) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 113257751363608) (lf 188431) (lf 188431)) (node (lf 5436416071) (lf 1008923970718318676) (lf 5436416071) (lf 5436416071)) (node (lf 16846250155) (lf 666607517010395144) (lf 16846250155) (lf 16846250155)) (node (lf 3260753) (lf 7453367412465659838520) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1171591) (lf 13087408144) (lf 8707854103567829532742) (lf 1171591)) (node (lf 1433745) (lf 7084369478396991160372) (lf 1433745) (lf 1433745)) (node (lf 64327672045651) (lf 891794096455729172) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798647) (lf 76969840771084) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 1080983764853276739) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 117660227125306) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057755) (lf 1099000916571226162) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 891794095449096212) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 864776894657298456) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 8855419050058031251528) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 122609640030288) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 118761349333028) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 98966515908636) (lf 1564815) (lf 1564815)) (node (lf 118760746287240) (lf 9298167939321234718810) (lf 118760746287240) (lf 118760746287240)) (node (lf 16980484325) (lf 6789167505832317108232) (lf 16980484325) (lf 16980484325)) (node (lf 3539287) (lf 118759604486200) (lf 3539287) (lf 3539287)))) (node (node (node (lf 900799099506311300) (lf 963877533110681628) (lf 134154915053648) (lf 900799099506311300)) (node (lf 837769598330101906) (lf 109963242962996) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12617996332616565440534) (lf 93464864047140) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 972885281047347212) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 85771570872336) (lf 10805715085) (lf 10805715085)) (node (lf 8120705081) (lf 8265042170506912530496) (lf 8120705081) (lf 8120705081)) (node (lf 138553499295962) (lf 6375997500) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050817) (lf 93463857414180) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 98964099989528) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 16107044948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843847) (lf 1099000918718709842) (lf 843847) (lf 843847)) (node (lf 3326269) (lf 882798990822244394) (lf 3326269) (lf 3326269))) (node (node (lf 15100813469) (lf 9297996768450533867548) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 105012487553032) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 7748461248061741924360) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 990899676335603772) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 118760812396604) (lf 286725)) (node (lf 352291) (lf 8855301932278463594524) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 74773166522376) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 882780298319200264) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885787659) (lf 900827139937992756) (lf 1098997070428012626) (lf 2885787659)) (node (lf 1482805) (lf 9298059832039456702516) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 6375833636) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 801722100888141844) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 6862999522521609830416) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897460) (lf 117660629778496) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553499295900) (lf 14967046204) (lf 138553499295900) (lf 138553499295900)) (node (lf 3162371) (lf 97860561813540) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 100063611633688) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 131955757547606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892551) (lf 134154915053663) (lf 1892551) (lf 1892551)) (node (lf 3473729) (lf 8707809052178392956970) (lf 3473729) (lf 3473729)))) (node (node (node (lf 873778601320824964) (lf 3539313) (lf 891820483728162884) (lf 873778601320824964)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1062924286098661384) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 7748524298456525225992) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 927851487487967304) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 9298122882434240004148) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687688) (lf 14496292900) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105067245805) (lf 6789203541226405904404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 900799095949033488) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998013082) (lf 8043744292016778559552) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450596896) (lf 1004423676336767044) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3457297) (lf 5369200676) (lf 3457297) (lf 3457297))) (node (node (lf 8117288054694580748428) (lf 13825064984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 1080977167783460942) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 972854494452875272) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 1098997068280528946) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1098997069488488516) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 7084360467899201519662) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 1004423672578670604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 8707809033486695284744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 16107724912) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544570728470) (lf 8855419040162426601526) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 138003407855819) (lf 122607492366386) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 81369229656084) (lf 974943) (lf 974943))) (node (node (lf 1677910023) (lf 981863889644453904) (lf 1677910023) (lf 1677910023)) (node (lf 516155) (lf 927851480038883400) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 111057050402890) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1062958370958917668) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 1080983764853276696) (lf 1319063) (lf 1319063)) (node (lf 4899512329) (lf 123153356161108) (lf 4899512329) (lf 4899512329)) (node (lf 13429788193594314408036) (lf 801715503818375176) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227987) (lf 8707746009480191049784) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 107215269134360) (lf 8117513259410799607882) (lf 1122313)) (node (lf 131954281660560) (lf 8264979113515059462196) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045637) (lf 122605479264276) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1098955282677268492) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 810727101253746704) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 1135009369000935482) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 105015709139000) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 990873288056635412) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345582600) (lf 1080949679992307736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 1135017065582624840) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 129749620613200) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 129756868476964) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 8855247889082935050268) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 122605479125012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960527) (lf 6789203534629336137736) (lf 7449960527) (lf 7449960527)) (node (lf 3244381) (lf 8117513249515194957880) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 120952453726268) (lf 155659)) (node (lf 15503646895) (lf 7600959364060951412764) (lf 15503646895) (lf 15503646895)) (node (lf 1071978770998051014) (lf 891787499385962504) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 945830694041911304) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 878307492667850806) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 119858847760436) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 122608700391460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 891794094777729044) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 810727103401459728) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 12885884992) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 134155384815676) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 1098976173398310948) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 12885426200) (lf 51131384569877) (lf 51131384569877)) (node (lf 47833655336967) (lf 131956025983066) (lf 47833655336967) (lf 47833655336967)) (node (lf 8121016393) (lf 1098999263142862940) (lf 8121016393) (lf 8121016393)) (node (lf 3178821) (lf 9002839868166017318962) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 972888583340376132) (lf 2483101701)) (node (lf 12550791339) (lf 927827293198991388) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632502259728) (lf 666609717040283660) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 66528306159701) (lf 909801896888844296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1206980094371930116) (lf 1008916280780783688) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64324987297813) (lf 9298167918430513791028) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978131) (lf 129749620613156) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719069) (lf 972875385979420692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83417800140907063963435012) (lf 9664364560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311931) (lf 9298167925027583557696) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345441441) (lf 1004413780866187334) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293461) (lf 129749620326436) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489035404) (lf 15033171992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486430125394151096454) (lf 9298122896727891165262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 666607514057605128) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 101160438956088) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 9002920943954426413126) (lf 4764803079)) (node (lf 16040452267) (lf 109962840309806) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 81370236092436) (lf 120410953375891) (lf 120410953375891)) (node (lf 134706416615604) (lf 9003001974662858768392) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5301985295) (lf 981897981551394894) (lf 5301985295) (lf 5301985295)) (node (lf 12416639127) (lf 8855301948771138011194) (lf 12416639127) (lf 12416639127)) (node (lf 9224371956933029675210) (lf 97862910869554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 1062930883168141332) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 9298140877041540218896) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 963880277192114248) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 118760812568650) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1062960569982205988) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 123153356161048) (lf 1269911) (lf 1269911)) (node (lf 119310502125705) (lf 8265123247394833252438) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441600868452) (lf 891787497707962376) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391829) (lf 972886383511781432) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 878300893853155356) (lf 8707854105766852788298) (lf 40133852274697)) (node (lf 92487031319405306755432466) (lf 105565196386356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879364) (lf 990873288258060308) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131065) (lf 7453313345080875483148) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035389073414974177288) (lf 79170474541072) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 9298167921729048674362) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 1062950674377728056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034785) (lf 8117513229723985657876) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 819754091852234776) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 122610043732050) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 828755793951522858) (lf 3359031) (lf 3359031))) (node (node (lf 4362346521) (lf 7084387479601361141788) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 122609103093823) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 8117369107938839773192) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 1062968271664152632) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 990907372917112892) (lf 1204357)) (node (lf 15436464262) (lf 9298059818845317169180) (lf 15436464262) (lf 15436464262)) (node (lf 8781650092016033906830) (lf 74773166686216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1098953083654209544) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 138550545711156) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 111063492804644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 118757188206612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 7084387473004291375120) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 8855365002464456196160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 945857082320945188) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1008911876090232856) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 15033368672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991333) (lf 5460866824533992112136) (lf 991333) (lf 991333)) (node (lf 3293509) (lf 1098976173398392882) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 118760409792580) (lf 4630618117)) (node (lf 15772115115) (lf 8043744272225569259548) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 765688908842614796) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9002920909869565952008) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720901) (lf 688163) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025301) (lf 864791192066850870) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626072694859) (lf 134155384815652) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975724) (lf 7453313349478921994260) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 131951059927056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 113263120072776) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 945863679390810148) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 963883575726948376) (lf 221207) (lf 221207)) (node (lf 44535120453701) (lf 1080977168320561230) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 666607515668217864) (lf 16040943819) (lf 16040943819)) (node (lf 3178833) (lf 1062950674377441336) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1098987168514834502) (lf 10134560903)) (node (lf 16040452267) (lf 131953073193006) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 122605479100436) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147507) (lf 666609714691473420) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892722831) (lf 981902379597906006) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 900822185693216826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1004423675128807474) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 972885281584218132) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 1080943083460100112) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 109959216529480) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1062960569982378058) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 120952453726244) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 6862999529118679597084) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 8855446079352376918102) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091621) (lf 118756382900232) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408215) (lf 8117477220718175928376) (lf 3408215) (lf 3408215)))) (node (node (node (lf 110510650499205) (lf 10469531676) (lf 1062964968028782672) (lf 110510650499205)) (node (lf 133603213615283) (lf 8855301945472603127860) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003847) (lf 1098959680724262932) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 8707691942095406694412) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 6641530507245635469328) (lf 9731956877) (lf 9731956877)) (node (lf 8120639541) (lf 7600959383852160712768) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 108858027065404) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657838145) (lf 9003074038853966594068) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 98961684070424) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910847266882) (lf 14362001492) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547845) (lf 1062972121699680338) (lf 16443547845) (lf 16443547845)) (node (lf 3178813) (lf 972878685990748202) (lf 3178813) (lf 3178813))) (node (node (lf 6510092321) (lf 8264979100320919928860) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 1004379691844468744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 7305739390291907379208) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 891820483057057852) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 129756868476988) (lf 1597575)) (node (lf 466981) (lf 119857237147676) (lf 466981) (lf 466981)) (node (lf 62128917192783) (lf 118756383383560) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 972885280778911752) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 1080962874132299828) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687688) (lf 14965932068) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419804) (lf 6789167512429386874900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 8265006115321614434320) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 1008911876090396736) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695248) (lf 1004418178778546244) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260685) (lf 1098979471933243428) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682645) (lf 13422362648) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 16912449656) (lf 113812943986823) (lf 113812943986823)) (node (lf 991305) (lf 7231754255613330292744) (lf 991305) (lf 991305)) (node (lf 3227975) (lf 9002893911361545863218) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 972892981386952772) (lf 9463472261)) (node (lf 15906201741) (lf 8855446047466539712540) (lf 15906201741) (lf 15906201741)) (node (lf 63228026216531) (lf 76972189941772) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 1062924286098538504) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 702640716170477700) (lf 14631329882) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152566751380) (lf 131953610063926) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139091) (lf 118758665084970) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204256988) (lf 8117396136133673811988) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 810733704834072708) (lf 7896134284241535614992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658630518499585720348) (lf 123158724870216) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942187) (lf 1004423676470984774) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 1098986069003108388) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 119852807913496) (lf 778263) (lf 778263)) (node (lf 44535120453641) (lf 1135024762163740756) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 7748299118475156291592) (lf 15772246187) (lf 15772246187)) (node (lf 3293521) (lf 882806687403638840) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355835527) (lf 107212048072720) (lf 945866977925791818) (lf 13355835527)) (node (lf 1974447) (lf 819754096281436212) (lf 1974447) (lf 1974447)) (node (lf 51132995624981) (lf 1004411578487455764) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1080987068958376032) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813337) (lf 123157785346106) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 105015708975160) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 7748524305053594992660) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 900805692213133336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526433) (lf 1008916275747618888) (lf 12953526433) (lf 12953526433)) (node (lf 893029) (lf 14496292944) (lf 893029) (lf 893029)) (node (lf 3309867) (lf 990907372917112868) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 810733700471226396) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 1080983765390327898) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 765686707470549000) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359067) (lf 990893079265935416) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960357789828) (lf 981891931620196380) (lf 1062970465587003472) (lf 109960357789828)) (node (lf 1089973376620331187) (lf 7600959377255090946100) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12618104422856248672278) (lf 122606955348004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 891789697402585100) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 8043483056850111528976) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023577) (lf 8855337980866691924032) (lf 66524816023577) (lf 66524816023577)) (node (lf 123160135155868) (lf 14965932092) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248952545) (lf 945849385739436068) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 1135006070465789976) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 983124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 120960775348316) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 972885283060613162) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 7379562406379015110684) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806795) (lf 74773166325768) (lf 61028331806795) (lf 61028331806795)) (node (lf 8855513644349823500462) (lf 972878683709046792) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 1098986069003108412) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p31927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c371438780920e1a883c629023e0a020d7c6190c9d06b60d681c5035d440e2a291170b99435604c85530a9e08e40bc8026902b3c6488a8ff08f4f0ff47ee475b8d0a1b8a38bc6350b8d1c4e88f875081230244388cdff0e13088478c45438d2e1732105c02b01d602a2048d0d51fe21c4c1058fc30aea3c647f7875b0e26082c7e185751fde43547f880910c223f942a1853f010a00842ae854d0a96115c7ee84ab0c0a0fa486485c8841743547f880910c223f942a1853f0e260214010855d0a9a152c38b8fed08ce44341bb878f0e121e9c1058e73012644247ea420b8122150c86a8ff10e2e3fb4233855d221a0ddc3c98711102a082c8834717a1aa3fc404885430a7e1c4c010855d22063f5404987171ce63f741e1820b06ee3fbc892c7930c0a1c4440a85c8a21f1e6c3c751038e2643547f880910c223f942a1853f010a00842ae854d0a964434881878f0e121e9c884c3e90956115a883d0d51fe2024429f8fef0aba44942e647178a9a152c230910e8123441c7f785751f860d9478c82050e260214010801b21aa3fc42ae854d0a8e33b488691030f1e1c243d387ff041639cc04980911faa3ddc2d7854507d20f9c25583fb0afa3f3c1d9854d0a96151c10c845721f1082e2ae90d51fe21c4c2ba8fc3221a440c3cb87170eaa1e4c388871d1e32449c10280850042005405690fb0416061486c8ebca20f3c642e1871321aa1574102857922120da42d39107079a3f747e786050afa172488dc545222f204441f87fea20f169c8835109a1aa1c4c7f8875b9faa024c739803522121d6c384874d222d44263898fd5013a3ddc2d48205010a006c2a3822b0f93091410b4713a1aa3fc402c854d1e3244bc8968fc30086009c89e911b1d7a00e42ba8fef040a15742a485472212085c7bb82450b52082c3a687530e121c4c3ad822b01161f247ea513d8c22184c7f2811f1f1944ee34b846b0c851f263e483f6a23701642a38ceb19da085c128911aa273081401a820aa26f181489ac5a70b9144be2a682af05323af47c680410226009a896cf19007a0d9410290d51fe244b40208ebd22021e5c38b875521f544b678c803d00b243547f8855d0a9a009c89687970e2e1d5401e8205041643ec14c912f1d7944ce10291318556082a897c1131f1944b61b2910106fe3af423081151fc944ae2d485c8a2531a642e551278aea3c6401e8fc2a24b1a647d9512386f61734890c793223f20c440a511d8556446634c8642a1ab446486a8f190aee3f0c01e82050aba151c6758ced041608846ff8059042e094488d8ebd05523eca88dc54d0082009c87380ff00f144262a39108a1ab3c642bb8fc3007a0d942ae90d5221a0dea86acf190ae63fbc042801b040a151c3c787090eb6085c125824521aa3dda88cc7550e2e1e5c78c85771f8600f41b2855d06f615dc87ad10d1f851f263e4846b08ca3fb425e8fe48f931f2441590f50c861a5c7f65117840a1574105911585563eca889c66702ae0b5a888c2050415443e7f284bd08ad44361e18fdca2171e9c41f878ea213092c10b51078aea3fbc2ae8547010a0da47ee8605220e172486483e6a20f008c00d83fb07fa0ebc7e751058036005403e510386ca440475e8021002a0ddc1bd8467006e3fb473981a3027144062b6803b08da0dfa87fc5590a960e2a87ec465020e04c287dc56f055e082a87cc66702ae125a87bc1eb0386148c3a288510fe143d625584bd1fca0dac3088107089143ce09887530e5b207439650f1808e0e1a0a0c7390ff620ea09dc68309a5020e0a08017027502060418013010143ae28985388b9f0dc487545cb8b9e14ec2e550efa1ce04da876c5a70b9943ae2df809d07e943a63468322a1cb156c2ff861b0dc5001e003800521c9439e088810f03c1104e2fe8412a12f14642fe8416870b0db41c246bf832e067405a81e1021e425a35ec6bd0d961afa84bc0bf004e065c0ce9096a16f0ad485b50d18012000c86850e58c2609b2871c51908251e8e3f787a2a18f431c3ad481f90a2207a870c83f0f4d437e1b6838a8f371c243cd50dd822604f2862c36d2189436e41f875aa1b30a1c09f50d78f3a1ea286ac5a90455434e38987c880030024000880d8afa0e5a386c70d10191dae389876a8f3b1c343ce50d18b4e0f9a867c7ab10621f1a866c36d0711432e2e690c98f4e431e41f8810a18b15dc1c547ad822604fa3b4c7170f591d763b488310eb9430e08a813ea18303d485fc7f70e4f208c39350bd82a2055401350bb82a6053c01346538d0605dc269464d80ca08621adc34506b50b8604a824d04710b7e329854b0c990b6e16d82df05f20b844c042df85b62adc16f899a85b70bcc16d82f1130d42e67e1845b1fc942de08990b58c3e0a02859c1c7039e06aa858c17302ee0fda857c5610cde18f2856c1c903a206aa855c46708b63faa852c3b9078e38a2850c2c9060d427e850909f214a3cc41458f96a14342841508289053a3c3a854c8bf087222ea853c6d30d9605d419250a5851e0a9478350a3895a22fa84fd09f2143428414a82ab1e09428678f82911f1d427e7888f8905323ee284ec6051f6d426e59f842b12494266212841b16dd425e03081e0a12b011c1c55093808a04fa848d091212600ac0178e52a12742446d780351b2d4246016803300723662847c1f706b1) (ReplayFast.packedGroup 6 0x1fbc38a47eb8fde1faa3dfc7ef0f7d1c863f787208f971fbc3e54821904620823d8c8230f611f4641c87d08fb320e43ec482b908e21123f0c8470fc11f3e42387ce900b2144402471990a21c623efc8510fbd1f5642887d48eeb21443ba476f90a21dba40ec81d10551fa640e87e88ef720743bd47e790621f9a3ddc8310f751eae41887aa8ef320c43bc471d90621c723dcc8410f711ffe41f87fe8e0f20fc38347c3907e1f0a364c8590d91213e42986c89013215c364480790aa1b22402c84f0d91151640285449007200c2a24801900215123ffc7ff0a891d2e40485448e93201c2a241c38e92070a3a3c74b03851d163a381c28e331d140e140118e32004238ac71500211c3e38780108e171c2c00847078e0e0042898c2050ace44c2900c04921bd0c4e1a38312862b0d1c18a4317868e0c5a25cc50d097111ee287847a88ff143c23f447d8a1e11f2240c50f0901101628884048807144420143e586d20f921f4c36907d10f8e1b483e288930dac22451ff8a16148a28fc50b0a3d1486285852087170db41c551d183ee47428e1c34f23850e261b683888277145409d45398a2614e21b1c34d06c542561b69094a3270d3c8c951a586e646928aac58722a945c60fa9170a22b1bdc88a51858b5e46128a8c37122a1454e1b89152a2bf18a48af512f86e244ba880c365220147f62b59138a2870dc48a151fb808e43fa1c3c36d070d43c61b690f0a1d30d3c874465389f2194a20bc519082d47e61b89094899f1454267438386da0e0a1fcc37107f10fce1b883f287e30dc41f844118a321042207c519081d105628c841488a30dcc2284329869e0ca2191c34f06450c861a7832088b30dcc22c445386e6114a1d8c36f0761126e28b849a8933145c24c44978a2e125a16bc35105ad0ece1b783b2875f0dbc1d743ab86de0eaa1d6c36f07590fd61b883f487ef0dc41fb445786e6115a249c5170925125628b84948a6b144c29a44d78a2a135a269c51509a5134628a84d089ab145426a50b186e242c2299c5130a6514c628985308a6f144c29b51d586de47528ccc373233143e628b90f8a2270d4488951f7809243128fac041233e04da8f9c16123e31fd439bc8390e6d47be32683d8a3db181478a51598b0e45628f5c4c103c147a601d837ca3cf04c48c0837ca3cb1544325475990721d623edc7fb0fb51dc641c8770a3c705d40d251e18c820df48efc797105947760d2817709f9476e397882ca3b3017406c8216871715d41c551d780b201941ec42598dc609640f051d580ca161c1d940dd8d0a19fc14240d981ba0364013437d86ca0df28e9c553003e085a8e8c50b0dee148a776ceed08ca118476b4eed9dda11b481f445586e611528e7c1e9065a47360b58192a397119482051c982fe03440f051c78dde143c8e284390fbe1f8442888470fe21f5c29181b108fd1d0e3c68742a35b07dc8d651c582de19f421c84b8a3871a141915191a3223cdc746845f1e75149e28585268713010c1c451c18bde17b42ad51bf8fea20de41c8836a37b142c0f584e90a45260618082eb05fa26028ddc0bb035946e68dc91bb031e06446cb51bb9b82062c6d451b99b6e36740c68e12a36f01648dac04100f1412677a904908c642224cdc6cd0daa1ad222ac62908a90b8e4cd82e2a36705cc05a81a4a3631be42ed86b6a35f31e46be84631a59406e768901b08c63ffa22ac11f08a946b628586f70a46445c1ad51ab86e216fc2ad51a9939e01b44a951a78aa6007c10c4325869e0c9255bc05900f1266e17d82e9156d0b8e4c382e31335469608a8456a347006400f8078a343010409c919f803a01e28cec5170a26128a8cdc0590431466628a851708a1465e2c285810dc509b6104826ca32b0dcc08a8454a3271a141925191a3223a5422d8e98a32311a42318f5ea31f2c3c512832d15c50d8e37e8362a31b0dcc22a481f808201fa3b0c81f0ec1462e0638248864f0d3c1934a79869e1a141934a5f82ea06aa52ec5fb0bee156a1bcc36506f125f61038087045914e637f853885cb0f1c1e0902885b70b6c4be82e514ba0bfc52f42e585ca0bb453c497d85b625f44b782e712e1462601b9182a30f0d3c30d861f06454616103808b0459460e2b4837e8f2f1fbc3cb472f8fde1cba8c0c7990e631dfc3984e4f9c8a393c2308e20a2ff45fc235845f1c9145fe72284651c9d45f62a785510d2145ee2a4854b0d2119362c3864ca2f30d34381820106c545de3818536a2eb1bf435d51738dd60d628b8c50b0de610ac29246bf817602d435f805d004d45be1b2856906f545b62b386990b9945ae2b585a9040e021c89c822b22d3436c3a6516786de146428b83b2a2c71c0c8b15165811608aa3b3c83f0ecd458e28982010a71458606b8100a09745842b7856b2095458679e85671e7d457e08f8458858b0d241625115868a44528aec03106f5456e1b7805f01c20eca8acc06522af094c10b5155859219328a9c09307e545460bb817307e5453e215841f125945363c0914b90a21d828a4c1cb03ba040239ec8470e79451e340867f0ab545162db85fea287024c1fa5141869a0d8a89fc68309f21aea89ec5e50491104e28c80e1082544be04983f6a25b13e435e51278a1607dc88a8525222f1e243fcc7fb0ff144560fb835ca21b0d242f28249037a0b1a884c515069e)) (q (ReplayFast.packedGroup 6 0x4cce2be8392a66318142e4532f897a44ba996c4832657016c1d85329811202b2573c32d06762b9a993c577212918fe3a9881d0c7d4c9630e8648a647047c3148284a64316d42ef400580060014116875d04dd4c7e3aa8721015129ae1968a6aa63b49a4056531b810e02b24bec5a912f94c6638e8750a62f068c84953158d660b7a4ebc9d913ae0cbc4f45313878215f40278398a623120c8ca530f80824c3608a813ca61715dc984c3d107114c1e3098640905f190441793058eae4442981c61d23494c061a8835325ff016410952fd8bca181a97dc33910711b263c586c88c47189c31152f98cee1a9297bceb91fc60abc78a52f5839e135a931c0cf24c54bce32c814b03e2058439987d525e312041c683d681a7060434784d281a303440698026a5df48741ae483f840220fa29ac1fd0a694bb60ff90eaa5d7052c32c847e8e971d5c3a552e984d218b415f52d7a176009c13982d696974b5c212841f169528b621284191459285620f8a14a5cf0bb40a492e58cb60b1a971c15709354b8626e8968a5bf07c40b252dd8cb219c296dc17103494b6608e811903c14a1e87380410271491e3778bb783e2491a5b1c34f02ea07824abc0df0be24a1a4a2c175064d24ae495894516c6108c5a54945883a10a45db492b92ae251420d892aa5af2d8c20c8bb6a5ab4b545f1895708422eda96ad2d50856108c5d952d592a6107c4a252d38bfa038420a51df8ada0dec8ef863ca5730a1c95c909ea5a3012409e44bb8cfa12ea966d2cd12714b3e0ba9192a59b2e5c2158b9aa597187c32752c9a2961e041ae52c782ea49ea85fc1f5217e03ca8c1c50b0296460c29352c5847e0c9a961c5730c954b060378164a57f059439c8772a57b1b543308667232a134a95dc04100f51ec63d887f6a573044c13e52b782ae126295ac37306e213423dac7470f694ace36586cf09aa4ac60e890e28e8b1cdc3a247438e861a8a957c1d109a94ab601b837b255702a4954c7230f314a960d690ad03564a9408052a783fa4932952c04100ea49e2951c0410279197632e835ca543011c1c5529f808245dc013529d80824a6e8bb8078a407480c8ff529980860e1294bc7370f0a0d7294ac58307614a4e26281e0a5230e7c208526f83d604a493791bca51f0104946d0e702794a2e0bb84f703554a262a485550c9d49f611a927ca50f0e7c20a50779dd2420c2368465207641dc02391fb070a4a1624e8450832b0d6c0ca92838e821e22940d24106f9483637d920ca4ff1f543f88526a4fb09e4013527b845e29e293cc17102e6009a93bc177035549d630e9194a4e70b4c0f0527182ea29e2937d1f102cd49b62bb864ea4d71b3436a86baa4d31c8c40d52678df61a1435d52658cbe1b8a931c5eb0801188e31186e2848f17ac1234a5f83f6297a930c7890ff2149a92fc7690e91497601b80aca4b7016c03d52598d1a0c9a92bc68309ea1aea92ac74d222148d619d9234862b0cd418a525389d61ba429252518fe2452c2f28840a49f1b5c193524d8dfe14da925c6eb06b64926352878390561e0a907d20f0c0d491e2939245a3e20592921c047070949063ab8798a17f42fc293508f8466170232ed20b02c917a634784d6862f02e40598026862b19dc0b5834709d61ba40f5850b0fe21fcc3ba873d10560c5c18a8193032a1a94351908f010e16a430981050b92204486d87670ffe08ac136865d0bd2201291fc045017d1d0e3a1884c897705bc25d523d80b2085a91dc5f30c1948e62ba8382a46f052c0b252358dd60d6a908d21102bd48ce0bb84d4a463178c200522f8b0e0ec2916c1d1020148ae1108e3ea4530e6c20852278252064a912c39b082a1b6c24c522383d2488637a835aa43f13dc29b521d8e521e22906c4fb24191d963fc8764a437445c29252198e4e03ca90bc68309a9209e3c58826a42b1c1c3c7521383fe14da908c73d0e69483e4128526a41b07f429b520b8e721e22412c7f9104948261308080849317ac1245207a1a61e52902c6750971480e41587f2a39345c48e3d0bf01e547160fe90eaa317052c0b051838e321fc28bbc05500ae0782860c42b218245c28b9c1c3101145962f88414a2bb15b48f0513b8be21832899c39b0931449e06480f2a24713ac8ff511d9b5e11946ed50fb823e18a414150f78026007409f508f8d46159c35246bf808a1afa12cc35304b1260628590f690b30d9489148578cb2471a291c6ef0a4521562b3913a90a715bc88e45438ace150a428c345224d211e28a91c8908b14348e248418696462a171c98105c520fe289917690730d148b9483186ca460a411c36522b920362d791648ff70d9c40647ef807243ea3f1c56f22650d761a2835c848f0d2c1234229840e08a2116c207045908ae103822a87d70da41f545258a1614921c9c36707250e661b38398858f0d241634249869609221f3c36907cd09be104826e84d70824135478d868a423a1acc34506b10d5e1a2835686f70d941bd437786ca0dda1bfc36506fd111e1b58446872b0d9c1ca439786ce0e5a221c36b0885112e1b5844a888b0dac22244bb8a1a12ea200c51108011d1e3c687468f171e343c5473b8f1a1cea0e1c7fb03851d063fd87408f671fec3d9477f8ff61f8a394c7fb0e511ce63fd873880231dfc008477d8efe1df23abc77f0ead1c8e3bf87228e2b) (ReplayFast.packedGroup 6 0x10e44a051f3829607c437491f323fd4f7636c86d10a26145435b84fca7b704049eac5170a324f529ecca9113ba137c54753d78a26145435984fca7ab016c1e683aca7a703ac1fe8940a7a315d490053cf802e114a9e6c5150a324f2604e85bf07f14f1e30f8282a7871a4c28053c18a2a14641f983f1002a152486f53b7883e26c2066c0cb019a1c1a9d9c7830d41476e28b851525c1272e8ed864292c7258c9d989c509d6272a9d9c4df09ca27429d7c0cf048d1c761e791be8e1f1c7438753ad87a601fa9c0d19d18894de628b8515266d4d3e30e9198a69b069427f5337822a114a970c37322bd48be28a8519245b16d41f851bf80b60eb229ac6fb09f614d28b5c68f03020c9a4c4c33b066a262288ec56927013a3e032922e945b142c27386350a4646fc3384a15945a2854507496392c64b844b2475b8df21d6a733c1c52459394e04493789ca302242d393369c6b1f0c3954817902e172a3e5c7cb0ed938ae164827c9b631b6c3064dad888e00341cc4daba2364cc26d0c43709b236826d4c683099d36862678d97895a2de2659c2a9031643cc8884c4d8b6a0fd21c7c2050fdd0e062df83f68023011c02180490052005400985470aba15242bb8575070200441c78465189a394488e8dad277247f43a8911f196614fc9988e40996747f43a8911f0e9a1f0c0838e41226e38dc1fb83f50956112c23a83b125a6085a626c013002a00a41c78c4d08ca399a626c013002a00a41c7845f08ca08847b68f6b1ed232cc65b85490aba151c6268f5107ee130c1118da11e3d31366268723103644dc7ad4c4d8112082c7ad482d81d602ba21ec08901510e3e2a3843d1b8636bc6e28d97071e085c122824b22d636c221ec55d0a8e20b421e8c4d1b47088474e4c4d8a92151c22e82211d223a5c74c83f70986314462682231d12368610c821704a60b4437185290951228e27e81770a0d10f621e82211d3510f6110843d21c2204489b8e92887b169c044836b10aa0fa41fd8439087a0ebc747857d0782013c1cc88a3269d20b61108e528023004441693b304423a4a42ac089279120b66e18daf1b8a365c308838f23fa1d4c40e88531b6d0e3e1558db6802315242ae85470052005400993b7105a00446ec8d99278a372a008c611020e0dac10282af002236ac9d68447089211d425583b107ee36846d1857d0b4e12b42a28da9103a1cb432190fd0d2606142824011840a4d3442a8611020e111c224847509560ec41fb8e2b1c6a02247268011071e2ce242ac2af0c22041c9d791fd0e9a1d543a987c30e5e207422490fd0c86215425581850d261414725482da78e088430881070aba151c9d993cd053620b43e593c127854f369d98f08a79715f41e0804f072d4f262d383e6905b20b430886410b3e2ce29bac57d07824dd29e3c22104464ecc9e382c91e294f1e2a38218a78b0ab488c818b105a1cbc87e535388924d4c3fd53c3888e11d41d88f40a7830f0459c53bf859208629dec6850d6d4ede9db8dad1ccf088473353b7a76e4eee7b682211ca14ede01493b71bb64ee40838ddb23fa1d5439781310316385a9dcc2a91c2d4ede9d993b584423d6a9d9c3c916714ec61648280a75b08149a64011840a1844083836b00221f349d653af8c22041c10287ef0e9a1f0c9d6c44708ea12929a6d34d0fdd4eae36a86cd2753191c35b52e38cce4b8a865c0890b4e432c1f34779a2220d043bc87509b3f00d40178d9ea74f08d40be8320a7330434148826f27324442965c2b525954e96903837ea74718749d0c4bd23494e7e01e857106fd4e762b8803d22214e6e1ac93910ce14e663b3874c832b07a40ca5397821a185c2245351a6a22022961c6b325854e56007826ea67315c401e9338a72716a42e653918f1620f29c7c6f1271b19c441e878b06b94e2e378835ca71315242aa8648a70f120c1d85385905a1e5c880533d807e4cf29c1c017004202fa9c0c37f224217229bfc61f056609fa88cc4650c2244629bec03f01f601ea9bdc353069a099a2a1c5a90a854de625683e8a6ef1c4c2e45375809e4dd23eec7470fba4baa9bac3fd072d00161888004a1af0ff486890d700014dce1a99149869a4524133534b8c3a46329a4c5550471322e3d1874897fb4d245fe85650ac6322a9a3c54f0bbd325e1e3882298070b0464b82ba97fb4d245fe8351069a087c11093010616300a650c5730c9215542ef4c97869e0d44648c113050932060a081608ec34bf43b0884097fb2ff46454c7b8ae61acc3244bfda68e32441a8835326022ff4109821526ce006c00e854f0aa232041a78353047231ec104804f077215f41b288230f1e1e6c1cb839907f611d41fa918d192e32842d7934aa6e34da4407536f897a11429b6c5550c954dae009801d02794d9e1a7835106a64d9c10953698f2e0dea9b3c01d050a154410a5365803a086a9b1c78f06f54d862df809d04714d261a883532692151c10a535f8b521ffa9aec01321994d6e2d783e6a6b3005c86f535784364d5600990dea6a7434c3d053518a22033c0e1534f8f3a1c2a9a6c7cb0ea94d2e30b87fea6930d441a990df0026084a9a3c35106a64d162c3806504354d0e00d821aa68316d4897533f879a0e2299ec07b2677006c05f533986fe4c143cc53378e9a1d543a890e10e42447c1f380a90846172299ad2830325))) (q (q (ReplayFast.packedGroup 6 0x3a61b6808906d2145c28a915f18aa466422982090aa2152c081801d2612459c5fd8c5f18ce00ac1fe804f0e161e749e540cd87fa03ac49f40a7887e10ec05380cb26f2467406640e781d624a2066cd89014235bc22e89468197144c28b84a31aa1029e21f843b117a4de468d83650ac600dc05380cb1a9a356422d861106fe1e3c06687ff040a326a066c5170a3215f41c940cb806e158c9bc8089019a032c1108ca4819b00dc22d8e5322160dfa065c56326f235f460e84670e3a0dfc69b878f21c20f9c1fe8d5c814f10fc21d88bd1a3600dc2b1836526f2144c28485150a3214fc0658bf11a9a35f4044846706fe1e3c3cc87950e4620743f480a7183a1c7469b83b9019a01440298d5d07fa2db45b789a7096a137428e8719215e1ccc0b240cda6f21c7469b879b1a9a02246be85410a7e14f438383990ff6040c0a683e11b19029e9bc80a701d63572053c467006e158c1bf87990e46029c0c88d02819714fc21f843b117a346c01b85630a2e142428c845b06fe1e3c3cc87c30e46129c5f78d59019a30541e380cb0892003c084810b080a179c8ea844101d2062407380a883131ed420040e9806e062407480a6888302840ef81cd01d604041eb8924880b145428c8b6c819700dc2b1845b06fe1e3c3cd85170a32032c9e58393a3aa34ba065c3c717de116c2848ce50bce12c433d80370ac6116c1bf8795103a1e64391878f0f861e6c29f84dd0c7a19ac336880510121fc43d980cb080a0e4c23c8ccc819706cc06585ad0a4d0e4e3d981c30a3a1002066c43b094e35645f7843f117a346c01b856308b60dfc3ca881d0f1e1f0c3cd85410a7e14f41b285090d2a19ec258871d1a5e0ee41c985e7199a110423b8479019a339426e863d0cda20240e1851d1a9133962898b7a999b14fc29e8dac872311041c887068b5b00dc26f85ac87271c74697806717de144c284851907260e5c23c80511a922dbc4d3851d0e8a057a38ec5170a321c7234ac0370ac6116c1bf87950fd220743cc87230f1e1f0c28a8519272e1124666800f02062db402080670a26145434a866f19ca0ac46a48137171a06142d6c421014d129e21f843b117a346c01b856308b60dfc3c790e10a26145c04484ad07ca16b465b8221185a129c1e78d4507fa35aa2d6c53f087e22f468d845b006e158c1bf878f0f8612b42248443029a040c870808907ca1e543f4881d0f321c8c2d68d8d1b4218f434d82211811368633785130a2e129c2898515171a4bcc4d64d8d8112144c28a806700821a54335866f171a26b4923816307fa1ccc3ea84808d2b18f43208695050e04dc0c280a709e2272621080c9217d16b621f88bd1a36116c01b856306fe1e3c25690e101120f942d685130a2e129c1e78c9507fa327a2d6c43f117a346c22d84ad0a2a16b460083c716a116b621f88bd1a36116c29f80370ac60dfc3c787c3095a110c224814d21c202241f287910e1a1e5440e87990e4614f41da85ad23c218f42d086950a2614545ed89c909d6107c17a8bb700da029a2d6c66d0cd614fc5f485ac9a374de428985171a2e347c25684a71a3636346474d138a2e14642be91d51a25346e68b85150a320f3c6898d1b07fa2db26c6c221181916b62d585090b5a20243ed84ad088611240a692f0917b348c21d843f0ac600dc45e837f0f1e1e6c28b851923aa0f4c6b28d511aaa30849e583fd1ac1359628b851923aa34ea6aac0411747016403f48bd88ce362245bc5170a3247546a2458b82260a0a2bdc299198d10fe21d843e896f144c28b83b5094d10fe21f8035195910fe6c893791ae618442b08d55011215ec25b93d11a4e118428b85150a322ddc5bc8b6906fe11041f0843f0f1d15ee9bc8d730dbe1b4428b85151b1a35943068605171e2e1c21c8b7c896f0814656443ba7ca47dc9ed8ba30876349a21fd0e106d212dc1f3443b806e158c9a78d7301120da428b85150a3210ec5bb8b7916d222dc1bf843f08820f843c784b78e0e1ffc02683910af510ee01b8563269e35cc04486df0da2145c25b8d8d087610e42c5860d170d162e3028d648877169c2b183690a2e145445e8b8307d210ec87087690f1e20443a4837b0b16172225bd34f1ae618b405085c31b4212dc9f38cac896f144c28b81cd03aa12dc21c8b8517161ba434f884b0ff246f40d58a1ca7cf028428b851517062e4c21d81cd03aa14540d58d09143e0cd419e9399151e0ad466b4da18b864d3c6b98513039a075428a85190356176c9f38439171a2db450f8da1171d4f9e28985170a3228745c28b6b170e36860f585e3083e1bcc412852097474f6c044934f0db24f9c2b180371b422e8c6ae83c306f61e6439180ad27d3144c28a84e309d22e325d1c0a11745368622d8da0a7cf4d3c05086d90a2607340ea85151a3e12b46d08b8d09d206ac50f4825904a181a9edd34f014235346aa8d1708b62e8e28981cd03aa14545bc8b7b09be06ac50d4947895a077c28981cd0a2a14645d18bc11ac20ff42108d3b27b6251a9f2d34f014207340ea8c7118c6069c63484ad27ca064462b53e58a2a287a9f1c565227134fe25693968af715ec8b38d3ea7c3187c08982b5050533ee67d829119ca33349efc2c9216d4d369938513039a075428a91f72699272e30889cb21f943fe023838b27b9250687f9198927f145c28a8519127e) (ReplayFast.packedGroup 6 0x36442328d72900711ac22f8d7c8f471e8c3aa47fb8ff64d3c6c0846b1b111fee6c0845f1add1ed607583fd0c0a250a3a4c4a31b111c762cf86408e171194320470780b216b234ac2c9050200749df467b87a24a62336c57d0cd746746b2463d8dbe1b4430645ab8346020a1c9c2b121b908fe1588113008a04f2085c0e7014e14549bc810b194a30d49a091f727ae326c6478cad0ac6116c1bb878f0f8634fc64180e727c2029c61a86d903aa4b12085c0e7047e042c1c993d70db2075468482910b56335a1c9c0a72701042e11f80e7014e14549c093410c7a042c1c9463da6f21b640ea8d03052233442d5d2c527c1042e05385ab2702039c8ce863d021619ac1108c20821712b46b0810b1a7519ae28b8519237d18f602283d307ba016c2d6c0fb00f116ae8fb80e68b1b116c6cb4543a33a348a11fc0e7014e087c1109381047e14fc602423fa3ee14549a082b7047e306429fc0fb236d08fe28c851723aa08fc07d8c1107ae30541fe8a7e847f146428b91d50a2605344858a7f08422a0a0a6d1b707ad039e0538c3118a2150c0738c7482130b2413f40e78aca039c9508c5b007a0dec3c790e10a2a4d0463185170a32053429f823f18a6022c63383e707fa0422073c3b501ce316c2bdc57521e1053628a934118c60da42b28205029a1e3c3ff85af047e314a2a1c0a71862145428c854322a6318a2a1c58d18f2150c2d68c510aca08140a680a718620da4401911f0af6039c62d90ff18e2319c34b86050b8915ee62882050b1a15940538c3118ce16b40a68c790a860da4401911f10021c3430285a10b8a15ec34b8c5b21fe31c22c6c0a71862163407385ab0aee316a2c6c5ad0b19179e28a851901260fe22d6c5a70b52318c9e68c528b570ed407390f118b5163662880a7186216349938c5a8b1b159401e8c67224a0dea2bdc8030e92447c3cb85c50c6a0dda2a1c5170a2a18443098c6925c231522a0c57d220514761dc8d22896b07d486044b1840e157c9af447b82c2482c1ac444986ca119c2a19121231110fe164821281cf039c1dc8c5e8417061409b40a7814e4f3410584058142090a200c2870105082e91780a681d30aac9f140cb86fe02a695480ac814f101405380e90152112406585a701120da4200855f26f212c410591fd050e10fc25a851d226211ec681451d8abe35ac45b8501a26e12de1fe881121c2215223dc2050c2244c423d44b58b4e157c2c685c910321c8421e80e5096511ee2af8dab19fd10fe1108c2d22623022105c0e90152032c200844926f2157c36f86d1193e183489b820b08f6204440c90e10f2e215421f83fd096a323a202c0a70152112406585a7011210042af85130a2a101434985cd10321c84056818509fd12d69ea8c94880b029c07480a90892157c20080cb0112101428985150a0206140568723103644dc64f44b18a2614543aa87510e4212c2202c4490196169c20244b38082467c09e44058abe144c28a84ff09fa0614349840510361732258d11f015a1734253c1852785082e044855f226e49a4105447b8abe144c28b8c15183a306404485a70c0a44dc408881921c21c8442a83e9087a10845e2843917ad100601a8c9b006a00ac01b8449191e100460044778ac610fa224d19d1b09110632d880488034f5464a8c9f07c30ef486b40a9814e03a49e880a908020f842b18c8e880300dc64743e1814e03a405484010f321c8c22093d126f208f41f044418a2614543598501030a02b40448c9a880302a49e8843f191d02a620093d126f2144c28a8565006a02a43598501030a10143cc843f1a2e332c67a8089052202b498c93e2887f0dec21dc3c707720f0c6998c190e3a3582202c0350e461d5c05693e301120e4e10f8cfa815300d42b293d1080a3564696808907261e6439180a901ca08848db8c2c880b00d42b2840127a210141c987990eae4f8c155857a880b1594102840127a2345c68f8d1319960da430b829927c61d343ff85af047a32ea200d3d10db207548ed8113075a08f419383e1040a159401a84010e9a1d543cb83931a2e34b468f8d1319760da430885af0ffd10069f18401043e0a1c7158cf088034f8c10f8287055609f41648ce087c3145c28c8c8f196e329464d8c7f06ca158c01b861108c20dfc10385af0f1e1ffc2be91d519290eb630f82b525850e4e1bd84b707250e660fb86f706ba445c8e843939a4636246b7846106fd0626954837a81d3318c04480e90312316c2b1803707720dec3c790e118ce0ff442a83e718ea16bc11e8c528313319c1fe83bd18ce146459b818917f60f4463641898142077c0e6851900ce03ac080892c81d3317c28c851723a9039e28b8519076a0f1c1d6805b17f5029e28b85190876029c6388c6301ce042463c8c7118b6119c2b0803706fe1e3c8708089014207340ea81a701d20f941fe8c6681d305342338561006e0dfc3ca881d0f1e1e6c1b48be70a2e142428a84ad096631a41b9915f18aa082430980e90cd619b43ff85ab07c220243ed818908f611fc1dc8053072d062628985170a322eac26f8a28829b145c28c857d0213475462f40e98c2618f434d8c5681cf31b40748c69095a02840ef81cd0a2a319c084810b18be4f545fd81010792039a085c5150a320ef41fe8b488213319c05081df039a145428c83cb07a2317c5fd810127a5)) (q (ReplayFast.packedGroup 6 0x18aa961c1f50842149a95bc1e9067620e49c891d08e3305b438c52a58aa215542ff4d6583ca35941ac528b825207bc19d84ed107235963c287890e6e1d046b2527f8292196c640525385e22a5291ac44d0ca5054e16b8153042d1cf6374812709d61cf290fc1490cb64d422abc5570bfd486e0f88a2ca40704a464051ff82ea1fce13883248e7b07948ff87f50fe61cdc39e8d659aca05828f4d2eb23c311c43e787d6909f1f84427493f8bf224fa13bc2770649474637386350ce146be27481290a4247c40af447b85e207bc23d519b825618e4640447b824e0cdc23d5199808a04e28c4c497092605541d7518386e60dbc249517384ea0b5a8b4c2ad1ed1459e85e8498a2bf1874327513d82ee115a89bc32f0cee18d43514e2589323894249512596ce2d6431c8a86a2332e7c31c8a96a20740dc1dc9052a1ff18ec54a50eda4064be2423c157108d435e7e583b91f7d430627c92328e1f1c3c0564c81990219c285bca5508422942857c6ef0a4d14e624e8538a14b42bc85289e6a15f049c0948a9ea14b04ac518502784e20afa799c43908fd3abe0fc8bd69ca713ac19d8cfe9c57127462d4e2582a2115a70cc271232536b60a48c528f1b1bdc90d878c9b5719642404da18de6149a28fc6f30a3d34be27a84d485cb0b946974d9f878e0f047994d979ba60f1c79a4b1588362c523a2c74502c136360c0817908ad05060b281410ce135f60e384989ad7071c87541b1a5b2115a0b3c6d70d9e4ea20b1c1670362058a6b2c1b70325357669b80650bfa30526acc99f15ea0bfc5a1499993320be45984d4d860226626a4c0610431351602b849a865306041944d3780ca085a58bcb1708322caa33cc0610cf134ce9c883589a5f429470f4d2d9c5a0ee47114d1f80c6122c1d84d1b8dce18dc3384d17802a006c03f4d138cb605248b94d098dde07c42934679859e08621f4c67907d1340e089828099ff474488b878c815f4b6422c40ab815e000c0554cfb84ae17fa67ac1f9034933c602d83ae801f04c400780ac8e0f04143834ce5900a20cc3384ce18a96151c16493bf003a0a124e5c4651395335630b939899a307c48c148598ad221625fdc1f317f533361569118945b1b9c5164ccb8ace4f12416c02b1059330e2af93308ec317943b04bef878e2fba28ec5630a391d6e1a7875a997700dc1bf4cb38ad243b2658c55f226d148e2858522993f0d2c89e4c6d8ae231b264bc03d1b3d32560fe921e991f07a491a4c7f83fa4a2a63ac1eb24a52036103880c8f1b1bdc3c646538a2a194a636c03d06f531a62b18c968edb11943b64c67810e16a41154c63897a0fda62fc1f92549207e02d83cf103d316e33392b698ab187c159864e98a7196c1624c45845e45aa618c4f7254d30a60bb84d2984307f42994c1d85460a9c6ed4c1987920ef47134c158afe0eba608c6e10db6145c0aa8499181b017c0f04c09981224d420e8b6e9813109c20c892c980b30142138425126d301649a8429172930066008eaf05223a5a600c2a905263c2a5fdc357229a21025fbcbf707822fdc5f783bd1c352fde5fb8bef1c312fde1e383c9204d2fc61dc83c31e812fbe1e183b91c492f9e311828297af146406b81e0975707bc0b04a8383d207cc0f788e494ff1f9c3e3499394fe2a0c539812713252a0e096812912e129fe4ae89d90256280a4a3cdd71bda0a44708494386560cb44f249418b7e027427c83f6927f17d42ad48518dee2142201c0c90846178c20148bd8c3e192245bc09b098a0fda401c6cf0dae1ad23fdc1fb22811fbe1fe8b708f6b114c2a593588edb00e415789ca8ed735649e68cc28e0f184c13645e78dde07c493f92ea8a3b0ee48f443918a2e14549e78940821719ac1b381cd03aa145428c919d02164d3c28e8c451ade029c0198123269a069c6c0818d0bce1c1c6a893cd07e633040428207015a287c50c83910e351c1e2568a1e8bcf145c50e451da64e042e8ce866b06ce19b428e85430ac61c1c05380e702164de43b58c45195236146b78cd5040a00f430b85e70ffe4d8a2f3c5a30b4e179c6a8476ba33a1c1c07390b7059232a410f8cec8e930acc14047078c7a4674335838d0a2e1454383861d08b2005c02c93ac8e0f46746b781070c7a150c01d80cd0ac646742808c45195232cc683463da33a30848ce82211951151696e87d51065140601f870687f308143f79169101903361fc934f0a26145c0668463094635ba066c0cd0a850fe62808565040a033433583670cda145c28a85190c7a34b415784651a3e0dcc8af84532332332c0818021003a1544307855507f2345c1108c0d23360b0c10b826d0ed6151412585af197518f628080390aca0334091866b0a2e145423683b9235e0dcc8af845323323374081801d0aa2183c14b863d04da0b0c10c463da6d21db2280c0cd0a02144c28b854308da1d22280c501269e46746b74501819a118c64740cd819a152c8cc8577100615d49ee40cd8cd603349848043071642549e08ca90aca35446228d610a023612066c66b03be145c0e685150a321fec84a93c1019a4d3c2298017071618f408088b7044230d464d8cb10f6a327a45bc123212230045fb8c15185a30a460c82050aca39443f740cd819a3074232934d185903369e081df039a088461a8c9b194a04040668c9e8ff746743fd48039006) (q (ReplayFast.packedGroup 6 0xd5aa2cc57f080e33c2a2bc059287d515636b86db0936073c269542d8fce1e4a264c09b0992060a931d26314194fae0be8326a7534fac9d48e9ca7d711842368e94a0a300ec01e8e929833306482883c11c71059e1328166a3630bf44e750e583fe4582412c8251abb2c342cd8b0e904b155c1968ae10b36463a2abca230b3628920d8c6f3104a147a0b3c6d70d9e357435b864502ce06c412185b904ba155c9f54d5d9aba06c436d8be304ba155c2c0945322e646c26aec5dd0b6209742ab8d5d0c8a4faa6aed0e504c20c2c12e85570bba16c437086d70dbe1b3c35c8d5d232e17fa6aec6d70db617e46ae50e5a85a059c36b86cf0d6e19140d8825d0aae4392a29c5810429439637086df0d9e1b6c49f858121ca090aa16c25d28592caea17835d16562e6a413c827285d514613891c29abb3574a1f82c9127e2b3c00d8c630c55510697184a2a85b1774a209355287d33ee2c08cfa9ee7169c2d48f729acb04a46b25221904e4882a15d42d1681209e413942aa6b7022c9ad4e4988ce116c724544f82ae128a74ccf5f1d3211947b5544d96fa2dec20f8b68a5034e742b8803d2501512e106830aa86351141854ebb9d6a3b0c2308ebaa4834e749208c6c836350c405c90df288206c2a24c2c128020aeaa23c2c1288b0b2415f5443a64e1adaa20d15907ad50fe2c08216a2af16048ab54318bba059a7f5d43108da118c7f554319f9211947e053e5a7ca36e46df84611b894f969f2846d08c639229f2ce2308ca38729d4c4631ec547ae02293f29d1b18443214af39e6e3a342328f3e875704e415f41b184ca090405086d70d9e06c4130823b02ce02ec12e86b70d7643c48f585570c8a1364a1883ab287e4f9457986f1167e285456a832d275150fe25494399c7608847aa43ab81fa2fdc2bf84a9075506c612e86cf01fa14dc27a92ed048203dc2ab80b9016606c2608c5f5225e2b3a0d8c6d70d9e1adc32281b10db6129485e915909352bfe7df83c71bf50eae1d58c1515fe50e42608c10a87b167c2ce8b9aa87750ec70383c31c1950ee1e483c71ff145162039144a873305457f801d08ad457601d846d22b923d631488f4a86f00e46dc504b8ad2412aa1ace1504423cba76cc6470af125964b28ed8a8631b5c36786b702ce50c2a19c6d70d9e1aeaa18c645127d4f965868b0b084a2bd2931ca23083628623d8c7b124c54f3e26f8b78a75305ac0ca51eb8dae1b3c8b584ff0d75435e86b83c3077a3eea8c4cb0f160a28044c78b0d15661bb409481e505da49fa777cb7d09d2288a76cd3e527512c5e37086df02ae47ac9714b15a5b2114a57fc6db0afe46249e741b18dc21b7c0d84afd9dde118476c4af7962a2bf457b8afe962b2c5c2128b14a85f1bd41ae542d883e2cda433c2e705fe260a432c86505fe219aa15c6f50c0d49869309114a803044c09c53eb8b02156a57bc41f15ed483e379920e97c7071c0eb810087ab0dbc1b683d492cb4f940f781e912c92ece5d9832f067627da5d9caef065a29025afc285057d2d2e2fd8b4b0c8a46c25a5c6d70d9e1adc0b3864514b92bce5a58be31766106c5af4a45a7d62e6a4fdca45065e0cec4fd4a45948a0cb4579492391f6248a9c8c6e10dbe16e411c9401012a078268dd3911a35508687d92e2a44f13b491351238dce448a48bc12302c123eea1088fb066a245aa14c39b0935509e32282bea84b0cc41998a0a91f30cdc19588f8a81b1bc4a065423807e02faa10c32f067623e2a0fc49b094950761548eeaa8373f74337907ca38316c42ef4f899d663e2414b8f10a36316c4490c5dd0ab5242636b91b10bb6059c8e048f5823e115a35ac4f50d690bc648482f112420be447442f185e20bcc47a4909952a242417f88e6a8333024492534184e24d041924d7d9afa43aaa0bc42b1619505601f807aa827071429b50e58b724392a08c6d70d9e1ada99dc01326754f4e71d93d31fb9503e09981a490cb219c1738864a81b1b9c597540b86622b22876c4eb21d9502613893a6a80f191413a82baa80b08d404f54038dea0d62a00c09927b54ffe01e80391dad4ff637883588aaf0dbc2ab53fb940a2b3419a8b2ea7ef4fdc51393f9865e27ca9fbce53065a2b927d1cfa305223d6a9facf271f260a6480953f3822a04e29f8c32f13e14fbe24183d6a7db15fc1d953638736128a2abc3710aae2b3e06b8410940f4d8c53b8acf0662281a595c6ef0de22caa9f5c41f16e54f9e36b832527b5414e82983c9077a38a2829ce3b0782414a9f2c1f703d607c44ae53dd9ff60f1c70853db8b7208e29ebce3b078e40da9e9c15b1dc926664cc8a76a79f15fc1d553698a8e4da29e2c2931f1d4f0e5998a07066a2b3a9e0cfb91d660a6c7c451b18c8a46c28b3d18322cd4eb61958337067227f29d4c99703ca2812830d061206e41cc2c6907aa7332c34585841f16054da62a485fe95db05b40b58aeca6c74d8c4f3832d14d14d8e19b832b13f1155e2a98556a6bf16dc1fa4899913221cc19b8886811f023c04681e0a6a3004c00a80e2a69f017c1d7534d84e2464c9a0c1cf05ad4cc60108138a5f30bb444752f385fe4a2a38cc7190e6547a621c91e8a5e3137c0b68980a5bb1f6c3c4488f8dce0794094863524fd113622692e290cf219c176888e8ee7314c3b9876f0ff21ce4419852302c211ac33852c5889a) (ReplayFast.packedGroup 6 0x33c42ae92070f1e1e6c68681c0a6570904619520798da0ddc2338caa838333c4286850b0382324c69e8c6d08ce1e543f484ef0d3633da0e0c55d19e24d4c90381c1265600f41be824118814caea5093331945481e1208c42838315742a585110a164cac24188230f221ee42179485240e119c0e054ab844230caa42c50f16ed4d4e2ae8cf10a22142c01b837d06f61e643c887570f7210bc0758d052656340665180e91a01341665380e91a094cae241854b0a8e143c8c6801d07620f3c5bb846718451a960268cf10a961574352932b006e0df41bd878f0f3643846868d931946324c64c8ca7097a120c228532b809a33c42ae932b08c24cce6c390d30f2a0dda995c04d19e21a94619854b0a921574288850d19464cbc64c8ca7240e324c686879f0f361eac3c783e500060dea903c50f2622120c627846d16ed1a960268cf10af2481c3524725808a4e0c09c46a589b24d4c0e0c55d007a0dec3cc87570b861b0c0da81c10d82143c28585dd04424e7407682ab0e4a1c9c41587870d4a0d6c5cc8b11168a2e2c943c49d22c5481e2ae8cf1007a0df41bd878f0f321e6c87087571a1a03a46c98cf90a2214342878d0119ee12f459e8b6d07362e0a6c9c5110a1a52fa617cc41185e30ec9888c4284d7184c14c826a996b14342858cb486fb11841be92071b0f14342878611088533c61e183b50792302c04083b5077a34441e48c0b1a42151c99584831a3a33c402d8d1f0aba035c6c380ff17da14246468d9308ca4a1c62c4d938c22143428784430f8620a438ec71d1b1f207c62c471d855e1c726c3c61117da153428685090a1e06140fc81e124f200a40208c59191a119415784431c6a43f26bdc1a318b233346794a7f8a1a143c308845d1af629fc2214d7b8a1a142c34b845d09dd350e02d937c9a57024c0134c778a1a143c230861118ee20c265ac69709dd3176233846d1a7a47ac62e4c77a40e110a615c79b07292fce046809321c501360268c2b044232d21f1c5110a1a169c1f1404da97231dc3db879b009a2fcc69580431a1a350c1e6807e9a1b1444287933298ef52e42858511085a2fcc69580430c0a364ca4283d11b0d2fce6c394b918ee2fcca5c878f0f3614442878cb5044230ac1e794b698ef31b465a4bf3a972142c28894ab18ee00ec6c38bf30aba0dec3c887b9085e039465a8221010230aa5f9d4ab18ee52e401d850d0a162fcc6c7846906f21e543f484f1031e34325f9d4ab18ee52e4a5d8d7b0a22142ca5e87910f7210b43008bf30c0a364a5f9cbf30a1a1424287850b167a2cfc59d84bf09ea14a424291c10dc552fe04483e4a97b52ac63b94b90076158c1bd54bb8076118c1bc9207088952e6a5c83c31a5552e6a5c83c9185552e61da9298888b14342878107088952de9998d42a95f43844088cb0a95752ac69585110a1652bc6c99477076a181421687b70f36361c28783d1079630ac9898d42a96b045401354b396822cdc59f94b18dfe44eaa57d4ab27a234aa9a9c5110a164d4aa55ccb52956088461554aba956010465a85110a1631b43c787910f361ee421780e500f20136288850f009a016c1ca8d42a6a731b49a9842ea93b1444285949ca95b185c22554ab876e361c40f8d4284db185c13654a988b64ce2292c6f30a49171e34c85670b8d1e360fb878ca833506459f8421166d529e27a883e870302741c054a580ca529a6cfcd9f2949242e4b9806d1215529e2c383aea94b37341dc8dce91cf01cc03888e6a947198c24c5125a24a43fc540863716ad20be2b7882ea1ff18d487f46218c4a18843714f3788ba3cdaa50c4671ebf11847af549f97022a2c31b8b7ea93b31b49a9842ca93707940f388eaa927267c0368924a6a71eec3c94ced8c3618643714ceb8cea138434f4615826604d406c4603864a0484347868908a1092606782488a4f33b467581e0895f1bdc0fb835d0f121fe429394910296524c2cc82ff0cb21bdc0fb850b068a107c301839906ba1e143c087370fb220145d58dab25d618542578107009e4d4aa49c2ff2925526637b81f5252e0582a4ac2fb292924862ea89208c0f178c211860681e707cc0795497873644cc0eb841481e74bbc079549580da524e96f920b222952460a586590de20d743c287370fb220dc5d592eb08ca19c26d5c14b1b55523e24e839b07b54b060f692c0a9171bcca45548d87364b4aa45c1f50856149aa44c2ff2229521e2c186e2a90b15d4866548388d23bcaa40c1f306b551fe2708439211103c697780f0a8fb1874228547b96ae166c5aa54798392074405d8cf5281e04d4068547780920e12a3ac6d70d961832a35c30d222549860fb9260a7f70dbca354a43865e290a5d9cbb327f551ce12b945696671bcc3748b32a7d711b4940476d8ade1db2666c5671999332e0198cca90af136c42b4cfb846a4faa2dcc5b919f547ae0d191eaa81b1bbca064d2f8d0634ba8b9c66122e536b61768daca1831a0c8604d378b0e34da939c35324e551c65a1946f8b362d026a2c05b1a8951b635982c0a8d715fc2ad5467a8d6519c587546b85fa0c044c75469a2420ddaa33c2fb1365519600b801d00fd517602c9156a133517484c841916e1305602d8c14a8c70e6c62d5461a42612a20b3c25d28ae059aa2fc1ef135d517684c8b94a8b7010c1c543898aea0e221abc1652416))))) (q (q (q (ReplayFast.packedGroup 6 0x10d698490950869171e00185c70f4a1814288850b085a1edc3cd86371a711e961de8d388b8f013400183771a4207042e3933f183d171e1108ca686ef18142e1856107864ccca4e8d0b0f6e1ee43cd87910c6e44041bb916f1046119c23080370f8a171c653837708c2119c411850b0f4a1f046b887e718351f0624192070f77143428784bd17051e962308c5d1a6918de1de8d0c86fb1fa4278400380060df40e0842f8086437a1bec00306fa4f44221800306fa10bc31b87a524720134361850d036a143c28587bb170a2e0c8b18d7f160e13dc27a8a1d17160cec92547bb8a221434285839b16de2da45b68d7f09ea2dd431a8b728f4b0134288850f0a1648e43d28b7b16ee523c5b447a588d631aa3d0c5b50ab518de21781c107b60e0a217c1c125424c242178435a9562fd2217d2390796070498485110a1610d45ff8c9301d6343421787bb0f3d10d60e09309009a18dc6868221086918de3d2875701d20884603443587060f2c607437d800607046c186370705000e221804d0ac21434287843500061f0401b8c3d06fa0dec6c18d571aea1e3c3d0879b1b16343425e8d4109062e0a3e0c443086a000c02685610f820df401e8cae8f8331246ba8d830f42362c69e846d0f811e862b084d908ce4d4c1bb4003800600f401b932a800701342b08003185e16d40e085110a160df41bd878f0f321e443cd87570f72343421686010bbe090461b8c4318821e8461d4c37986e341468087a189061e8261bcc9301d233da3d0c50d0a1e142c5c18b850d0612f437d86b8800709042b08c3d0a22143461b837b104644041bb800308c20f9462087a90f421e746864c378f1e43841f5823d186d30f601b8d9322160dea617c241187a158401b837b0f321d5c64c80e919f11f1662087a1985e30ec5fa855118860f3c99645c7987a354c6a591eb18c110d62218d29086a090461c804d0b8e344468687a50eae31bc64645c78f42171c60547a1879e34821f5c5110a1a022c2d783ea8e3b1bec9764435991a10d41108c0a8b8f0884646443588863234690804d086a34746aa8c59071e1d343cd8d0d0b8e344221ac04d0a1a143c308843518b2207c6888d0d0f42434c2258103021a4a8c10f8cc90562338a21ac6110ac214442858465055e361c3e287c30f7220a4320859b0102039421a4443838201341da83c3077a0f241c18d111816348464685c71a3a110c2328d8e8b8f016c5f6932d090615448df8451231a05ec00b811900f612840ff8bd68887361c3e188290c22158438e41c18382171c2214c878df614c263ec5a707c643242e2480fa95e0f8a2e3c3c9077a0ed42a385c7070a4a640098c0f183e4e1c60d45c780220ed41c2444383821524026850b0886203c3028cd91a164a4c1108c99225e4cbc6518c870d32171c0d184f709f2313c2328bc88b8f342c64c8093008e144428580bf0476039463e84350b521ee440985c6a52733bc865c2211955342e288850b07c610b4678c7b90f5133be30285110a161a5c21687b91026172a66cc04d038215d4407860519b2307c288850b085a1efc3db83cd0f36343469c4cd9901e110c0238cd907a20e1266cc605008e33646868c0f07960e1266cc5110a1630ca639cd0d18671e7c3dd842c8c6f18dc657482d803a04e2407c575195e110c6c18221184e03ec3f5c3d101011f068f58c728c6f0f443e044438aea152c2ae84430c6e1814657880f0a1a142c3f58b3f09ee2cf23f5cc49030a362c416850d0a161d343aa879b0fd634342788d4108d611746398d83262235d2416c21f227233bc14382af053231cc66c81132761203e31b86050aea3124657880f1a8234343d2875719e1203e2ba86370c0a20b46574637888615d42ae85110a16203c21687b70f36343431b8caf1a8220b61e687c18442309a31bc5110a1610b43db879b1a1a1f0439181850c6e15e464983cd105a2ffa31bc637186533c60748d0a901f15d43df44438aea14442858443195e181421687b70f36343464987bf0796329a3dfc5110a1652ca221c443101e010c3df480f870a18de31b87bf84422fd231bc3d11885110e2ba855d0af2144428584430e9a1d543cd87bf1a1a10bc6a080e501d6309c02183cd24b5110e2ae85790aea157489c8287055e0a64639844319b115e6288850b0c0a10b43e087b90f7e1d5c409880f23fa17242e5853d0c6e1682221c0490f59070622181c1009a15e4a508cf3191a2fb467885470a221434284850b01d21d343aa879b21c21efc6868d93085e344468a80eb181634841e78b37167e2cf468f84090a564a4a3f3c3cf167e2d04a2c85290c191a9600a807889df432c31d91fc888707040268d211a4a1434287850b0d4a3474308845d08861f1c3f384ef0d3633ca352ccf10d4a34f62859485167212745bd46a58a9633c469286a51a5211ac69e8c58a943090461c4d3d99e2152c9888d11191a34343d28757048230e4637c0e919e51a96288850b0c0a29fc2168d1d0f6e1ef43cd87e91a1a32d4688846b18b24c4469041c1809a33c42ae86a50382528401d8c6f08ce0ddc3c793530f86361a637c54b0aba362c63793330f6e1ee46bf879b0f2234341bb8d3d08c24c446b854a1838233c42ae837d06f64d4e3c787910f361ee468693331b1635d46a084671b06120ca4253338a22142c302842c8383) (ReplayFast.packedGroup 6 0x2b5427683350e871d0c913483b8006326431686c7036a06fc360840710762d14506899f02524bcc6408af505da20fc1008b17157116562bd80030af2076424e8c99192a18b436381b5037e1b0427a94a70fce14dc0e2813b0906105441d8d59141a480c4cf457b800615e40ec849d193232542bd859509ea14dc0e2813b0906236a2cac1d90af232542bd8003093a3264284859509b214dc90981cb168620ec67686490ae618345cd8429127116560ec8579192a15ec001849d193216544d688db91b610524d6c489080e44222cac1d90af232542bd8003093a326428489ad082a12242ca85730c922ff467645958b2a27b628486e3098634946c58cab0c0a0f0ca4e49ad8006326446dc83b168516561a6918f17d515ee001849d193210443f3848314fe17a426c819393662d0c5128b9f03262b8a2bcc50d0af2438c20885f1073615ec5c8458f8aee156a2bdc8db0a1a16645c745798af60764001862d0d8e14340da81bf0d82142c1b88595093a0e6c2c78bdb138a105447a893f0aee0f5c0338579028116560ec80031932165424187a111b516560018c990b2a236a46ec2d905fe203c57d48db8a1a2cf2447c5f9074a10522cac5951077101c3d0c3c3077a34422cac7a103b21054244850906a21b8c2dd83a70b2a0f0c1e48d1d181620ec31b84348f4310541d381d90b2a0f0c1e48d1d18161e8441dc52b03fe349403d845f008231623d0c1d9082a122428483c317da1b8c2dd848b0af6000c2868537086a31ec354860d1a521a443028b63063a271c5ef8a3b158e2f843d0888e8f8f066409c4595895207622bdc1d9000618b4363850d0d82142c30e857b0b1e16543d4c50d1721165636081bf036a143436380030c3e18b42ca87a1190226b23d0c3010f4116562868003167a187c2aa84a90b2a26b23d0c2d922260bac4c2459582461434094859505b20bfc1769113156a1fec4f64595800618b4363850d036a06fc360867110761ce40b292c100ce165447f912f21c916560fe912f216206922c7c49d073627145ed92d322ca4b8c52d8bd9158a0bb4338883322961dbc886457b83b2143487184110be20e6c59e80030c1e14343d488db11ba2f7c1e183c90b2a163c2bd87c70f4234523e3c60f2616304c3d0c5a724be0f8a2bdc00307920f0c3d080030c3a187c30783c30af51ea6001861d0c3e183c30283c307921e842bdc7c7199215ec3d447c78a960e0a3d4c50d0a1e345468e8c39021a112c8678d928af71434287823b0af6345468e8cb9021a112c86783ea8f4334a49858c2683b3000c288850d0a1e1ea40ec86db0bfa1e84307861f0c3a310c24b8407039e353c6b68cd3021a112c3e387ab07d60f9465f808527cd1e8636d91830bea000c712839b0f4215dc9fd47a18be2000c286893f0ae6360c653860516b907663d480030a12438c20a81d907360e943d04ca7878634823d0c7a10b8614340e092ed184718346114c998aee0e0a3d0c37100061e846c14c5d86e21e862b987a08f531ea420a839b0f7e31720eccced0c3a076262ec415074a438c1f6837100061424627855b194e076630c81d9092d313e1b8861d0ab51efe00185771a42000c2b98d83078618143df47a98006142c6278c990aee1ea425e84070a6231741e98b3e9933000c627861d0db6460c49f47a9800615dc6578d2107861ea41f18c990c0a52723d4c7a90f724cca657c0030ae6360a627c6db189e310a653c6870dc6438c32f8ca387da156a649c6cf0d9a525a646c551074a318263ec1bb036a143c5838a1d13560cec6479283244d31ce0bd802698df14442858b6e98c324fc207841507da075ca51855a98bb34841db8d38989f1b5c20392f5092d31260e8840909ad310e24a849303ae1b6c20a4c4183f245821acd24906b130ee9418358986f0e742fc8414985f14442868b6c98472cf44998429171d307e02093f2983714345c64c07881e104436d8bff83ae126a5fcc68309ad2fd620784110dae4aba53fc4cf09a21b5c95841938252064a40bce5123f917a60c085e8832706ec0da81bf066a064c90883c519e5203e10091408fcf1bec27a94131a5d1a2e497842916f91a1e343868b0ab51f162f890e28f7b035c20a47bb8a1e142c5c2463781360fda2e3c6db080e126a2bcc2d908870bb48898ac4886b122c20481e08867005499843778a162dea0e0c50d0a162e32026c483097a318c2aa84508007070431b84350b8e013400183770a1a143c2218c39101e345421987b70f7a1f0c40e85791a3a18446c3844b1af61194081919918b115e624187ba88670ddc30285110a1610b421983b507920394605805b2829110e0e0804d00060ddc2b084430af232323e0c24b1a6d1e9612e8d36838310d42e381c107960e0a31bc6370f4a10d40e0933f2196308a3d2c4350b8e0f2c0018605009a0704288850b0f4a0f24110842d0f7a1fa465a846b219a012462747a5886a171c1e581c1009a1e94235933f219a01245fc47a5809a000c3028697196a1fa440b4637886a171c026800306ee18142e185610a1e142c6928a7f0d2e347463e84831a2a18dc1da83c9181651645c58b85170e1bec3064637809a33bc00144358b8e01340018377038210d41de83c91a224c2460744358b8e013400183770ac2070431b8d11086a15e4649463780061814288850b18e5)) (q (ReplayFast.packedGroup 6 0x28dc8538ae88f071a8c3c193fc891b18b436381b50d824e32223c50b18360e9624681930d961b3c001861d088e134c0e781d1082a1b34287850b170a0e9424b448d83261b2c36780030c3a111c0698c2909a607140e884150dfe1bec3818533093212341cd8929141a288c2cc8a249253000c246861f1252444c16c89ad13862dfc4d9928b161d270e001862d0d8e06d43608671107a1e2c4e189b1131e2624a0149c3800618b436381b5037e1b040a08c8100ce04a441d8d3c935b2e7c2cf8b449253000c31681b50d8246244948b81136a2e7c561812905fe49fa494c0030c5a1b0c0dd81b50d820cec4d6892916fe1d0c4d949298d8e24a42ca8d3c935b2aec56092f3130512661e58c98888f111c3dd819300061abc381844709ee1236a42850f18fa2e2a223c19300061abc30e85590d9e1b2c366847b0736312487183ef1932126487c8497217a111c27b8ca71672000c64c8ca70919111e0018c990d5e141c0c280290c3a187c307850f05be0a1c09a8cd31ada3484635810508c6111c71a8130893314a41d2447b97fe10521d2c39b09510dde0018577194d064e1d2819306ed102e2b985de874b11ec4d689c30852000c24c81930a1a14245bc840b16fa13d41a683a49387270c0c98d3c938743ac0e381c9244a270c0c98b389387000c1da8c99194d26b60c989ad25da24ba4d6c1930a1a12744d68b510b3e2f0a4d6c49d093213640c980030c5a1b1c36186c1192a13d44d68a11124e26845ab8b59060219c441a882b0d460cec1308af8935b064c46ec59f16fd16564d480030c5a1b1c0da81bf0d82296c58244998326484c4978531107e064c69e840b800618b436381b5037e1b044d48b0516fe01bc205447b83265212205c2ff0281064e0c9859511ba48343df81930932165446e80030c5a102c36b89ad0a6e20fc0e289c3256a134c30e893f0aee11ea4e1c6c70a1a06d40df86c10a1e228490189c2935b165446e81930a1a143c27a8b82881723742ca849903261434287840b05b226b427a91790c3126b620581930932165446e80030a1214c429b883f0392072c871841519da12941b8839d079611ec65188a18a1a143c30ccb2705fe270a23dc83f000615cc76c81bf0d82143c5468b0708f626aa205c8dd0b2a000c205857324ae237400185770ae63b6424c81930d8e14340da81bf0d82143c551919b1385102e46e859503261434287840b294e2e0a205c8dd0b2a064c001850d0a12143c4d68b27114213d43f3840b07da14dc30c855b0392160c20a49ad8d8e126436080030c5a19c441e878b036a0d72494c2e7256d23762ca81930a1a143c46e8c95170523760c987bf0b2a12640c9850f101e000c31686c7036a06fc360850f1356236e0948c8105b245e2433c30322f1203e5838b8b25e626aa3dfc50f1439186e30d861d18510e962f88ced074a19222cac1930f75163e0c0868f06490d6e3c5835a8933064c217c50f1711102e34184f50dc6072c29b41c186761d0a0c9c50d032607045c843bf87a610bc1ed41d98c5a15dc1eb806713da27120e0c19303b207021d2c5730c1907660ec81c9000643ac24e8c99074a07640e490eb093a064c06b840b077e12641db8081181d12660408c0a877f0f141df8d108817000c31686c70a1a06d40df86c1134624a446e806d02810e960ec81c921d614dc24e819301ae0774001850d0a1210346768c7b1845064e0ec80d703ba0724001862d0d8e1b0c28481bb036a06fc360840b19da0e948758c95093a14dc27a8c9909b231ec3068499081e1224884819311b6219c40788fd0852288a24cc0031932102425e87a125c612365a28ab9133e283497c8b42874b07640ee85090006102c67683a5091a103c1b88499090a163c3df8c608b1f076420583a509321214246840f07da198c0018c4f0aee0f4a24cc40b03b20e94246840f07da0dc433186670daa0774284800319da035c0e884d318f612642ad80030c5a1b1c0da81bf0d82142c2bb860d07ae4b340338abd0b2a26ba24cc0030a1632643d08b3e891b1b542468c48874b035c0ee81d70a121b8c24c836f074a0e6c001850b0d0e15cc306857b980a2cfa24cc49b098e103a205c6db03b2075c206849b000618741b98499081617d42fc80d70392074431686c7036a06fc360857b192a1274697858f0f42267c5a18a0d168a04a49798c8115ea0b648a0457b8be217d42fc80030d8e06d40df86c10a1630149668579967e18b451d89ae83b3000c31686c7036a06fc360850b111e15e42bd81d90736104420a837107da0fbc4d78b97135a187451dc55b0aee0f5c03389ed860205024d6c6db06e24b8ca2a849b157a13140e390bd05da49fc0918129144202f40d241d983b215ec254483b87860f24605459585da05022bdc1d9000616542bd849d0af2325431686c70d8606ec0da81bf0d8220ec87184110be2120c2f488db10ce203c2cc8a2290cf16644d8483b83b2000c2ca82df0af615e424e8c99192a223c31686c70d8614240dd81b50d8220ec20a8489091626b446d8a3b14fe26d44b0898f09da4adc16c886706a245cc62e89ec94ff000c31686c70d8606ec0da81bf0d82203c5008a5b85fe0f240a04a3b869a20fc26186e2901f18b40948c8105b20bfc51d880f162128ee3a1833522f22b2a3a1c4ed0e85236e5a28a0d133e) (q (ReplayFast.packedGroup 6 0xa447584187819214443c287890e6e1ca40e1815d030e03b2574d21d01dd2b1ea10911293df15249b649d793ae4eb4a1289ee958b145c9324ac38c460a1255dc54b0bbd2ae62119220862705ac1894ab584a2085a0d9d2cf064a1a2432840f5808252d2077c0ef036603d23a3c34902921d1a551c9af276e269a53fcf6508d63da20cac6eb02da13940ca42778d1209da52dc68522e928ee1cd8ace946f151c8f24a2f85fa4452514c4bf08a1283e76084631f8d1efe2b587be93db3fac75d49c785ea0c0454a49c3a93e43fc88c49b791ea4b8a44fc89f004d21ae4358026935b26b492989b2935b0bcc17f89749357058c4d1c1ef252d265637586f1173d09b6086826c930b16d41fb49298786062246dd29921be0f342a58e24914300dc8b7483d806a444498c80a483130624055483b9f863f942318ebc905f0bf46a6481793a60bec598480f8702090a3dfc035102d1eee87c864c8f5334dc62d47a186a61bfc2f986e28f0749e40d247198066062c05646c7866a2b2a361c1ef03e623c2360c14b29291a9650d8b8109d62dea29fc53f19591866934931a8a7f186411080390a7e3092350c01b0d49186e95588228c330884612810b1b22186429f80cd055e20bc2cf92811b0219ec693453f98e2029c29f8c468c33184c3088cd723b635ca2fdc0911fe23f9423084651f86480475e45998aea4c822cac047017d15ee0fd81a88af334dc07094a48a5f522c88b942e8a1305dc0fe84f70351110e270884483831f843eb41bb8e3205820c9c3530bf61b8a069c1f9017606aa001c5110006034c28684430326143c5d4849d1692167c5d840038376064c06980030382483464a81770c361b2c26a86490a92450c63f41c18376064c41f80d3000618b43638511036a06fc3608a19134e2da4581857916e506ee00181930a1e1b040df81b50376144436186c70c5a034c22184f709ea07042848a0f0b3e28ba284c19309ea1424297457985fe480a284c19300061b040df81b50a221b1c31680d3134e2da446d8b72838312745d78a29174226dc5d688db03822c4a221c44301a630ba221c19322c6034c001862d0d8614440dd81b50d82123422185088a5f034c001862d0d8614440dd81b50d82110a284c0d30a22064c50c84f71841123637d84f50a61110e5818b75134e07045b4443589ea04ea0bfc17f18e50e9601f8d2a86ef50b427841d98d0e317426a419398de034e21a81d906ee064c2218c9301a6142c59f41d9886a064c36684432306324c06981d9074a1b3c2858c8d091a156c1f690e301ae15ea246c193074a000c223c6f90c91110e06987ba886b000c0c980d3074a142c5cb84350c921be42cd8b94886b064c367850f0a16034c5c284350906076420783ed00062e5c46183a50d8e06d40df86c10a8e15dc3d08578886b034c0c986cd0d9e10be25484a3073611ea069c1d9032610bc294852f0e061bec37f83a50d96000c31686c3037606d436086490aee111c24e843508861e8424180d3091a16542cc8b9d161a288c97989b0891b2e7c4d98b0f16fe27ec3a18a24886b10bc00181930d961b4c1d281d90df61c0c294852f2566111c24e86490aee18b43638509036a1b040bb84350f422d0c57a8d592719111e2878b8916ee111c3df8177185249d40d444478a1e203a217c1d903261c0c37d86ff000618b436181b50d82143c223842f170e2c1c5c5848d09b213dc50e833b05fa1e0a246c0030c5a1b0c0da86c10a1e30844d58a1d05fe0cec30293b327f910be217844780060e940c986fb03b219241bb8c930e0618b436181bb036a1b042238c210885111e1bb80030c5a1b0c0dd81b50d8213dc221ca0d15ea2d144cf81c1167107660c984430e061bec37f81d90f520e94001850d0c921234450849d088e2c2428682ff0b32271a246c19308861c0c0ec87a90a1a143c1bb86190e06324c223c9a305fe2bea221c50b0a1a1ea40ec844305fa2ca2221c50b0a1a064c3d481d9088624a45ad44438a1a142c2878bcf05b21b3c366839b08f6271447a844283b31ea41d28193000618b4363850d036a06fc360850f0a16111c5e7848d16b60e6c33881d9107a19243c5835d0dfa2ca2246c4470326143428586a1091a2f7437c860517b112363d4883b107a1e2c419876f088e064c365850d036a06fc2858929165212349fe492983261434285870117b210a4130894c8d431ea441d84470326000c31686c30a1a06d40df86c10a161a842cc8bd88d431be43808bdd0d422ca241dc0030c5a1b1c36086708d431b2c4198835107a1dbc415878b0d42123697d833b065e2aa451c8aeb214e47fc1348c531589111e3d4850f03261bfc28684470b362f42223c1930dfe1434223848d16ba1274649448d888e064c37d86ff0f520e940018649000618b4363850d036a06fc36085771076019c0a089c6888f064c38186fb0f520e94001862d0d8e14340da81bf0d82111c24e86710c9220f42bb878b091a265457d814100ce20ea246c1b50d820d72223c003088e15cc3028d82888f064c37d83a50c92000a1d2c50d074a2e4422380030c5a064c30f83a50df61c0c494850d091a0b6488989ad05fe0b9c4c249ad932a0bb455a448d8326111c00183a50e0614342468b0892531b1c28681b50d82143c5ea8b2717a624a4450939a92531434287833b065e) (ReplayFast.packedGroup 6 0x7ac8de88870ffa17ac435850b06de0dcc66887468bd70dbc1b88421082222d228fc16f185e13645fc81d102d22bac1a388c911aa217c61186ef1302224c43644418cb2213c422416f917e1104906816f107e147c44f435b8de20d6a28fc8c90de2009400f8023003222e443c886b09c60cb41adc2ff1ac905be220920d117e232426c851f1172231c43c8c6b116a097c44185eb019e12b40b7867d0a1a0d1c012801f004600641b783730de207a4196835b11764b8c4488d1310d50d6e378884506b61f9228fc8b90882483443c88bf1192147c62c86ed09b205bc33e850d068e009400f802300320dbc1b88373191a220c3a0877f108a22ec9718c0710d6224445a81e5243d1d06376836f06e6323440486590cb6318445d451f865a1364012801f0046006491187890e82473c094886a8883110428f826511b2232425686ef10c231ac46792c30ffa1e2c517451f9186110425688e111920dbc1b988b910ae22ec971851f1121238626d88b88a3f0b9c1cc444191c20d1c464836f06e6147c45c88c3118e323445f885d10ae142c26d867d22e2110445d47f18cb6224228fcc6f116a1444470834711920dbc1b988b91186231c64688bf10ae136c20f867d1176147c220d2e30fe2110444848d786de0dc41b98ee11dc60ff476f441786de0dc420b48b3a3e2148a458c2410359216e0f281ed10b522be0a58baa915707d48e348a984e20ae2453c2fd1ca52266287850d11ad21f61b783730cb2196c43e48958bc62ae20cac33b03291c6e30b871a882f035c20b4889844e090a443c0c9018e3202434d33529012036012801f0046006443547a79ad612523b4c1d50dc51d7601e8571274a34fa3a5cc5911091c6e086831104de1d748c2465d82ea0c82328c3c3220516be14e939c8a7708142b585a70e964442056c0ad076a0f5400f801900fd14d615582a91de512b6131889e8417304c53540ad815a12b4105836d1ff631b43c9911f06e6405429a902108c222e229ac5590a9a19441b9901506e2401c1b68ffb0d2632cc80f86b3203a30bc85143e78dd24bc2105c0ad095a22242ac8025053a0aa46538c0127623af2056c4ad0a6a3c042d78f2b06de3d141b88f4d06da3ce401280190cba399404483e70e3202b41058e9687cf1c6c39190e10f320dec29d808907cd197629a823b1e0116be1b68f39006e08ec732453586e23d342568559004a14d43af9185061e0a0c78583111e5514d61b88f4d0b5e022c1b78f450ed20f9e1f383fd1ea912b6256828724820dbc7a283711e9a3d541fe853518de22d229ad1a307a912b61b68f39050e0f54256874d0a6a444401a8e7d01f6468a29ac36d0aca3ce2256c36d06e240bc8e990db048a20341258f7e87ab0db41b782e5234e14d41ea821f1bad0f561b78e2907aa0dcc97188ab1c8611e42568dff0606227c43488b103de1bc432e453587aa0dbc1b992e3115612b411185350606227c43488b103de5244454453587aa088c1b783711faa3f3c8e98c4f0f4e229a256c3d5128e221c25683d505ea21a2256c3731eba0dc47a688871e5622641958535095a225244ccc5923a514d6443835506720e6444c88b30a6a22ba4a3c221128d329e01280190279328e26e91f2928f0f544438559004a328c14089469947375c6518dff07aa221c164894699470dcc72183d5110e1564012836f051637b4140828325c60c3c4558895087222a2646c5e50bc632064418c4f116931f62b485c92242208a63dc1ef05f650ba639c36d06e63bb48238ef308c6421a638c6d50d6d31be1b78371159d2fe61b8837317f131ae1b7837118492bae27a8c2e83872bac0e148ad85a2086244ac37106e622542f488ac8e8f22ec3a38c61a5c62242471c1c52281238663088e10de6238a630c6ed0dde237a62ec1fb06c5316612d889e90fb21c4971887c985f0dc41b98da890e721ec617887298a709c415d4c2789ee309a44fc025003e008c00c889e989f17f41b7837101c2105a624c1cf038e06a2623d085208a11848454c2f90c60ed400f836d0032216c03d806f185e30e471084631b8130e622f845b1b7130be1b683731b7e39142348e1c984f05dc95a4c258be2103a611c36f06e2031c0648c2291270dbc1b981490296224a468c0e1212d224e44992e311a1308e4669097110930861558f0a983705c409981a898270cec4eb4a6b93ae4eb45354c0f89da2882605cfe31eb60a748094bff9d9e3cbc157902497db2fb415581c297db2fb474e82951d0d2fb614982ad1e1d1e365348a7715620cbc3c64beb8dc6131c5934bcb8d621aac3714b2182fa5012578c4bf0d2116c62d885b30dc529fe152829d2041259e8528967025a25ea518ca3116422f147298bca948729fc74b47bb88261eea4fcd3c3148627e419d8af094870cb45214be1834630825efc79317b7447c2e54bd58c3a115a5e9c5650ac6157c79e4bd18cde3da2569c33d15a52f3e333830897871bf49de4bb1806e0dea5d7d4690b952eb625e8502975322f415c4b8380760dea5aec0b508652d6e1228d36845b0c449ca822c96af1acc20549bb884226ea008c38500220e0a5a8c1f5215d2d2625e88f496630e6c3de47bb8f764752594c5bb09860fda593c62108ad2c5e3fd82669627187457dc4bd08ad2bae14c82ab055e3aa20e1c1c3052e0aa47cb41c39da2)))) (q (q (ReplayFast.packedGroup 6 0x224600c893e910f006462f40d180320342442c01925ad220e00c8a5c9103006494f431780320c5a43fc01923b11afe00c86be90fb00648a3487b803242ea43cc0192179009e00c80268ab700642ad487387862ec21b2c365176200dc90a435783de0d5a3b4c1d30ed120ce0f5883290e307cc1ae475d88b61d72105c355041514be0fb852e90df3024a0c486d8c4a28a2361c1f70d85165604985948f43144c3d0486b8dee2cca001c00318c921960018d1890c7000c60b48618006358a42fc00319d121760018c9c90b7000c61f48578006359a427c0031a8d21360018d5a908b000c6b44843800634c241ac0031abd036600c80d890671ba4876482b83ca46ba406d099167d202660887bc8e7b0cf439e4805865650923f8c171281d1f9606b90e28fbf13e406947dd84c60c2a3edc6fb24ad1e9e0018cbc8ee7000c667474b800633f23a3c7ab26b51d1699382be8e8300dc98d46a38202099a34fc1fb24ed10162e184048ce3166c54a40f3819203ca2f4cf091e2a0a34749455983e650ba2a9c1f31129058e03681628a9b19dc925451f8086236a26bc1eb224512b636a86cd11c60c9223fc5fd26bd105e5228b9687ff120c74743d58346024c91f43b788d2118c7f34373953a10ac487407d808601f21b8c339144d0dbe2d4803110b10db627184ed09d22f721a5c33514f50d2673c900f031a3b1a162c4d709a21a0c28341bb83760ce419b8a3483772a8419d89de819f0ee41e08e068183399c0d240ad8dea26aa03dc3c11f7501be37b9260804b0ee46fb4023838e450200fc6d70d71006603d837306e202b42f480c1101a01bc0f888c90dde007c012836d00320dbc067813910f621f401185230fea1dc441b86711dda128c97192e710e1033e45c80ad076e4b3c134880d00de232406781bb003e1564012854d00320dbc1b9864f027a0a04a208c72837702b41db868523fe2242067c1f10dde196c0a48772815b02b444b40c1815a225c1b983710bd2232440680cf05fe0304464880d05fe01bc46984df0731033e1b983710bd2232403786ef101a316403d80c107fe234c449888525e2031c067851e8183232403786ef101a007c1b6836f24de019c1ea83d7095101ee4068301119101be00f88c28047008c26d84e910fd008e44084e311b1007e012801f00460064435836f06e603041db86fb00f601bc24e87a680f70dbc1b980c125c60edc05688c90a9a225c45c847f11221a14221850d0692196c0a482ed10f20794094816d02c21d14399876f058a09a48e18325039e126c36d8417116a033c117888280df0dbc1b980c125c60edc464806f09f622e423f889110ba216c43c850d069205241768887025206ea037c8a5003e006403d834b076e02b4012854d06da225c45c885d088601bc09c84ad187204a46e044ad804a006409c887288871a1437d84fb259e07f40ba86b9259606a21a5c0c1076e0dbc1b88373241a301c1a540c1876e483422180c1069722d443c88b9004a007c011801910d604e409488d681830edc23f920d10f205b422188bb15d622644648025003e008c00c836f06e2313c567841111062174060834b03ce21ac0a587dc8887110c45c43b7919612b400f8553076e316410d43b7895a22e44648635076e15642a6864906aa21941858fe2895b0dbc1b992e3095911fe056837106e6225c2f488be836f10e423f81b7240912b645c88c9095a22e41db85590a9a19241b990790887110c85443ff868a0d2c3a543b79172110c1db80030ab2153432488c906de0dc41b988cb117e1b9c31a86750d3e10e445d92e3180e224445a880d0692196c17683ff19c91a7e00188c906de0dc41b9905b1af20ff445a8c6b180e231c45d880d0e821f6c9754443815a0dc41b98442876f15642a6864911920db41b883b7095a40ca1dbc0ad06e20dcc1db84438bd2225a1dbc5590a9a19241b983710d3e41ac1b7904f076e41b422188bf114a10e424e88ba888715642a6864906e21a7c1b9906b08b613f4221469f919212b631a88ca88870db41b883732062419c230907082df196c173867082d33ff42309016827f1b5435c40ad91921a8c37386770ab215340b48649068e0dbc1b980ad027e309c45c88bf0c6a1434270816f25c622ec32c947f0872110c84387df0efe14a4421874110121a7c46385e10b8618320b7c8b90d4602b409f88c9184e22fc448865b09c214343738677068e203417691d1106620d4402882b191a44dc25688c6827f232435186e702de21ec43e813f113e0cbc43182ff03de34cc8e8413f804a006409c835518b2007c2a9821b02de218c2ac854d02d2192443d813f11920db41b98303060227b209fc6a3119205bc43d86350ab215340b48649004a0db400c8373027e21bc199901a815b1a8c464836f06e622e446180ad25c61fc4012801f004600641b7837325c6224443582ed243502b625180ac8d4705a446545eb838a1b2c29b451f919a31bc42f416f82d205bc33b88ca82df05a40b788cb09da22e20b7c1691192232c45c86e7066a18d43518843109a452c3c58c8f18b2227c441826104c621744638887193d05a6464816f15d630bc26c81690a3e0994130889f065a46b42cd88de8a3f05bc1b9865310f105a60b783730ca621e4011816f00322fe40e8816915d60d1c4648025003e147c461885d0dde) (ReplayFast.packedGroup 6 0x30ee0bf84d4987316ec1bc45e792f62a942f38aac82b7056c708449180c6124261ac09501c530be7d9866f20412fa66178be91c1930be6178be9877a0f2470440cf819e2fa47fb4c2f87824002456c5851159056e0ad8eca985b2ff428a82d50b62156a613c487058a13fa611c219113221ec0f04c1783a2304e0e481a89823365c1e183c91b9930360d0819b03c1147628e910909f90dce1b98a9e98132bac7494c07a8620c325fcc939125e18d449d4beb82b207825f4c3c71c112f9e7dc82af1d652f7632683d695872b0c8094bcb8d5a150a5b1cf2507fa3c8a5a5c2c926892cce1538f308003158c1fe800106f52c9e44c81e0962b03f407b81e0801f003c3aa4afd81360782269c17f09a5003e019872f0e42003a575c2a3054e3d6a34dc69d0d36420a38fc77b0e3d2b3e18c824295870abc7634ab9855e4082535c5150501106620d841917c928ae20d8a2a8997132c3b44a5d8d0e135218fc31f0471291634181828a4f02242934a2f945e0a8c1458eac945f3ae414b8f8a94533d5c0c68e6082fb05f450fc179004d124624892948f631ec463a49ad829e04824c4c0d102011e2e3c58d08919b45ac47a41c383862334745402384e2008a4c0c3cb07fd2406030805d03c123fe0e89151216217d420a48f1883e23c246bc11f0c524ec230dc0310c351c1e14d870691a7008409e48cf919e234c77884671da9234e22d845d1db5233e57e8ef4916b1a1435c488191c60e623c8c09903c11dae0fd91e28eb70abc9f5473187ea0fcc2dd84d284af095c9ed46e383c2226429f400d801a234a36fc00d25351b6600688d68da3003445a46bf801a233a2d8c00d0b6119b60068bea8cd700345934643801a2f2a320c00d251918f60068ac2832700340c94623801a4a3a310c00d162916b60068be6811f003404745ab801a18822a1c00d19d914fe00690ee8a3b00343ad4515801a188a289c00d16c5129e00692d888ef0034440443b801a4a721f3c00d24e50f96006917684b3003412c4397801a465a1c8c00d0d7d0e2e00690e686f3003437141e1801a0782085c1e9065a30ec8e740af801a188405740e785fa0e62066c03f0b59029e8c9864880a3154491e400d801a029c9c085010c790036006922f07be129c1c5803b08ee1e4c88f8563021601446ca876b00a718148954051819a19ac006922f279a0e2c01d84770f26447c2b1919d072201442cd8d8522563302028c00d245e129c1c5803b08ee1e4438685630cda10ec07385a10c8218143098900801b14542898be9094e0e2c01d84770f221ee43ca881d0f1e43843cd85630cda10ec073866b021603341fe8cb7072e23fc005800d00a601448ae864307ca0de42cd83e70859145664d8513819a0e2c0739338895f0bfc257443b88760e2a253d19d1ac10e461c584610ac614743cc87950e6220741c5846d0076039c36c853f0a26145487e84a71d190e2e31e854300860e2c1c8451996e624e42108b968723150c4c0863d0cda1b7c368860d27aa042c28a85190722362469d8d6f1b0a35841b386110c0a1fbc6a893cd07e233042d185aa930319ec31e495ba63e4f8a41ec18b107922fe132886e8b5712c44088cc28a4f47f401a931e8a2f491429144d7819222fa137c61704dd0c561258242860b0bf44fd41df8c2212c20eac5510c9d073618a84d681cf042c0e68cb71a1e0aa40738cdd18f2044c14386d90a7e029c98b8c4a839b07540738cc7039a0b240ea8c89055e315c0738cc7022607341438281060a15440edc25b0429075615585130a2e128c65441cd92b6077c0ed81cd03aa467429340e7850e260414982910db214fc07380a70b5630d24c0d19d1a0d256e0858287135a256c08992a313120a9410e8c2c92b7256c4c08cdc935b26b465b82a718a126b615182a518f1262665b82a1191126061528c8292b70a3c1458cb6826f010409b4379807604c48c083788c3703ac30d48ff8c22184c47f8ca49203145c28a8cdb25c235da47fd1db1905237e48188ff09ba2402424c849142d22960fb865911491b664ad86d911bd0be64d68b0f131e0be453746d989b207340ea86d90351257649d84dd1265256e2898515128f24244a38b8c8db3136436c86d10a2a146435d9379245a4f448ce8d231ade16346a84947973213845bd493f971e136c5be49099212139c26d8b929243238c5cc8b8d09ca2882471c8e3144e137450f4909970213745bc48e389be13ac5c948df8a2a237c470c8e109d24f3a470ca1f09b6286a46fc5131442144c9f48b7a91b7115c30e867f0d7123661c283830026151c1d742478192091a425c4f5242521269f889fe895b26244ad832f12b906de425877f10921f640db4023860612b49a082d70d96008a46bc03f2535197e8b5828482a3197c0a8849491ab0ec45fb48d380c630323f9c1810d1e1fca467c881034d1ff644c81a68f171ff43c59488919b3cc414d8f069197037c01348c9803208dc9d5855a918f02f405a8878918734dc20994a4917f10ac0fa91c88cbf124c62d865f050122ee12f936091731a0c35b46418ada4e1432048b58afe521a452c2f31a364bea00cc0191241227e00c8b4a81eb006407a41d9803207621d2c01907491a1e00c868682ff00640bf478380321e0a44cc01924f1225e00c94788c2b006430a489580322422449c01924f9)) (q (ReplayFast.packedGroup 6 0x511c75d942700313aee20587050b612efe5df84dd17753ac612f8d369a7f073c69f4e8d926a29541238b6e8beb10443de85f5116d26ee476842b13753476154939c8f771eec69b496f92de2a52630c9b7094500ee01d91e6822f045c68e4c09a1f20f3c97148cf98c2233c2358c089d0b1bec16f496f860225ba73ec5b707e12bee631855515f5132e2658d1a9cf3190c6c54e65a16a187c65ec11b022e32f413f4a85952a167c2cd8a849ca750f4a3849878b6e0fda16ec2dd130d27be5ab86b313dd39464978b7d160a2da437a80f2950326845408127142138861a68059115a48f4a2b8d8b1a0f1bf46834c39a54a150a2dbc5b7187135b67108d6c9c87109459c4e3591221ef2714ca9d073229ca712c4bd08a538868a7893708422dc2515d099145537b65448a93083e2a426d8c1f923c536a614a82ab1e11365e2368a8a9b2b27bc20548f3832619e412c48f185fe494a476c8f311e223b26c8c411081e4b4c0e481d7272125be175896e9b1f2a4c486842b1521362e2a393468edb1db477243598cee0d626c4c4150b9d31e61a88c789b0b403c742818b1dcd360e0b391c09b03175461f8d7a9aff40d422e903c9af7059c3214d799a6e0f4a6bbd35f16532ca41bc4d75915a51cc1bc4d7389f206b26b8d349050935be251882fa2262d249714817905e205a6b6c93516de108c5ca4d6b82ea348251fca3f26c135a61c0858f26c1359e36d86d70c56224251fc58f279128aea158b3e942b116c8434a13942a284c5158a3e95930cec5644d6596f624bc2158b7c946b49042338f6894073fec9208f2a93eb27d451a832f1405072e0e581a49ac741149208f649ac340dc9208f549abf224420a4d5b8dae10526abca231432107c5104d5384e2323a6a8ca23161a2e547298b9c9a9f45f41cb4d4d96fe166c5be4abb8aaa2aea6a5c017233d351e2cd89389487290c9208d269a830aac9204d3f838e0692000c3bd0001186e1e2861a80a7157c029483d855220f20dbc4e1036d34f60f794909a7715ac9c9416f8de205ba3a4c61f0e9122d637e88b490971bec4254cd18c4e334269cc4bd0a920fdc010854b08ad34d62c2837890d30abc9dc418783da061a0f3c1e710d11d0e0f287428c0716a463e41b382ea06ca0bcc1790c0524a62b189288a3f19ec28f4d33923a2f345854d31961e2c4431a8b049a5f0aa41558ec29a57038c0f04d2996f62da4210892e9a4f4114823846b1dad2bae57592f6940b404c7fc846d1d8d27967df8eb908da3f8a3e5cd27140a0ce419d89e484db4e5c3e5826c98cb21ec16b473d96f626a450d873d1701302622f8c6520850fce1f883f30a9e26f600d821685fb0bf417d89bc965b302417d83011659281653a833d1409349e5208b2f066e2aba592cb25067a280a68ec11b03c127de5d993f71a39250e4fb894314ea0cc4566494392860cdc53349f7940a250c4fb4c01935e3004585435983d20d62600cb9914424a2c5bd4ad3a5162e621acc6eb06b1042e378810a94c330047658f2b052e3e5241cc6eb276620e245cc6bd117213fa1a5c34b14c120164028ad290f321e424b4ad9865a2b62692c4e71621348e0f8898e9a43026411c4d1d9596280419a8b1098c3412463091cb119d346628d8d18950f276c536833b150d346e253866a9a331a9468ac4e709d2289a562cac506f120ce19a88329a2717cca294d119202085a687c6991c8102de05880b7004d12460bb84909a1734dc1eb4d078d060de2028c05108ad2c9e0fc80f900ea01dc5934d05826604d40134d01877a38b2248c1d30ed205d42484cfda8ea1ada67cce110792403267bcdcb2482381a679cccf19e3087c1118dca925300dc4944cef844237fa4adc03512b533b610a839797fa0e5a674cd3725c532363688c8c8a77184c1b4853a99cb0f046e94ce383fe040266ec1ab035a010444c4cdb82fe134266ccf2d0442384a66bc1cf013e21ea669c13502662622668c31d02360a12667cdf304423c42193c32702f229ac1914cc9958e128a663c5731645330615f91e30509328e7008b1d84423c6a58dcb1b163e26a45928ca3163932fe2b193710b412fae1c58138971b0f945f548e191c22e345bd84e314412c8e2a186488ca3440c32883bd205128ce5198b2286af052c1ab48a797022c1450d8b7f114e2dea65ec34f03c132e637c860d0dae510a51ec4db14792bfe57f8caf879232ba65bc6cd1b6132be1e18df4995b0b3c1854cab87164662654c28705bd329e43d830a994b151c2a88648993f0f246e74c9d95220e645374c9b8c263d6a218c3fd10aa33c42184c09a362265a59dc2231bad25a610a82130a8e4d722ebc4ad12d117462e885d710fa31e2452cb3b168a29f457a8b43114a2cfa575cc0915d60a947754c8f987e0b5a348cfbf0cde40f2194c68f065112462d886908813124420481e0991b00341d845e78bce2a52644c9010425320e0fc81a699034d941404c79987e0de263ac397043131ce168837898df080c1858c6b859e07820a8d10702a1319623488ce98c3233c236904898bf048401346898b661a242ad4ac5958a198c2ad4c5989d627725e6c421160523a60f888e8946728cc5e38e5317991a1e34392c48b5716ac62bc4a723193146628846908d63f22628cfc508da3fd2627c4671d7d312e6fd83c11f9530fe33286610ab5) (q (ReplayFast.packedGroup 6 0xb2410b936b0385124611e824106be09841b0825b11160a1c1818ab11a9a292415f84910baa1ae433f8683234a311c81588e1180a06ac858906089230d341d5c2151912084ca29858519a215442488013003a0eaa558c88b0606096c1b0835f069a290c2514a9f9e8a3b946bf4a6988ba40d2524c2b1119a233a521cd37042a3224a298585039e0744265849a9117098412d888b152a0d841af834d00a209045348a43149129a612d80511a1612a24f3c083119d223685388f491170c24854825b06120d841af834d04823d7425141cd955a279c4468ab114d2222c0e64a43948606b469b8f4d05ca40ac6234a4993522a745248373153e429448750a985923e52521c0831486239c8dc859d13cd429e8b590faa14b49446844f5d9a6e0b2497181c31e9b0454041813d035605dc8568013287e346a785cddb1e41334610a8c8919a20e5a264c11d0991376e233845b1ec5371e6ed82951b8d3c0647a8c4521f539e67ae8f011e9a1c6c7854051888e096c1a68051107e48f4a2b8059115a39e2851ca95212f166c5494e2195763884282502d9e4a4d6c77d4fa79ff23df47cc902d0e3640d27d1d107038536a66d48fa29f2b3e54610cfa7052a30827d3cfa705223da27cad0211f2a0a64795508b8daa1b6c36e8ac48c6f16d431b4cbd997a0a02843c64d25a50146028903e9f2f0c0c2234051888e3e5c130825b1a9601446bc4e21a2d60a0a028c4a31c420142468c64d11a140fe9048446a05728d48238fe988ba40fa466c8cd26453e5e2238ea984b64bfa696c4db0a452b9e2cd89ce95872b0c5738f5b055a3a4a374cb03123a263c588806d0dd12c661118d989323055c3338e1f25c50bf617e8b1906022642675cfe90b91291610a83970d0a2ff410a821319120e5c00d801d1489303e69683c7078240aa538c5a720b5272e01689ca836f06dc67547b19a32303c5cc42a794ea29ec4ec8a710f62291a147cf97054e0a3c7544f979da20a347cb410b95ea2d0c506810b15a9337e2748398990b321466f47919dca3efa04ac0950f2101ee08985ac804b01ec1e38024998b46344f64c85990a0a4466250858b1e13f2628c5a920b52a1e0d1923e867b0cf45434c4f98a23ad46278ec280f701ec6fa50838b5244727f4d12106f5225637c889499af075c66b4ea7812e078217bc9c712ea0bdc4d949c98dde27224b7c295055a3a9a472c2ad131907ae0fa81eb11c90b7616e896e941f283c7f4506d806200f46e4506b9bea08847895067811e02fa82dc56b26ee4442824ce05055e36d24c8c2fd13210a2e14582a5051e371a145cdf10516376a648c2bb19220b024cec1330721263634c89ca9307108454e44ad895a175c4ce832d13190bae1758982a08b0e5c68850438dfe48ea53fca7f102940ce380913aa05f366c1108e5aa0533c649208fc29c3f132c0f04b3ba7ae0f241e18e1e8e231c4410f8b3a85d30ba4560502580da24d280fc3790da219a2416c0131059406e0e383628f771eec1ed50019bf6088478a4ff785563eba4d2c4e5129912564e389a505ee25ca249d0f90c9a124c24a85851a9105563d482131a6e08540aa94a29f7717949074a7f94fe3cac1508f6897cf2f9c7884c09822e0a0a59ad16b225d0b764e382f705b928268ee81ac93f727e44fd859b141128f61b684e714792b46533832f155d28265048ad1066a2cd2592d409143e0c8250bcc09094501460288c08837706ec5928a72867b285c580833d13fd2b365668b529f234b4c1334447888e0d441854d75852e3e42572cb4515ea0cec5064447888e32b2513cae516220cb45134cad81022cbe1328e52942f0ce419b8a16964f4d241214acd87322be232fcacd06662cba298c65f11e9111e6568265164e14c47fb8fbb047a0c2c12f947500b2111c25186ff1ae9111e604861d247a0e5c2a384469fef2c9c65682651b06090c776c03f156d360e2b985db0c12182c5914cada002360c03a8077195927ee4fd89f893eb27d45824cad81fe03e46568eed03c1360e80080fb04864004185830d164e15cc6c18ff7194140567c982971d8d400628090009f773eec1e95001964e099c186830b04964002803cf5308c63a4a800c2670486102e80085550c8a102a800c573110619247fbc5d51da927ee2cd89fa964f2c9c18646e98dd22722573c2ab28392b0e5618f26907318d441c49f595ce27d27f5c6f125924eba7e7cb0b1f972b7c1978b9895e74ea45794b27964e0c2c8db94469f77010c55b48958bb622543064f8ba16e24127a2d03924823d5a519c041033e066436f435796ee26a41ab8b04946328cc2cd8a3096432c840134f3d8b3626ca778cf5d1d2e11947b44eed8496435491e4c9b99363c225f6c6f113552c9e5f68cad164d3b969208f5308c23d6a5f6c07701f203fc1868bed061604e4a234ee1825a04ac4b0437186e229bc4ee833b152d2fb61c58117057d070e5f681c286e30dc4588833d14010dc619b83709dbf3e6c81f902f0e363dfa298c7a50a623ac402d8079007e090c75dc24b04cd39467288b69125e108c5be45318f4a3aec758830d06160f3c02d8267236a3b7c2ea86fb0bba3b5c61f85311106190a504c9fb14113b7e186830b1942511a75dceb11d753b5e13a94269dab1ab43538c789d770c34185805b0a0222b469b82c90f82161c12e91b50486) (ReplayFast.packedGroup 6 0x42c74788c32742124a466c19f1199279e5fe8d7b0c86094c13348cd833227f40f0425992ee28540148051047a282c12c82bf288e23349f2822115e509665fe830b0952129441681570cce14ac29485b104b24b8c2bc89e7118509666c58505042e130425f8258942b274402883dc93a300a44e88a0ba862067c0cc830b06a231ac4fec8970c2a099a43fc02909f21ac435584fb0baa1774251887f057e0c2c63c8c611dae4fea43fc5dd0baa1ac4355819f033204cc09a830b06a231e40ab81e10b0221fa4e8c9770616511c185802900a220b44e8826707ae141c24e852b06a2362c1d9915b08260b3c2da89e7916e07824e8c051179125de01485dd0baa1aac358897704ce0c2c1298c7892ef059c63c830a921325dc539878b153922be59d8b5315f22d542978926911b41ec83e8467206d21ae2ee887d0d71189e313894490732c2c26d8b08863b078418e8c08815b2db45c78423126500a6056883f005120366a782168d4724246ed88388053090401481ad015a07f40d590ad00a207f4186830b026a226410686a28e373944497806d135100a60148d4c8d0f39740758f268bd74b746d544919c8a37bc7098de50e3638ca014c0ad107e00a21b6cf9d1f02410438d9030805308f4014836d111a279a1b6c2b1288e2922014c30d092208f4014868706da17ac4064687988e40742f5c6e913f500a624880ad00a208f401486870bd520e679b8f3e8bd70afc41c886b064617ac1904687847a45ac0148491015a0144343886b8cbe27ec1108f0a8d0f0afc435823d22d60a1c028849d09062fdc3438cf7115e3cc49208ffe915f119c1108f208d0f2124276826b95b22c020b4d49319ed00a61858687057e20b41438491047a0b0c41c816913f60c3c59280291212159488888af0e9a1d9c1358f9d08c23e92484cf6b1ebe3cea457cfa919aa422241ccabb23491a1e11e916b09221a1c4fd816982d2408a343c23d22d60afc056805105b21a1a413cf2d24823ff2343c12315764654988849d02172fdc085465f9c92387422e8e22892302b437d86b90bba21f4248830a8c5723441334491841e484c13344539542137454d436d86da119c7f4436d942a411a108c4db09ce2aaa056c0ad163d034e484865f06720cac57740ad892202b4164830a815b0db441c80ad092208f412082bf0422114c099813501a5175e5c08b05065e2b6a069d0ad02460b6418587050bae18ac4d480d316362efc88a920b115d18ae5e2859b178d12be4d0806d124d114e16c8a3084230afc1b684af026604d42ea85dd015a124416c830b187e084400c887d0c561a1c22980d382ee034c4a446878f5209744a444af857e0db4056849108660c2c4138b7b16fe2df458289a9095e2dda1b6c839015a0db41588d2708ce520a1b6c287107202b4248823d05b20afc091868706da04cc09a824105b208f424880ad1072048c1b690ad06161c142eb80ad10720144435902b076a3a3c172486b957646522ebc35121f2199c62d806522b2009c44c866d013d0db6406836d147a13a4273886b22d6175c50589fd135601cc51a8f7f06223e6a343c0ad10722034248868713a1203681084671ff51a1e15f8287026604d42ea85dd107202b4248805105b20c2c61f8211003221f4315880d09b61a1c22990c102ee034c133820d004e0f741f783b11ada2b42343c7a90d0e09745c78b090a5e24ca406c5dd0baa30fc1208211003221f431590ad047a290440642118422083c44c80d304cd20368ca84530aa243040bb80d304ce083401383dd07de0ec44068ad185ca3582520c5dd0baa30fc62d80650b0e009c44c8019013e1a1c1f8946316762cfa4e8c23d238620924e0c271061524265688a74907302b40288e4b04423d92374d16b11ea1ba2413c23d23861ea412e8d7e8dd72a4427489dc8dd30c8c19086251b1902b637480ad0922090485681ad0baa177411e830d0616128c2548133026a0ac461f888704ce083410780271132006404f86871eb917962f288268dd312440568051047a3d3418684a30952514477240ad8dd21bac16c80ad10720e6448484e702ee2e74069852f127520e60568f4d06a2090437490ad035a1bac2488051047a34941868133026a0ac425187050cba199c41c85b104ce177c1068253004e22641bc809f22f60fbc3368d33132341d48408461207102b67a6835104821ba40d681230dd61244028823d0b860b6418682b1094619743338b0b015a20e612089c0815b1c1413386c3015a094c1bc8b971f9e19cc41c46e989221bac6c5830b06a20b6418684a309521c144e88d150732511c416821704ba094c128820313220e6c37449d189220b6460040ad93a22f944aa806d015928e60bb84d086db2ecc8b5836d1482138451c4f4d89220c2a4a4c94916f51bae25484a309220c2c3758b1f04823d340d68133026a221c12090ad0baa08f4133820d041e22640138019013e48d47aed48d07e13d362488b1f0dd608f418594510952128c0288ee5a88e0ac42198bc91aff055c2ee85d5187e0d441338203041e094400c838b03c21a1c0c14cd1a6ce3342375c4910616128c12082d9157628c40d681230dd609740698d3702ee46949714bc984ba342a58fc4910619270673380d28dd71bac4a4cb7d160a14bc49746eb963e2f244a489c10dd62ac603689aa9117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f445a82f9147a0f742ba85990bbe0fe41059259038a09e429943f99e223acc7b78fb907f23eb213cc575238208f41a88abb1b1630b4128852d04f2302245ac883069e0d6455d88b51a960a041d548b591060d3c1ac83ab047a2aec140827f023649642ef857523dd220e1ac8a3d058121ae874820b185e2a54147c28f278109e613c8e2086b346849e883dc869f0d3c8b18358902b515c63c435986b20d3c51e82c10bce4f448d091ee8f533fc47d982ad1d790d6651e834f05f22054851434f8bba17541a7825b06b220fa2f3ca3d280e00641078266869f0d3c37d85dd0baa30fc1a882670f52094c321439d9f2211321a7c39d069e28f416094490576044c416804101ba090437d937318e90e761ce834f010612742f3471b9d723f8c78a875b1f7d179e16d8a3d04ce421c38d844d1f4627b2226cb650e350e761a7849d0bba0f4486f83cb2542005c04182db0df6099c9b992d30e362d940e1825314d50d3e1ce917883630d3c56680290aea06c46c781c321be004c00b8b1a83630d3c51e86fd159a0d34014839d0bce0f2c5618a95089a1bac545859b0362259c773444d8aea175461f87a90c86220c251844d09fd1ea6107886a8bcf0e741a78acd05b222d43d4853508f32a5454886ef12262d443fa859b0fb2179c552897b1b5611e40368bb68a6b2ae429a91691d2d22d612d8a3c873b0c241a7cacd120628f437e886b0aa222d418180290aea0d3c15f413f827e1bf41a6839d1ad9240e51e834d0dfa1aac18180290aea437c0098c7491f7248c47d891b065a240a47bd23900511c7654a8083037623dc38e895909da0cec4c98ef496cb2a5454689751a7a29ba5b0cb9d08462dd25accecd1e5a0abc811409f82e6027a2d9cb4d04fd0d3e9ac8284864f16cc1a790e9064e2d361a882cd0b61246648c898ba82e247248cc32b15ba262c36089188edb3d5483e876d20e52ae67658ab91e552b369e88028947b0c3401493d12861252e5a6846b08ba3b8a03ec05900f924f62098d37147915164a5841b1279120632c814b0a8a12021a4cacd069127665a6907508ca3b9a4acc9e112b234f44ec4b4d9dd641e422f90809653138c5c94a35a66e05dc51a4b2584aa084a58fce3904423d4a58dd3b10aa24efa580c5650ac6158479f4af3890e121470f4af191961052577cec5055e3ffa39ec73d15152b6e1a7827c8c47188c0d243a591960e942084ad9839243aa54fd3830749250e37d9212915f22bc067480592860f0c4024915953e06b2483ced3078e36f247bca9521fe1c721abc92f01d60d5a419c911122a23dc419890695af4d846c84ad180be038a566c18f03223962564c41511fe304a30ac61506692aae80a82a905223ab2489c59b12251bae3758a8a8aa72a24549890d0aa629ba553d2a918d12036009880c916f14a459443599a6e2ff490686fb0a561aac5229045187e074445b841106b12a7e09e8111035529de7dd8a7694f72a7c4a44a6d821620b2531ca93121a29bc2978a9094bb02d405e8026933b2ff44ce4a4d8d5a292e61c864e9493298c536832d13b5290616481c2947b104420780df287d28d68ca93370aa229724ebc901059e34aa424c1bb04161ba4467433583a207240d2431d85960b3418e876903c109ae424826b15920c3c19a8848900b0f24711434b85263a4a105c34b13ae082c402441f96ca2d8420f8b4c937338341108f268697082c1a589d691db23b44dc8423139928c620383d6942b1fc4660435986b20de2465c0db119528465378a0106622b2a4f8c32b13e1281e602909b1681250e81e83c71c8123e66c78943140e10ac47c891c94172b0c2c5887e93eb4f647a2439d803e21ac683839d081e105406d8984803f1b3c00f49e7822e18f24bbcb950b362e5a2f2c06f155a1794525413f8d9a04fa028ca031cf2490476f402980a200a41ee8e52805300a465080290d6625dc469830d107e12a24e8c2610619234e35686a70c8a234a4bbc0290d5a1a9c359805104820f5c4e880190c8a0c344bb839b107e128a4e8c5830da2064c8a44977869a096c61c48d3872e0062205c40b04cd23362b992e30c3a4c9400c85d50b023b52457cc0f0556367a445c083009521fe6d493f48ecb096c186410b833e06640f040299ca6042c12d802906191d8615482ab1db51c7653d8aa71a7a25fa290c01511a50eae0e190a286b30e5c2ff41b185a234dc1a884d9047a170c18684a304c20d8497185b10dd20d641bc83970bc2222c54a81b112f62ab4526891303e214843b28840836306c43768a4b0ec224421acc6ab0c4a2bc2172c21528a60eac2c286428053394c014825b02170144685402980520d6450a82e50216014411e897705b21c7445791c50d962ce44a285d727b91c76282916b13ea4f7459c42e5942a0d64085802900a2090416c863f0e3a362c2838ce321ca4d3c172947a8e3b136438e8b3b15990d664e8810b0052014412082d906b221fc6c5863f04ce0d4c4f3852b16722fdca1d8d1f119a478c2eb49e784ce0d4c26c8acd17ee347c46694470c9921fe43f835993a2042c01484d900a208f42e182d912ee14148b589f52876284457c8b5906b22b5a461c3510bba360231fc1f9112e040212cc56f0c7e4442085c029142a2ff412c8051047a0b64185944705a20b3c4f388cd0246136455d850522d6) (ReplayFast.packedGroup 6 0x7b45578a7514ce034c2a6453386a214ca31bd2b903d518ae99d8a9e8bcf04443e345e582ee1f7a2efc0df2521174602e8b248b670d346834599817636c22a9c1cf184d14ce37c85d083b315cc0ec44098dba1022296c8391609114e2298a9c89f728d42a5919489270e7c57841638602058a23cc3e70322063c72a445984423692226c34d06c2096c5214443913206aa1a4c3491b090fe60d4817102ee11621f3ceb31f6a063473443919a6e33221acd0ab1f910d4e78a92411f7d0c9e88984a285cb0ce47dc427f99ae0b5a0edc42f1ad9046ea35830681c30a0413f811b14f1036631b8ea71309007e120801f159a03840d881ad147a07ec1a68303142a2aec37e825b05c9007e12080d903b603840d882bb058207f43f8917913fa099c1a983270bba110c37d84fb003e18f2193cd8b157632446a4851283b7090407080d903620b0415d813503fa1fc48bc823d13fa099c0ed85b521620f9a0edc09f041a009a09fc5510cc2054a06cc0e101b231740ed81b127a20a1c1da823d24e20aec09f835905c6324499185510ca60c9c3158d6d0f22252209fc13f01b3076c9e880d904b6053669b814c81b32aec0ed81b101c24f440998135076a08f412080d904ce0fe41c8932087f342b404f802707f2083464843f985760a1c13886e905c618ac6b68a7a8723152455d8c0305761c146c593d1026604d414390b1072232441fc92bd04a60834336888507de35b4a338fdf1fb63c54a548fbe87f348b48bd85fd05aa0de21c8c27122d60c9e193898481b308f455d81b11806076c07093d1026604d427e916b1922099c06c8a330216513c1ee41db858206c60d881db005215d42ef8a3d069a0e4438185b105a20c221c8c0e10362076c51e81fb159a0904504432f97fa0e420edc1db21450c9e00d821883b703840d88abb03b6427c2c581751a06362c11e89450d1215d4193832f03fa09441f3432f82aa35b4299948d09450c9e0d88abb03b6427c2c580e1047a25143658b1683b707ac0d88abb01c209040ed825b05f20c9c0fe850923664b6c4c284570826113424e8492864f06c40ed825b05f2038412081eb152a07ac6c781ad09b20c9c197859b15590cbe2cd878c864f06b462284fc83b70384120833503d606c455d85c303b607f48bc85092366478c96d898508ae0be454589ed0aea47048718553152e29bc1978a6484f317945238a7714e907ae0f5839d04f22ccc745427985420a7c74e41eb97ce34bc78f82ad1d11076e07081b10482099c0fd8a08836303842ee81b100522b3486f8013147a1bf412081ad0d56096c2ee85d5061250fc63c41b181c248340708c5d05f206c462e8a62836304fc0d880e118ba4b1c53f81551ada4b4ca46881f19e624644bb41b181c206c427d88b08363038409f81b11b1e2a542ee85d5048206b4a0d85e7094506c607083f9213e09040d88a7e839b1b3484541b18bba17540d68d731a7e1ac425188f5211650a2054c037015105563ad8c0b05420a94793413f81c2317413340e184f2038412d8155027e362c6b681b10b3224f20d8d23d1a1504fe0ed827902aa363c6b6823d01c2096c37e85d50bba06c41b1813f213e07143558a79039a34dc49e8ced1ade0f6a0e6cd4b102a09f20aac1db047a038413c865f0aea055455d85df238207ac5668361064e16cc0e18a950ce207320f5c65f03b6038412d82790b864f440f58aeb28362a520f5c3d120022bac4e38a9103d614b20aac65f0aea076c070825b04f2170c0d8836303c64804296815514fe2a54548847906022122296c3d120022bac4e388490a59197e38d865f1b16076c070825b21ee085a38dc65f0052076c11e80e104b609e41da85c30e3645ac2818aeb13e91c6e5618a910e3607d4419465f8052076c070825b04f2170c1b181e30cbe2b0c38d452d938e14b44e7471b876a2a4442489c70e3521264bd8fbb12d5076e13c8849036203841818d8b03b521ae69b83d890930b0432fc0e104b64f448d08d0a8a670f4c1ee805b236914b618089ae86b309d432f40e184f228f41ac82c110d6212484f83f9047a099c070852d0aea141c7808532909309e451e8359058221ac6c78883047a1bac28388b50cf62a2c4248a04916b0be46514883952a28f41b88c2e90d709e451e835905820be411e8a6307f22f9c57588f9127a45ac31b8a788bcf0d4c35886ab04a62b121acc08304ce09e451e82bb06b209c42f39467236e27dc679435990d6362c1ac486b84f228f415d82e3022603744358c4519f626144688d6d236e4002435cc910aa20d623adcc0b1fee3c52334cf1125023eaa32fc20f003114ce42488cf0d4a2d62296d1c12642438a1fccd6d15d50eae7d98ff1052a3e321cec2a3053a0a94768434f8cbe393a10dd1d7043509e61a782790e0645e40148acd0aea177c1ce8309169a0eaa1cec703069a45e401485750bbe16c455d8d8b06064a1c3344279869e0ed451e8279093a0fe404182f90a5a0f2c1ce837117cd14b617c8083147a08f42968f111f563acc3ad8fb88a5b082c0dd86e913d90fe61a78a3d1b160b0415d91a107f209c44fd8cf287f30b041acc82d043109e644182f9069e0d6451e82790d42352c11e82670756091455d8283188a26141b883f884f3220c17c834f06b228f411e827910d602442ef4279869e0d644418267048a)) (q (ReplayFast.packedGroup 6 0x99c1c581e1258e08c409e887b1921147e0cf844702023aea1b4c6bd0242090c4a08a3d2822483419a851f06d207ac8718a15158635b422380c08a770c345044369a82228f409082430a3e0cd435e8941241a438c50a83691ada37b406084470581147e37e81fb04b602640d2436982420da41219411142a3aec060867b088e506a1b4d12d06d223d415f8a9486d322d40908693030a147c33d83688a3f1a4c0c2876c86d326e458f83690442066e6de8da51c82332c71f41218d7a28f48969411241a068c50f92430aba15248978cb902420f2c33d840f0336128a1b4cf5b1ba6272c749419b817635b45618475118e126c47a82bf152a2a4c0cd8f4b1eb2374c64d8f411e1216241b485a726260824645419b833638bc6de8deb1c8238fc2c480390a75066e01792550f3600bc2c4931320ae4154826853b1f41048651e8cb9225a287c2a4912f0d7a47ec92181a3033602f405d9411241a1a4c0c28121118e44cc28f8d6d2871048629a84510eda35b46c7840f0826438c0908b4b05811b0e361835c94872b248a14a3d8d9a31c251ac30d1c320c2a517c24d05c22f0c13341cb83a6072a50fc0bd21bd26de497842716f51d863b089b690e3275c64446e184c60c32073c26304ca483450a86e10be650cc2f885ef09b2287c121822705f2039ca39814c81cf146469986f101ce24d44388e8c943f06840cd8d10942b1be43064a0985f2128c04844818dda12024acc95903c128163a09269272527fe09a804a863b0c7465e46958a96151c34a48b38d66331a403c605078633aa0efc36b03bd16367d68fb11f6a16347d54675916619d23f0c26501011f663fb81bd24311f5e0de90be8ceb12741cd8c9315b210520dcc6590cea10e497587d70fb21f8440381b9240922ce1cd86cf0db612746be41f183e222cc0b049fda61a43e418449f784c2519a4facfc524823c6a4f8c261088d07de0fb945f161507de0fb8d228c87190c4a149efa1723fb24f1c40f082a075c06c49e1968224942118b3690e3453443849d980aa038a26ac1c509a925e6168821492d72404456427984ca09e44b5897903de29d24e7c1f9035604cc09a80d0938f464c2c78502936f2bbc79040c183f203021d7c3af093a0eca4cbc575005115fe2bf914493270f2468049839c820f0482b494b929627624b8c3c11cfd25ae0f881f712e1259e5b793af14a9257625193ef095125662438c5692934b3c84240d181a2042a481c6051ecd1da634285bd8df61ada19ec33d23262924481833713e11336470854c863f026c2668768813302643b485bd063d248e35d85bd0d0a348248fc9b72225246e0328026923338fc1108f5892273f141db8ebe899b13341fb41d58a8e0752488c25318e5243e2bb8c54921b073424d40e18c3e0382481d40b13fd23e66e38291055637c2474cd751e41234e54b8c59152117a651785e8919b099446648d1804a367c1528c0e919b458451548b58aca15842af8f6c86972aac784834b1e4d22c69d3820a90671b0c41948498d8621240f6891e8243075c09088ca91074424166858e90931b0c4198996907324741cc893482a3316c0a8483383ea23a240fd14b04930924420892c902b2b6c535480d8e6213423f8ca991306243a3efc83f061906de54a89e913c2278c4ef86e721fe19640db41938cca064a3e5c45f1f81086e9ab821a8f8f17cca1f4791879610423c6c89918bd1d6e99281208e3b07cc97780ec8e370c849d38a1e8dd70854a29917d1a691aae4ae89348d4f34646004689a836055454a463d95222a2c2738a96895b2d74543425584aa30d2205cdb705bb088474540af895a01b447d401f815e18f4205826306c200a400f857504b60d3486f8ca100261a9c344864505ba0062344c64f0aa2085a338cd37077d18f6057840b04c600a41e5801f06be0d841318ca10d6614dc25188cd0899007e2058263003d102e057863d061a0c2c1a88d83081518f6057863d061619c49e894448ce302bc51e825f088e342a054c0a9176118f618680ae88a72ea4160413b91a622f2057c13b0ae602bc30585db0c122ff459140af827602bc4698ca085bb1b441df41b187323f3a0a6d0010446087c6e9413b815e0b049e8801f04be0532057c453015e15cc31e89ef1b2a06c41b18c5d04b645e40e2864f035e154430e861f02a604ec16e88e11fd9114e0578453069a096c13191791b2a0d8c0e385730c9e06bc52684a30c3a50a2229c0af0c7a06c617c80af0362114c2b98241047a27bc32781ad0c3e461c4128f8888a715cc041864f05be31742ed82f904ce094c22941b1836202ba31ec5db05bd06c654a82df0bb6425a069c25f1a1502be0d885db04c602bc17c89c31fe1025e04b8d5e815f06c412f826305f219c40f585db01a6127405792a70e3a1472057c1b1047a090412f82630c12182c17c867101a6176c29580af0a0a45ac105851d93863ee2057cbfd093a07ac2ed85d923c60cd461880af0a3a203486f451d93da2a2a069c1b10ba61764305824104be098c30482f90ce207ac54a85db0b86128ca0681cd14de1b0c1ae87890ff2034c0d6863d0a461f2c7da40d389b2147429180d28ce34f442598d0a8cdb2a4c48684231511114e30f8c85179508462298211155e1384554465f8092512231ec08303d61baa2a6ce3d04423d5a069c91112f2) (ReplayFast.packedGroup 6 0x1b8c29f81cf0c4502462b483c519d500ee2d485a71f0500061a98167000200ec2808e0304423c7201dc0d102ce0d4c0008fc71cee00dc01d8185012203043cc87230e8249747bd80891fb23c744a08221035a12cc70140c186a6059c06880011f8e158c1bd83c31fc102467e380e512523f82000c00106a603440608e6b02ce1a4c0c2824301aa039405587231036024206ac16700760352048c0910b95035662e80e71d7503061a980d100023eac01d8c5d02ce039c0488a93161a0cac09e8ae0812318147df400186a600ec62e81670d26000405d809101ce099c11d92c70182181478a803d10b216a47ba40c18b962a4c5868ae110320cac3cb8c6d1e21024605e80bb06a603441da8aff24b6435a000c16704860d4c0b38563012248343498185069a173440888190f3643843cb8c69018203546cd8e71100e00048688e6d07f60f3c60a8a151455030604880c106a6059c2b18693072225042df809d286642b40d681010ca60fda1a6c35302ce158c04880c100761a4c2d185a7069a0e444a09433215a06b4290838b0202194a1c8ce6f1fa20f0c3028bdf17610e2e1fb8fd6869b169c2d1809101820d4c01d81670d261364a1990ad035a1484080865307ee3f4c7e8845b0699040621b861d02024c446c44101a1824c0c7e9409181820d4c01d816701a21a4c7f78fc30ad202441c58e73020206b493a89ef069a3f721c5c0d106a63f0c0b38fef0ad208ec78c8f77007a16a44038fdc869b15a41c8409181220d341c54391878618145d7438b81a23f0c7f78569012239cc080926b2166457c24b434d817a02d432781af0c3a21e210dcae90ab103060b386bd06a600ec06880c11fde412c7f880d11f86040473981a30f52365c75e41018d26061406a8fd5128228147bb40d5811232cc934925c81834834254834d017603041a680bb01a2059c896920d147a128c01d81f904620e2c10d86d30d7a066408081e10722035488391a5259e2c9a1c8c4a30952126c1e78bc8820307e405d81d7072204021a6c38b241a059c51e84a30952086c37c86d306a600ec62e80d10d260d341d144f9851e0eae4b793c51d850e8e1eb83910936441c84f8a951b1e242498789e48723073c0e381d7118e188a1a6c3b507360f3c241834c871748340b384a9076a128c10d86f9225a0d4c01d8c5d01a21a4c889891f11ea0e6c1e787a5069b35b47ed8fbf1bf63f8c308803108c2477c0aa89088437059c35e84d906a600ec62e920d0d6e1a1433f821b069a097464e839107450d36906816704361adc33f868506a600ec1a6838b074612a42519113158e162c1cd8d6d25ed0e8e1d5858b0f510e2e0b38cfc869b48340b3803b18ba0d4c35e84d9193908c629091b28437059c1a9803b18ba483435b86850d7a136431b8c9c83b71a04847403b84360ae40ed84f90436483416086450d5e1aa401d823126ce31d4676801d258e0a12118c4a306a20d3201dc1db043600ec06884f911ea0a1c62e818528ce20ec75e8fb31f863f949ff8d1d020e43ca01dc1db09f223d410d8167050e0344906818506a62f4c7448f131e2e08c4083803b076a12a478c4369918e34fa1a9cc5d28cd0d3663086671a6e227c1bc42319d123c4c2318f1683b7059ca198a15043606b405a80bd02ce46eca19926b050e3174068920d046200746a5888505c62bfc15c83532052047c0ed4231843606b40b386bd0c8a46ec62e82b9017a02d4013823b04ce49c410682848437267410d823104ca221c729423182ce090c62e8ebb02ce50cc50a421b833e06640d18133026a3174068920d030a2254118821b04672ff468b84768437034462e8233076a0a1c10d423382ce08cc0d18941048508ce0688c5d241a128ca3384f90952061409a81330346067c44a8231079e247c13c823300ea097410942339ada08ca13cc8cb245108ce6738a328463262411884a909460ed41eb83a30736009c6b6808528ce3efc7388563015108c61ee8b3b140e35647ee421ba8ce40a20b3c21b02ce176c9068d17010217944c28231127a28aa118c21b02ce020412e8d550461086e90685db02ce086c50380d10052053210dd20d02ce07e405d88cd04ba08c4669816703f202ec90688cd04ba086c85681008437059c2ed80d1005231742ea85c3241a2d5c10d423182ce176c068802918ba17542e1920d23762d5ca36821b89520be410d4167803e02ec0b380c18182072e0fc807700ea1e0a0b3c01f017607e42ed80d1005217540e5804100ea08f407c8cdd113249c45ab86b10462059c15d88c317fa279a118cbfd0c45072e00f825d1a16034606893d10395086e53f82788397034491c801f0176516c060412185f209e2068c0d1024215dc50f413d847649c2090c12101a215dc86f8013002e04f424c81ca83bb243425141cb9a7e35cc90684a317aa126c9718663043104f60688121039606b435782430aee437c00a81dd066a32644a0813d1ae6005c5ea804300261aa41ed86d10766156c87c82330435077630f8543259e095a09ec57721c6104c44893db0c3e4b3a090d1f701a31af41b492010a92012409082432822285409e81d703ba0b84967811301a228ba09ec6bd06d248042a38199033e04f41a6825b1a2104f6a0886bd0242090c50a83692402152c2a380490332067c28f813d04ba48f4080413da6f6))) (q (q (ReplayFast.packedGroup 6 0x529424d423183920994118936b127a038a073c26501cd221e4588265003e020413186dd110d22d669b8bf691672ff43058609116522c6132801f0bb20e0a443c5db04ca007c4dc8dd31c363ac45f7813c910b01b44c74879917e28aa439c6a12845212e00f88f69093363c7a248479b5a4ba40b741e983d2263a41dc6450c8e156a28ec2f905be1472419c429083624b2412c185104a26a47708974904b049c0948a8a8ef30aa401c87788ebb0ed446a464b852244e2205cf9320163fe4793875d20090b7620582dd1d8a010c4198ab685bb20947678ec71076395c3a48793223e014c75087990eae181416e8db700b23a2c8fe85cb043e0a1c12586931d66085c97f85470aa20b2432581c2907720947678ec70c0a0f0c2b48e8b18da1e4c88f912b04763a82419ce8b106608846db48339d1627c410f8eb2904b102c4128ec51d16087c75989f1003e01f2412cec71d1615941208e57047a3a8404383c3255a03940734289853a0a2414f8e8686e30d541b84815902a2e9c2148b46902b108c20e8b548fb32f4478c45fd8bfa099a3d8cb3504851ea693683d68edb268c5d547498ac621ca3a0c5a90b091c7e30e93108e331aa435783968e17120c9a546f39aaa01d48da46e39196104236fc44706be1b7a36ed49300e201cc475404d89060132281c58f2386140a369c69717391b2625e83808d8f504450a404d9c4a008402646b58b4e02248b692690e311ac60fd81a48d4b07a49c5467d876a40fa338cd47126d01e603a80788cd3091410a46638e3e0d0224bc9070792125a32dc6990ace16a49c98811045b436c3b38613045908ae863822a8c870b3c644447788ee3a4c0168dd28b63156c43e85b10d7518de16487488c5334e486f8015002e2bea298c56b260a1f3208fc11f059218a429844cb8a124a120e9c1d30995188e2b491348bef1b744b545438df6150a1c5c6db071517d602e8ab48bcb212428d883284ab017412a45cd8bb2265a1a8c35113ad0e9601f83a48b170a1c50545858ad233aa265c1c50995154e24e85528927004c249455984462c7225cc1d10be9070625c81c125d5150e34186b48a7f1f6492345258092430a1f8c5f104ca007c437409787ee025c1f8451f9326260a1dec51f077a327a28fcce51e8111e61de83c91bed117622e8dbe88bf3a6423c8e9d08be3d8a23cc45d08d63a521f3c47907ce39d40c58ebe89bb13e42ee84dd003e147c12e86708a3f176c01485dd21be004c9509201003e059c1308075079609749b98e67047a29e4196840b13720e44a1f87bd0c86513428acd5702522a8a27cc4dd003e0984a33823d0482059c03a8e6714f20cb466744dd8bb6394a20fc26304c224942e18b4111ee45e4503841f048213648bc8b3f09f2283462e869f168a137459e44f9a2f22cfc2748b38883f45e459f86f303ea14943fb882125fa096c52744198832107a275c287146d106620c8bb9084a2ed224bc3c31b7111de01780391b79110e47d8bb3084e09aa220c7b10d490e8e7758e9d074608846e243a387463bdc2218edb078615a474e803d100e490410f85a91d863a9402c824b1482084a1d1c441029e0e8a220ce9d1b8a110410e8ec28883110c22080288887368c6e2867b1de511062208da31b89110674e821f1d860fce1318446878b0a1c18643a39d3a087c81f8ec286b325c46d2432ba82a4cf402a8057181901865fe933b00ba0184606431d83a207240d342d3856e12a4041920d05bd0af627589a484ff09fc1ac8ff484ff09fc7f384611f8909fe855845d1f8109d60d186bc83b717dc0ed41cba36e010403a8ba282fb2ff423b414f80ea007a065c037019504ee20683d2824344d4044931c81ff381414c8de681f3045c14180c102fa493a03ac9f100e9030628a831c813f0a4492040858b52446c8954077a78e07aa03ac08501f601d407f915701f2097469b8415247a16142a8854f0a8e4bfc130930113ee01dc1da809f048609d438d9113191e31940a7813b0182072c13f82bd198a19a4090864304150af62a785471daa28da13fcf8909f23b5445841218b8609946f68120827701dc12e813b247909d608b83c51642302204fc07704ba48f404f813b8a8e437a04fc0ff01f6097497f8077247a161403a8885010a03e42a3930104ea0f1404f94490276090a13ac0ff01f6097469b83d325fe01dc91e858500ea22149808275010a455c07c841504fe0b4c15e84a3194a1bec4258e7c85a703ec07f825d247a021469b83d300ea455c03b92ff0b0a09fc442930104ea03e420a84a317d6110c27b83f2810b03fc12e923d25fe4c0407c807500ee43540f082d3010a0ae41d18bea810b03fc07d825d25fe01dc07c930100ea48f486a81e110f608d404282d304c227dc07280c103960cac7348f111f12256a1e2c11705a62bf401343a38496000491e8ca5057509d6423891e827f09d409f43918daa1b341cb897887171b341668814869b18443854347868e138c1a6435384ba007a1a6c67d0a1a1102173c6f5068a0b9c32d86c90ab10cb6195834d144e2254412432b94220cb44f9832b13b90cb6196833714c90d361a693f914010d3619d86c6827b2d1457a83392481040602c937c81cf007c04040d59e1e035410f8f8e81ab3c3c1108df100b240fc1da84471e1e09848da80790386010c9208f9e8183) (ReplayFast.packedGroup 6 0xc1d687730fda1434287810d0c2e112c3e68757262a0adc42f85af10b9002e3a5800b10c21fb442d850d0a16064417684f080171d2c430885b03221fb422d884d106a06d4001800f0c3a4c4442183b910ba1fb442d85110a1e15c463680a90f1e002c61541b590b61fb401b850d0a1609e442b81b510c211a41be8830836b20d413c88570196210c00781b5109a216c3f685690c3a143c285870b090604749b7886d109e30f45c283b50a5214ac46740cb90b61fb401b83b9019509e60da884d0fda216c286850b0ac606fc4308469031a0ddc65d41bf801e15cc3599324836b1fb4231844521a60a6a08cc84f10ba144442a90e1102215ac2ce9134809b1eac1f1400f801e211442d81b5009a046442685b510ca11b48f58002823311843f6404d809a215c4228119109a361c3e188290c222174429874a823306d4007885b037e219402385110a1a143c2858629070a04645d28bc1177a113c13c4119837e21940da800f10b6011c1c285110a1e04645d0849d106904668fd8047070a19d43da918d08a2130408c81ff0bb106fe0da8845009a215c2b3850d10ba00f41f5884d06fe1e3c87083e3037e213a1f5c03d1b0e14c4155874a872b03ec31541b5908a013442b8861036a16d44328cb505db1fa414dc795273e21720dac84508ce1fb2007c04d108a215c0da886110ba0a6c001846b031a0e3c157800e85370bb4426869709e6088443141b5908a013442b82ed109a20d442e829b10ca06d40018115072a213c5a48e250ee6120c14c8843077249021cac5670a2213bc1ca429b85da21343148525109d06d6176884d106a159c050850d0a1e0dd4880846d07d61e3c3ca84bd16921e6c3b3881d17761dcc241829b0e0e4c1c42181b5137d149628888550f5e1d5c39182ed109a00d41c791fd2652149400142ed85da1fb643285b5906a19ec431856f84422172176c03718ed06fe25e8b78836b0bb40da81bf0a1e4b9c98992be8a4b0a1c0c2852489df21543d787570ace13ba279c1150a1a142c60f92a3030a0a1c27987ed23f9032e065916e8adb1304118437d8f2a06341be43eb90b6213c432856d08da0e566c9910b1975032e8878d0c809b090442d874b107a2114065801f2472217407487550f2e1d342b7823d10ca32ec870879b08c21e9c41a884d07d6213c2da8c63009a4414421839510c5032e11e801f0482211491c885b0f4e21743a5886110ca021c2b780ca8fdb1d5c3f6483d8482211441e82650052273a41ec23d01ca216c3d3885d0e96021c2b7883d27a2000a4e7c85d043e217a065c4670322032a1ddc3b91a190e56288850f009e0eec1ca445188a2463427b938285d7007c11b824285d30ba418082ea85d30ba44d949cba2c6471437f8266934b144c48447b58f6a11424d1cbf700223062078c1f301e126868bc8266932f16cc48f498983320f62424c25d14a52056013844f09a515161da88150a8911768bf83a308ba3702335c66b09350b46168873d888e0c0c75445df91fa28642118a2285a3111c13081cb088e0d8416c80810d420ed41e783d1003e0b4489d8989107e177c0d6899705be1cf441f89a10c7a21224d0cee113860e8a2efc44701020b441e78d4b06be1b641d285df11fe21ca4cbd26b2866103c2d98906932723fc3584989888e0d7c04083cf05a2262400f824306124b4c49e82c91ad126466b58242931300fc4c442d19dda0b424c4c6d903a2073c4a0895a8c872ff432145b197fa16c236fcbfd0dbd03e65fe80f8930f2ff4757498597fa2faa195cbfd065502565fe809493072ff44e7497997fa278a060cbfd018125d65fe8caa92e32ff4525491197fa24424b7cbfd1a211bae5fe86ea92d72ff4579495b97fa419a4accbfd14d922de5fe88b682172ff4085494197fa3032494cbfd2089249e5fe901e92132ff4604490797fa261a08bcbfd022d24065fe8c568b6f2ff42db48d597fa39f2467cbfd191923365fe8c6e91872ff463a48bf97fa3222459cbfd1201221e5fe8c2290e32ff458a400d97fa003236ccbfd0db11b465fe86d08d7f2ff435f466b97fa19aa320cbfd0c8118865fe86208b5b2ff42d6408f97fa023a2eccbfd17ad129e5fe84a688772ff421d43e597fa0f921bccbfd06f107865fe81e085a32ff40e5844706be0b440d283610d4202042ec8d4b0bee21c412881e11aee0b3c2a98b8c85a3111c1b08081003e221c18482d10485221e04094730bf50b46168824b013117ee00f82428bb3019c41f81ad0bb20d2447e8a251432272451045d984c635b209bc13723ea01d4a3245ab924e2d4c57c89a10d822d3a23ccbfd0b550e1e23c8c4a869f233c95d8805069e0f241e38a69132108c65fe8958839b2ff40cb8d05033a00320ccc3db21e1038e5fe80950471037e5fe936b01c6190203dcbfd048201ec19a8d3f110e182c304825f04ca007c2ec85d31a6e105443c8c7f03fa471468d80d9921a129203dc8870c16182412f8265003e01ec5fe80d910f24a9c0fe91c50332042c25281571911036669b841480f72ff4132801f110e182c304825f048208f42ed85d304c642b426c80d910f222cc06f80db1a0a13f48b5807b095208c418682f91f66308463185fb1c5103665fe81c903ae090463f80d90c1643ac132801f0bb20e1c073860904be174c25281cd046227fc099866b1196)) (q (ReplayFast.packedGroup 6 0x45ac18b895b0462154c162843502b20b3c16091790416147218bc52b0a0e504451e85b30405060610b821904b6511c186417b808e074c09c90950a8e47ec95090c501ee03f40bd81cf030209741308215288e242418682d705f228f41058cce82f7074c02390950a8e04e40bd80fd11660c5a0bdc0fd01ee0074253817b022e26b410c41398272179c392810f10e1074e02381d3090a044609c810f022221c49c1448583a648042a58011090a02d400781771852203436a86cb0dae3254217448582ee03dc07e80b1046230a46ad880c83a7490c120823b22d6126413280f701fa02ec059825d04c2011c0089095218a151c2a486bd03a6121425185370d961b3c267841507e91216971821483a7152c11884a712021324371849d090a4da438281d2893308ec8b582412486011c008849917ea130499d80bf270605fc66d8c3b011a485c3129475218a4634118849d040635b41af858b2892234c2a644c1802212645fa823b22d609040238a39218205dc284923303521894a3a90c503f635b42c58c07058218f42a644998022024c2ca88ff182e06a40fd91f90a920fd452191650bf911ae1108e14880f2d64075c2a905560e8a008c3cb24720f2c4c080eb0022101c94c8e46880f08847b0401187960042075c3cb25320f2c1c18547070a004c1d88483002203ac24c9079079603ac00883830a8e0e1400983b10906402c1e580eb002251dc1c18547070a004c1d884831dc612641e580eb24860044a3b83830a8e0e1400983b109063d4c84891310ea61dec34c84c1091200542ae88d91d021ad40c5905f0ef20d0c203830f06aa11ac83a88b7095111ae2e184d908d61af42eb44c1855e0aac76444b783f21ff21e4c60507922d02075c3cb0932490c1c18385002251dc33d90910a8e004c1d88483096e13047318dd501d618145a08265124912de1e5838500260e0c2a383b1090651dc33d92432122004424c84b7098308843028dbf10d21f046288de2896f0f246ea4353803e01d41ed83531a6d05ae0b589b288eb2d8449d446da5a62b5a20fd0110d2e403a1e1c8bf02ee1baa1c4c619225504f675c83891b6a04f475a804300b211b403f413d87863b0409e8db5047a090474f841f1ca90f0e30284751d3e0f0c11d8e5488eb3a2401e8571078639541208ec10b52201a20fce89010e15c430d43c3806e0f0c3a48793223e107c09e8ec100a63a7c75991290b0a32c42e583a30b463adc349809d04964bfc91e8239115228da236c41f008601d455b441f9b6a0e261108e88827b053c75c83891d6a0f0c1c48eb5083e13e4744813d1d6511869ba83fd0e8e1e7a163c8410d8a0b1a1ecc037006200f46cc439d87b20e7482443d99b9230746d743bb87760f644af44518b0e0194443444f88960b0490085490a8e51dc132825f0bf6085c10a801b18a608e2225c0bd133a431416044458ca20e248294403a0fe1a6484043e982963cca123c16724d507ce35486af06f1064e27389a882df17cc37c8a15032614ca0b5c25f12da099447581f306aa519c9c587812296007c37f860d0bc22102079c16d02d62c245658271065103c651280f1143a03cc2ab826511fa258403681ed246e1cdc3c2938b02dd03ce2228a2481e303c40798a0c82df098c50040f38b3e2892078ca25089623f40788a2101e628044b082ff0f1614bc1cc8421144628641cd8c25048e05bc4f54247873617c433392e311c21a9c26386f906f105be22588fd01e228840798a01144a2584a448785106e0bfc1cc814902de52642358a1a81e7098c4b08a2301e2288422588fd05da2892078d287089623f433a8a1901922804512896105fe1bc4079871d014203c4541835d0f02452c12f89d5048e06d611385fa81e7112c4b0806d11f903c6500844b15062894378896105fe0d743c388210f121ecc47e86751432032423a887510ee288c2ef80f30bc6181c918840301e2169c2c48593071a4c4c0448e2b0f3e1e744f587ab10020fa40da444b84ca155a079c8fd14461bd450c85df01e51116180896087d7007c1c143e3896e32c21ecc129025a25ca1ddc1290256276a02bc05500ae25621dcd1510e610eb61ec857713110dfe74b846d1ed10df63ad82be86ef00bca1b42bd91be0af44a784df12a90cde089832f28010bb621586ef00da0c043eb924685cf049c19b82dc8537448469d42798912249a0dfc397042d05d600081bf0c8e05d4186861f03f61bf4084914082eb00049ef817524e2000451a823b0ed506fe30f864f056600020dcc95d085d000e00181b8836b000c17341198c8a191c44841039fbe18147f940cb85be027e90684a8809b26dc59c400b8182070a001c56f10c6002c02d80cd0005002e0058842801f0454197923e8017002c43283b9009a1e6c3c7800e809b002c1dd8864801f002c4328c6d10b9002e005800f0aee43c4001400b8006003c2bb83b51a1a4a848fc879f10ae0134427400390b61fb40df8857001e06d4001803700161dcc08982b505be1a4c0658843013e21642d487c10f4d027e1e392a310c5002e42d81bf10ae002c00787ed0ad2027c081810d109a2c4c42781191879027e42d81bf10ae002c00781b500061d2c3f6856910ba192c04f874d02321f0c13c93a3109909e6286850f295906fe0df8279109906fe0df800a84f306d4005874b001e) (q (ReplayFast.packedGroup 6 0xff62f985ef0be226f49af43e1904a0b721ddc015003614843c143b7a87e183204dc09b03c10d261a480f086e7052c21c91e108f90d1e4f0883316e2107449b4317940e30944374307832203c216dc6470b610b1669b945308290ab686283d685430afc186429f881e1b8c0898d66851b114c16f40438086016602c807880af015c03c428585ba3e24151828d1e0d01fe38c8ca480f301e403f4281835a46e4078427d84b608e42fd42319df63c8c79284611b95088e5b18f26842345e4254420b810604f41dd8a8083a712a40ca41bb810604f20dbc2a1053e0e8a0cac7091bfe3ecc0dd8195036e01fc02190f503a506ee7d987091bfe06ec1da8ab703a73c643848dff0086010481482a9027906ee38480811bfd06de38480591bfd06c62e18888832b3c6403a8cee831b26ec476418192260edc3e540ff81fe37220bfd15103fa14248a981a482b30b6c183813c8273044c15892d0823b03ec36c411797f234a431a8b7508422e6207cc67b00220ed464c838513460e0c91c851f002e15242a5845701f2045ca5884a8822f30142a181170d1618d45fc84291735045e5fc8429173903e600b8457002a0ed443c83f50a8603e42a2892b0c6a11d207cc01708ae51d4821935101f214ac2b640f989aa4932017ce011b360634078402d823a44f2005c02f01f2045c3f5800b005a312490085470cf104c69da8e40805b03e40178047218a425401685470bea04c40ce81fb180d04c60f08513032e08c208bc0bb005d03e6023867b218a00b4225802e811b09f431382808117065c01dc8b31a0900be023803b017e00bc1e89104807703ec017c03b008e4314017403b808e022c07d803b001620fc86280f701fa25d460394488117011c9c1933b212a43142a391990302512201dc00b02b213340ac8011101203f407b8265008e002c862808b12ea513422f822108b900b602390950a8e00bc016819d0bea1902016c02f02b242542a592a10016490c35e8c17005a132c47a84570386129c10881fb05f23272016c00b022e056484a8549225e490c005802f182e1e4495086bd1892152c008808d0262144c4d2823b005a37b413280f8805b0044921800b254242542ae854b02b21524897802f182e1e4404686bd076a146c24e81d3151645fc016803a81f308446f680f9092104c635e80fd03fa08ec1088ded0fe251d422e894501f3088c0bf8cd8811b305c62481eb0386269407e81fd047635b4a3a8945021100be041800b25421af40ac808b008e42542a4912f0a96157492183b50022045c046845f08ba00bc07c81310a3612740e9813921fe082c84684ed036d04e64f4812912fd04c622f802f25421af484a8549225e157449091110e9a1d443cd911f0262065409c82dd08ca405a0cad06f26ea417209cc699152d04c68468cb120e103e635e80f91242101a07cc3b50a3612740e982a9055e04c45ff408d822e1af41da80a1027207ac0e1808d03762d64a1a88e3138604c2046c23b107e0d7c1b0808d04ca2024a26408da67602fc04680f88273277c5508a9b032a29cc41f826104c60dca08bcac312962a2a045d0950a961ed422b848727060474438400b82b2490c0238011218a425495091fb0a9244bc04584ff0272141424e852b001606c405f938312b61da404686e319722b0c08b8a9501e22a345458a8915262a3c53285e30dda0d1a0d8c1b113a205320d8c5bd05820afc3428ce08017056404584ff0a5214ac2828047027242548fd92a1218a00442a4912f008e32e4a0885bd081e1a140d880bf12b6023408b800b0cd906c62de868503620b04118cce1057d06c607b85bd0d0a28f448489d1016609746328a4480170a1c00581ea811705640d8808b0346056484a8549225e15748fd92a1008e431492183b50022146c24e84cb241a074c01d8039005a373c6ec83e11ba1074e1d182dd04621a6430281d31d2208846dd41d38b4e2e045c98b8b0b8a10e4408823b03a508c674d82211b8500ee897803b2776082e0988605041608c414282211ea10a162d383fd1e920aa482d42319c6e0ff4716420b8c0a10b43db87b90f36204c10593cb196238da105ccb1209d04c680490031c2e0ff43028c3326e900ee0c2912f007608ec098820b050e270a105c8e521fa1cac39690e10ea644445b1902c826350d415690fd0e561e6c0988f4f1bb24dd47a34131855a43f439687530fc500ee01d81311ec2406410587a30fc504c65c086991c1e0884794403b847600ec83490591c8e11847c3403b83a6202c408803b0c0a04c42be87170b41082e834905926ea391a0e9c03b02620d9c2be81d309621ffc1028efe83a718cc3178b9e8263389c1108f428117068c0c28159212a1524897855d23f64a8402390c52486004423b8ac30476034427e84cb03a60814888874d0eaa1d4c397881d0262022c83b820b08ca2c7a105cee31d463b742be81de82632b0c23b813107460b747718ee90c22214a098c131020e2c7a0e9cac31eb63a4c7ac8f27131a3d4a045c3a31c82415c83c804f011506c606884fc81170dac08384650e2a41940458f8482b342542a385f502b105fe1318c25036234ca0bdc3610e0905660e981590346250427b817a822f0b0415f811705960a120bdc369094505660e991fb2542011c8629243047604e40bd933b017e16549c1817f011a) (ReplayFast.packedGroup 6 0xfc4131807b2472097c305823d0ba621e42e68203127a0b1475882c918f22fdc4bc83290986110c0268cd884eb2bdc509833b083108c614b826511ed06d61108230809b013459f40ed8736031e23783da80e701cc46e8b3880e701cc1318d4c80e7026c58281ef05f603b45bd91150f121ca40da892f00da01cc21d84d904ea110404d806d160a2dec37b82fb06ca294c0638ab10e3a048c05081ac84eb0e4c13a8d650df244ea21dc09b160a0bec1cc8b7a81db03b449781b584ca3532076c09b160a0bec0f78b7f01da1e249c540ed960a026c03680e508761ce423e8b6914a6031c0f7872901da028417d8b7f27161e048a581b5275d11f604d82fb03de19d491b8b768877026c03682fb03de097c5be8c7b0f121ca423e8b690cea4b4c5bb838d08762dfa23ec423224d0d9604d8245109224bc0368b0505f607bc5bd91150f121ca4039948d0d822dda039c92f16d234a48934071895e01cc03888ee8147028c1b242c584260174162447985f2054a060c35f018111d61868194887707bc2f5938a886b19f45fb441f876a2fdc04083d997ee27c4130946721ad09ee2aa827b04710e4e14b801e86a309741c183850a8e10d214fc2972471056e0ad8fb2852f0fac147c075179109d65828b7f0f162dea0e6c183001906de17c819482fb087c58c40f782264b42058c1b7051d025e1b0844681170a5c6f4403b883e404a007c275008a003c5f081a3032e067401d8115261a0adc04580b10126023c27d848f0dc635b408e83db070a414c71d888d095d022e022803b01164c3201dc03b061a02ec0998275001e065c0ce809716ba07340be83da812f2f840d180450116006c0498cdb053d00ee02281a3032e025c099803b09a20f6404985bb0dae073457891428077025c130819d032e09d40078be10346011407b803b053f024c503838520c103de04b819d032e0474007847907b5025e0ce80450c820e4c07b8309033a01143208521032e09442fa8d3706a2151c2a7855103aa025c14f4393801e06740cb811d008a190413a83930ca60b7c7ca82511a6e0f6c5424275801e011413a89fd001e09d43ee819d18b6055c04781cc84eb1b841328197033a10ec00782b7048209d45f081a3008a11d423ccb5d039911d6143826520a60f6c1c282631ac616ac59f84e71689003e00781a3094626743ef408b833a022a237c00b07ad11961288d36801f068c0cb819d016a231c0f08465001e11bc23a81cd09361b3429b4475861215e4971446f88ca12a2007c0b50176003a232c0bb016a11bc007846488df26741864465847601141c9849d076a02ec0ce8197118e078400580b50346098c12d844d19d20c246a6828702661a8c46592411ada1cc47d34461848601ec014445f8dfa44fa1d5c3670ac2150214ac2950cb502462fb809086ef073c32141b7836e0eaa18fc5b7063d08de346823683d300f41bb41e583ca07a2229c57722bd03ee07d86a083b717540ed444f803a124a226c2b701060b7c0b3920d09460c3418486fd227e4c0c971841d84b634da042c2070109000e270800287cb158c40343e186be11321abc355165502464798928806300c40484233930633d20fcc96b08f1035e0a7808104ca40fc06b81cb03d60b0454240d781ae039c65040d78d661ab40a79461010102de8f68f1c809b01341ab851b10f20f840bb80d70f7a1f941f781f9001a13644c380b7002e043c05d84b6816f02dc11940d78a3613641ab804d07c205dc36b80d7185108ce0fc86bf1881035e0fc887901ae129c26c80bb188208cc64143e1809a09940788eef09d2390a026c51b10f2281c2f883e1009a13a4078816714290f861f08427168a139c59c43e19276139c497435787c209941ab8425127d0f861ab84271266136c4974357967a136c59c4249a69a069ea2886650cc223220d2c8e71215064e078841d16522e020b5c3e500f1045e08b80f082a703c404184528137026c79e89b0822f020c1f0409b84c6519c04d898f022e26bc37b826511d644543c487f92586269c2f88153003e28520a9c117135e263c1cc81931369045e0b5809b933e167c4d9402f805e010c0a6402f9d620fac1ba845f196e51d40d2802f0d9e17bc2f981bf1a26004c0a990c504ca17842f885f31f1609243b187d107fa344c694851928ea128c63092e3086e1b1c08b846f09b248cc220402f834a09941f5860d142a1b9438081f728ce00bc28c8d33022e1b0c9c7825f0f021b1440f8f8a805f117c1f5860d0e02519c50a8eb1034a12a465b867b0016255c6129165085e07440e481d70c52026c09e81a708821564017409b8092045404d41a587d61bfc821860d0bde069421a8384834b0fac37f860d0bde17d422f83eb0dfe18342f6904300160d5c0fe844f13220692227c04923ee113c320435788be0fac37f860d0bde410c33d800b04c603c424e826528ce40bc10b882d027a062c1ab812902d705ac4c7445f84c61176a33819488a7209409e444b90f21ef450343eb91620faa1a9c49d06a50d260d6834887d715d41f5825d0aea13746c590df086b004c10b442d848a48f2210c0fb10e50bce4cc88f112f60bcc4e940f39a62263c5828acb162203cc33b8742883b13b42728b78880f0cb45014237846e0c8a1eccc29105a134a015c3d9192e37340158e5e8137232c013809b21c5))))) (q (q (q (ReplayFast.packedGroup 6 0xaa44dc413182aa0534104837502aa039c09883b516760b4c40241318ae201ec098922b27be22843cc87571372192c1108dea84130dd40aa825f116a35044dc415587e60552035c56500d50556104825f01ce0ab403d8cb728ea180402780370ac60dec3c9911f02aa3d6478a85850c46172c29e8f4b0d2632fc45d866f25fe48f47ad9341146d055603d9241050e0554a2e923d142a28da156c07b0c02039c1568037009d0ab6027856306f61e4c88f82ad22563d6410f8fe0855b3bf410f8f74854f01ec12140e79cc2039c74142a58e3248f2150c3b524b6107a02bc04100ad039e22c821f05a239c204cc3770132078200cc01924d61bec16d86bc80f7039c03d8eb107d60f5a06fc52101bd01ee03d8eb10052098c2228d59032901ee75883eb083e176c13182a100f62b92150c02901ae33ca149cbef009d007e00f8a068513128c0ca4285850a0a2409e82a905263c1214ac37f1e710a3e014814c84b3099412c8e5281fb03f4438887b117d09be69b80c684b30a3c1ba804e84af15dc04192890a4206cc11c42558596399211fc4e900e504ae095813c843b01cc04d812901e1081e5ca806f1619066e2ee8ed883132a9c055412f80520b02015c02b20d606240be411f8136049c078410d825201ca083c56d08ad04165868a5716e22e6c0f78fea8203512404140e9821a09ba052c2b705bd01f634d840280d7157c7ac404f809e0164002c1cb000901a681f8075096500164dc806b027201ac8fb813110fe00a403e8dd31c7e37ac2b28069000a3782034c1311bd6184c01480691c7e374c43f823b1b4a03a401a875104b2447c2cd85ca80fb04c41108c9b00523d6434c8f0900fa0a5477e824b0f823d041d585a71ad23d2a035c1cb029901a671f8d0f1c19013e02c8043029a040402c819b1ba611dc122824b009e01a4143834b22aa1a5410e40699dfa081c0148f591d26398463380870ebe1c840358f5306d6041c38a8069014a062c793406b850e235c1a5404f84963bf41038dd300523d647498477048a08fc7308c67010e1d7c0278f53025e01ac082811f1e1101ae390872f00d61c52097c3671e822604a1c406b9cc201ac034812f087a28a43148f4a809f374c1b581070e2a013c7a08011287108fe0059438833711dc08081a5049609140cd41a5844236f20cdc109005248ac2d4856b0336088472081a522221d3486d89b904520c441878deb05924dfa0d2c2a91c19066e1c78751223e16a48b689b8821308846f0410180b20404084814d034a15dc487819b218a029e0098015042e153c2a880a70471066e0a6819b034a08fc01487c10476243c1a589b903a2399c133860122ca28fc23b82551c7e374c5388e2e84ab0d941108e931eb239842af818b024108fe3e0839106be0d8411f8099287e004c156423f917e25bc18181d4834b05341c887c1033606941af836103620ddc04a83db04c608fc459896f03c224a4130943f0a9e0954170868f0702103a11fc1d10132095c2dc858f07021e420d2cc070299066e0a6802913721f0415085470a92152c2bb85f5042e085411d8ac3288e004c00d801d059208fc11c82a504ce51d41928029034a36340cd42a581ca16647338ce312320cf41929193077a0d6436b83710a4e2bc415342a1829a4334009843f0696326415f823f087e0a8211fc263150904260808109029908b616b8c8f24d64e22084c10102120162002c5a90009087606390f083630b241af836119a10426a1c80290016090a080c04300b33cd402c8f7d0202088410f8e1b1f7e092c97f87c103960b447cb82c907a62aac54241019e6a04041108e1a82033cd4131821f088e3efa02ccf3500b240ec014810080b33cd402c8101843e3efa002c613000a08b492a40598926386c0d88059001e11fa02cc0590926386a02cced30212016479a80390ad63fe415491110e9a436c4be8e7b0b5208a4122810080f3016c03c410185a235e40804109895e3efa02ccf350ad60c3c24c8109047e016410e9035058243ea10ecf35207a3b4c1c78753103a3efc152834c80b3101473d8045047e3efc79a821d00b2386a11fc499080a39ec11f8109207a12641878f351da60e3c258874d0ece1242258cf35071e1d4c40e9323206a33347fc410989320c3c30f84af1f7e0acc08444af843e3cd224ccf9906223fe2249c2211e6910161138404869b1a441a6449185860b243838f98891f07bc0a48917108d109640b8b2d084a3562243ce05090b088478f417d82fa40ba23fc041105a01e20f4c1e92221066e0cd8e3888fb11fc2bf446f8036005403c44439ce2062c7d7443b807231420c0c181027906360c6830125a910e616a82b888333a144b841c1887207021f8c0f1025204f2118c23b1bb908261da87e082d314ac19440d98e264442040c30d027901f610282091e1100a60148231109500a613180290dfe0e4c118807d01ae17342ed85d300f6097c3048d3707220de41f5841f010203643ef828702d1036629583770a0a12fc06c4081883e176c572407d8bb600a437f8393088e097c8e28d37088a2b94026ce1104423caa014c393095208c4040802900fa0134a1c436584423d2a194c35f040502062ed8231009a01ec283801f010201ec11e85db13720ca48b589210a990ca6131832c809b0e4c0268231010101361188a070bb6) (ReplayFast.packedGroup 6 0x356402e84b924c6179c150813c80bb09945a0802b04b209041308d59213a02ec4a18ae4805701d43d2826121ca00ac02e83870349017612c82651ab2205c20d82fc805700ac03a8ce30bea151c12e8e6704c2342c9008c8300f900ae03a8ce30bea153c2a38be303fe097473388bf191e0174a1f82610f4a00ac68583db0a524804035889700fb519c03e406ba4020be486f801702a6478c2d6402b80ea338c2fa854704c21e9400a82f903aa0e1c03a80e50706082c58081850055014e0ca8c4f13da129c083403d8aee4c949c481dc801301ec65040079b96001c11d803d1c1a001c004823d1c2a18146ce808716821f045f4403d99e63834003800904be08ec6ce8087047a38543e089691c120b241f18d691c1500260048e0d1c0e18142e180070476033c6ce40079c1a377c0038e07287600f40db8e150c0a1d02003c007001306dc70a40079bbe3834302800719e63844226808b08760b72003c5651bbe383430285a90b922044409870d1c2e002409c857d1c121d9c67980530c9a45546ce82c31bd201ac0038c508273383430285a103be0ed467c8be907fe383a004c5650b52172440d8757071e0b743378df3027208146f48c510c261644004808484ef00f41f2422b818e490a035c0471c2e0a1c14c82af1bd201ac16e40e98052090c04cc24b0722099c181835f06c21744a298098810f0ed401a8565008609dc110860519e6014c1ed8e090afa0f8c70580870b52377c1259361061e022c888874d0ea21d3c3b3911f0e1a172c2d0869301d2385c31a807281d3010c2bb890f264a37a40748e0e8117010c1028e17089a243c04582dc840b0a1c02182af05320b7407b8de8810f08841da80531c1215f41b38605006a15941028cc320b6204440982870ffe1c3430785a10c621ea470b40539a6e1f041228ddf010e16a4115805284ef0fac021846a84eb199c4cb4079807e01e41e9427180f61be412f827104ca4cec1db41bf837e084c354944684e3098c0008233912a0c3210ac30d0616083c41d41ab835606a460d832e827f14fc68440aba5120b7c8c98238814f1814701401580ea2f8c733823304b20994143826104ba04fc00a82d90052090c3d280a70156151c2a485f5042a085c67182c9003608e451a87f3064a1b5c20a892101e242649cc89c7104e0cec4408b98815701d412e83910f4a00a471a83d7048609942dc87a504c209641ec80ab08960cb4572926703e61da2055c3d904b201d41328cf7079250d2053c01504ba00a412180ab00ea399c86f92010026084c21f80a7288d02ae00a807504ba09845f18e670466151c2bb8217105a301a010c239004210cc5af407f88aa09fa00ac07517c6399c12e82770a8e153c14f824305a607fc2c087a50f7a0984119826501ca0a1c0be8cf304ea00541098013003620b4a24823905720c3c18d83970e0a01fc171869307ce198c05540158a9e151c64782710472005486f8d0a84eb098412c8265058a09d2169c0e31aa622fa162c2870d260d4403a817d04c22f4c20f8d5920d649045d88f1d0f2647b45ed429f84ee01d412e826117c6399c1198297047a1e942c0829f083e33cc26e87bd04b201d413282c504d607fc1908271117d0b1613a8cf284ef01d412e8be31cce08cc13b8215042e20b445442ad8cbe0b0213bc07504c22f8c7338233065a33ca09fc0751cce09dc2aa855104ba04fc0148243137a08e209fc55104ba04fc10a42a1821a026a14dcd3707b101d603a8b2e8503096413284248447181450742099e5608240058e5c8413004402183eb0142372c3438f271e460f047978605086233cc79282430496173c6b482c90589033e104803706ea028414d82650446384c14082a11bbe092c7588263019e0f5c57a8585124a293c67885a517f50a8601b83750b5211242c28e1727ba1134679429b8142090c1ba943b16821f041eb4223806e0dd4a1d8cb71142161467b87930b4e16a4143911f1c16377c2e585cf0d920ff43e0869304c652c423d83d7114908261e38c690c061e3c3cd82211df61f0479193cb07f6173c11141b7805233ca0d6c25b036106961329470833b166c5a14197853620c203bc077050906260cb818904c606da0cbc7e1023a09941e7825f1a961a840cb85f112ae105461283a503a2072435f8d6f0589065e280826500f6097c1318005031204740338243044e0be469985e50a32065c9c581230f121e040d687f9229613642918966832f14646998bed01350626132807b0396097c28086a1057248f497f82430a9e09c411c418180f644ea0aac8790009047603d86ff28ba1832052cc4f2696060203ec21d027901ae00787ac807701f401d4005800a01ac28080a4821306740cb811c814b029400281a50c0205540278109007a1d020aaceb1052504c601f82a0814b08ec002806b8262013a002c00501ce05546e98f2700d63a4c0c5804f031201b404d406b809e3c9c03d800502aa374c0d2806b0c020f1c4118793223e44a42e5814d1eb61a4c0524005800a013c1da837517e2350c6084005800a374c10481cb1d2508260278123034a08ec77e85a90c0241442c24005800a019c23b81a504763bf42d486010b0a013a002c005034a08ec77e85a90c0231f402c41a580f63d64027813100f61404915413182aa097c1ba8131029a069469b84352482)) (q (ReplayFast.packedGroup 6 0x36c1f58029195a32ba06dc2f3085208aa069ca7d0052449457a8d5901a60b945b340d380f651ba006c00d075d02e60149178811f0e4c04740b3872632b40148710812f083c0e9401f885622aca454009895201ec00f8393001200a4344812f1aaa0532048c07b07260a64047c029195a0532004c24100f60e4c14c800902ce1acc073900d060e41ea045c2091e41016e1e792d280a7016c03d803d1d620f5ca2e847f08de183438081b704be48f41578551194a014c453405b8312034a01ec07b00b600f4819845c80b700f403d9033088e3ac41ed403d80f617c430686e5206652c465b8a1500b6022c1e59165184a10bc0eb803d0c52519c005831d005e0c34185902711760cb4039809b01e202e4059408b80f640cca588cb70be2285402d83b5094610bc1cd895d184a111c0c48bad28ce110404d80f1027a049c4fa405b83021bfc36685f1089e016c045808f085e03d49f9804912b9023e02d81810df21bfc28384410e0217c4227809b0de6519c725806d05a5022e219805b80b6022c06d87c5013a0c92045c1810e021bfc36685f1089e341417c808b008201240dc85f1089e34140c0870108e9022e2f8844f1a0a060438086ff0d9a4c34217847480b7060438086ff0d9a17c42278bf3008a009c12c810f022a0424099942901a614ec900405583fe4662028c25303a500b60168019094600fe016801904e2483437d8205084200fc4568379069a1a04076403fa41a081408c93ed018e1292016c02d241a1084016920d0df64c9c159828722c643ac59d81c52326101a016c6450c8e00640168f97007e1aa435782c5077e016c368892702320eca01fc03f264e0acc32282b7050e0064014943324d608ec223842105c2025c09881fb07f20c7c028402da64e09c41ee82992871006600c80bb0566191432382b700520da405e80b5047600b4329878d003a015402f83a7075225048a9887d0ab650cc2e040558ca6243424d86810db6091c2e089411196454a016c019047602d405e8271241a015407480bb05660614014932717a6191432382b7050e1a4c05082d9005a023c0d4857b03c6074c1858245041e083443e855b102a168c0ed83df011614b403782070b36077410d81388117336404583410eee1dec86d8753045207a4781408b99b2022c1a1877b0ea607a478683111e05022e1ab88510f121dfc25d808b17b22714036821a811f02ec32280190d5200b435781a10121015600c80bb0566191415b803f01f60da402a802d05c1015601f878d1a8a01544a08246803302ec04786fb040a0adc00c86a9037e2444461418389122cea00cc0bb0c8a023c13880190a9e20fc076c21503a503a614c80ed04cd023e1a780bb01d207fc322864704e210840e9835102ae06dc128820f011e09842ad818303b60fb4133832d13710d46185834f817608141a6c30304b6084a074c0bb056603a205dc0bb01d205d430f81ff276103a6342823b064502ee13880e90176074a1a3c34b14f902ee07480bb03fe08145e7830919d250fc2d98bd482370a4475540e9817607fc9e380e8817705d405d80e984b6046a05dc271061200a40e98ce908be07545ea801d042d00e601c80ba802b00540744099802a026200fc015003d037e00a80de82630054098418d802a063219ec01515a105a600a8168865300541944317802a0c5a13ec01504f90cee00a89a081f3005407c42bd802a0af2195c01520490c9600a85fa864300544e542eb802a0baa189c015069d01c600a807085fb005433842f1802a0d1a170c0150dbd018600a806085b7005425642d3802a20e2162c01506550abe00a89d88543005469440af802a02ba14fc0150d550a6e00a898a8533005450340ad802a02b214bc0151b1d0a0600a851884ff005436e4269802a23ea133c0151ad9099600a8d4a84c30054466425d802a0f5212cc015247d092600a8594847b0054a4d422b802a0bc2105c01526a1081600a933a8407005425941ff802a4e0a0efc0152599077600a91a8817f005405f41d3802a099a0dbc0150405069600a8904827300544a94105802a2542081c0151259040600a893481fb005449c40f3802a24c2072c015126d036600a891c819f005449d408b802a253203ac933002b097400a80751a6e08ac04540bb81b234ea059c0f301e1022e03a841f07ae0692015c9c10b1d00560158261002a0c32043d28b00e501f60228100805700ac130807d076a074c130807d076a00ac140407d80fa02ec043847880fb022c059807c811701d4043802b08f23104132809b05f2089c12e8259082e166c0824087811600ac06780bb28ce021c07240cf8116519c04380cf0056039612c82651aae4e6455180b900e5033e03a863e8173337c56940b3852e090a045d467032a01f40439467011602cc05c802b094502e603a8be3052e00ac1328b311476171c5d6844102063542059c07d00ea03b4a33802b0511022e03a80bb1881021ea33800102a60054015807d010e2c2c00080f1052e2e5c35287810eea1e1441b87710e6e026c3498075032a123c0058abd064e0924134832d15be001c7db8fab06de0c4a043c00101e209946ae8cdf00e501f66ac802b03a501ae8ea94a507420eba02ecd37123d00ae03a87a50056031c12e805d06a20a6a02ec26504ba00ac05c80b301fa02ec13087a504b2) (q (ReplayFast.packedGroup 6 0x45343524005800a00bc01e825f14a100be029802b1279001604d8245000a098c00f802f00a604e42544053966e167c5b9402f807a040c5b986f1021a03b2002c263004a111c18682870056013403d8005005e09fc7268da71c621efc6eb402f9a6e0f6a012c263004a00f41da8005003e0d140178067023a062407889650136519c01c856305021bc49c5805316de040446080c9030e1c740a381450145014e04d926f054100be017802528ce0f7401e83d71a161934032806b00a500960028cad004900ae015802f018e060401580c7007a32b47588701083e036e6ac80da8057098c186804d00f6090c45d802b07010096131827f003e026c17d802481b709fc01940c7809a173c15340a791f2001a030c46304d90136026806103121082030c3f3009b098c053823b022a0b2403080ff167604cc00283dd04e20c8c02686ff027206841908155294a09ac2f68007228606d2026c0a7022a0b2403080ff07ba0c34167804d001e097c00282711a6e02f443c831701b6105447f8af10bea151c1be404d8266029c11d81150592018407f83dd16760c8c138826b009901861388eb1018e03fc20f80e90dfe055409080610f8d0486953883f15ca076a074c00501d221e208ac7dd014d03fe921825f04dd03ee1108006814f098ca3380a70066097c685827e81df1104919894681b306949d7810281a70ad419340cd988a074a01cc033007232b40a78f1300b214042b28fc70c0a39ac01a80cd01e23eac0c8818b1f8a015c09e40cd9cd651740c2812107123ef47b885cf0f8210540e58334807300cc33d8194806737ec012c039027a00cc70080251bea0fac701802f23ee381435e86050da500e600380331c02063c0128df507d6380c34e8605005e03c40688b9c806700946fa83eb1c0600e499385771b36157c30280cd027a00cc003818b071204846ee8df9013a16fc1fb80f11ae60a32066c0251bea47dc01cc0251bea00e4053c00b032900e601c80251bea0124053828721ba03fa053cdc91b3600d40128df507d6380c70285672222029c3a8911f005e01cc2e58635173500e609e8e05004a37d41f58e030072366c0668df90c5237f46658006819b366c0128df507d6380c35a8006807304f40128df507d6380c70285670016026c11d815b1bba37241ce8699007100960128dc9050e49041ba8afe804b009470184dd01a500961ba80cd01de38046e4906d000e1a7401281970461009606c8dc9008a03bc700837508ce116c70281951bfa1c7c08a8025065e436492040ef81b20b6c1ba80cc81b30dd40668dc91bea04f406c8e0108d24ce4154800681b337d407780d91bf503be6fa825d027a372400382a915fe490206ccdc904763dcc13b40cd819a18146fd40cd9b3637d46e480cd1bba1f0400380d90b9644a43498e05004a32a492040d99bea20643cb802518d9033601b85690712420c6288185050e04b40dd404f84c6013a042c303222609cc0ab866703f604d42fa81e102e605dc48d8c6122cd013e72983030046036404d82fd03da02140ab804f06ea1a4c03980cd01f603ba066c507114607ec0f088b30bea094468580cd0a9e038e071832481f7139c4bb40ef9fbe087c7ab408581220a64133839b127a077c039846d105e0c042cd85970b222e5446284e7145a3de47f986570109036617e80d917322e745cf82ed013503661818c5d01e2036472986fd060631741cd8109023209d206cc09b00da03645ca8b9b13922dc206cc06d0b362e5c5b9823f09ad031613182e9018a483403980d9157e166c56040d981e204a40f6806d02920574399914b0ede0b1c06c859b04b6295a06cc25b14b10316131897705d2098c0f6806d01b2052406280f1026201cc96f87370fea522c5cd8d2d171d03160f6823f018a062c25a85171735036655f82ed158103160f6815d03e21cdc5cd87f522e1030e37a81e6803f026c00f80c528ce036403681ed01862c1c58786590b3648dc586873300f61f5403983e902490316a3380c3160e052c06c806d03da2c4458786590dce34c40a040c381862bd42cf8b0e8187026c0398b0f018a03c406c812901861cfc39b8162818704bc07780c501e201cc0948b0f003e030c715866701f61a1469b859b0f422c32097c01f01de01cc09780c501e2138c092c7db161103ee07881e515960cb48e640ef961e01cc06280f10252030c00f849d21f210dc06c8b111a6213b423887d30e76058a062c01f161e07f42cd8b0d0a72167c57a40c395660b8c04d814901b207b407d81650e661dbc9728b0e803f026c06c8b0b03ea03ec00f8af5084e2c3ca33813e803f03ec04d80d9161607d40f1801f1606449c39387f71a122c3a00fcb0b01b2026c01e8b0d03c603ec0fa8da1003e1fd43fb81bd018a030c39b872702be03bc01980d91616078c44d889d00e60494415870e83c72f3401e829a83b709fc00341bf904a03c20dcd3d30bd225ca0b7c0bd13fd01ae099816e80cb019403541a9800a074a0d0c07b2085059e0b3913e82ab01ec306413980f652c2099c07b28e902e605c80908263059c22f412f86a60242093c3b50625043e13c83788213024445c40ff851603fa07dc88501b103d632e850281db0bec55840e9807a12a2001c6e70005036e2f8815481a70e4c004c0b301ae0a3c06980b90011034e16f80d300f6) (ReplayFast.packedGroup 6 0x8202dc017241a020c0df803900a2125c00880f9052501460ce812c807332b40159163002e111c17c802e802f137400b402180e6016c04d4017802e00843548073241a03c426c80390df6026c11e806300b601ac04381a700a20de2043c01f00ea1bd4039809b02520b8c56081490ed901ae00f862d05fe4e3c32a8379113e0132031d20d01e2026c094916310ce45e422682dd00c6166c062808680c7031407e405b81e204a40314021802e01cc90680f109b200e437d87690d6e1a0433f809b0252016c16d802100c7007c196835b00ea03f457680c28043219c8bc80210485016e90680f100e6026c09486fb0d6e19fc3408769057e0b74196886722f2008406e81ff04850086010803d84b60c2a00bc0390df6483441f8c870a6e071c0e492670d7a1aec935864710fa005c24e8c3728fa235404d80f100e60cb409482dd056a47dc15b822d05c6163200bc6470d7621f493584a5002e223c46a8103013603c4039832d02520b748079303056a102a00bcc99070a00444cd8803002e19aa01cc7db0df613d429b81c9038a1f9c1c9803907de040c04740398d061ae435d864503b231342fc86d1082900de0158039006e0a540394037879a00ac01c8037050e02c40a8807308aa3bc201bc02b00721f6401b4039843e00ba01bc2c1152900be0ca802b805614041e783d105a200dc24e803d007200bc020ca950b3601aa01cc067007201cc04d826501ae010402681cb25a601cc09e80a50252118c29580f10a1218540bf86211fa6088c06a8fcc80831c0c41f87fb00ae0fc201ed17928cd00de04d802b006e0c040674037839600ac072805b079e14041688037050e0ed403380392482158c0268355027a2e0c3cc877d064a396c788846d03160c3c19f4037809a039404d80ff05ea00f4020813d006e047c20881d10d6100f6026826515e21b8c36780370ff604da01bc04d027a264c08f402f813601cc101812a80570b4401581a901ae0f4428083b528ce016407380370ac60dec3c790db048a3f84633824b1ee900ae280802b005e072c1a4402f98ba015c01e802e80bf1bf462e9179021100f68bc84a305d2013c17b402f827a110c078402b87a201642b1850101ce00dc1e783b506f61e6439191790056015c28388a30d6100ae039826508de039c015818503f61afc994869f11fe251c831402b813611fc22080f102523b9a00dc02f0541004e03680a2801b1aa435786d1076600749a5806300be006c00983cb071a1acc26c862d0946256427a920d0a5602fc015800d01e201cc04d8129007a00fc04e837316d603cc0328423012502760568093959e01645559006807f2a341b98a8e807b006c00984a3241a02fc175883a805f0474092813c803318146ec4003807a1abc01f8167000600bc993825d03fe0e5400c841f07ae040411d916b278e0d1a00cc6af007e059c017932700060e54102809304ba075401e812103e6027406683dd02020ec43338019047603840dc40cd8912128a04ec1830eb900be359803d007e12f4001809d25120fd40878101023200bc06684a91885033624f9438805f00fc00184c5019a464c30f927b0d66027412181d5024200bc0f94119807e1314066927b0549043e01f8003098a03348c9861f0c9e15dc35986af0d5200f425e8167013a090c94483f5021e04641e98a1704ca42d208cc61f25120fd4090839b079e249c44182f70329043e30f864f0aee28c41ee87a9089e043c4458892819b1acc357803d007e059c001809d04864a241fa84c508da08e4090825b03e606bc066839b0a7503360db8408813b02741214003819a1abc01f8167000600b41ca814c819b1abc01f816700060e54993803d0202039408c83ed03e620ec2c183d680071914323803f0d521abc35982430b9e46ac08c86d1082a4b4c23681c91ad20acc8a08002807f033401e803f09fe05d412e802d057100fe94483810d6644bc121403d825e00fc27a920d0d5e09740498205225e241c2a7803d251100fe27a812f007e4a24897412f89ea0336359880e8007000c06640518006014204bc003012d005600180148133000c04c412d80062d02092c0030a290486001847c823b000c0c6411580061062086c00306750416001817a8207000c178410180060a62056c003015903fe001829681df000c1ab40ed800627ea074c0031ca50396001826681b3000c4fc40d580061fba067c00303bd032600185fe818f000c4e640a380060412043c00301c901ee0018a5680eb000c5cd406b80062a4a032c003170d014e0018b8e809b000c0e9403d88720862017cd6905aa3202015c1cd004d009643e85c10ab5001614880d48007098c00280f10056000c90681fd0dfe026c01282d9009a01ec00f81ef132a0d744d5878502461cdc8f18165028605540d093910485000e90681fd0dfe026c13f8c310a7201cc0aa85e100da033c07e8075000603ca015c263000a03c404d802505b200ac00f802f06560e6426c806d026648cc119829e805f00941868025005e007c223800501e204cc44a91ff007a3f2c003403d912a04cc012802b003e0b641cc84d901dd00be1858024800b098c002809b004a0b64026801f04be00f4017827e807b007c012830d01360b6401e802505b222540438b9e807b1bc408689aa805f00bc1138324805f0fec03680fd01b2)))) (q (q (ReplayFast.packedGroup 6 0x5c43580e8800f0884003403d802e087c1108032806b141400684fe804b19140cd8024800f006c00b800705520a446d9400580360aac002401b807a187c00d8034807b006c01e80f7003601040758056806b49b401e401b807a005c00d800b006a014c2bb825b1a6e0662029c035035a014c00d4035806a0acc1588c06806b00f400d80530aee287c01e801b00a615dc30f804d002e094c11d800b2542092401a80250b0e066201ac01b007a005c0298577056a002c02b801f006a22a4326819880a700f40238337007100d6057805c80370054032825b007a00d430f857700360344324401b856a34dc01e85770c3e45e400b88bd06c605340e48d5f003500d601e801702fa00d4032825b00ae02e41218355050e00e42b2811322221d4c3bd82ad030a0cfc187805300bd0196026803d07d60c5202fcc911ae215449a1405d800e0c140194057802e03ea01ec05700ba00f402f405d8592015e02f825b00ba015c0898001016601949f0822f0486023484940658082007c00b82ef006633cc155848480bf017c031c1b10099017e02e801700be015a02ec07500b9014e3888009809a07ec8bc8009094606ac0bb805280bb0a1c920805c80bf00043884057802e010402b813d055233ca02ec0170149015e14e8062808704445ae8d04802f010c656850100ce087c00b80990649010e020805700ba010c101876080bb010c101806700ba087c00b405d80ae0104132863700ba0aa4474405d82360b7202cc021195a0c6c18c837903c204ec127820b02d5015e1ba80570f8232b401083d280af32b4280832480a70c0c02e403f84b6004652c859b00f5002616d8053001200fc16c80b109460ba400480b100ae0004069805f0a0e04d404280110a8e024a01fc001002a00fa029c0090726021a01fc0090726000401f82b5062a00240588001009a017c28388a3033e0a2402788be807f002402b803f00ca1f048fb83d6807f0c94004403b84b609f42a7821680234b8c2c38084801312a400484a50a560004008886707c1004600082b7005201341288087013a25d2004c05722f201d406d40018082004400682df000201d48bc804d003e0be403f8b45224a0b92000c0e900120044000808309ee0b6400684d9071a048c24e89c300e6026c01f83731722120402940118002002404180110216122c25140118952000404181a30a4202440049363067a0934121400181064dac004800100e21284241809100220404039809f05be00ec0938b4480030ed40088071030a0024290800100e6029c1cd848301ca0ee402c80e70ac602a4044906308b6417a053c07109450006007800105be02b2038c07100fe20fc02640718106026c41f801f05f2048c0fe85370dca09fc4d540118022002604180710eca01c400780090726013412181fb0176029c02480f701be24544a4846c817701c4007804d03f631fc004839304860e0401583d7009224f406f40b180fe0432038c071014f002401583d6811b08ec52e820d011901c60048393001603dc12180650496095a004c08328ee32b40208009019601c4014800f115e1af405881da80e332b400080cb008223445a284950066121c31d80708013032c0d180a700020024121821104960132053c0a70226068c230838b0176042c126804d06c212a464a88f5283d02ee1658308814f0104656827f014d02c65a2833906662b5452f801e815b011486e806480eb167c2ce807480ff01fc1c98314814b087c835407f801a096c03f823b014a07fc8cc820527120e4c652800b00560f5c1d784130f620cb410e82dc814b02f405a81fd001a01fc652800b093a00ac1eb915b08a101fe03980ad04b612740059467014a003c0d1807f00c902b612d81ff233202966038038813b0c34043899d180d024e86f895c811f301c1604087862a0132040c361018101aea4682a080cb0aec84f804080c70a8c16e405b85720a14020403983d6009e16080408047008c0204021805632b200bc033005e32b2006c6fb001a43ac0e28017241a321c26c848d22c60be40108a3502a50036906800d002e01cc00580f100721374013883f294e136404d882500b61274031862d07ae0e3401f837300a6166c5c8403f9712166c0324027801a005c26e920d01e2079400f81ff2126026c41282f9027a009c3c2811705ce1cdc196918b0ed202ec5464027a71650bc03a400d802e0034906808301e2209410082f90101003600686fb0a6e13d426c84dd002e48340df805b093a018c02d849d241a03c411e80170df614dc0df809b039e050c27a84d900e600e43168117004e45e416c81610e661cd43ea87cf08e60dd41eb838d007e0cc4025919300d636ac56e404b83ae0952013c083039e0be40108159027a0b2c8c9400d8df614dc27a84d900e648340788017013606fc041805b093a021c316800d003e0b9c5478a9523d22a32006c01700b6021c04786fb0a6e45e400b928903aa4834041803909ba0c2412d8243046a0034166890f159e07cc1eb81e1081a0322006c6fb0a6e005c001849d02f2024c2a585770f52012c006839f004d024e49e8114811f4a2412d80e2810f016c24e8017241a1bec29b81bf09ea136426e8063a41a020c1d1809b00e603c437d806317861adc08b867300d618e45478a8d02da0702035ca9506622b8a031d20d0ed2) (ReplayFast.packedGroup 5 0xac007801d00f1003e00a836106be000c143800700d200741218021001e0a1c034802b14c10086132846f06c20d7c14381c307160c241658059050616b4127827a803b000c143800700d200ac29a857718aa298200ac447000d003e132804b216a0b3402c93c6800f00140018287001e000400a800b002e0d841af80070032070c0ea82df0bea19e4006813103c225040b888db2322128c1848ce900d60d2a00ac003001e005c003828700021ac40b9876b0032070c944827c801f005c00a800f083a0eb2007c007002a003c00b800300370a1c00c81c2802b0f7400b800700060a1c1af83bb002a4a242bb8c55036609f200ac35f050e00640e180490c8211941ed400780060a1c003801500020f1400c81c306c205a416f81d5001a1aa42fa83091222128c10b8ce9003a18740834015800610040018015050e00645304015810e000c14390a10029001e0018287000e000400b801903860d841af801b04b60754102821680370a1c18482cf0002070c121824b012a0b7c49180aa803306c412882530101001e0018401000d005e1e28002802b070c1ee824908a61eea003c003050e0c241648a60800703a400380410042000c1818bdd000e01040058014800703a4026800700fe000c0268315017a02d4007800700160c2c0238ca7059225743c64003809a001c03f8329062a09444ba8005009a001c03f830b012e09441308041062a002c1298099180e005ca2880250006132400d4017800a0b6400f81f701de1e143ac822506160b241618329000e01340208315001602841298251013204140fc8019002e03d400dd19100e50066002808b05ba3c1c00c8f290956018200cc01900da0af467f81dd0b36028a00cc96319fe2b9c063401192063d52003c0410e7a010404c80070082090c0078011105a0d3200bc005002e007a008c04d04a2001c0208243008a003c15880470e360044076800d036e2612003c0410132001a00bc0af04d2036400c821a800f001c0284011800a3caa003c0070aee4254121400780820afc003824500c5001e008825b011d001600280290079001601e8007000a010404c82430016006c00b8035001e05bc32e82bf005a014c05a800f0016006c00b804d008e329c12888990f1a07840fe895c806b015c003800500820264121800b00ea006c1028043069a00b4196858f046e1ec43748193006a49041b6405384b60d7c1b083030785001e00b800700a301d41ee80508087010400d8055057d001e00280070082010c00d800f0e89011ea25804c8087011c020801b040a4c9c02182be800f090c04c8040800b0a1c0038057000a0f1412d91f70002)) (q (ReplayFast.packedGroup 3 0x1c8bc801f002e1c4200fc01f0aee000c01f93550015007e0038026802f005c251401d88de10b4280854f04f9006e01f8002800f0e4c00340038726000a00cc2870c9d002602082450011005e027804080030a1c0004015850e01da009c2451ad500464ce8040801f091497f400d848a22fa005c2450425001615a80408007000c0029467005d0016a338003001a02c4026824b003e00cc007800500660c9477c8f1d016e002c2d4803120d5003e03781dd0b36004c063400d8e22000e03a8007025a000c00684a9001d000e00b8003050e004400082df003500460018287002e0b7c00c8f94801f00140084007800e) (q (ReplayFast.packedGroup 2 0x1c00a8005007e20b43e4800b0cca329480d82d6802b006c0018007001e20b403e84330016008c01d400f8006006c0038017006e003c1c98265085a13ac38c8a5b0029005e001803f16b60f5c00b8007001e15dc02d861f0031005e0038038801f005c001803f003a008c0074017800600fc5ad83d70006) (ReplayFast.packedGroup 1 0x74800f0396003c00180010015000e001800503f6003c1c98007007e002c0048011001a19a4121854f0025002e0038710800b003c200800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31927 : (runProg 6 (evenMask 217) (s31927,get4 s31927 0) p31927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h83 h84 h86 h88 h94 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s31927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R (R Z7698 u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R (R Z5139 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2001,(R Z5964 u82 82),Z2001,Z2001⟩,⟨Z2859,Z6825,Z2859,Z2859⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4176,(R Z7829 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1285 u81 81),(R Z5544 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2214 u44 44),(R Z6182 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R Z7016 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4764,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u20 Z1414 20),Z5716,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2397 u106 106),(R Z6511 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3299 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4980 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1754,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1754,Z1754⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z6676 u44 44),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3614,Z7449,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7726 u44 44) u94 94),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5161 u38 38) u102 102),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2039,(R Z6012 u44 44),Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z6844,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨Z1301,(R Z5571 u106 106),Z1301,Z1301⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6210 u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3199,(R Z7071 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z455,(R Z4857 u124 124),Z455,Z455⟩,⟨(R Z1494 u94 94),(R Z5735 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2476 u44 44),(R Z6551 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3378,(R (R Z7238 u82 82) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z712,(R (R Z5014 u76 76) u106 106),Z712,Z712⟩,⟨Z1799,(R Z5817 u106 106),Z1799,Z1799⟩,⟨(R u52 Z2668 52),Z6722,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3647,(R Z7598 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7755,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5189,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2096,Z6079,Z2096,Z2096⟩,⟨Z2989,(R Z6868 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z300,(R (R Z4605 u38 38) u102 102),Z300,Z300⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5623 u38 38) u102 102) u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2328,(R Z6332 u44 44),Z2328,Z2328⟩,⟨(R u63 Z3235 63),Z7116,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4878,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),(R (R Z5758 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2520 49),Z6595,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3456,(R (R Z7258 u82 82) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5038 u76 76) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u52 Z1828 52),(R Z5843 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2750,Z6744,Z2750,Z2750⟩,⟨Z3696,Z7646,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4032,(R (R Z7798 u44 44) u104 104),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5521,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2144,Z6139,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4716 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R (R Z5677 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2354,(R Z6452 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3261 127),Z7146,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u88 Z1650 88),Z5785,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u52 (R u49 Z2543 49) 52),(R (R Z6636 u44 44) u104 104),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3536,(R Z7281 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z757 79),Z5109,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,Z5867,Z1885,Z1885⟩,⟨Z2806,(R Z6786 u104 104),Z2806,Z2806⟩,⟨Z3735,(R Z7671 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z7711 u94 94),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5146 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,(R Z5988 u94 94),Z2016,Z2016⟩,⟨(R u88 Z2889 88),(R Z6830 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4388 u38 38) u102 102),Z7839,(R u1 Z201 1)⟩,⟨Z1289,(R (R Z5551 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2223,(R (R Z6192 u82 82) u94 94),Z2223,Z2223⟩,⟨(R u127 Z3163 127),(R Z7041 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4815,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5720 u38 38) u102 102),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2401,(R Z6520 u94 94),Z2401,Z2401⟩,⟨Z3318,(R (R Z7220 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z686,(R Z4991 u76 76),Z686,Z686⟩,⟨(R Z1762 u106 106),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2652 52),(R Z6688 u44 44),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3618,(R Z7567 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R Z7736 u44 44),Z35⟩,⟨(R Z1045 u22 22),Z5166,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2049,Z6024,Z2049,Z2049⟩,⟨(R u113 Z2958 113),(R Z6851 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4564 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1305,Z5577,Z1305,Z1305⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z6216 u44 44) u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3209,(R Z7096 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z472,Z4863,Z472,Z472⟩,⟨Z1499,Z5743,Z1499,Z1499⟩,⟨Z2492,Z6563,Z2492,Z2492⟩,⟨Z3397,(R (R Z7242 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1811,Z5823,Z1811,Z1811⟩,⟨(R u49 Z2707 49),Z6727,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,Z7629,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,Z7765,(R u65 Z70 65)⟩,⟨(R (R Z1154 u19 19) u24 24),(R Z5424 u106 106),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2108,Z6095,Z2108,Z2108⟩,⟨(R (R Z3012 u106 106) u124 124),Z6873,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u83 Z1369 83),Z5653,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2339,Z6411,Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z7122 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4885 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5763,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6604 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7264 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5049 u76 76) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u52 Z1837 52),(R Z5849 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6752 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3703,Z7651,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4084 u76 76),Z7806,(R u20 Z147 20)⟩,⟨Z1235,Z5529,Z1235,Z1235⟩,⟨Z2154,Z6148,Z2154,Z2154⟩,⟨(R Z3068 u124 124),(R Z6971 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z364,(R Z4740 u76 76),Z364,Z364⟩,⟨(R u20 Z1402 20),Z5693,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2361,(R Z6467 u104 104),Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R Z7156 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R Z4920 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6651 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3557,(R (R Z7286 u44 44) u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z761 15),Z5114,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5886 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6807 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3746,Z7676,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R (R Z7716 u94 94) u104 104),(R u1 Z18 1)⟩,⟨(R u83 Z963 83),(R Z5150 u106 106),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R Z2025 u104 104),Z5996,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6834 u44 44) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4436 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,(R (R Z5555 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2235,(R Z6198 u82 82),Z2235,Z2235⟩,⟨Z3175,(R Z7045 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4822,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R (R Z5724 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6535,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R (R Z7227 u82 82) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z691,(R Z5004 u76 76),Z691,Z691⟩,⟨Z1783,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1783,Z1783⟩,⟨(R u52 (R u20 Z2656 20) 52),Z6700,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3633,(R Z7578 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7744,(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),(R Z5175 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2053 u38 38),Z6032,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2969,(R Z6858 u44 44),Z2969,Z2969⟩⟩,⟨⟨Z275,(R Z4584 u124 124),Z275,Z275⟩,⟨Z1317,Z5585,Z1317,Z1317⟩,⟨Z2302,(R Z6228 u82 82),Z2302,Z2302⟩,⟨Z3217,Z7106,Z3217,Z3217⟩⟩,⟨⟨Z484,(R (R Z4870 u38 38) u102 102),Z484,Z484⟩,⟨Z1506,(R Z5750 u124 124),Z1506,Z1506⟩,⟨(R Z2501 u104 104),(R Z6575 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3420,(R (R Z7247 u82 82) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R Z5830 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2727 113),Z6733,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,(R Z7637 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R Z7776 u104 104),(R u1 Z101 1)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R (R Z5473 u38 38) u102 102),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨(R Z2130 u106 106),(R Z6104 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3016 u106 106),Z6883,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4652 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u83 Z1376 83),(R Z5661 u124 124),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2343,Z6428,Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z7127 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4898,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6612 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z7271 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),(R Z5053 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1859,Z5854,Z1859,Z1859⟩,⟨Z2781,(R Z6756 u82 82),Z2781,Z2781⟩,⟨Z3710,(R Z7660 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4140,Z7814,(R u20 Z160 20)⟩,⟨Z1262,Z5534,Z1262,Z1262⟩,⟨(R Z2159 u44 44),Z6156,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6975 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4747 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1406,Z5706,Z1406,Z1406⟩,⟨(R Z2370 u38 38),Z6492,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3271 63),Z7162,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4968 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5793 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6659,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7424,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),Z5128,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),Z5930,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6817,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,(R Z7681 u44 44),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7721 u94 94),(R u65 Z23 65)⟩,⟨(R (R u83 (R Z967 u81 81) 83) u84 84),(R (R Z5157 u38 38) u102 102),(R (R u83 (R Z967 u81 81) 83) u84 84),(R (R u83 (R Z967 u81 81) 83) u84 84)⟩,⟨Z2035,(R Z6004 u104 104),Z2035,Z2035⟩,⟨(R u113 Z2940 113),Z6839,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4516,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,(R Z5559 u106 106),Z1297,Z1297⟩,⟨Z2240,(R Z6203 u82 82),Z2240,Z2240⟩,⟨Z3195,(R Z7049 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4840 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R Z5730 u124 124),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6543 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R (R Z7233 u44 44) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z704,(R Z5009 u76 76),Z704,Z704⟩,⟨Z1789,(R (R Z5813 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u52 Z2664 52),(R Z6714 u82 82),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3641,(R Z7590 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7750 u104 104),(R u1 Z43 1)⟩,⟨(R Z1075 u81 81),Z5183,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2084,Z6063,Z2084,Z2084⟩,⟨Z2981,(R Z6863 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5608 u38 38) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2318,Z6311,Z2318,Z2318⟩,⟨(R Z3226 u94 94),(R Z7111 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4874 u38 38) u102 102) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1513,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1513,Z1513⟩,⟨(R Z2505 u104 104),(R Z6583 u44 44),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3437,(R (R Z7252 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z733 15),(R Z5032 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u52 Z1821 52),Z5836,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2739 113),Z6738,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3690,(R Z7642 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3886,Z7785,(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1174 83),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2135,Z6131,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6894 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,Z5671,Z1394,Z1394⟩,⟨Z2348,Z6443,Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z7133,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4907 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,(R Z5773 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6628,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R (R Z7276 u82 82) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z752 79),Z5104,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1868 u116 116),Z5863,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u86 Z2792 86),(R Z6762 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3719,Z7665,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4156 u38 38) u102 102),(R Z7822 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1273,(R Z5540 u124 124),Z1273,Z1273⟩,⟨Z2204,Z6168,Z2204,Z2204⟩,⟨(R u63 Z3136 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4756,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1410,(R Z5710 u106 106),Z1410,Z1410⟩,⟨Z2384,(R Z6503 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z7190 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4975 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1734 u38 38),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6669,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3601,Z7430,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z5959,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6821,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R (R Z7690 u94 94) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R Z7704 u94 94),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R Z5141 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2002,Z5982,Z2002,Z2002⟩,⟨(R u52 Z2865 52),Z6827,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4336 u38 38) u102 102),(R Z7832 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1286 u81 81),Z5547,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2217,(R Z6184 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R (R Z7017 u44 44) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4767,Z406,Z406⟩,⟨Z1421,(R (R Z5717 u38 38) u102 102),Z1421,Z1421⟩,⟨(R Z2398 u102 102),(R Z6512 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3300 127),(R Z7198 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z669,(R (R (R Z4982 u38 38) u76 76) u102 102),Z669,Z669⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5802 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),(R Z6683 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z7462,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7729 u94 94),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z990 20) 52),(R (R Z5162 u38 38) u102 102),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z2040,Z6015,Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6847,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,(R (R Z4553 u38 38) u102 102),Z249,Z249⟩,⟨Z1302,Z5572,Z1302,Z1302⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6211 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3200,(R Z7075 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z459,Z4858,Z459,Z459⟩,⟨(R Z1495 u94 94),(R (R Z5736 u106 106) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2477 u44 44),(R Z6552 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3380,(R (R Z7239 u82 82) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z715,(R Z5016 u76 76),Z715,Z715⟩,⟨Z1800,(R Z5818 u106 106),Z1800,Z1800⟩,⟨Z2700,Z6723,Z2700,Z2700⟩,⟨Z3649,(R Z7617 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7758,(R u65 Z65 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5191,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2104,(R Z6083 u44 44),Z2104,Z2104⟩,⟨Z2990,(R Z6869 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4608 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R (R Z5624 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2329,Z6348,Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z7117,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,Z4880,Z512,Z512⟩,⟨(R Z1526 u22 22),(R (R (R Z5759 u38 38) u102 102) u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2521 49),Z6599,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3458,(R Z7259 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R Z5042 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u52 Z1830 52),(R (R Z5845 u106 106) u124 124),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2753,Z6746,Z2753,Z2753⟩,⟨Z3697,(R Z7647 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),(R Z7799 u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5522,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2145,Z6140,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6911 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4724 u124 124),Z349,Z349⟩,⟨(R u20 Z1399 20),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2355,Z6455,Z2355,Z2355⟩,⟨(R u127 Z3263 127),(R Z7152 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4916 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1655 u94 94),(R Z5786 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6639 u104 104),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3539,(R Z7282 u82 82),Z3539,Z3539⟩⟩,⟨⟨Z758,Z5110,Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z5869 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),Z6787,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3739,(R Z7672 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R (R Z7712 u94 94) u104 104),(R u1 Z8 1)⟩,⟨(R Z889 u22 22),Z5147,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2019,Z5991,Z2019,Z2019⟩,⟨(R u88 Z2900 88),(R Z6831 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z213 1),Z4409,(R Z7845 u44 44),(R u1 Z213 1)⟩,⟨Z1290,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1290,Z1290⟩,⟨Z2224,(R Z6194 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4816,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5721 u38 38) u102 102),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6527 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R (R Z7222 u44 44) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z688,(R (R (R Z4993 u38 38) u76 76) u102 102),Z688,Z688⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5806 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u52 Z2653 52),Z6695,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3619,(R Z7571 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7740,(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z5168,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2050,Z6027,Z2050,Z2050⟩,⟨Z2961,Z6854,Z2961,Z2961⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4568,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1306,Z5580,Z1306,Z1306⟩,⟨Z2295,(R Z6219 u82 82),Z2295,Z2295⟩,⟨Z3211,Z7097,Z3211,Z3211⟩⟩,⟨⟨Z475,(R Z4866 u124 124),Z475,Z475⟩,⟨Z1501,Z5747,Z1501,Z1501⟩,⟨Z2493,Z6567,Z2493,Z2493⟩,⟨Z3412,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1812,Z5824,Z1812,Z1812⟩,⟨(R u49 Z2712 49),Z6729,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3665,(R Z7633 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3878,Z7768,(R Z87 u82 82)⟩,⟨(R u88 (R u83 Z1156 83) 88),Z5427,(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2109,Z6100,Z2109,Z2109⟩,⟨(R Z3013 u124 124),(R Z6874 u44 44),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4620 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,(R (R Z5654 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2340,Z6412,Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4886 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5766 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6607,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R (R Z7265 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R Z5050 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1846,(R Z5851 u106 106),Z1846,Z1846⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6753 u82 82) u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3704,(R Z7653 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7807,(R u20 Z149 20)⟩,⟨Z1257,Z5531,Z1257,Z1257⟩,⟨Z2155,(R Z6151 u44 44),Z2155,Z2155⟩,⟨(R u52 Z3073 52),Z6972,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z366,(R (R (R Z4742 u38 38) u76 76) u102 102),Z366,Z366⟩,⟨(R u20 Z1403 20),Z5698,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2364,(R Z6474 u44 44),Z2364,Z2364⟩,⟨(R u63 Z3268 63),(R Z7157 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4952 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5790 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6652 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3559,(R Z7289 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5118 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5911 u94 94),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6811 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3747,Z7677,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R (R Z7717 u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R (R u83 (R Z964 u81 81) 83) u84 84),Z5153,(R (R u83 (R Z964 u81 81) 83) u84 84),(R (R u83 (R Z964 u81 81) 83) u84 84)⟩,⟨(R Z2027 u104 104),Z5999,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6835 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4444 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,(R (R Z5556 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2236,(R Z6199 u82 82),Z2236,Z2236⟩,⟨Z3177,(R (R Z7046 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,Z5726,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6536,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7228 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z694,(R (R Z5005 u76 76) u106 106),Z694,Z694⟩,⟨Z1786,(R (R Z5810 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u52 Z2658 52),Z6711,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3635,(R (R Z7581 u94 94) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7747,(R u1 Z40 1)⟩,⟨(R u86 Z1053 86),(R (R Z5176 u106 106) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2054 u38 38),(R Z6035 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2971,Z6859,Z2971,Z2971⟩⟩,⟨⟨(R u86 Z276 86),Z4588,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1318,(R (R Z5599 u38 38) u102 102),Z1318,Z1318⟩,⟨Z2303,(R Z6230 u82 82),Z2303,Z2303⟩,⟨Z3220,(R Z7107 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z491,(R (R Z4871 u38 38) u102 102),Z491,Z491⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨(R Z2502 u104 104),(R Z6576 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3432,(R Z7248 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z5833 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z6735,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,(R (R Z7638 u44 44) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R (R Z7777 u44 44) u104 104),(R u1 Z103 1)⟩,⟨(R u88 (R u83 Z1162 83) 88),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨(R Z2131 u106 106),Z6112,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6884 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4656 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u83 Z1381 83),Z5662,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2344,(R Z6431 u44 44),Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z7130 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4899 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6615,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R (R Z7272 u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5054 u76 76) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5855 u124 124),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u86 Z2783 86),(R (R Z6757 u82 82) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3715,Z7661,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4152,(R (R Z7818 u44 44) u104 104),(R u20 Z161 20)⟩,⟨Z1264,(R Z5535 u106 106),Z1264,Z1264⟩,⟨(R Z2162 u44 44),Z6163,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,(R Z6977 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R Z378 u24 24),(R Z4748 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1407,(R Z5707 u124 124),Z1407,Z1407⟩,⟨(R Z2372 u38 38),(R Z6495 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3272 63),(R Z7166 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4969 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6660,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,Z7426,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5129 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),Z5951,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6818 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,Z7683,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R Z7722 u94 94),(R u65 Z24 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2036,Z6007,Z2036,Z2036⟩,⟨(R u113 Z2943 113),(R Z6841 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4517 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R Z5567 u106 106),Z1298,Z1298⟩,⟨Z2241,(R Z6204 u82 82),Z2241,Z2241⟩,⟨Z3196,(R Z7051 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),Z4848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5732 u106 106),Z1491,Z1491⟩,⟨Z2454,(R Z6544 u104 104),Z2454,Z2454⟩,⟨Z3372,(R Z7234 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z706,(R (R Z5010 u76 76) u124 124),Z706,Z706⟩,⟨Z1796,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1796,Z1796⟩,⟨(R u52 (R u20 Z2665 20) 52),Z6719,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3642,(R Z7592 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7752 u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5184,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2086,Z6067,Z2086,Z2086⟩,⟨Z2984,(R (R Z6864 u44 44) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4600 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5618 u38 38) u102 102) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2319,Z6312,Z2319,Z2319⟩,⟨(R Z3227 u94 94),Z7112,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4875 u38 38) u102 102),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1516,(R (R Z5755 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z6584 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3439,(R Z7253 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z734 15),(R Z5033 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1822,(R Z5838 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6740,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3691,Z7643,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,Z7786,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5499,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2141,Z6132,Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z6905 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4697,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1395,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1395,Z1395⟩,⟨Z2349,Z6444,Z2349,Z2349⟩,⟨(R u127 Z3257 127),Z7136,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z4909 u76 76),Z579,Z579⟩,⟨(R Z1630 u24 24),Z5779,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6631 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3517,(R (R Z7277 u82 82) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),Z5105,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5864 u124 124),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u86 Z2794 86),(R Z6763 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3722,(R Z7667 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4164 u106 106),(R (R Z7823 u44 44) u104 104),(R Z189 u76 76)⟩,⟨Z1274,Z5541,Z1274,Z1274⟩,⟨(R Z2210 u44 44),(R Z6174 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3138 63),(R Z6994 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4757,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1411 20),Z5712,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2390,(R Z6504 u94 94),Z2390,Z2390⟩,⟨(R u127 Z3293 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4976 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z6671,Z2594,Z2594⟩,⟨Z3602,Z7432,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z787 79),(R Z5136 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6822 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,(R (R Z7692 u44 44) u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R (R Z7705 u94 94) u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5144,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2003,Z5984,Z2003,Z2003⟩,⟨(R u52 Z2871 52),Z6828,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z194,(R Z4344 u106 106),(R Z7833 u44 44),Z194⟩,⟨(R Z1287 u81 81),Z5548,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2218,(R Z6186 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3154 127),(R Z7018 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4804 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5718 u38 38) u102 102) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6515 u44 44) u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3316 u124 124),(R Z7215 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z671,(R Z4986 u76 76),Z671,Z671⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5803 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z6684 u44 44),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3616,(R Z7473 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R Z7732 u94 94),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z991 u19 19) 20) u24 24),(R (R (R Z5163 u38 38) u102 102) u124 124),(R (R u20 (R Z991 u19 19) 20) u24 24),(R (R u20 (R Z991 u19 19) 20) u24 24)⟩,⟨Z2047,Z6016,Z2047,Z2047⟩,⟨(R u113 Z2955 113),(R Z6849 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4556 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1303,Z5574,Z1303,Z1303⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6212 u82 82),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3201,Z7081,Z3201,Z3201⟩⟩,⟨⟨Z463,(R (R Z4859 u38 38) u102 102),Z463,Z463⟩,⟨(R Z1496 u94 94),(R Z5737 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2478,Z6555,Z2478,Z2478⟩,⟨Z3393,(R (R Z7240 u82 82) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5019 u76 76) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1808,(R Z5819 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R Z6724 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3651,Z7619,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7759 u44 44),(R u65 Z66 65)⟩,⟨Z1129,(R Z5192 u124 124),Z1129,Z1129⟩,⟨Z2105,(R Z6084 u44 44),Z2105,Z2105⟩,⟨Z2998,Z6870,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4611 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,Z5643,Z1364,Z1364⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z7118 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4881 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5760 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6600,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7260 u44 44) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R Z5047 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1831,(R Z5847 u106 106),Z1831,Z1831⟩,⟨(R Z2774 u38 38),Z6747,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3699,Z7648,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4072 u76 76),(R Z7802 u104 104),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5523 u38 38) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2146,(R Z6143 u104 104),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4733 u76 76),Z353,Z353⟩,⟨Z1400,(R (R Z5679 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2358,Z6464,Z2358,Z2358⟩,⟨Z3264,(R (R Z7153 u44 44) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z590 u44 44),(R Z4917 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5787,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6640 u104 104),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3542,(R (R Z7283 u44 44) u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z759 15),Z5111,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5870,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),Z6789,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3741,(R Z7673 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R (R (R Z7713 u44 44) u94 94) u104 104),(R u1 Z9 1)⟩,⟨(R u83 Z960 83),(R (R Z5148 u38 38) u102 102),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2022,Z5992,Z2022,Z2022⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6832 u94 94) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z4411,Z7851,(R u65 Z221 65)⟩,⟨Z1291,(R (R Z5553 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2229,(R Z6195 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z7043 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4817 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5722 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6531 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7223 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z5001 u76 76),Z689,Z689⟩,⟨Z1765,(R (R Z5807 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6696,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3620,(R Z7573 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R Z7741 u104 104),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),Z5169,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2051 u38 38),Z6028,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4572,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1307,Z5581,Z1307,Z1307⟩,⟨Z2300,(R Z6220 u82 82),Z2300,Z2300⟩,⟨Z3214,(R Z7100 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z478,(R (R Z4868 u38 38) u102 102),Z478,Z478⟩,⟨Z1503,(R Z5748 u124 124),Z1503,Z1503⟩,⟨Z2496,Z6568,Z2496,Z2496⟩,⟨Z3417,(R (R Z7244 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1813,(R Z5826 u124 124),Z1813,Z1813⟩,⟨(R u49 Z2717 49),Z6730,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3668,(R Z7635 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7769 u104 104),Z88⟩,⟨(R u88 Z1158 88),Z5428,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,(R Z6102 u82 82),Z2121,Z2121⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6876 u44 44),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4624 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,Z5659,Z1371,Z1371⟩,⟨Z2341,Z6420,Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z7124 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4894,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5767,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R Z7267 u44 44) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),(R Z5051 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,(R (R Z5852 u106 106) u124 124),Z1848,Z1848⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6754 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3706,Z7654,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4096 u76 76) u106 106),(R Z7811 u44 44),(R u20 Z158 20)⟩,⟨Z1259,Z5532,Z1259,Z1259⟩,⟨Z2156,(R Z6152 u44 44),Z2156,Z2156⟩,⟨(R u52 Z3082 52),Z6973,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4743 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1404,(R Z5700 u124 124),Z1404,Z1404⟩,⟨Z2367,(R Z6476 u44 44),Z2367,Z2367⟩,⟨(R u63 Z3269 63),(R Z7158 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6655 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3560,(R Z7292 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z763 15),Z5122,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z5915,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6813 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3749,(R Z7678 u44 44),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R (R Z7718 u44 44) u94 94),(R u65 Z20 65)⟩,⟨(R (R u83 (R Z965 u81 81) 83) u84 84),Z5154,(R (R u83 (R Z965 u81 81) 83) u84 84),(R (R u83 (R Z965 u81 81) 83) u84 84)⟩,⟨(R Z2028 u104 104),Z6000,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6837 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1295,Z1295⟩,⟨Z2237,(R Z6200 u82 82),Z2237,Z2237⟩,⟨Z3189,(R Z7047 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z441 65),Z4825,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,Z5728,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6539,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R (R Z7231 u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z5007 u76 76),Z695,Z695⟩,⟨Z1787,(R (R Z5811 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u52 Z2661 52),Z6712,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3637,(R (R Z7583 u44 44) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R Z7748 u104 104),(R u1 Z41 1)⟩,⟨(R u86 Z1057 86),(R Z5177 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2055,(R Z6036 u82 82),Z2055,Z2055⟩,⟨Z2977,Z6861,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4592 u38 38) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1324,Z5603,Z1324,Z1324⟩,⟨Z2304,(R Z6231 u82 82),Z2304,Z2304⟩,⟨Z3224,Z7108,Z3224,Z3224⟩⟩,⟨⟨Z502,(R (R Z4872 u38 38) u102 102),Z502,Z502⟩,⟨Z1510,(R Z5752 u124 124),Z1510,Z1510⟩,⟨Z2503,Z6579,Z2503,Z2503⟩,⟨Z3433,(R (R Z7250 u82 82) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,Z5834,Z1818,Z1818⟩,⟨(R u113 Z2732 113),Z6736,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3688,(R Z7639 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7780 u104 104),(R u65 Z115 65)⟩,⟨(R u83 Z1167 83),(R (R Z5477 u38 38) u102 102),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R Z2133 u106 106),Z6120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,Z6889,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),(R Z4660 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u83 Z1382 83),(R (R Z5663 u38 38) u102 102),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2345,(R Z6432 u44 44),Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7131,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4900,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z5771 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6616,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5093 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1866 u104 104),Z5856,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u86 Z2788 86),(R Z6758 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3716,(R Z7662 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4153 u38 38) u102 102),(R Z7819 u104 104),Z174⟩,⟨Z1265,Z5538,Z1265,Z1265⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6978,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4749 u76 76) u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u20 Z1408 20),(R (R Z5708 u38 38) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2377,(R Z6496 u94 94),Z2377,Z2377⟩,⟨(R u63 Z3273 63),Z7169,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R Z5795 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6667,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,(R Z7427 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),(R Z5131 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5955,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6819,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,Z7684,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7723 u44 44) u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z984 20),(R (R Z5159 u38 38) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2037,Z6008,Z2037,Z2037⟩,⟨(R u113 Z2946 113),Z6842,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4519 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R Z5568 u106 106),Z1299,Z1299⟩,⟨Z2273,(R (R Z6207 u82 82) u104 104),Z2273,Z2273⟩,⟨Z3197,(R Z7052 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4850 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R Z5733 u106 106),Z1492,Z1492⟩,⟨Z2469,Z6547,Z2469,Z2469⟩,⟨Z3375,(R Z7236 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z708,(R Z5011 u76 76),Z708,Z708⟩,⟨Z1797,(R (R Z5815 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z6720 u94 94),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3644,Z7593,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7753 u104 104),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5186,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2090,Z6071,Z2090,Z2090⟩,⟨Z2986,(R Z6865 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4601 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1337 u94 94),(R (R Z5621 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2326,(R Z6323 u104 104),Z2326,Z2326⟩,⟨(R Z3228 u94 94),(R Z7113 u44 44),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4876 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1519,(R (R Z5756 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u49 Z2514 49),Z6587,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z7255 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5034 u76 76) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u52 Z1824 52),(R Z5839 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2744 113),(R Z6741 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3692,Z7644,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z4016 u38 38) u102 102),Z7792,(R u83 (R u65 Z126 65) 83)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5510,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2142,Z6135,Z2142,Z2142⟩,⟨(R u63 Z3036 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4699,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1396 20),(R (R Z5674 u38 38) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2351,Z6448,Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z7138 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,(R Z4910 u76 76),Z586,Z586⟩,⟨(R Z1631 u24 24),Z5780,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6632 u104 104),Z2541,Z2541⟩,⟨Z3521,(R (R Z7278 u44 44) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5106 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5865,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u86 Z2797 86),Z6781,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3724,(R (R Z7668 u44 44) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4168,(R (R Z7826 u44 44) u104 104),(R Z190 u84 84)⟩,⟨(R Z1282 u81 81),(R (R Z5542 u38 38) u102 102),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2211 u44 44),(R Z6175 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6996 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4759 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1412 20),Z5713,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6507 u94 94) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3294 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4977 u76 76) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1736,Z1736⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6672,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3604,(R Z7446 u104 104),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z788 79),Z5137,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R Z5962 u82 82),Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6823,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,(R Z7693 u94 94),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R (R Z7707 u44 44) u94 94),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5145,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R Z5987 u94 94),Z2015,Z2015⟩,⟨(R Z2883 u24 24),(R Z6829 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z4384,(R Z7836 u44 44),(R u1 Z200 1)⟩,⟨Z1288,Z5550,Z1288,Z1288⟩,⟨Z2219,(R (R Z6191 u82 82) u94 94),Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R Z7040 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4814,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5719 u38 38) u102 102),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6516 u44 44) u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3317,(R (R Z7216 u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z676,(R (R Z4989 u76 76) u124 124),Z676,Z676⟩,⟨(R Z1761 u102 102),(R (R Z5804 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z6687 u44 44),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3617,Z7477,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3832,(R Z7734 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,(R (R Z5164 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2048,Z6023,Z2048,Z2048⟩,⟨(R u113 Z2956 113),Z6850,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4560,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1304,Z5576,Z1304,Z1304⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6215 u44 44) u82 82),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3208,Z7095,Z3208,Z3208⟩⟩,⟨⟨Z471,(R Z4861 u106 106),Z471,Z471⟩,⟨(R Z1497 u94 94),Z5738,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u44 44),Z6556,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3395,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z719,(R (R (R Z5021 u38 38) u76 76) u102 102),Z719,Z719⟩,⟨Z1809,(R Z5820 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6726 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R Z7626 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7762 u44 44),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z5420,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,Z6088,Z2107,Z2107⟩,⟨Z3009,Z6872,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4612 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1366 u19 19),Z5644,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2338,(R Z6408 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4884 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5761 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6603 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R Z7263 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),(R Z5048 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u52 Z1834 52),(R (R Z5848 u106 106) u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2775 u22 22),(R Z6751 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3701,Z7650,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,(R Z4080 u76 76),Z7804,Z141⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5528,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2153,(R Z6144 u104 104),Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z6916 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R Z4737 u76 76),Z354,Z354⟩,⟨Z1401,(R Z5692 u106 106),Z1401,Z1401⟩,⟨Z2360,(R Z6466 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R Z7154 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4918 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5788 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6647 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R (R Z7285 u44 44) u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),Z5112,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),Z5882,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2820 63),Z6806,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3745,Z7674,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R (R Z7714 u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R u83 Z961 83),Z5149,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R Z2024 u104 104),Z5995,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R Z6833 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z4428,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,(R (R Z5554 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2230,(R Z6196 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R Z7044 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4819 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R (R (R Z5723 u38 38) u102 102) u124 124),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6532 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7226 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z690,(R (R (R Z5003 u38 38) u76 76) u102 102),Z690,Z690⟩,⟨Z1774,(R (R Z5808 u38 38) u102 102),Z1774,Z1774⟩,⟨(R u52 Z2655 52),Z6699,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3632,Z7577,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R Z7743 u44 44),(R u1 Z38 1)⟩,⟨(R u86 Z1051 86),(R Z5170 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2052 u38 38),Z6031,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2968,(R Z6856 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4576,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1308,Z5583,Z1308,Z1308⟩,⟨Z2301,(R Z6227 u82 82),Z2301,Z2301⟩,⟨Z3215,(R Z7102 u44 44),Z3215,Z3215⟩⟩,⟨⟨Z480,(R (R (R Z4869 u38 38) u102 102) u106 106),Z480,Z480⟩,⟨Z1504,Z5749,Z1504,Z1504⟩,⟨Z2499,Z6572,Z2499,Z2499⟩,⟨Z3418,(R (R Z7246 u82 82) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1814,Z5827,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6731 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,(R (R Z7636 u94 94) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7775,(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R (R Z5464 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R Z6103 u82 82),Z2122,Z2122⟩,⟨(R (R Z3015 u106 106) u124 124),Z6880,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4632,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u83 Z1375 83),Z5660,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2342,(R Z6423 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z7126 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4897,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5768 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6611 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7270 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5052 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1853,Z5853,Z1853,Z1853⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6755 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3708,(R Z7655 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,Z4136,Z7813,Z159⟩,⟨Z1260,(R (R Z5533 u38 38) u102 102),Z1260,Z1260⟩,⟨(R Z2157 u44 44),Z6155,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u52 Z3086 52),Z6974,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4744 u76 76) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u20 Z1405 20),Z5704,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2369 u38 38),Z6487,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3270 63),Z7159,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4966 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5792 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6656 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R Z7423 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z764 15),Z5127,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,Z5922,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6814,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R Z7680 u44 44),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7719 u94 94),(R u65 Z21 65)⟩,⟨(R (R u83 (R Z966 u81 81) 83) u84 84),Z5156,(R (R u83 (R Z966 u81 81) 83) u84 84),(R (R u83 (R Z966 u81 81) 83) u84 84)⟩,⟨Z2029,(R Z6003 u104 104),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6838 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4480 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,(R (R Z5558 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2238,(R Z6202 u82 82),Z2238,Z2238⟩,⟨Z3194,(R (R Z7048 u44 44) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4838,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z5729,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7232 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z5008 u76 76),Z702,Z702⟩,⟨Z1788,(R (R (R Z5812 u38 38) u102 102) u124 124),Z1788,Z1788⟩,⟨(R u52 (R u20 Z2662 20) 52),Z6713,(R u52 (R u20 Z2662 20) 52),(R u52 (R u20 Z2662 20) 52)⟩,⟨Z3639,(R Z7587 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7749 u44 44) u104 104),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),Z5178,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,Z6043,Z2083,Z2083⟩,⟨Z2978,Z6862,Z2978,Z2978⟩⟩,⟨⟨Z284,(R (R (R Z4593 u38 38) u102 102) u106 106),Z284,Z284⟩,⟨Z1330,(R Z5606 u124 124),Z1330,Z1330⟩,⟨Z2312,(R Z6232 u82 82),Z2312,Z2312⟩,⟨(R Z3225 u94 94),Z7110,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4873 u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1512,(R (R Z5753 u38 38) u102 102),Z1512,Z1512⟩,⟨(R Z2504 u104 104),Z6580,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3434,(R Z7251 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R Z5030 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1819,(R Z5835 u124 124),Z1819,Z1819⟩,⟨(R u113 Z2738 113),(R Z6737 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3689,(R Z7641 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7781 u104 104),(R u65 Z116 65)⟩,⟨(R u83 Z1168 83),(R (R Z5478 u38 38) u102 102),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R Z2134 u106 106),(R Z6128 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6890 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4676,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R Z5665 u106 106),Z1390,Z1390⟩,⟨Z2347,Z6436,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7132 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4901 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),(R (R Z5772 u106 106) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),Z6623,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R (R Z7274 u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),Z5103,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5857,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2790,(R (R Z6759 u44 44) u82 82),Z2790,Z2790⟩,⟨Z3718,Z7663,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4155 u38 38) u102 102),(R Z7821 u104 104),Z180⟩,⟨Z1268,Z5539,Z1268,Z1268⟩,⟨Z2203,Z6167,Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z6980,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4754,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1409 20),Z5709,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2378,(R Z6499 u94 94),Z2378,Z2378⟩,⟨(R u63 Z3274 63),Z7172,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4972 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1733 u38 38),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2575 113),Z6668,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3598,(R Z7429 u44 44),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z768 15),Z5134,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5956,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6820,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,(R Z7688 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R (R Z7725 u44 44) u94 94),(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z985 20) 52),(R (R Z5160 u38 38) u102 102),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z2038,(R Z6011 u44 44),Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R Z6843 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,(R (R Z4520 u38 38) u102 102),Z244,Z244⟩,⟨Z1300,(R Z5569 u106 106),Z1300,Z1300⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6208 u82 82) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3198,Z7070,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),Z4855,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5734 u106 106),Z1493,Z1493⟩,⟨(R Z2475 u44 44),Z6548,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3376,(R Z7237 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z710,(R (R (R Z5012 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨Z1798,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1798,Z1798⟩,⟨(R u52 (R u20 Z2667 20) 52),Z6721,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3645,Z7596,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7754 u44 44),(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),Z5187,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2095,(R Z6075 u104 104),Z2095,Z2095⟩,⟨Z2987,(R Z6867 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4604 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5622 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2327,(R Z6331 u44 44),Z2327,Z2327⟩,⟨(R Z3229 u94 94),Z7114,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z4877,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1521 u22 22),(R (R Z5757 u38 38) u102 102),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2518 49),Z6588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,(R Z7256 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5037 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1825,(R Z5842 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2745 113),Z6742,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3694,(R Z7645 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u106 106),(R Z7797 u104 104),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5519 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2143,Z6136,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4712,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1397,(R (R Z5676 u38 38) u102 102),Z1397,Z1397⟩,⟨Z2352,(R Z6450 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3260 127),Z7139,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4911 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u88 Z1649 88),(R Z5784 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u52 (R u49 Z2542 49) 52),(R (R Z6635 u44 44) u104 104),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3524,(R Z7279 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),(R Z5108 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z5866 u124 124),Z1871,Z1871⟩,⟨(R Z2800 u102 102),(R Z6782 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3733,(R Z7669 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4172,(R Z7828 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1283 u81 81),Z5543,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2212 u44 44),(R Z6176 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R Z7002 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4763,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1413,Z5714,Z1413,Z1413⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6508 u94 94) u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3298 127),(R Z7196 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4978 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6675 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7448 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z793 79),Z5138,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1980,(R Z5963 u82 82),Z1980,Z1980⟩,⟨Z2855,(R Z6824 u44 44),Z2855,Z2855⟩,⟨Z3765,(R Z7696 u94 94),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31927 ok31927)
