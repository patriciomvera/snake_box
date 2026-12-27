import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 131953073193006) (lf 12953329809) (lf 12953329809)) (node (lf 4899528773) (lf 882795691481792520) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 972878681561825336) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 13691543628) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027404) (lf 97865930522636) (lf 120960038027404) (lf 120960038027404)) (lf 16980599003)) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1004413776973873164) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 7969939277134040809492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847)) (node (node (lf 51131384569877) (lf 9298023790048298139676) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 1004421476776607804) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778331) (lf 8117414160427787976742) (lf 778331) (lf 778331)) (lf 3391803))) (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 119858981978166) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047159881) (lf 846777889042399240) (lf 7047159881) (lf 7047159881)) (node (lf 16846315699) (lf 115461338054716) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017453136398098436) (lf 16644595832) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1974465) (lf 16643981396) (lf 1974465) (lf 1974465)) (node (lf 7583948877) (lf 118756651761676) (lf 7583948877) (lf 7583948877)) (lf 16980598973)) (node (node (lf 10000416900) (lf 11677319192) (lf 10000416900) (lf 10000416900)) (node (lf 33539064487979) (lf 990873288258060308) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903762043081) (lf 93469494558756) (lf 136903762043081) (lf 136903762043081)) (lf 3326221)) (node (node (lf 121506840682645) (lf 864791188308672556) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 1004418178912763974) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 108863060230186) (lf 1892515) (lf 1892515)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 102265520603180) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 138550948364346) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 972886377069330440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 990899677141106756) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 864770297587662864) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 107764958093380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 747678908983590932) (lf 133605361377491) (lf 133605361377491)) (lf 2105595)) (node (node (lf 31337759301641) (lf 918844280247222296) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 12819136548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 8117414159328276348964) (lf 121510733373595) (lf 121510733373595)) (lf 3408159)) (node (node (lf 270351) (lf 1135012667535654956) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 115455701016658) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 103366038880306) (lf 7047274567) (lf 7047274567)) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 1135007172595253302) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 918844280784126024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755211) (lf 666609717644263436) (lf 6241755211) (lf 6241755211)) (lf 16712130745)) (node (node (lf 1140957193) (lf 900799095949033488) (lf 1140957193) (lf 1140957193)) (node (lf 65424633258023) (lf 118753631862792) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133264076821) (lf 8117396136133673811988) (lf 51133264076821) (lf 51133264076821)) (lf 8658067577)) (node (node (lf 6107144219) (lf 1117024657037197336) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 1004421476105519154) (lf 4362575901) (lf 4362575901)) (node (lf 68725718556749) (lf 118758262374436) (lf 68725718556749) (lf 68725718556749)) (lf 3359023)) (node (node (lf 1564827) (lf 688172) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 846753699786227720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 7969840217733447778360) (lf 16040943787) (lf 16040943787)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 105565330604086) (lf 319523) (lf 319523)) (node (lf 5973286983) (lf 11006148616) (lf 5973286983) (lf 5973286983)) (node (lf 7584211049) (lf 7305793462074738245692) (lf 7584211049) (lf 7584211049))) (node (node (lf 7453250302387237781643) (lf 1335380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 981897974504915022) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 7453313345080875483148) (lf 5302214727) (lf 5302214727)) (lf 16846250203)) (node (node (lf 7748434236364146507923) (lf 900805692213133336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1004423672578670604) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 8117540251321749930004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 918820091528314908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 14966816828) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 111061815083046) (lf 1827031) (lf 1827031)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 89620666875928) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7527136375461634375738) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 101162049536008) (lf 119310502125765) (lf 119310502125765)) (node (lf 138555110080740) (lf 120958896275516) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 86321394720901) (lf 79167790186512) (lf 86321394720901) (lf 86321394720901)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 7583948817) (lf 6567779561946705330196) (lf 7583948817) (lf 7583948817)) (lf 16980353213)) (node (node (lf 3691192343) (lf 1116992771199516696) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 14966489108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006221000) (lf 801730900605157412) (lf 136354006221000) (lf 136354006221000)) (lf 3277077)) (node (node (lf 103914386137229) (lf 900822184887795756) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 13288333382) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 11409358890) (lf 1990819) (lf 1990819)) (lf 3227975))) (node (node (node (lf 1543577607) (lf 117658683621420) (lf 1543577607) (lf 1543577607)) (node (lf 32438747504683) (lf 112163071557696) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 990907372917112840) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781975) (lf 972886378143219782) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 981863889644126224) (lf 9731956875) (lf 9731956875)) (node (lf 4094058533) (lf 105013292728328) (lf 4094058533) (lf 4094058533)) (node (lf 1089990970954113218) (lf 7231925398996240449556) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2105535)) (node (node (lf 48932092846101) (lf 963882476215304216) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 12819152934) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 7748515306650433257508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173)) (node (node (lf 778267) (lf 981894675969933356) (lf 778267) (lf 778267)) (node (lf 97926681079912863791333380) (lf 14497079384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 107764085456946) (lf 16040911015) (lf 16040911015)) (lf 3424599))) (node (node (node (lf 9740205143287027277830) (lf 1135009371618508858) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124849165) (lf 963880277192114248) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688525) (lf 7231862344203410636812) (lf 51132458688525) (lf 51132458688525)) (lf 16711884985)) (node (node (lf 10805715085) (lf 918813494458548240) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 6980100104) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544200349672429617172) (lf 7969840197942238478356) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 8658034753)) (node (node (lf 10537361547) (lf 10469343260) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 882806688410271800) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788973043788) (lf 6936741474914936373286) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3506479)) (node (node (lf 1826967) (lf 14630469676) (lf 1826967) (lf 1826967)) (node (lf 127007486189767) (lf 9395339272) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126030764498567338) (lf 7305793459875714990136) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 900819986669961270) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 93465468026888) (lf 48933166964745) (lf 48933166964745)) (node (lf 7718199347) (lf 8117450201319434911804) (lf 7718199347) (lf 7718199347))) (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 131955220676686) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 8117414146134136815628) (lf 131405532717199) (lf 131405532717199)) (lf 2072701)) (node (node (lf 1946361877) (lf 100059182366744) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023577) (lf 14966423564) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106603545) (lf 120956211920916) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 86322065875085) (lf 117658213859356) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 1004421477313478724) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 6936777505910978658346) (lf 876647) (lf 876647)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 1335320) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 109963645616186) (lf 15503581351) (lf 15503581351)) (node (lf 118760746303684) (lf 972880879511109640) (lf 118760746303684) (lf 118760746303684)) (node (lf 16913416420) (lf 8117477227315245695044) (lf 16913416420) (lf 16913416420))) (node (node (lf 702640716170477700) (lf 9663873040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 138553095848026) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583899665) (lf 7969732111551181389844) (lf 7583899665) (lf 7583899665)) (lf 1056863)) (node (node (lf 5838921751) (lf 12482723864) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 882810541331480612) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 7453313358275015016484) (lf 51133398278219) (lf 51133398278219)) (lf 3490073)) (node (node (lf 6936696433977169445004) (lf 1135009369000722476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 13557555274) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258149) (lf 7453313365971596410930) (lf 7047258149) (lf 7047258149)) (lf 3195211))) (node (node (node (lf 11208351879) (lf 131952334995500) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 963875879145603136) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509461643) (lf 14496235528) (lf 129206509461643) (lf 129206509461643)) (node (lf 2039929) (lf 13556842570) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 8043564121643404345360) (lf 11745222795) (lf 11745222795)) (node (lf 4094107669) (lf 122607492284424) (lf 4094107669) (lf 4094107669)) (node (lf 8929206034056095482002) (lf 8117369114535909539860) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056383)) (node (node (lf 84628054252200188107210772) (lf 688152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 12819185706) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 107763145932836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559)) (node (node (lf 86441664369572614215221262) (lf 112155823800364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 112713432342661) (lf 14764728412) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 972875383026942002) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 5033271307) (lf 12885450816) (lf 5033271307) (lf 5033271307)) (node (lf 1351112876580175884) (lf 131954818023496) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 51132458639373) (lf 6567788564747913576460) (lf 51132458639373) (lf 51132458639373)) (lf 8389615731)) (node (node (lf 5570207763) (lf 7896134284241535614992) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 860268902083624972) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 7748515297854340235284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249050817)) (node (node (lf 14698111123) (lf 7084369465202851627036) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1004413779926663224) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 7969795171841569341478) (lf 139103053766813) (lf 139103053766813)) (lf 3424565)) (node (node (lf 2214830105) (lf 100067235512366) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 846758097832804360) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 882806689014251576) (lf 7449731119) (lf 7449731119)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 89619861700624) (lf 1204363) (lf 1204363)) (node (lf 3020201989) (lf 9150503894947532996662) (lf 3020201989) (lf 3020201989)) (node (lf 4899512329) (lf 891810587452260360) (lf 4899512329) (lf 4899512329)) (node (lf 1990835) (lf 891816087292264508) (lf 1990835) (lf 1990835))) (node (node (lf 80999653353768227677749252) (lf 16107044899) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1974447) (lf 14362001492) (lf 1974447) (lf 1974447)) (node (lf 1071978770998050958) (lf 108861046964236) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 14020102025499227422780)) (node (node (lf 83418980732527781374738436) (lf 5637505048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 909832138022010900) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 91270471270436) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 121506572230797) (lf 138548935098396) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 13154902084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 846770195413827626) (lf 1990885) (lf 1990885)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 864780749122306076) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 12482936890) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 891820483057057800) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147447) (lf 115461874925636) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 702640712344371216) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 837769598262853778) (lf 105014769737770) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834460741651) (lf 6567788569145960087572) (lf 47834460741651) (lf 47834460741651)) (lf 974959)) (node (node (lf 14429642887) (lf 105558753935384) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1004418176631062564) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 828752498369429540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473693)) (node (node (lf 8117414155484147122316) (lf 963875879145439276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 1004421478253002834) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 101167015591986) (lf 15369543845) (lf 15369543845)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 119859653066816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058123378647646346) (lf 6124985642184786214924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872528070710259286072) (lf 14496366680) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892968591) (lf 9150422809263519252496) (lf 13892968591) (lf 13892968591)) (node (lf 1387141674337337364) (lf 107758515421192) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 51132995625029) (lf 7231952420594004721684) (lf 51132995625029) (lf 51132995625029)) (lf 1958111)) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1004406082942500914) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294557) (lf 7969939285930133831716) (lf 51133398294557) (lf 51133398294557)) (lf 3375405)) (node (node (lf 1564833) (lf 1135019264605519916) (lf 1564833) (lf 1564833)) (node (lf 8412634141899923931268) (lf 1826920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860044872) (lf 11946229810) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178857))) (node (node (node (lf 10403029131) (lf 13423108168) (lf 10403029131) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 963882476215369804) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 8117333081340843999244) (lf 121509793800333) (lf 121509793800333)) (lf 8255266875)) (node (node (lf 10403094675) (lf 117657408552976) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 860285394758287372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 107762072190996) (lf 135804250415303) (lf 135804250415303)) (lf 1157563659344281792)) (node (node (lf 1286173) (lf 7379562406379015110684) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 12819300408) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297944732) (lf 101166210285606) (lf 138553297944732) (lf 138553297944732)) (lf 3424567)) (node (node (lf 4362346521) (lf 112161863598126) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 990873288056143880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 111063023042616) (lf 16175194287) (lf 16175194287)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 105563922071696) (lf 136351119769646) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933166964805) (lf 891802890870751240) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040714415) (lf 118759604551736) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 13691805772) (lf 11476885643) (lf 11476885643)) (node (lf 11745452175) (lf 131955086458956) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 6936804511016068513804) (lf 990904631520952460) (lf 990904631520952460)) (lf 16980598971)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 1004418175020449804) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 8117513229723985657876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3285391)) (node (node (lf 51131384569869) (lf 900805693018800156) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 103361073111100) (lf 138551150198940) (lf 138551150198940)) (node (lf 778327) (lf 103365233573926) (lf 778327) (lf 778327)) (lf 3440955))) (node (node (node (lf 872488965) (lf 1116982327450206224) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 882806686598234120) (lf 5973286921) (lf 5973286921)) (node (lf 16309182643) (lf 8117540273311982485564) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 1135039058432458864) (lf 86321394720907) (lf 86321394720907)) (node (lf 1974417) (lf 16912449620) (lf 1974417) (lf 1974417)) (node (lf 5302231057) (lf 120955675049996) (lf 5302231057) (lf 5302231057)) (lf 17249050845)) (node (node (lf 85771907383428) (lf 864791188308672536) (lf 85771907383428) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 1004423673115541524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354006221000) (lf 6789203550022498926628) (lf 136354006221000) (lf 136354006221000)) (lf 3457297)) (node (node (lf 103914654638221) (lf 12214255660) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559225) (lf 972886377539240006) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 115460130095146) (lf 1990891) (lf 1990891)) (lf 3342661))) (node (node (node (lf 882795696851353733) (lf 105564055535660) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1515685) (lf 7527172407557188288576) (lf 1515685) (lf 1515685)) (node (lf 120410416455883) (lf 108858631045128) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 120959433146436) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239499) (lf 900799095143497744) (lf 3154239499) (lf 3154239499)) (node (lf 4094107699) (lf 12818645087) (lf 4094107699) (lf 4094107699)) (node (lf 120410953375891) (lf 91269397528596) (lf 120410953375891) (lf 120410953375891)) (lf 2105591)) (node (node (lf 48929945346057) (lf 109956800512024) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 11006631972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 846766896878944292) (lf 138003407855819) (lf 138003407855819)) (lf 3473695)) (node (node (lf 778273) (lf 918844280247222316) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 14093639762) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 7305793456577180106802) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 864793393975787578) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 112163608428616) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996941) (lf 81373255860236) (lf 5167996941) (lf 5167996941)) (lf 136905775325369)) (node (node (lf 2214731785) (lf 109960827043856) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 122610042732552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 828743702276407316) (lf 48933972254741) (lf 48933972254741)) (lf 8658067569)) (node (node (lf 3959644179) (lf 900805692213264412) (lf 3959644179) (lf 3959644179)) (node (lf 8389140541) (lf 12819251250) (lf 8389140541) (lf 8389140541)) (node (lf 51132995575837) (lf 990882084955062308) (lf 51132995575837) (lf 51132995575837)) (lf 3408175)) (node (node (lf 1826971) (lf 136347495596076) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 882782497342062600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 8117414170323392626744) (lf 16846250187) (lf 16846250187)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 9150449851752004452406) (lf 352291) (lf 352291)) (node (lf 7047028807) (lf 11140382728) (lf 7047028807) (lf 7047028807)) (node (lf 1657395039200723048) (lf 7453367414664683094076) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 1597524) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 13825114190) (lf 16040452239) (lf 16040452239)) (node (lf 100949364644899552838074382) (lf 8117396131735627300876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846250171)) (node (node (lf 1220629) (lf 918820090991050776) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 105012756545548) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 972858890352525332) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 112160655638556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 891820484734795844) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 118758396592166) (lf 1827023) (lf 1827023)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 10939105304) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 864793388674187322) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760746303684) (lf 12348489736) (lf 118760746303684) (lf 118760746303684)) (node (lf 138555110080740) (lf 12617318460) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 112709673787525) (lf 864770297587499024) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691405331) (lf 138552827412566) (lf 3691405331) (lf 3691405331)) (node (lf 7583932489) (lf 6789140490831622602772) (lf 7583932489) (lf 7583932489)) (lf 1153060609606779068)) (node (node (lf 5838675991) (lf 1135007169977434136) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124557991190806554) (lf 1004400584444756004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136354006221000) (lf 97867541135396) (lf 136354006221000) (lf 136354006221000)) (lf 3326229)) (node (node (lf 121506572181645) (lf 918836583665713196) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 14966898758) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 6936804531906789441586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 119857706909740) (lf 2617319431) (lf 2617319431)) (node (lf 58827026571307) (lf 9150503900445091135552) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221707) (lf 14093533192) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781943) (lf 120959567364166) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 9664036880) (lf 9731956871) (lf 9731956871)) (node (lf 4094058517) (lf 122605478772744) (lf 4094058517) (lf 4094058517)) (node (lf 981902380672499858) (lf 7305712375291212873748) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056439)) (node (node (lf 48930482233353) (lf 13690830872) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575931) (lf 14966636582) (lf 4362575931) (lf 4362575931)) (node (lf 8191345281055680184474) (lf 7969876235535350530084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861)) (node (node (lf 188431) (lf 13422362668) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 14496292952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 891810589734125618) (lf 16577781959) (lf 16577781959)) (lf 3473751))) (node (node (node (lf 9740205143287027277828) (lf 900825489529700416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11068316684945203691532) (lf 13422461000) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6241755205) (lf 8117306059743079727116) (lf 6241755205) (lf 6241755205)) (lf 141303956054201)) (node (node (lf 87970662170764) (lf 7896125277042280857616) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669463) (lf 1564680) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 846758100785922068) (lf 1761367) (lf 1761367)) (lf 8657969217)) (node (node (lf 12550643867) (lf 1134992876326191132) (lf 12550643867) (lf 12550643867)) (node (lf 4094009373) (lf 1004410481391730744) (lf 4094009373) (lf 4094009373)) (node (lf 12839352759550854397980) (lf 93469628776486) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3522863)) (node (node (lf 1564815) (lf 16107044908) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 738671705165299720) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 7748515317645549535288) (lf 1957999) (lf 1957999)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 109963377180726) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 11408850952) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023667) (lf 882808888037507132) (lf 2023667) (lf 2023667))) (node (node (lf 42334217707533) (lf 14631067738) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 136353267253326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 103363488743436) (lf 131405532684431) (lf 131405532684431)) (lf 1711438235534573660)) (node (node (lf 46731190542357) (lf 105557411594264) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511308769138242404376) (lf 860285395295158292) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 66526426882121) (lf 9932963860) (lf 66526426882121) (lf 66526426882121)) (lf 3260681)) (node (node (lf 103914386186389) (lf 119857237147676) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 990899676537126980) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 6936804527508742930474) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 138549404860440) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 7896125300132025040954) (lf 12282290311) (lf 12282290311)) (node (lf 14497161414) (lf 990895278289027080) (lf 14497161414) (lf 14497161414)) (node (lf 16913465572) (lf 111063828348996) (lf 16913465572) (lf 16913465572))) (node (node (lf 7526974222789667537028) (lf 1116971880478343184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 136355548954736) (lf 133603213631667) (lf 133603213631667)) (node (lf 1513252360850833424) (lf 8117306064141126238228) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 1007735)) (node (node (lf 12282159251) (lf 1135009369000722456) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 1004410480049553444) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626206978123) (lf 7748461263454904713252) (lf 67626206978123) (lf 67626206978123)) (lf 3375389)) (node (node (lf 8117288054694580748428) (lf 900825483422728236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 13556768842) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7748461271151486107698) (lf 6778560549) (lf 6778560549)) (lf 3244363))) (node (node (node (lf 13355835527) (lf 136350381572140) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 12885590080) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456770) (lf 14764703752) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528440295513) (lf 118761349382226) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 105015708942344) (lf 3825508373) (lf 3825508373)) (node (lf 51133264076883) (lf 801722104512135188) (lf 51133264076883) (lf 51133264076883)) (lf 2023663)) (node (node (lf 84628054252196339615170568) (lf 136347495596056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094124077) (lf 14966669354) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 891802893152731172) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 1319067) (lf 963882476215304236) (lf 1319067) (lf 1319067)) (node (lf 125907571875973) (lf 14967079004) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 118759201898546) (lf 66528037642313) (lf 66528037642313)) (lf 3514795))) (node (node (node (lf 2885902347) (lf 1080969474624847936) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 6936723446222775697420) (lf 121509793849541) (lf 121509793849541)) (lf 8389615707)) (node (node (lf 3422773267) (lf 8043708236831480463376) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 666609717040283660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 7969876226739257507860) (lf 119311441748167) (lf 119311441748167)) (lf 17249018097)) (node (node (lf 12550627467) (lf 7084387479601361141788) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187741) (lf 1004418177973239864) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053652125) (lf 801732000116785190) (lf 139103053652125) (lf 139103053652125)) (lf 3506485)) (node (node (lf 2214830097) (lf 102266258800686) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 882786895388639240) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 107764488110136) (lf 16175194347) (lf 16175194347)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 79169333854224) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 113261912113206) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 972875381952888840) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577880275) (lf 108864268189756) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000833945388945089052676) (lf 16107462768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 1117010363385823316) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998018190) (lf 909804097522712588) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1711436586065559612)) (node (node (lf 85771907383428) (lf 119852807585816) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 1004413777510744084) (lf 16711688377) (lf 16711688377)) (node (lf 48933972287513) (lf 6789167521225479897124) (lf 48933972287513) (lf 48933972287513)) (lf 3195149)) (node (node (lf 121508719730843) (lf 900815587817930796) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 13154115652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 103365502009386) (lf 1876131) (lf 1876131)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 117660227125306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 972885277557686280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 8117540277710028996676) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379332) (lf 8043483056850111528976) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1089973376620322978) (lf 105015306608690) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102157552558725185994768402) (lf 6936723450620822208532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 974943)) (node (node (lf 14429905047) (lf 12885426200) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1004421475165995044) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 101166076067876) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 8117414157133615890572) (lf 12885426220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 990907379560972370) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7231970451485188653106) (lf 1892455) (lf 1892455)) (lf 3260753))) (node (node (node (lf 891803995751956615) (lf 837769597188259894) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1053944579064422562) (lf 131954281152576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 6789068428839538032652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13872496543862660726840) (lf 14764802140) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7600842263877932630150) (lf 7527136352371890192400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 122608700391432) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 7453313349478921994260) (lf 51132995624981) (lf 51132995624981)) (lf 1958079)) (node (node (lf 1946378259) (lf 16107044888) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 1004410480989077554) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605901) (lf 8117513238520078680100) (lf 68725718605901) (lf 68725718605901)) (lf 3391789)) (node (node (lf 1826977) (lf 981897974504865836) (lf 1826977) (lf 1826977)) (node (lf 1026930679425286276) (lf 666609712007053320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 7231970454783723536440) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 13422362691) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 981896874993287244) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960038027460) (lf 93467883945996) (lf 120960038027460) (lf 120960038027460)) (lf 8255135803)) (node (node (lf 12013707411) (lf 119856431841296) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1004400582834143244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 7969885233938512265236) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 51129237069845) (lf 864776895999770652) (lf 51129237069845) (lf 51129237069845)) (node (lf 105565801365660) (lf 14966784056) (lf 105565801365660) (lf 105565801365660)) (node (lf 1135028616763637916) (lf 7231970444888118886438) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522871)) (node (node (lf 4362346513) (lf 113261375242286) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 81370839941128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 7969939296925250109496) (lf 16040943823) (lf 16040943823)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 1335331) (lf 138550143057966) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 972867685371379720) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 120958627840056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 120960037978252) (lf 7231952416195958210572) (lf 120960037978252) (lf 120960037978252)) (lf 16846315739)) (node (node (lf 14161240211) (lf 85764859985944) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 972854491702034444) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 945837292588253204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 109961632350236) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550108) (lf 12819333180) (lf 138551351550108) (lf 138551351550108)) (node (lf 778319) (lf 7969876236634862157862) (lf 778319) (lf 778319)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 1116999919636250640) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 136351656640566) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028745) (lf 891813885987192840) (lf 7047028745) (lf 7047028745)) (node (lf 16980582643) (lf 972880880585080892) (lf 16980582643) (lf 16980582643))) (node (node (lf 112709673787531) (lf 1135043456478969976) (lf 112709673787531) (lf 112709673787531)) (node (lf 131954281660560) (lf 119861129461846) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583948873) (lf 9396092940) (lf 7583948873) (lf 7583948873)) (lf 17249050813)) (node (node (lf 10470203524) (lf 918834384642424856) (lf 10470203524) (lf 10470203524)) (node (lf 94905178124558541550665770) (lf 12819005460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564376776) (lf 6936777502612443775012) (lf 14564376776) (lf 14564376776)) (lf 3490065)) (node (node (lf 121506840682637) (lf 1116992771199516716) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197728441) (lf 108858631249990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 118758665027626) (lf 1925283) (lf 1925283)) (lf 3162439))) (node (node (node (lf 1105927) (lf 109962102112300) (lf 1105927) (lf 1105927)) (node (lf 12349391012) (lf 109964048269376) (lf 12349391012) (lf 12349391012)) (node (lf 129206509478091) (lf 13288128520) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880279) (lf 13154189380) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 918813493921415184) (lf 3154239495) (lf 3154239495)) (node (lf 3825623077) (lf 1564767) (lf 3825623077) (lf 3825623077)) (node (lf 133605092909203) (lf 6789167512429386874900) (lf 133605092909203) (lf 133605092909203)) (lf 2105583)) (node (node (lf 31337759285257) (lf 13422362648) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 14966620196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855771) (lf 103365099356196) (lf 138003407855771) (lf 138003407855771)) (lf 3490079)) (node (node (lf 221207) (lf 109956800512044) (lf 221207) (lf 221207)) (node (lf 46734412161093) (lf 14966997074) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 7969876243231931924530) (lf 6912794663) (lf 6912794663)) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 900822190994817082) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 9150503904843137646664) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688581) (lf 6125057699778824273932) (lf 51132458688581) (lf 51132458688581)) (lf 17249018073)) (node (node (lf 10035172900632860393480) (lf 9150485859658302554128) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 122610311200776) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 101165002326036) (lf 51132995510293) (lf 51132995510293)) (lf 8658067521)) (node (node (lf 6107389979) (lf 918820090991181852) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 14966734898) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556701) (lf 120957285662756) (lf 68725718556701) (lf 68725718556701)) (lf 3440943)) (node (node (lf 1237135) (lf 14362001452) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 990868890009567240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 846777891995222072) (lf 16846250155) (lf 16846250155)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 9298023804341949300790) (lf 417827) (lf 417827)) (node (lf 4899528713) (lf 846770192460890120) (lf 4899528713) (lf 4899528713)) (node (lf 17181843694) (lf 7748515319844572790844) (lf 17181843694) (lf 17181843694))) (node (node (lf 24740957888523) (lf 136350381572180) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218744414351) (lf 117661569302606) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 101164465455116) (lf 131405532717255) (lf 131405532717255)) (lf 16846119099)) (node (node (lf 1677893651) (lf 10469212184) (lf 1677893651) (lf 1677893651)) (node (lf 8120705081) (lf 12818939916) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603593) (lf 118757188632596) (lf 48934106603593) (lf 48934106603593)) (lf 3178761)) (node (node (lf 85837127663780156267462668) (lf 113260167282716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 1004418178778546244) (lf 516143) (lf 516143)) (node (lf 843877) (lf 120957419880486) (lf 843877) (lf 843877)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 13086588952) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 105565599039546) (lf 12282355879) (lf 12282355879)) (node (lf 118760746303684) (lf 882808885621522440) (lf 118760746303684) (lf 118760746303684)) (node (lf 16913465586) (lf 7969885260326791331908) (lf 16913465586) (lf 16913465586))) (node (node (lf 112710479126669) (lf 918813493921251344) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959840787) (lf 131956025983066) (lf 3959840787) (lf 3959840787)) (node (lf 5167980561) (lf 7231862348601457147924) (lf 5167980561) (lf 5167980561)) (lf 1056891)) (node (node (lf 5838659603) (lf 864793387331960856) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648939) (lf 1004403882979688484) (lf 103916399648939) (lf 103916399648939)) (node (lf 16644776136) (lf 6936804524210208047140) (lf 16644776136) (lf 16644776136)) (lf 3424537)) (node (node (lf 121508719730837) (lf 102260219002924) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559289) (lf 1004418179181199434) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 7231952437086679138354) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 1335340) (lf 4764803079) (lf 4764803079)) (node (lf 58827831894059) (lf 9298077853035035983936) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 990910671452045320) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 13288407110) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 1116971880478507024) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 105014366601224) (lf 3422855189) (lf 3422855189)) (node (lf 1089988771729391762) (lf 7748434233061047418900) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056431)) (node (node (lf 48932092846089) (lf 1117004865827602456) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026797) (lf 891817740988891178) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 8117450188125295378468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326245)) (node (node (lf 778263) (lf 1117002666804314156) (lf 778263) (lf 778263)) (node (lf 97926681115943859833552900) (lf 14967046232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 108863597101106) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 1138699) (lf 981890282822516800) (lf 1138699) (lf 1138699)) (node (lf 1351112876580225060) (lf 117661166649416) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5167947789) (lf 738667311682322444) (lf 5167947789) (lf 5167947789)) (lf 1153058410315055288)) (node (node (lf 1204243) (lf 8043699229632225706000) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 778248) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 103364025614356) (lf 48934106587207) (lf 48934106587207)) (lf 17249050873)) (node (node (lf 14698127515) (lf 7379481341585722294300) (lf 14698127515) (lf 14698127515)) (node (lf 8389107757) (lf 891817741928415288) (lf 8389107757) (lf 8389107757)) (node (lf 139103053766861) (lf 6936777503711955402790) (lf 139103053766861) (lf 139103053766861)) (lf 3375413)) (node (node (lf 1826959) (lf 16643981356) (lf 1826959) (lf 1826959)) (node (lf 127008023060679) (lf 801722100888010760) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 7969876246530466807864) (lf 7584211023) (lf 7584211023)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10939293740) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7896125297933001785398) (lf 1466531) (lf 1466531)) (node (lf 5973286981) (lf 846774590507466760) (lf 5973286981) (lf 5973286981)) (node (lf 2056435) (lf 107764756545596) (lf 2056435) (lf 2056435))) (node (node (lf 24740957888517) (lf 14631329882) (lf 24740957888517) (lf 24740957888517)) (node (lf 1581231) (lf 138552290541646) (lf 1581231) (lf 1581231)) (node (lf 1071978770998051014) (lf 8117450174931155845132) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1711438235534573628)) (node (node (lf 5704458261) (lf 109955994976280) (lf 5704458261) (lf 5704458261)) (node (lf 12953526455) (lf 828743701672427540) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 7453232293481722200100) (lf 48934106505241) (lf 48934106505241)) (lf 3293449)) (node (node (lf 121506572230805) (lf 131951865233436) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 107764958167108) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 101166478721066) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 89620667007004) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 9298077849736501100602) (lf 15503646887) (lf 15503646887)) (node (lf 14497161412) (lf 103361072824328) (lf 14497161412) (lf 14497161412)) (node (lf 2023543) (lf 8117513256112264724548) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 7084252365015470014480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945163411) (lf 138554572243056) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 738671709728833556) (lf 1728595) (lf 1728595)) (lf 1007727)) (node (node (lf 14429642899) (lf 900825483422728216) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 909832139095752740) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398212635) (lf 7969822192339821985828) (lf 51133398212635) (lf 51133398212635)) (lf 3391773)) (node (node (lf 8117414157133615939732) (lf 918839882200645676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 14966931530) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 7969822200036403380274) (lf 1876165) (lf 1876165)) (lf 3293515))) (node (node (node (lf 11208417415) (lf 136352529055788) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 1116998268757901376) (lf 129204361715851) (lf 129204361715851)) (node (lf 8043708269824413548682) (lf 851976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500640313) (lf 990907373722501202) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 4093943829) (lf 122607894986760) (lf 4093943829) (lf 4093943829)) (node (lf 48933972369477) (lf 97866467393556) (lf 48933972369477) (lf 48933972369477)) (lf 2023647)) (node (node (lf 84628054252200188107210760) (lf 14362001432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 1004403883919212594) (lf 4094124061) (lf 4094124061)) (node (lf 51133398294605) (lf 108862657576996) (lf 51133398294605) (lf 51133398294605)) (lf 3162411)) (node (node (lf 1319063) (lf 981896874993221676) (lf 1319063) (lf 1319063)) (node (lf 1026932878649893058) (lf 1564776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282160193960349040712) (lf 990889781536456754) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195235))) (node (node (node (lf 5033517067) (lf 1135012670153392192) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 138551887888456) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 747674510937079820) (lf 112713566560397) (lf 112713566560397)) (lf 8389615675)) (node (node (lf 5570453523) (lf 113259361976336) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 860277698176778252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 8117450179329202356244) (lf 135804250415315) (lf 135804250415315)) (lf 17249018049)) (node (node (lf 14698111115) (lf 7379535384781250838556) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 1004423675531460664) (lf 139101174472891) (lf 139101174472891)) (node (lf 138553297944780) (lf 97867675353126) (lf 138553297944780) (lf 138553297944780)) (lf 3359031)) (node (node (lf 4362346525) (lf 105564793733166) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 891794094777597960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 891813888269008952) (lf 16175194343) (lf 16175194343)) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 864780748316999696) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 12214501430) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 97863514603528) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577880243) (lf 111063291478076) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 16107044931) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817455) (lf 14630469716) (lf 16174817455) (lf 16174817455)) (node (lf 8781650092016033906830) (lf 111060070252556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1711438235534327868)) (node (node (lf 85771907383428) (lf 360472) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 1004418175557320724) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 6936741473815424745508) (lf 66526426865689) (lf 66526426865689)) (lf 3244301)) (node (node (lf 88521223348365) (lf 981880382318559276) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 14966882372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 882798992432857130) (lf 1925351) (lf 1925351)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 1134996726765027356) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 131953878499386) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 107759119400968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130803) (lf 972885278631592004) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 105015709261880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438002440724053245970) (lf 7231871355800711905300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 909407)) (node (node (lf 963870385950048390) (lf 1116998268757737496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 105014367158308) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 7231970443788607258660) (lf 138003542139091) (lf 138003542139091)) (lf 3522845)) (node (node (lf 270363) (lf 1080969471201902636) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 990907373118521426) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 7969840214434912895026) (lf 7449944167) (lf 7449944167)) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 864791194952532022) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 136352327729216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679437) (lf 7231790286609372577804) (lf 1679437) (lf 1679437)) (lf 13872528070709319761976)) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 108864469516296) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 7748461254658811691028) (lf 46734814781461) (lf 46734814781461)) (lf 9445859000902036996286)) (node (node (lf 1946378251) (lf 16643981336) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 909832140035276850) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 115459727441956) (lf 51133398229021) (lf 51133398229021)) (lf 3457325)) (node (node (lf 1269911) (lf 13825065004) (lf 1269911) (lf 1269911)) (node (lf 1026932878448541828) (lf 738667307118723080) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 7305757431078695960632) (lf 7181262891) (lf 7181262891)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 13423370312) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 13690896460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 6936777489418304241676) (lf 990904631520952460) (lf 990904631520952460)) (lf 16980599027)) (node (node (lf 14161191059) (lf 9150566924451595370512) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1004403881369075724) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 891794097059708948) (lf 135804116164807) (lf 135804116164807)) (lf 3187075)) (node (node (lf 33537050976269) (lf 105563585773596) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551351550138) (lf 1004413780195098684) (lf 138551351550138) (lf 138551351550138)) (node (lf 138553297830044) (lf 7305757421183091310630) (lf 138553297830044) (lf 138553297830044)) (lf 3326265)) (node (node (lf 10805813393) (lf 11677630510) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9932275720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 8117513249515194957880) (lf 16040943791) (lf 16040943791)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 303139) (lf 7527136373262611120182) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 90166933094408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 12348883000) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (node (lf 11745419407) (lf 138552156323916) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 7305739392490930634764) (lf 1695823) (lf 1695823)) (lf 16846315707)) (node (node (lf 14161436819) (lf 864776894657298456) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 1004421473555382284) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 115458653700116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 9150485866255372320796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 12617244732) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 107763280150566) (lf 1827035) (lf 1827035)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 7379562422871689527354) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745161) (lf 990893079265738760) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980582629) (lf 118759872987196) (lf 16980582629) (lf 16980582629))) (node (node (lf 112710479093899) (lf 702640708586242064) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 5302198289) (lf 6272631656766815633428) (lf 5302198289) (lf 5302198289)) (lf 141304224522429)) (node (node (lf 1237015) (lf 12214255640) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9932890132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16644776150) (lf 7969795170742057713700) (lf 16644776150) (lf 16644776150)) (lf 3178773)) (node (node (lf 121508719763613) (lf 864793387331960876) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559201) (lf 13289119814) (lf 12953559201) (lf 12953559201)) (node (lf 1990851) (lf 120957688315946) (lf 1990851) (lf 1990851)) (lf 3211591))) (node (node (node (lf 1006706695) (lf 10939433004) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 9298059838636526469184) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 972892974139195400) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 111063962566726) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 963849490866208784) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 122604941836296) (lf 3825623061) (lf 3825623061)) (node (lf 133605361344659) (lf 93468420816916) (lf 133605361344659) (lf 133605361344659)) (lf 2105567)) (node (node (lf 48929945329673) (lf 112155823800344) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1004418176765280294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 7305793448880598712356) (lf 138003407790235) (lf 138003407790235)) (lf 3178789)) (node (node (lf 221199) (lf 963880277192015916) (lf 221199) (lf 221199)) (node (lf 97926090784102505085681668) (lf 990910671653404760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 882803390479368242) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 12483584058) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124898317) (lf 113263120072776) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 6789140486433576091660) (lf 42336231399437) (lf 42336231399437)) (lf 17249018041)) (node (node (lf 9731956877) (lf 7600977371862391160848) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 12818645000) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200349672429731860) (lf 7231970434992514236436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 8658034801)) (node (node (lf 10537361555) (lf 85767544471580) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 1004406083345154104) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718491165) (lf 11006705700) (lf 68725718491165) (lf 68725718491165)) (lf 3457327)) (node (node (lf 1564823) (lf 1117010363385823276) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 76972793364488) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 103366441533496) (lf 15772246187) (lf 15772246187)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 7527172402059630149686) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 882798990016725000) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990771) (lf 7969876248729490063420) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 119860592590926) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 7969840193544191967244) (lf 113813078204559) (lf 113813078204559)) (lf 9298289549712696230074)) (node (node (lf 5704425491) (lf 1116978477548142616) (lf 5704425491) (lf 5704425491)) (node (lf 8120639513) (lf 9396019212) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882133) (lf 990873288862040084) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 85837127663781805736230924) (lf 10469670940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 972885278027612228) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 11140923430) (lf 876645) (lf 876645)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 10939432984) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 900822185693216826) (lf 11745419399) (lf 11745419399)) (node (lf 13490503876) (lf 891816085010481160) (lf 13490503876) (lf 13490503876)) (node (lf 16644980964) (lf 891820485338775620) (lf 16644980964) (lf 16644980964))) (node (node (lf 112710479093893) (lf 79170474541072) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284424723) (lf 136354072559706) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583932433) (lf 7748371182666264117268) (lf 7583932433) (lf 7583932433)) (lf 1056887)) (node (node (lf 5838659591) (lf 102260219002904) (lf 5838659591) (lf 5838659591)) (node (lf 103916399648923) (lf 1004406082002976804) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 7231952429390097743908) (lf 1794139) (lf 1794139)) (lf 3473689)) (node (node (lf 121508719730829) (lf 12482723884) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559265) (lf 972888576562495562) (lf 17248559265) (lf 17248559265)) (node (lf 7047258181) (lf 7305739413381651562546) (lf 7047258181) (lf 7047258181)) (lf 3162443))) (node (node (node (lf 4765048839) (lf 1597484) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 113262583201856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 118754235842568) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150697582724241866934) (lf 118760812511306) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 1134986279256424464) (lf 13892722831) (lf 13892722831)) (node (lf 4094107685) (lf 122606552645640) (lf 4094107685) (lf 4094107685)) (node (lf 1089990970752647314) (lf 7969795161945964691476) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056415)) (node (node (lf 84628054144109948558278664) (lf 13825064984) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026781) (lf 972870984376451114) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 882795693897973796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 516111) (lf 1135017065582231596) (lf 516111) (lf 516111)) (node (lf 125907840344261) (lf 120953259155548) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 115460666966066) (lf 15503777959) (lf 15503777959)) (lf 3277149))) (node (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (node (lf 1351112876580225036) (lf 119860189937736) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6241755149) (lf 90169349013516) (lf 6241755149) (lf 6241755149)) (lf 2056315)) (node (node (lf 3422724115) (lf 112159850332176) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1826824) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 7305793440084505690132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050865)) (node (node (lf 12550627475) (lf 95667980976156) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 891813887665029176) (lf 8389107741) (lf 8389107741)) (node (lf 121510733389981) (lf 7231925408891845099558) (lf 121510733389981) (lf 121510733389981)) (lf 3391797)) (node (node (lf 8191210140627507527822) (lf 16912449580) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 828743699054886920) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 8117450199120411656248) (lf 7584210991) (lf 7584210991)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 882803388063301640) (lf 7047028805) (lf 7047028805)) (node (lf 1990867) (lf 7453376421863937851452) (lf 1990867) (lf 1990867))) (node (node (lf 42334217805837) (lf 1135026963804553306) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433745) (lf 981902372551442516) (lf 1433745) (lf 1433745)) (node (lf 999912930287337614) (lf 107761535320076) (lf 999912930287337614) (lf 999912930287337614)) (lf 14020102025499227422780)) (node (node (lf 5704491029) (lf 112155286667288) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 1004406080929234964) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 7748380198661611896868) (lf 66526426882073) (lf 66526426882073)) (lf 3326217)) (node (node (lf 103914386186381) (lf 136349911810076) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 107759119622212) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8117414162626811232298) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 819744752848519196) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 113262180548666) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 12616957960) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 945863680867319876) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379338) (lf 7379400270195359711248) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133603213598867) (lf 105013293342740) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618231379) (lf 90169885884436) (lf 50033618231379) (lf 50033618231379)) (lf 1007711)) (node (node (lf 12282159239) (lf 918839882200645656) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 1004413778584485924) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 8117396144929766834212) (lf 50033349713947) (lf 50033349713947)) (lf 3440925)) (node (node (lf 8117414157133615939724) (lf 105558753935404) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 972892974609006674) (lf 614467) (lf 614467)) (node (lf 1876133) (lf 828760194950823986) (lf 1876133) (lf 1876133)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 138549404860460) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 117660629778496) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634004080183119200394) (lf 6051198665889813790732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872528070710259417144) (lf 120960775323736) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706439) (lf 102264245534736) (lf 13892706439) (lf 13892706439)) (node (lf 1387141674337452052) (lf 122608163454984) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 48933972369429) (lf 6936804515414115024916) (lf 48933972369429) (lf 48933972369429)) (lf 2023615)) (node (node (lf 84628054252200188107194376) (lf 1117010363385823256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 860290894866645042) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605909) (lf 111061680865316) (lf 68725718605909) (lf 68725718605909)) (lf 3309867)) (node (node (lf 1319055) (lf 13690830892) (lf 1319055) (lf 1319055)) (node (lf 918844288368394372) (lf 852063) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282196222757368004680) (lf 120958225186866) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309923))) (node (node (node (lf 9597722763) (lf 13422362659) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 113263388508236) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849485) (lf 91268860657676) (lf 121509793849485) (lf 121509793849485)) (lf 8255332411)) (node (node (lf 10134659219) (lf 9664364560) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1004392886252634124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 882786897804951572) (lf 119311441748119) (lf 119311441748119)) (lf 17248952513)) (node (node (lf 14698373275) (lf 102265050841116) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 101162049855544) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510666272924) (lf 6936804525309719674918) (lf 121510666272924) (lf 121510666272924)) (lf 3408183)) (node (node (lf 2214797329) (lf 109962840309806) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 972858889278226440) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 108863999754296) (lf 16175194319) (lf 16175194319)) (lf 3539321)))) (node (node (node (node (lf 7158066364012550996100) (lf 9663963152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 117659958689846) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 11945787400) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315731) (lf 7969939299124273365052) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000834017453136398098442) (lf 16644333688) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1581201) (lf 16107044948) (lf 1581201) (lf 1581201)) (node (lf 5302231113) (lf 8117540246923703418892) (lf 5302231113) (lf 5302231113)) (lf 16980599005)) (node (node (lf 10470203538) (lf 136347495268376) (lf 10470203538) (lf 10470203538)) (node (lf 1531963) (lf 972882532805312532) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 8117333094534983532580) (lf 66526426767385) (lf 66526426767385)) (lf 3293453)) (node (node (lf 103914654638229) (lf 11677319212) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 945864786217418822) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 107763548586026) (lf 1990887) (lf 1990887)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 100066497314860) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 136351925076026) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233316286277107722) (lf 13153894408) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712130791) (lf 118760409858116) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 819734300642869264) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376418857106) (lf 105015977697340) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438020456222074355730) (lf 8117315071340380995604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 115457138689183988937637950)) (node (node (lf 13745439023113) (lf 1135012667535654936) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 11006369828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139083) (lf 7969840206738331500580) (lf 138003542139083) (lf 138003542139083)) (lf 3359007)) (node (node (lf 270359) (lf 1116998268757737516) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1004423677276291154) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 846774593460338738) (lf 7986815079) (lf 7986815079)) (lf 3227987))) (node (node (node (lf 13745036271621) (lf 12215148598) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 138551351017536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996997) (lf 7969660049559096819724) (lf 5167996997) (lf 5167996997)) (lf 16712130777)) (node (node (lf 1140973577) (lf 9150449830861283524624) (lf 1140973577) (lf 1140973577)) (node (lf 30239992635415) (lf 122609640030216) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076869) (lf 7969822183543728963604) (lf 51133264076869) (lf 51133264076869)) (lf 2105473)) (node (node (lf 3959660571) (lf 16912449560) (lf 3959660571) (lf 3959660571)) (node (lf 4362575917) (lf 972875382422962226) (lf 4362575917) (lf 4362575917)) (node (lf 68725718605853) (lf 972867686445547556) (lf 68725718605853) (lf 68725718605853)) (lf 3506477)) (node (node (lf 1269903) (lf 117653516222508) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 828739301008310280) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7748479288848530505784) (lf 16040943819) (lf 16040943819)) (lf 3342697))) (node (node (node (lf 11476787339) (lf 1080973872671359048) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 117661435084876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713499443340) (lf 7453286323483111211020) (lf 112713499443340) (lf 112713499443340)) (lf 16980599019)) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 1004406080392364044) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 108861583835156) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 51129237020685) (lf 9150449837458353291292) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 1004418178241675324) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 7969840207837843128358) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 12953329821) (lf 117659421818926) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 828752495148040200) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 115461069619256) (lf 16040911055) (lf 16040911055)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p32024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc21d443f876e10fa731c4e31cc53ce61098f3898670e4461941258b0e0492792c38f1e493a9e1dd8ea69e5f0eec7974f3384263cca624c39118913c660568f189e5b0f047964ef78bba3bda76bc3bf1dad3b661df8ed889a3188c2684ecb877e3b2a763c3891d8d3b3e1df8ece9d7b0ed475e4ea187763a82505c57114150a4e1ca8292893b162c24e42598426096212ec21304b9096e109825a9cbb0efc72e43d987760f622a4c5870a910f561dd83d488b70efc22d4455877e1152229c3bf08a524a610a8928892f162c24b44958b16125224dc58b09350bd61c982f485f30e4c17c42fb87260bea264c3c109910d1e1c8834686830e441a0433f87220cfa11dc2110475097e109825e9d0b01fc74242b9842a0ae215ec2150579132e1e084ca87f70ef41fd45098b121422283c5890a0d14162c4850485e70e4c17942f787260bda160c21505810aee10a82ba857f085415f4261842609821fec3bd07f90fe61de83f887eb0ef41fa43f7877a0fda22bc3bf08ad11661df8458899f0f0426745018b121402281c5890a050ec61c783b08aa3161c2a8454d8b0e15322a5c5870a95153e2c3854e9cff0efc73f4f37877a3cda794c3c11e513c4e1098f129d4b16247524ebf842a3afa754c3931d513d0601f87a69e7f06b408f472d8fe21cb23a0c74103a13cf62cf862a8ef31fc43bc4f3b80a207ba79cc28300fe097279bc0590b9e0ff26adc0d501a2007a1e5c3b3079535365f2860c899b0f04266473d8f2e1cf229cc1650cf612dc29c4c338d060d025fccd5b1a9232b426d8d4c97e31474287895497cb17d42f985aa8fdf1fc43f74bdb97e22f940c0818317b52f965fc817d17c92fc65f88be102fe30ca266c62309993cd62c4864907da141a266c10709993cce1df85e70b553cc601b8e9c9d4f00ec753434387220d0a1eec47307b93cbe02083dc9e5b03f42674f2b8b12149a794c5870b121322793c5cd0b921b72626c3c101fa1332624c6830685311e6238c4909ae3132623c4e109b6311a6adcd5b195e13646594d5b89ca13746ad4ec38dde3b0a792c6f107613c8e1e084cc9e43170402685d71e3f019c78ec7dd0e2b1f4438a4f1b817e09fa78cc1fd06ee15cc78a434587220d1278bc3910d060d1278ac16b036d3c4e2f3808704bd3c3637086968443083c2db82209e073c0c7864f118b5e175a787c6010bfa16aa1e3c3b3078d3c36105806f049d38b67868e3d082638b2786c41f080e3922785c51f14d93c2628b851514e53c1e6518c9d08ca325a782c41f0b5e0f2a718c46d08c638c2781c7550e313c0636586c10cd93bfe37186969dfb0e4430a8619068d3bee23484671c853be61c886150c320d0277bc20b00ea093a77ac20f1de91e863e887a09deb00e41104ef38d5218b2778c7a30e571e243954eef88e22fa2776c11703113bae37886aa9dd317bc1c680bf04f93b9e372839c9dcb3b4437686dc9dc705340a38cd89dc3033c07544d1820e1342171c38b05c53b7e387879a9dbb00a41e44edb877a014c06c83fc856b007c74382b505ed3b6603e84549daf05b40b484549dab1624744801f02ce07ba769c78b0ec320343b041d983b207ac075473590021cd2768c67f0cfa16aa05dc5df0c0902de05b800d01753b3e03e84569d9b1a042b886aa8933162c06c84989d9701f422c4ec9806e1ec400f4ec78cf605941934ec587221a2c761c5f30db93b062c383910d1a1b7275fc623020e0af20ddc6130b5618fc31741b98372074c0dd4ebd8b8a013c1f24ebb9ce63ae603287fb8e921c3e3fd870e9d6f03ec01b81a902353ad634186dc9d6706bc05c4eb1807a048a757c0fb003d3ab60588191033a07ba383c7a10e0e3aae3a58e729d53193409d82f68f5f1ebc3fc87989c03105c700421d805e082c13285b304393a9e23c83dc9d4b193409d85048e531f843944ea38f5e1fe438c4ea180760f6274fc7310fa61fd2092c6810a99047e092800f023d3a7603d80b09d330efc74c4e9b8f62046a74cc5e7010e115a74bc07b050209723d8c0f901ee07ba3a7c7b10e9d126630184989d2b162c301849c87af0eec1eb4e9380ae007a740c2151d011f6e2c584988f571f443d547c18ff21eba3d2c3bb07b91bf637e87a48f631fe43ec47a787763a4a3aac7f90ea91df63d387b08e171c2c3be47038e061f023dac5c107c51c0638087da8f4f1c043d343db87760f6a3abc7b50ead1d463fd87509d2716d41ee4e9181f6048a3dac7070f693a3e3fc874e9d1b083c11047238fce1c8a745c1fd015206ca744c1350272007a743c1370266007a505c68102da15320e7c1cf038e19d4194893d8d321dfc40687fc873f0e1c1cf492981f60af2319c08f01c918b631985990c59248e494893d061e0c0c491493d9252282c180893c92530c3417f830b12513a16108828d04b13a0e1a98a2a9d0303ec30c82bc9cff05a40b684589cfb37e42338df29cf7075c0ef81b69cf3324c2388e289cef0b9418e4e759cea383c2108e129ceb106420b8c349ce7081c10e4e718422167c159823a9cdf1b24360816b068539b62528a769cd712b424f88f49cd312ac2508a669ccf014402a81ee9cbb00ec72e4e65806e048a731c4d509be340a730ce611cc6008c0138c569cc739845f5802d17b53986012802b00622f7272fcca108e2395a72ec47507b9) (ReplayFast.packedGroup 6 0x1b1452e849b07ce2aa42688aa106be12dc7104823a0163c648088901203e40147c18aaf065628fc0b2882306920de47fe8a5d0c0612640fd8f471e261e2c149877f045a3fc45124823947e402c78c89ed0656407c411860309323c4c14a829314ba0904116834d144a379c412c30512b9208e8058f19203e40147c18aaf147e05944f6901112020d4c7fe432ba022402c78c901f200a3e0c4f681d701a6035c06c8a030bde208c44f88a1155e20947f38a3f06f23c94124867b02ca0c5419582a9144920960ef85731d5d208e0ef80bd0ae6208c41288fd20422364757c3771d5e3122810c2490cf6059413e87630f020d4c1945011a0162aca78cd00b15660a5c78c80cf20163f1404580a3053e40447d28fc184ba17ec7e04f1983fa228444f89ed152612842528a8514e615cc0568f19090a0a5c51f80eb07a2280c12480bd03be0324065829f003e3e6c0d98a5d01fa1d8c09287811ede2aba80fcab3120212a4549501d8c06036424d501b92022acc2588a729fcf297451f8aaf069a05947fe4f5781a63d5a757c1d71cf606d40578eae826304c47f34f6f869a09247b75019833e1ec280bc03f02414056194839f20271e043c64fc99f920f22808ca5d156627b45018a3f201f17bc1a6824904de1d643ae87610f2209f40e08f46a0170a8c805500d9da609f27d2c3771f493e0e2b68f82a0170a8414c86ef120229744f68a0303f602fc7df8a9309462a142b9860d0d9a1aac1a48377147e09247cd87610f160e64185895ca013240454984a714e540168028900a00f05ac6245005956612bc54250038c323e827ebc6190c5d0cae7748fd706553bb60b085591dd940067f281771ee60d127ffc1df1e720d127feca3f13da280c7f5c67b1fd53fd67fa817105713fee025822a9feb3afc7fa82ba9ff3179412f4ff78ce61a627fac6210a993fce09982f29fe30aa47634fef8276141a7f6c7e10ec5073e12481ce9fd709247748fd706513fa61248ee89fcf18ec1714fe588963f8e0ba854e9fc3110c7efc6c10d8a3f762a78fdb83be1f6a7ecc73d03153f5e3c087629fab088c3e84fd38e7a1a5a7e8c03701613f3e0ef854e9f9b1c042c94fcb8e421e8a7e4c5d71f8f1c043cd4fc583fa3b827e1c72d0f1e0e827e0c5e70fb53d663408f589f7f1bbc4064fbd87d6125a7ddc73503153ee62cb85a30c5d3dce12e82590bce3dca7dbc3e708553ed6366860c9f670e7c7d8c18b1f5f1cec3c94fad8b6e18ba7d5c0a91da93e360af8f8c9f53059c0b4801e9f1b0d747c64c4d8c2e31327d3c2ed05793e960b58f169f47120c7d0c5b50c5d3e7e36186cb0d553e7632286dc8c3b187436e4f9b8be209f27ccc03d1d193e5e2eb8f958e021d227c9c5e504c11a2e34583449f230dc46494f6186d23d827c7c15f1f1b19d41944f8b8b6a0f6a7c4c6e5073e1a647c3c7e10f193e1612483289f071a047c0c16d1eb13dfe0fe80ad1dc10f5e01d83d69efb3a1c17c4f7b8d1a15427bcc63b026213c27bbc43709010ade343816f056e0d1a7bacebf068d1f363e687329ee705dc2a74f718e6a1d0239ec73d10113dbe0b2867b06513db615882f29ed70fa42d54f6984b23c4c05384809ecf110c2a54f658bf218327b1cf21073d3d86372839e9ebf05b42a74f5d8b9e0fea7adc1df01d53d66221854e9eaf111c0444f55888612620e7c6750d32073c3fe876104f93d4e2218f5182ee1a342a74f4f87ce125a7a6c11303113d2e1f3849b0da6141a7a4c1f51e8f1bac1cf4f218e4a1e4a78dc39f04e23c163ae87909dcf057c0c54edd80fa02e2761c7310f253ab62f8827e8e071c0c3cf4e97815a06ca409c48508fe110c2bc4811825605423eac1d10fa9203e2fb849a901b17dc306480b87ce141a400c1070c460afa3ffc75b04d91fe6005801502451fc601b8eac856b0e4c15a47e988263c82319c1f30c6514e62c085388fcf00a478247d38cfe3b0a1eec3bf07b91f461c68f1a8f6f0e1c77347b587663b723cbc3b50f6912f61098e9687430e1c1d0427d871a09f2127c20b049d11061db844087c30ed41f043e5876a0f92115c2090455089e104822684530824114427f871a09fa13cc38d04f110f61db843c864b0e24192427b871a09ea1cec38707390e6e1c3839a87330e1c1cc43c987660f221e6c3b307990ee61dc84bc87c70ed41f144bf877212fa25dc3b909751e563cb87948f0f1e5c3c3477b8f2e1dea3b5c7970ed507463e981d08e771f4c39d47898fa61eda392c7d30e491cc63e9873080131e24004474d8f121d32390c7890e411c5e3c487168e0b1f44382471f8fa21c7a3f2c7e70fc91d9e3f387668ebb1f9c3ae47c58fe21f123b8c7f10ee11f263f887c88fc320043ff47c390021f0a3c0c8010f011dbe400876e8eb720043ad4745901a1d12384c80d0e111f3640687cc8f8f20343e3477f901a1dfa3bac80d0ee91f3e3f087ce8f731fa43dc47b38fd21eca38ec7e90e391bee3fc86fa8f7b1fe43de46bf90261afa3ebc80f0d7d1f5640886be8e8b202c35f45938faa164a3a1c7d70b2507463a281d08e7f1d0c0e847098e7e0742004c70900111c1638280088dff1bfc00446fb8df600227a2c48508b13d0e01f87a486570e24195432387120c8a193c389064d0ca61c4832889df160c27744f18b0613c2245c585091539b62558e6c8877)) (q (ReplayFast.packedGroup 6 0x1aa784c6510b123c22868c4d5160643362c4858721993ac607d8eb0a19f185c79450cd81fa132a865c6690a4d13461e084d0a193194479550c78f361c04862c7a30e2e1e6437e8b12a1871a340bb83449ebb01647ae50c18de619b275ac6ef1d693d6e7e385d49633074c7ad44699632240221fc07108d210fa85fc265182542f62d1825e9d571c7c75550bb8da6183285bc4b50aa642da85cc6810a9142de2a4853108d229ea85ac5b11ce542ce2f38458a16314b485486f30db942be2ba816d0af942b62ba857d215705b42a850a98a5a190429250a78b86012c11450a5865a0afa851c5c1082601341f150a19aae2b762e0841315b9427e2e18ffaa13b170420985d6a1371d4437f4fa78c9a3e9a84cc43507e92f8e016802717c5265e28f8996a12f1ba41ce9095a1161962592cb4116922c92384c7090f15424e3348ef29f6707d47d94b25964a0b345b1509185ba2de2847c14700cd4236334862ca1171e543fb5089863a19442eb50878dd2421632c87f70f2a0e82841c6e9074141ae2cb906aa10303f482447278df61c9a83fc00f20fb1664746507b9d1e08a2833c00f003202d282ec01301693aee1e583b98e060ee25d8c00f003202e25d3c04b00cd2e7e10e8b4d844609125a4c3910726414221fc531087d087610e8b9f16912c7e20f83c89627109458f4add809a41f2476c41320d9087610e88ed162611d456e8aea96272c4c83f907b17aa16c45a49067161a2e9c5a68aea96a31d2c38a905c969b104c02680e11d752c4e83d8b49172a2c4c586826516a12c4e10e8aeb11da11d456e4af980ca3c742ea4add97aa41ec2d88b4920ce2e9c57c8bb10b82104c02684890dfa0f8a10ed07f17322d2483d8bd50b6223b422e906715ba0f2457587a30e9a2d245ca907b17aa16c48338b13043a2d3283fd07b004e2baa83ec48907c540fe36d86c9207d41ee5a4823d168141e62e085d48efb1df421e4b1f809a170458f50778c2e3c8a83ac5a304c141ce76f83caa0e300a41e58edf00c923b65a4823d11d9418e01487a30f361c5c380806706123c425cac39107260e5457ac25b20c60962476c8ed15ea2cc65ca85b10b5e2cc25cacb950b662cf257ac8ed15ea2d22837c41f1e213a7e74f8150a0db0134033506b8b4618aa829c00b002a048257acaf5173d3f36026814500cd2e7e5b1839107260e545b6c2bb0572167c5aec01504752b76202841f15b92bd657a8bd4966b01bc04e4af595d6419c5d38b4115ea2e6258fc79700ca12a42ea4af59626104c57a87b49627009c2e08413009a0e541c787a30f361c5c38080650baa037430382a495eb2bd40138413009a2d4457c86fd0f2e08743a587150946019210ec391071e087416682c9161a2c948298b8495f3009c2e08413009a0e4c1c7870d0fb2019c2eb830f0ca20c745bc4af595e22ec4233905516192bc61c8839515a7179c043826091db16d44764ac99f9a175a4a4c94914fd23b64768b4904822b4c7978f41159a0b4c5644a798bba10f2519c94d142b2c4c50c4949950a145c4a548ed9692419c36d81eb07260e5424d88ed0f4a002c006823b0b3a115a476cb4920ce07ac36d849b129213ac57c86d1072207841c983951e5e1e94005800f007e00ec11d81d90b3e0b047918af10aa22bd45198b9f01c223a425b88ec9293252457c8b4920ce0e4436d81eb07260e541c78f2f0f4a0f54005800d001e00fc01d823b093607642ce859f08ae0b045788af5142a1484120892314f12c4e1828309149529e60f586db09362db4519c0e10912239a50ac0e111d5252657c86d71692419c0f38507129228543d28a79007e045458f4a1596920e441c98395142a1e94005800f0476167c1604a1587262be436b8b4920ce079c2838a15072228cc4a481470f4a00fc1548b1295f32be45a44b198a2e23e23fdc7fb1ce52be683383910db607ac1c9839509363cbc3d2800b001a003c01f803b047616742cf845705822bc42318af596322cd41668b5c95e32bc457c82cd15e941a67358a670946238a833c393072a41962e780590475418e2ce801304754186328852ca0bf17041f0505d81c2019282dc5b51d4d416630b8628a0af00ec3d2505587220e54823505383520dea828c6190575413e01e8220a09b0e4c1c7904b8cd20c72824c1ab1cc9411e03d8258a08b194418e5043882617041f2c04d07c9410620285c11e2140fe306903d872a0e3c152503b8c2203d41dc503981fa048281bc6171e5940d61b187b6a06729c453384a911c540c626285088c3b188430e502f83ba15427b5c7db093611347b5502d810201dc23f502b815a07f40db5029809600a40338edf078d3a4e0f781011d25409e0bb868d0a99409606480cb003d18ce3198f219e420e82811c15f0cea0c9a810c64b05f53e3e1b882491f1d406e3bc8782a02316cc1e54ec980f6084c764500b8abe15645514ffd8a2e147454c4fe79e1225744a28f0b8a262552784cf091e162aa262fc1810306317a7d3c13b0a113e0e31b86589c6338c47834101820a04040f74e5f9c9e32842338e3e9c77397c71d4f1983f20d8c372830b07393abe48084a3152528fe1c8816b03dd23f60b5834491b305b4224854e914339c47d34823845a0a4a195c32b20163c6480f90051f0615cc4f6901b11422abc411868306ee05ac62486ab1dd6) (ReplayFast.packedGroup 6 0x25ec08b8111127125ee483811512f52a266028c1b059230c2534c4b70ab2340a478c95d0a222aa2412c2a905ad1fa62fd85aa8d8f1b343ed4611810a150422c44ed80f6097a207c1ff07610ee61838824847f16e4797402b80562f348678bc50d8e445430883b9047e042c1068b0921ee4404580423fa22a00ac20784ed07be1624594823f086629a2363d1150d8e134c27690fe8d8f18448678b03041a08fc8a18ade8c230ee48678611222a416c36347bd8b6a415a363d12117a63f1c5e285890b0e13b42698a968c2300ac5e643b980562f343638a891652433488d820d0fd216bc0159115223e0ee457d8b0315ee434430880f509da00d475d43b98d8e2a2459490cd005644543f483df0862446c4789115223e0ed43de8b2b16722cdc276861101ea13541dc47bd965216bc01a8ae50f321e8c3cd87bd0e2e1c048208b4720da2b7c56884ed20752d1e287910295cb161c1e483cb08ba44e457248f18b5e445488f83b50b1223c478490410fba1e8459b8035079614445364b37959e2ce426a87e695cb135426f8bbe8d8f44541ef802b15122ca45a58e8105ca10c436a86c70cda447c5e68b7b0caa29ca544c23f0056445488f83df086229aa3f4c7e9219e2e323f4c7e9222a00ac5c884ed047e447c2c48a6911e344541ef842a8fd300ac5c89115165243345c684ed222a447c1ef8589086229b2015c02b0fd22e723f5c6190c551fa64788aef0b6a1fac867823f021644545a581ed03b6078c54480eb15ca122459b90f703662c443f48bd2966f2cdc169824116e12b962c58a8a9513161c2c58ea722422f4c5da8fc7151123c688a85b5219e161c2c5820d16223a9c8908bd3176a3f1c2448a8e8fd708f45a5402b80561fac478911b168e0b4456b48f180561fac4788b8905a60b44597402b8fd623c40158ae5168e2e261068b10968f00a488a84050b5e08fc8398fcc95cb2b1c56782d3041900ae3f582fd005623c488a84050b5e2eac88d823f006603c41e587a30f361cac38b87011f9a175c56386511de62b940bf830f02311fae8958b7a805723c48678b4b160600ac5a347c79f061f1c3f5402b841a00ac88a84050b5e08fc1e587a30e2e00ac7e68ade968f09045b948f191e22d1c594912b168a2dec16282cf16ca3adc5c44b47a22a10142d78033047e0f2c8638aee91e34454202911b006616bc11f83cb0f361c045d590c90bad1fa60bf90f4847f23c411f90cf05aa0b4c3f48b8d16d6135c8958b908fd3433c27184e509ba2ee45df8b7f21262dca11fd14711e244548678b8d16722d1c2d7803309c62ee411f8b730fd22b7a8a3c8f1222a137426b8b9107be1624795c42f0a491fa679581450ca21fa25bac4e109b62ee2478c8f122292b965ba8ae5004a3f32478c1ed03b6433c8a38bd320b643dc5888aef178a2ed407588f0a28f433c26d8bc4a28b038404d5143828e254288ac58b0b1244528a0c1a91fa144fe0d4811ea27b1b64363860ca27706ac08f5139835615da89bc229226b3a3c386513381f644c601b8120a25f012c2eb874f045144b603d825ca25719a47954b5596aa0b141678b5896ab2d9c1648b54a2531c5c3d6512785ca0aea892c5870b1601f422d512380760f6a890c5870b1611d476c511f881e10145c8511d83520e1288dd04f16514466185911382a23b0c1ce4fc7976a14c45e24f119f8e3c42106c20d16a3444c594420d841a2d445ec4bab8b12162c2e185c122292d465d590fd11e600b4577911716a242d2873c4b715152eae1ff90e708162eaa5a9c2a504820a4a479c26516a5048e00c800d024511f624488f2841b2ca423e820ca1af107c3da4b1f82f215e2106c20d00462bba106caef222e2ed403883b717b22c7c3cc87a30e9a42d45a2803d024203b407d86fb041a2d9258fcaef176a2f6488b8071076e07a436a90d71d1e2c7c5a2803d048608f45bd82f91696082484f86fb05ba03b45b2907da0fa0af258fd11700e20edc10385b10df603b4090803f173a119c58f50d78e8e446488b803d048608f45bd8b4b0412048407680fb0e0a2d943a990d6a23342d45a251178b12162c026804b222b2eac79b8b4a88fb11f45948f3f171209a4889d04f168944460d6858721e5418e20f9062a21f16e474650d785ba427a591c5c30ba923c624480e111e122ee26988ba951312245444b1ba1ae026a45dc531153911f645d8b1b17a62ed486786cf08fa2e745918bc4a16f161c2ac8a809647136485b447d811611f258dcf410116120245dd0cf011607b40ed81e30b0e2c8c58d81b3163a14c48879111159603ac07088baa2232c6c59190cf163a14c4045808f03da076c2c380eb11f5443e298910d8b0e27a2885c02d1ce5442630c910781f60afa882ce8116c9429630c90a4a207162453650d7a1ae0192880c4ed091216242c58a8ca1ff162454c48f3809e17141f148f18b12161c2c588f1096e23ca87ec5870b1643ee04385e708b543e630c82bea1ef11cc87750f581c222e2879c6a90af143c600980b0a1df161c2c5845508a600342cb87a4a1db3e1c34a50eb8b6e3bd2874c32d06f9439e2c485870b160fd41fb859d21cb004c22d50e3865a0dea870c6cf0d8e1aaa86fc0fb02414376006845aa1b7186431850d9818e3e6a778cef10231403606385f12019435e38e8710a1ab1bac1cd50d38ff6))) (q (q (ReplayFast.packedGroup 6 0x48f64a2831114e5479e8f3894aa4772efc15a51f1a3e647c291cc93b03e225f2889c12b2225063e1b0839d1f5e063a91bca5b149e128452452358b2e1812919c5670abe2a02918c1f506c20e747d781849f6307d41b08fb10739487636d86cd0db21b1490e522f8bbe115a916c07900ee07ba915c03b016148a6005800d01b5489e081832f0571489602983f8a447178412e5221855204c290fc08303dd4876793823aa437045c48652198016004c05c52179542146c53952158a3a294a907c51d0dd20c449075213862214748fd4f75a04e3dcc7ba52118bc2096a907c3650226158c0a8520d825618dc8fbc51d061e47da905c51d23ed48263b78824a40f00e474e51778c7245da902c3611dd9426684c842a93430c044d05203802e0fe2900c0fb20910e760fa8361073947fe2cf85a30c0947f6088836102a307c40a8839ca3f7044c0fc83690aca1edc0a8c78f0f261cb439d81509d3f04a431c8e9ea2970d048a58342a3f347e417d50958622425478c46af93da1abc4f051f983ba0d1a8aec211042a0bd2521c5e12259054652181509d73009c75c91148fd317fc3f44d079c3a457470a49e39a0e135467c491fa3f2273448f851b13c547e68fc851f0a3a27128fcc9150a322462889c1f9222547de08a8e9ea22704441b09112a3eb1414280813907f147ce1e083bd0a01354e10a83c10c4616aa4f3c04700c920b6415882d0b55215642988550b55213e426884f0b55144e4f385130a1a278a4f3c9df0a32279a482cd53080e353a050c0a11232045c48251f19d12141a357c51d1239197630b862e8cb71974357865aa3df036c0f751ed8d663c328f5c4b50aa1342e2838d0b0a0147a603f825ca3cf298c28f8a84a3cb15440ee850883131cf40c451e38cea0c928e5c7ef0fc2472a8d8c6e123614786089818ca3bf05b42b7854ea3bb15c47af4e9f9d3e19628edc097022247528ecc32d04b5475e4fc84a313f547562b3818d0e7a1a728e9c019002a036a8e8c13b05f5028608880a0a39f013482191cda25201928e5c6950d6619628e4c375057d471e538851f15652c260fe8b089a1704d42674cfb99e633ec2028d0a96e300640b48b70a38b077417d51c382520b8a8e0c0650dff1c3c37f4ee786b23b9a8dfc54f0a9205c479151bd9d862c028ddc12902a146e679b842e9a8f107c2098d46a36f01348b39078a36b1ec409e51b3894a293a8d8c5610d39434e01390d2a35f0f9c30251ad820607ba8d5c4a513b939f673e8c8ca35305dc0b784cea34f009c88a8413009a3ae28d2c13b05f1468e2da8482a343106462a519fa0f61d1a8cec027005a2fa28cdc6cd0d8a46661bb86aaa32700d48c95175a2ea27b28cbcd0b059a37428bcc10322f1465608084cea3271c1c8805191805a3aac59a4003805a3aac0014ff797fa0b3460f41bf82c23f647fb415782ae2fea0c6c18d037a063a0abc2cd1839054e0ab81bf02a5290e0e2818892832504521831114c9463e7038c2b083e37ca8b9c07922e546360d7847aa317462c21184151801462e60284191a9545fe8bf8ab2a31305dc1a351879dbe01aa8a6d14d047546160259162a307170c85391818e9e17528bfc95b0a3a2a7a8bec17702da0e0a8bdc05709f60fea8bcc32f057d45de3f78658a2df1c340325137a26e0192878c6e10cb11f5631c81290fa926fe00590f0934b45bc4d282ff137d45d628b89e4a2e7065c0584ebd8ea61eac75e5171804a30028b7c303061a26828b6c15122d707140c25169835e02da8b3cf1d00c9459600c80b092cf429c66140a1822a259a04fc6690a59000e0508003013d458e014806522c33b7c3da4ecf88ee3b3a8afc7a121ad27061478604936327041b1834b136127064d38357138145762338c92a2b701ec05a515981fe0af28abc34511fa05cc05c51558052107c8a9c04b214e454689a8064a29f07f40d84f5b9eb60f228a6c01304b9452e041825ca2930a3c12d463383f618ca8a3c5df1e890ad62d382b4a18f19148634b8983f62e22450c055114144e6371869ca0031a3480048f197e223c275ac3911d6944062d99100977f04dc5df511f86ca3d2288ac027216942de2b190b697c700d45f150318c8a40c2811c35d204523662b788d89ec307d47b04f598ada3d627c0c56f1f011f9e1d987e6a207042c88d4a0b8b0e282a880c035079143fe10a821321ef0df487ac38502d60d1a86bc5af21ad3b7601d84751db9434620e84e30795432629d8458a18f16a42d38e89003e0fbc2835073888e034c24b4fef8c9a3fba171c63905c540ee81d8a6ea0673aec819504182da153281dc8fb094e2a3a784c6851e113f3602b83f69c5b38b4620840118753cbe0ee81d503653c260b684c10ade153275dcebb094e12c45484ebb91ea129447f4eb78bbe116a735c5c707f138be36d86d30b1204e42838d2780a607ba681ce6b11de129c53b4c43988623fc25588ee988712c42568a82977f08cc17c45f1949e129c522448b818e17c42454bb99772333c1648cb097730b541658d2697130e6476987d096e304840d94b4b83fa032c0f74b4796962dc45a3840b18792dc65b88b4b88322d2a5b8cb4718712d2e212840d1c5d2d1e20b840118852cde30e82be9613162c06781ee960307e40a84ae584220ef42e78ed0955307d40fd81f9114d2a5e2c18aa892f7) (ReplayFast.packedGroup 6 0x1102979cbd7084a2bb2978c5f725df1bcc30652ed8b0610a45768ba9004e473a975c0e115d94ba603e80b4a0bf11ac5e8443b8b0a160421d4f358b022a723cec79d15d3106420b8ae88f3b2e5c2128ad88eab01dc03e87da8e0716142c1905e887701c421d44bb806613741e387030b02160c07884ba849f0eec1e78f3482c71614880879d096501ce3aa8073049e058c37d52e780460192831c5c300961e648318e8f1ff5443e020910ea0d341a453152e5a4222b4c3ed52e38c4a189c3f450b38726190c36e4e67810e42ca6a3c05925c5300e733823a920b300c6a38904a5c7173c1fc4c03980e30042028c029ff319242834f8d866a3fe249ec61d0575186e30f861b0db9043623890d680c7043403147b98dc219d449e8f8c8f3b1ee43ce52e18c2a184c36e52df83f64b320c5c1f306e2023c0c552dd8b6e18c296dc683068d4b660fd92d786ce0e7a96ad01306493ab60638eac8e6b1cd43c68398a5a718fc31e85aaa5a31904967c3e71016079424d52cd8c6e421a965c2a52407036430192029d873b0c93e52c98d0219f436585210c4e342c1f68ed080d70f9c80e406986d23eca000c06b000201a2963c5950b3247d468584cf002a0fe2962c5cb0db94b0e2dc83daa583313450552bd84220a4a901c4991e260a4a1fbc05307ed28ae1ab836314553d8e0fd839e9c8307ec8454e379c82136c71b4e8383f63d8c07249b78c2e13224d6c9b706be0d2c4d649b79d0626da523c5a12405273e52389b306c6273a523c35f06da291a80ac67503793d1e0f98371011e06fa0e0c24105f506f61a682490dd617bc0de827d0382071c80a41bd8ec61d843c0878b065206f47a3402b80562f62928c3bd257946be8d79250a57f29d45228369130937a66f48df1080237d2868c02521a1228607f88a0938317844e052a58b664a92930c1f724c142563739094a3870c248e151498bc245228eec68123b9469632691a4a06304d481848d98d122362803c377200d3a4e1de8e92a2eb45d448e52bd8b8e16aa94dcdf308da3232478c8f115423ff44a85289936a4a244b24e339ace4a6c6524c9d993a118c2368e32993b325c22f8c9ca5770f9c7f7415582aa3b0c1cc52b98d9a1b4c28481dd0a994ade2ae8a9ca56b113c2bb49df825204ac50f49c18b92270248cc9c5123214544ef52b384d231ea958c11302a14abe69d8c8d04ca3652956cda5194209946b052ab89422a4a513d085144d29e603a8a78a553012c8a852a7a0b61aaa952c5af1acd4a8e2d885b31c894a8627f8550a53f29b428889449b3b21e444084ab113530462fd8ecb232d303e6ce8c0f082e30426cec4251b394a7694e8c35082e30b294ec4250832384a417c8f1105d4a6e1328da8a17f2fa485f8c08a53339642128c50851f0a3c9114d359962051469a5297891a02ea94accf3028a37b2446cd511b3e098c70a482f905e22328c3c7b50052461a935c2631c4d237e31188dea47300c45f94a27a52a25f24bac97512f226cc1ac8a269cd349ac91c4a918622252a24fce6914e22a0c24f8a90a52b28b41ac89ba92eb25d41b2834f135125d64b1834d12e93c2e7858994a52732342318df89bd3105c2058de8a5230c2474f528fa51e2a1290aca5d242a24ea947c94b0a3a29f2946cc932517366c1328d44905f3ff44175289869e0d944d5508b8dd2422c1d0528784924362942c1fd01d54a0e50983b914e5465636d86d923294a062d99184a4ff485c4a289510a32257293ec6eb074124962d99192860f0c1c18889249cdb288c182895a9cd339b47348a6284f7092413d527b8422083c1224d9d883236728d9ca5b2366291293cca5b149229562558a44927323c452a9215127149de3f2860aa10b42144bb834d12d142161b2834f135d0ee637486510c720ee48424bf19ffa2fc44a85275814a02ac743519184ca4642939c1d503ca03aa7b7ca3114de3dbc4fb5271885e49be9238434a4db174c305526b83f207d448651afa35e0d441b48976a35f29041a789989e0f19d40af81889bab1b340b78dd5068d06260c486988f0f171c8d7477b8ee22092171c3890c720c0c15486bf0ef61e1c0e2c2e3038a0c9a77dc56711dd38c67838e311df611c4719495392a638b2845d08b0cb5499e28f9266a4d320047d3404f809e08aa933c06102a53d362b28f4ca227145c8894f359e6a16aa932c3e70a1127ee06080bf13f5063e088818ea4c7128c54851eda3da43c2930c1f903e222d28b5ccd71b560b346964f3b8e7645aa627c6db0db2313c79d823aa4bf068c10148df820e133a455d25f11be0c3c455525f86160c34459525d87e6016a8b6c1f1022245b292dc1c524611fee3fd80668be317c446e5217a42e147c28e8a6aa4b3145c4ff52578022006c059520d8dce48328f2c6cd0da6479292ac945094a253a6eac6db0db203fc8d64d639a1e358c1668dd4a4a714b4701525192fa28b41ae8a5ea49f2acc4ad924d8a2e2a9a925c4f3085d49262e383fca48f0f9c29352458c320af28cbc0cf092d42563748a5a9e1712844c64e498196016a6afc6372129313e02a921c9883313c212840b1881313e627840d1c912a6e8cb8d5e92af248c701495392a6145428f851b1535254e78589530a1a255a921c55914b149062e383f4a46b165491a523f802e004c00582331d0e016a3b7c76f0f19)) (q (ReplayFast.packedGroup 6 0x141c29e860f158a13d43f684950a761134324864103d615fc9708831210216d42154831960a20c45bbc3bf175e2e8a418c89f0a3a20c2582cbc708d611bc5c78b0515e716d472e4ac58a0e03d429e860f0fda125422683bf0c9219040f5857f25c2033c5628b4f0c5216ac5058881104220c441d92f724ae2bca562c3d5097e1834561ca6311c612bc53847ed8d9613f4989460f819e07ac0f2857f0dba183c1de83f1091e0f9c2568685263a18346218a628c1f14242a18494895b220443c84ad104114f62838443092a0f9c29e927f0a5a2f2a29ec507088612541f883e7077a03d40ef8f5903d615fc97081e503ae1adc0e481c30d62190476086dd0d122da430785050a7a11ea307c3f1077a0f9c5b4844309e619a47ed856f16ee183c1c1929c8c1f0d241d891ae8a0f03d406781e503be1adc0e481c30d621b4c36685ff0bf6124c24885070a120f0430b87ed0a422da430784bf14c625147c08f59130a29d4560c36f16dd1fb636980f503ca124c28486170a0e077c3f68f590c5216d4217852c8fdb1b4c07a81e50926142430b83c10922033c2fb85fb0bfe310c30784018802298a307c5f7263a1fa444d84af104110064408ac281eb1aec35b81c30d6203d428587bf08022b04307852107ce125c24d83bf08861134440894b150a1fb430b8ac3969e16aa3f6cfa72572285c2a983091d3e196408987ed13161f845058693150d183e560840101ea183c27984f9158a1f6c2218a6307aa2e6c2bf841717822b0c26c86dd0a7e2f3a562c0f50a5a100436680f51582183c279848d1ef63f6c85583bd0d6e07240e186b1158a15b49798b7794ea25144c28b7714612e0e7368a5a958b2204971857c8c1f125c24d844314c60f543074ac1880203d456285211582125c5c5849a958b2b1420080f5174a14b2560cac108ba0f542008ac50d0203d41de84f309f20fcc5db848d0aa205d40b88b83003d2ede22087da958311741ea8401158a1a0407a857f1b3a21e42fb83c509362b049814ba587ce125c24d8ba50b3616a43174ba5877e2e9497d86170a761fa45d7c5b520bd2e9622783bf0d02077427b8e890a9a2e0c1ff845d0b6a3a9c5eb4ac581ea2b145cbc5210c592d7e2cd85a90c512b1622e840101ea0f5498d8b970cbe2e2c220c57f16be2b142204b8b889e0efc22e83d50bee36745af8b8a972f14b407a4b8b97a214ec97d8e8917072f0c5cd84dd08da2c9c01b8b0e96df15945b74b778aca0d745b7cfd31e992d7e2358b9a88831b7429f8bd087ab16d41ea4401880211043ed849707ce2d7a5b4c5b507b600442d54b5f877a17dc2fd8581112629bc5569251095612c42da8a8111f611fc23d80ad13d2264c2bc92e30d522abc1b585d3170511062008581077e11041f3889309361fa45a7c5b5085d110620087bf01ea1604796844109e612fc53747bf8bfe0fc424d460f891a12fe5d2841708162e2a220c0f5080214b42c0866912b229bc220849b07e23cb43068aad096223ec25f830b261112fe5bb841716d1110653785ff091a3cb47d38de906022882200c0f50d7616042bf81c3039a1ac430c861708021104537852d0cd23aa44ac8a2106022af45bb92e1081612345b744418a420f9c4ac8aaf1f4e10ee5108309241510062c0849707ce4bcc53740f58b02160c20093190bf617dc3018b970c1e186430b931107ce12345378aad12b212ac28d8baf176e2d7c07a84bf0f7e1ecc220843b169e44b45824b978da617ec68583e7172e16d41ed801124a14c6620085810afe1f6c24d92a107ce0fc47968ad914dd3cb61df85b507b60f54008930e972f2e6c5e584e309aa2c9c7968bc2880315fc20087db09360efc221844d07ce0fc45d983d526324a842d5931f171e21e42108b96a63f0f1443c52a1a5c2185c950531989360fc43ed844d08860efc2bf9081110216ac98c92a18c26079c2825081877e185c44085aa976716d43d7cb9b1796135426f8bc30a762f42200d02f176616d43d784430a761234200842b14c6417e82f8b9a976740bc30b86d323e617ec2ff92a10b551ebe98e85b50b5a2ecc5cd8bcb17ae105c27184df0f5e2c9c5e89081161d4c762da931b9766117c5cd502f8da640bc98852a180224a8422e87a508ba17dc7db8d9ca5431b3498d81dd1102110c9508496a6370044369880b07b62b6443c53198d0a1b743ed8645089a16aa967c6c50d864b3a98bc59f0b420fc45d1531582e2007a7fcc37113b92e8e3f48495093611340f28ff90b55100698a8b8f08022e8a98ac409082a2e2a56ccad9171e10645704ad98846105456c46c783ba07943638550a05f1b34246902f0a094c4e0ef848f0aa14c46281850103ca1b4c24d4af382260244579530f888a16aa986c495092e1b4c985c1e50a113f3e24a84970d9a3f3a7edc5490a961b347ed4f7b82ee3dea445c88914d6222c55193050d0217dc3f48a9f098212ac2a4856d14f94c2614f8a58a60f160c54c5305892a1f6c27983f103be1a142a8530389f21b728f2d1e509291a1634286890b554c062fb87da974b2e942008b96a5ff033c24d52fd807e0f6a97dc6d3091a142297cc3091d52288297bc011003a047297ac5810b062a92976c03901611c0e2058702a5d711bc5874ea7847e0f547538b4325da4bac58747af805e10ec3d783c8888316142c080750bba) (q (ReplayFast.packedGroup 6 0x1a42c1888f11220c8403080f50d8a29fc2008aa7095e12ac47c8a6d019e3daa200c6f30dde18a2034c58301ea16d435881c303921adc19083bf00d229fc98e87af153101a63608fe108863e042a986a308fe2644555808b0a0e2a9c37b806914ad0efe19080f50d8a1b0433283bf0886125436384f30a4d0efe07a866500c218bc07a86c50b06169c53f83bf09e60c8424a844d110601842ca85b5097e10021dfc0f50d861b1433283be8b4f03d4332832100c21b1436185a70d4618a498e853b077f14b429383e7077d169e82f80f5064220c47ef43218b4e0bf42c08583154a0c843f98a211d52237c752432181ea0c842d386bd20c11fce19083030b4d1af62c08583154a0bf436286c307ce0efc4ac88df25f1169e190865100c203d435d858103861ac42c18aa50b4e29bc1f392cf0a1619645a787f70c521e541d086f114b1169e19088890fe61f9407a86bd0b02070c35885a724da2ab22d3c6ef0dee2ac42d38a5891131aec35886590842195a2d3c7f70f2a40d2190c0f525ea01843628581112a224c55786650de64b445568a6f088212ac2588a8111f6033c3df930f0fb501862d386170b3203d436286c30b02160c55283bf07ce29bc190850503ca25643ed80610b022a7428d8ae080c316040308ad911f6397493943218b4e160407a86c30d8a185c2c18aa506420efa2d3c61701ea1b1436086c30b061b1c22185a70a9a41040ee8889111614145828a991322158c5de84d709aa2c847a08b929117222407a86c10d8a185c36384430b4e15340ef849b1012417a444c0f50d821b1430b86c70886169c2a681dd03be126c361858314fe0c84282480988520f523f6c9850c1f04444a245a781ea1a8c36086c50c2e1b1c22185a70c1e199429346c7892a4c4c3ed460f8b062a6430b90af0aa21ebc5e58bc31e82135c59345a781ea185c36286c10d860efc1f393130fb6110c19083d515b20f663d78a6a8643199419043bfa616126a190c3e70a5903d635b81c301ea20241ec8553077e166430a86170c260c8498683e71e6a42ac7bd86c7262614143ed888b0bee29ac4c78a39153e0d7425888f71f120a7c529432181ea160454e8443089e0efc30b85a90b4e0f6440480f503861ac453e83210db617dc246849125f640bc54f8fa703aa04e428584af095628744a888f714d6148455080eb06123eac74f83c18222263a190c6130c3215fc97092a11d820e4c10e8af115722aec51c8a1d06420b7455f909315790efe40480f513720efc1e088890fda1fa4982844d088616ac324860f0f7d1fb607a83d9137220242da880d153e1fb42218a7d095629ac1f3842e8fdb16d42a986b70392070c98e8a7d0ade15b423f898f1546022c54b837113c10f0640480f5078216d42208fb714d50f0640489b9077e03d42bf88890fd90efe1e083bf077a47923f6c7e9262e2e8c34285ab089a1f6c0f587ed0db926e607a8f3487b303d42c083d9153911062da8ad887b3202407a83d91fb63f3c1e0861709fa0f9c1f884f314d611047ee87db0d12183c5b4847a888317ec5b48ad887b3202407a857f08860f640ef81eb0922123c970860f0d96153427a888916ee29f21ecc443089a202407a87bf13721b2c366861509360f9c55b80110b3622041ec8440956f0efc2d585b5088229f24dcc57f101226e43df8443089a0efc07a8ab70b5616d482f8a7c956f03d444449b98c2e15340ee81e125f64b82404c0f5260d1ee618b840e885711b45cd40f58856194407a85810b062a9440487b91372264451d86290b6a417c53f844308f528ee30a8617208126e62c18aab0aca2f423dcc0f50b0620245558581154a10ac32886b70392070c3dc85b5101a2a9c2838a7f13724c72283c553088615bc23f899101162a5c1a4835d147605dc7bd84cd0a0d2a5e7ec8efe8f73154c2158651101203d42c18aab0b022a943148617152e29fc2218f550ade3dec4ff899114760d743dc824913c92a5e404842b0ca218a430b86150b02160c07a8aa508ba15f48558a971cba3f1447c84af101a2a9a54bc5810b0603d455286170c2a42ac21586511373149c3d748098b0603d42c08aa5101226e42b88991022e287e08f8b26937316042c18aa50d021aaa404c5810b062a9434086a91012110c53f905f106316d472e880ba5d62f42404d1bf0c2e3f6a29ec1770a0f1a341a1442b81ea160c2158954895b20243ca839e885703d454b85810b062a942158991022a141c5558a0b189a2adc25645078b0603d4283836d13c9141e348858301ea2a5c08a842b1322160455285070c62185430b9041164e06b45c345078b6a2e6c5938b87189a06b45e184d917a110ae2c1842b14ae0e3c08981790d6e07240e186b1023e12b45608aaa895b160c44788910b022a942bf868125c642cc36e8a1f0cc20c0458a442b822605e42c1888f1122160455286b70afe07240e186b1072e10ac555868125c6047c1858ab7162a198436e418f8616063a215cb6f06d20dc44dc41cd86d22dba07ac0f503ca033c21581cd0b0223ec557843b095a29ba21dc6410a42202a0e6c5810856141c53783e7169e1aec2c081c3039a1ac44ac843b0ca219747d34507885603d42c080cf11f612b6258880d155910ae29e80f503d615fc28392e1019e183c3f68495077e2b1427a842b095a2ecc5d1442b81ea) (ReplayFast.packedGroup 6 0x1b041d84e3589ae38d2678c4d319e13a7e1dd83bd168d3a5626b84e31c191a5e33986e50d2d3a2e0f186dc9cdb190c17a4e5582d60cfa729d06321ad1ac632186b08b8b4584033404f8b8a013a0e7c35b039d38e629290a90a1113be0ff83791e4912e609684b909dd37ee0ee81d5036937b672a84dd1a1d367e7148d6504c6369a6acc5f70929352e06c8e949a530a6412e4d0ba0263b1a66fd0f91002040c092461f8c3e132265ac565131531ee33a92d48f131a0426745438dba150c570448b8f12122a5ebc6ed0a4a19b25e8c08508b51c1e91691ee8b6716cc3834bcf8dda19b25e5cd5108be355a5e3c1071d492f0e6a58d5909ba32c25e0c135171d2ef636986c50cd911460698450976f4a8c9528d509767189431385aa8e0f00d438383ca90631bd4418492d927e0d5c4964baf8d524b725d4c25d04b22e962f283429747172c32083fc973711b401783c897271e746524b8f8c82141204ec07101392e2e65a82cb1a512e1e2518a4e96ef033c064845696d30ef41f6813516d12dbe8eb88d296d3141426285aa969f16bc2e18f5a88a311443ed4b4390023aa2593c5f724912c862b98484962b19348e84b0f883e3c4486b4b0586ae0aa47f8901b02612bc62e782411d5208ea576cf1d0bad14fe2f1853f08b12ba604385e704b92b8630d84ce95b344a48364ac58b6a18c2561c6fd21452b0629d84ce957f0d3c7a44abda4d23aa255dc25901a64b9255cc5970b4618c255bc1b520b606c254bc6170c612a462d184ce946b0aa46d54a218b123e7250fc61d0581278e04b8fb28647057c19149d98276193411682fa93731ec4090494da00e0d0c3438630912b256c4a584a1129d224622491be911f1a0c775488b87ce465a444c41f20e1221e2ca859f0c6107161ab81c48f731bd43dc488384b201fc90f4831862e190c336480b99ca13746f947f391be3e9a3e6ca91061625320a9c1530f5f07e47e1479f88de325a3cec46d1c891e0e8da81ee8ef731bc1318c7a8eeb11b401783c91f96026a381c70313b20d444d5470386ce0d3451a46bd9bda37ec26e8cde8d7732842318e4e8d6f084c95e46b18de60c643364693872604cc8d686598c860bda2d3cfa9036116166cf8d5104ca325a114d09b0451160e236846b194515ae29c8d0d1c7e1374729453993c6138c26b8e38897f07e40fd88b08417082c03786fa8977010496144418dca0c343db878f23961e32059c03b016510ae2d9841d23250f862d891151f2a42721ecd19f1ce5071618182a90cea1b840e287fd0d2907163ba877f03890f161549023022e1dec3c143bf8d2a1ad430541c9a00e05ac78a9133036905d62ac8eed0f9a14e2034c3950c021b72030c58500c22a2c034898d129e044c50f416382ea4c5207ac6f50cd901a6030858502c601a456c843514cd01a60b1858500c2160454780f50ade29dc545806914ce0f145cd40698a1616140308581151e03d42b88a950aa601a42c18a8d0d761adc358852115261fac4a7869310061fbc32c82fd06123aa450d416380c216142c08a8f01ea15bc2b880690b062a341ea87a5001a058c29086290b46185430b84572155058e03085850b022a3c07a856f1e82253c5938bcb028e2bb207ac0610b0a16045478583151a2214443806901ea058c51d816d03920f6c01f8e8b20662f94190c4010c1907264428887039228ec46c85ab0c920f441f6832123e2112c24043219476148431741c991b228ec23a803b014e477474483db0c521484127416381ea01a482b858500c2202c53b40f580c216140b180f50909061e256869481eb061c07a90eb1685061e2c2806102c7417c53b40f580c216142c08a8f147601a4443888508ba23642d5806117362ba42dd85830b0a2a34533910107da1e645d486fd07c101a62c28061110e22142c18a8d0b022a3c2da85b700d20ffc07a818720be29dc242844b17ae2f445cd8b4302c6440406e87990f3e1bf43e7870317520fbc0e48179015e15ac00f84d909862f0a0e4c585131a3f445938111129d070e3608fb4830f03d42cb80610b0a16045478ecf161e070c53b856f030d070e2da842a830f16d42cb80f500c23b3c58785850b022a3c0c38a950ada10ac53b418780c216142da806907fe165c07a8ecf161e26342c08a8f0a76154c4ee86b70392070c3588371012e06245e184bb173503d62da80610b0a160454786b70392070c358931d14ee11ec23f856f0aa615b4045898d152a3fe47ec869680d316d403085850f3a299a030c1c90d6203d43608321077e01a496780610b6a11040c386ef0dee29141ec8fdf263a154c5318f8108fe261495f808b1f650f660308187077e110407a8069259e1bdc52286f30b6a0c840e1844314c6417c29d8ea524fe4a0a0c3c3bf00c211042da80f500d24b3c19083d9077e018422080f500d24b3c2da83210d8a1b0435b81c903861ac47ef931d0fb6154c3518a6314d6033c53a8f8108fe2f2c3498b9b097e022c40384e30e76061a030c3bf01ea1b0c03491f3259e0c8403086c5262e169c35e8d9d0b5611343ed80cf0d8f310c56146bd81ea018420045a781ea0c840308fe10d4618c2283ca6b153e12c447b44bf930a07364ca84b1117901a6190806101ea1b0435b81c903861ac42c18069097e3f847c086a3132218a45558a990dea295c0e68954897f))))) (q (q (q (ReplayFast.packedGroup 6 0x3b520ddc3bb037520d61dd8ed090670eec743482d87763a2200fc3bb003d16ae1dd85aa90573e1c34d4829882e2e6a413cd6b04ca31da0aac1f902a906f60de847e903b190429090c090330784745481787fa205629384328b030dc42c047d58dca3f7a3a8c05915e11d0e681906885bf1ba416f42b58b520ad2382d0ff003909d62d482748cf301ec7c644518bf6114233bc3bb04e621646ad462b86ba3c1a181c30322ed164e1b691da8b03025c8ea433f98224bfa16fc31122250b760f88f4c831f07e40c742b58c8e48ea157c30b23f909de20991ce84eb191c15a424d8ac64ada112c5c9189d08160fa9204837b12142b7845a80e715cc240401d909a01cc1098859114600720c5c1651fd5007610a8213003a30cc4334073842a084c00e8c33109a01cc1a6886680e721bc14f80728187033c3ed407380e60d2c061886e80e701cc150821504260074619886306be2102061c2a100e70854109801d1866219c00e8073018613bc3788ecd06a621641c685a90b3616942d0831b062a2064428884b10aa20b441f80bf0bde16047ee40c5859232e2039c84d00e60854109801d18662164124886680e701cc42640c390b209cc1524073842a084c00e8c3310ce01cc14f883b06b201cc42c82a310de205c44d911f0bde06f43c586790cee1d8413e80c50186084c1078d1d042a36441088d69040a366460685c30b62009c3a185930e0a1d441578ffa80e7006c00880b1049a083c10992b31a41007600e8867044a01cc42c82131145007610a8213067e05ac34e801d031609dc41d418b842a084c19f816b04ea022c0c5801d0dca05641a0866f044a3ecc7c481f9105109de2af889283170854109833f02b205ac413869d044a007403987d510b20e3400d8211002221b442e88390b02157c13b881d01623e54047818b18e60b7c63e42778faa0854109833f02d620e400e869d10da157c2c0882710ba0d0433782250422360c11282131b361f5442c8225003a0e3410a8277054621cc37186991b823bfc3fe4275844a01cc126c20f04264a32112c01d00e61f5410a821306ce0dc47f88e551071007603987d5042a084c43a801d069a0d944348e551079007603988590b5208542cd8213003a21a41248d910552218442d862a803b089417e80730faa21d410a820f04260cfc0b58159107a07d41cc87930e7600746c88d1d059a4a2c0c2401d844a0bf43ea8875042a084c19f816b107a07d41cc87930d3a225c2c0882710c205643ea8875107a07d442c838d003a08440088833023604a408881d104ea32ea112c07310b21f5443a82150426093412488690d3a0cfc413816b112e0564430883d0b0207d417f82250f260e62126c7d510ea085410882131ad236446c982dd10c2216c45283111065089642c838d042a084410982ff1b5635dc6c982df04ea0742039c7d51086215c41b8225106a3d843c5877f0f261cec0fa807310821a744258eed108d08963ea8857106e210c372901b108228d417e839b0f161dfc039c6750dca205410a821100e620fc58a885b1092214c41585171abd01ce42c8215041e08141088213055236446928d6d1b7e0c9c60a824d044a445401380730e8d28d680d88410faa215c41b8843042a08445af8a351cda20fa51ac2ff1469406e10a82131ca920de4218215042620dc1b4833f02d620d277fc2e10e89216e10a8211063239b23d9c7b314f120de80d8842904f0854108821306820cfc36591c48fab0a7c42c8215042642a43ea8827106e3bfc42d883f06b6228e1248d9a906f1f5441390a9106e083c00d8213002202c441f83712519209e41385a9042a0074107859b0036084c008862b0dea103c1d8811b03a60cfc0589081251a45ac180882a904f0c6c5af47d5904e42a443082a10faa228a854c21504220c5417a82f30d8607541d847d5906607dc85488a510b202fc3ea88692266215a3eac6e710b217bc1c6821504261a741a0833f112e19bc0ac85810fa944ce41990a9114a21641248ee90eca1de4894c2a9238542a610a801d0422084c008831b0dea103c1d88e6d106620f408d81d310c2044419f83012102335a84dcb150a4d4206840835706da2102840c85706a621a2695ccb7058e34aa817c01d0022048242cc8590532226c14b902ea0db4b6c1bd50638dca4b6282fc6ef0c1940be41088590d6e408e2548884a0370d444204ff983f649f2294cb150a513fc6421887506b6218a7efc3511ec51ade06c86030d6d3f7633d816503ee1b9c3ea4f9d8dc61a5234ec1771f391a6e34e86ad0d353f6e1dd8b1901523ea27ecc603245d3f4e1bc8eea9f970d0c19f8fc38bca44b26a6c3bb0de63532778c65f0cca1b726fec4e509ba37f2716c5c30b62175a61cc033187103c601980f118733bc41e544099c5a1054211840918713ede2ac856515613ed60fa81f311b93e7610a82130d1a0d1a7cac1f503e620727c0caa907313b0e7618c2d0826384a761c407080a30d274fcb19036121f60fc8ec316010eee74f83bb10f93dc637a86f305493dae32182f8831702fc7b8818a9eb70dcc2074f49861a4b7a3e1c4e70f861d8a2e2c0290b89278e0b0855d06ca278a79ace1508be387278ac1f725211bfe37f80669e2307e493e43bd8dd20c4495843bb87760ef42174eff86e63952763c3a325193a9e19f834103a6) (ReplayFast.packedGroup 6 0x945ec802b1756012c8958b81025a135c21380670e1a3a3c7fd82a9125d12de1e084b717b207a41668b2d021e2f4c35485871de615d4328845d175607a456a8b0f221e2daa25bc3c1059a03bc153810f17a6161c5ec82432126433c354802b17662ce426b8acf004a012c213814710ba1c4c3948b1f02310f061e084399652043c79f8bd287832c5c0878bd3041a44ec57f41e980560f0488d82c705a216dc5ec822305fa043c5e98587087219440f48b590d5215d422e8bab221e2d6c5878ad083d316dc36a81e905f21864230c2bd001e3a3221cc10f17a63bcc317861916b10f0601583c116520b4c5a243c185fa1b540f4822305f20bf40878bd31d0244445aa8b2b05862cba193c301141107b65c8842715b504be2c4858716ca13445e2412d95ae051c5c0410f825e2ca4096810f03b70f044a8416591362a2a097c10f023d04b609684d309b6446c5558bcc825b433c087812d171a1394097412da19e043c096812f823e2c72096c5b5021e04b4867846116ea2b7c0978b0308ea00ec5d683db091210a45d0412f83da076c045817f01c203ac45e412d825a15642c3858b151d04b62c5898c821f043c57b855303c6076c41081b3219e04b426d84e5175a44845c6412d8aa6078c0ed8821036643ac0968af708c2154c0f181db104206cc0568b7d0b0e2a745518377147219ec0b2812f168904b62a981e303b620840d9810f0d222ae48928bb4821f043c09684370b0e2a748678fc6825b2bdc2a981e303b620840d984db219e43ac59c410f95ee161c096810f0aae04544ac410f95ee04b4230855303c6076c41081b3015a022c5be810f064e04544af432786f2045449d42b592060de446e410f8692161c2c582b503f6043c5478a9506ee0b4c1668a371a160e62087c4e10db216242c384a9021e2a945568f4925de2aba087c4a701820edc2bf8535087207ec1c38031040e0b4c087811507321e4c39281d101ca012437f42b5822a22c2096c587153a04b457b84610aa6078c0ed8821036602b45be85330a6a04be1a488f715460b4c166837706f228e4529832703f6404c1cc412d95ee00c410383b708c2154c0f181db104206cc05680af014e12dc5be81790b1215fc2c3858b11ee2a2c54e8a9905a614c421c8535056a294c384812b025e04b43938118856b162454c8587153a0dcc51c8b05143a0c5415a8f2916e52bde5948821a2062082555c02b22562d32479c00d00320482410c82116fa161c54e81a9096e43344794709870e030483181fb0e1120868668b7d0352042c4108377041a2c0c2698b0722562bdc57e4821a19a2df40d4810b10422aac608482196fa06a4085882106e62bdc316831b18292bde0859103041a2bdc162910915f520862c3855716fa06a41a48a590dca155c866810b1042134c60848218b12161c552810b1042256260ac20d15f912de25b89e1221a155c23085530db2076c0f1858b036602b446589dd13de12a482f89ea896f2df408581a9219a12dc608c20d160520860fc8820896f16242c389e513d212dc4f04b7d9822154c0ed81e3036a4334230902b16fa2dfc6278c1513c20db45514c4f8b0e27a41b68ab0982b162c2ab8a95120612a489e8ab496fb16242c3858b16fa2a3c8738a8c96fb30440f1855308c240ac55581db036e029c2c38c4f153a23dc298889b182a27841b68b7c989f2aac2c3855711f612a489e8aac982b1b642c3858b08b64bbc8354aab8b12161c5558ab1096e2a8a608c55321c12c462548a8a94970c1450b48f396223f1c87e88f316891f363e68a4b061e24da606c2a30e852e6e6088a8088c32e6c2308c0d13ae29244a581f90b1229fc1af886314f93036230858715023034608ca870aae29f2606c5530d9e3f4a5d9cb61059a2cea53dc53109b629ea230cbb308c12f96005905c88c311845da4bb38b0e162c76c90ef173a11c45884b9b8b0e2e6c4c7898b0aaa264a5cdc587216e093453e4af181823e6a44dc4a9153d221628e8a9290e721cc09a8502910311dc8b4486782ee1a34861834315d23afc7bd470584fa1ad47c246f78cde0d1a34ec3fb168d0c9634e83250dee1b043778704864b2034192485fa22a1d1c3a4884f9d1e1c0484f82db2111208609591188d3b49ec00e885904e6166a2d2cb15063916866848e6319e9166e1d182a4864b0c94578889b054221ba192caf11136221434e801d104222041bb885903f60d242d4859b0b4a1684427886704922e6c86c86ad0dd21d8c195878110b60c94154885e91030e5c0e187048d3b208400d801101620e5c00e838506f6006c2d2869d08b622043548480910322042518884973700741a48859049240341cf4af1a046208244bc56f02da225a55ec9e1123a14444f24a3580ae349a452c55f1e8d228e42981b2912f07f474b489388b2178c355487581ae007a439c5011fde191415e486da04e3b3c7bd4869957a351c8d24863822a0c2c288812b237a0e62430c0a501d5176e01f9038809f3af402745d98bb616342ec485d804a423a42bc5c725890eee1dd8bb28d0b0eec34241638776058a2d3c3bb0b4d21561dd8faa90a70eec7d4485187764b22426c3bb25a5212e1dd8f7c90930eec9714847877649d2421c3bb247d1fa61dd87e890830eec812483f87763b2241ec3bb1e1d20ee1dd8be490730eec77248378776)) (q (ReplayFast.packedGroup 6 0x28961808a249c2317a42d54b69a18e2da48184e0d9242496450146e18dc22ad2705c7270c5d38268058fb7153936d60888ce088cb11947274bc7978e3aa2608c5311821366634383469b231b2c6c84b9197221f4a42ac0a310a9353e2f28d4e9b2317a45da4d7d8d1a46226b4c6f511112e760098b9c9abf065c3948707001602d26adc02b07f9353e19a825a8c37186c7914d35888e1f6a5a1cb431d49349e27c85269a3b07f40d94d0b8a6a1c925aecb5d0579340e0a38c2a99772e540eb8cba99fb46fc2644cbba3d216743924cb9976a12da63ec6cb06620bda627cb7b03dd30be617842e974f34ec5d38ce49873314471f841f1cb130be21a852124913056376871290e73afc43941098212007a193c3271275304634385aa9443288432485aa980b30145294c0787da1742602c93b0a22295a52cc55714b1019e89a8066980700e48ad42b7856e0d1c34684c897f70e5442b8eda96cb2d945fe814918a12fd66898cf9083e2ff250cc61b02023c8a503ca190612281a5ecc1a704052f4e80e90fa979b215c1fc4bc5978a33dc5fd840719f92f165e2841f080a2fd25e2cbf3082633ba5dac64b0c8e16aa234c46911612ece0b1854e975b13e479b45e38bc612da5d5c51d21e12e9e1668db89743198433384b6973b006409e4b4d8b22067c0c98b4c86670ccc1bd4b91866607ba5c6c6630cd612da5c0c07f01b52dfe4168fcc8f2f1e5c6f34b459d862d147044b7d99ca30ac0a38e0296f710bc27d843496eb3a6464e4b7380f63f2c12c4b6b80f202c25b3c3b5076e385a5b2c14d028a34323cbc7971c5529ee7058e1119ce29ec7064b61844608740f788330e492d6e0ef81d703692d665ac8c01084a353a5acc4170832301a5aac1a5033207ba2c4c029009616225a8c4e3028e434461c87a3000e1c5c42e458780f6161c7e8458d882646da2c4c06522c61c342c6907a8b0f01ec2c3819d00aa16225a6c13d03dd2d2e2e18d7c968b386420f8c2e9677217465b4b398e4e16aa59bc23b0e4a05ac90c4af98096170c57c4b338e5202d2597c6f31e021ac4596c53504752cae07d801e965303a407381ee917316d454b48a79172045408b88a6917322bc08888b8963f31bc2d88ca4963b3c0c59a44a7894e232a58bc82d0a112c1e0b1854c894f272c25389dc960b00b4755809c960720b4281409d805a027257fc64123e9082e59a820b0e31187630e82bc894b129455a4afd894a263257dcd55193209946d04af78bc6116a2a2c54510312bbe54a84a712052bb619e826095c709a46504ae182c6112c0444173859a0b4c6da416f82e605bc00f4adf8e02176250cc3050622286256dc37515d2430a56bc84101d509ee2f7827a868343d41a04ad583fa162a568cf3308fd2b3e1968800959715947864ac78aca1a6a33bc67705252abe1408ae89557015402881ee8f2f33b461b8e1b009a104c552870d0e2e1bf43d187df0f2e0b4c6a28aab221e3852555cc370826435c2d784a120f12a960268413028a00940334a3f867207ba51ac4a113b9287e2828135024126e683283191d5124f604181ee925f07fc0b583730361226e22b84550bc61532444c6410a4219b209fc13f0309220e4418889029a051c655488997fe05245f548839a6a3012015c02b1469215e0158856907f00ac7784839805624f2383c02b0e0d150e0158542904300ac570478380561e0a3f8c02b13711f4e01588828f6300ac50f4069805601a2349c02b0d251cd60158b368e5300ac916461b8056186a393c02b25c11c960158c028e2700ac859470980563a6a36ec02b16951b660158eb48dab00ac858461d80561872367c02b1d25164601590188b1700ac51f4589805620fa080c02b0201161e01587f08aff00ac3e9453580563c9a299c02b107114c60158ec489a700ac3d844b780561b720f7c02b03dd10f6089851d252110e60fa83610e6a08121e5c02b146a0fe21e0cae91ea108362c8843c83db1d24380907883c7165c77a412f8b3e18ba096c2db2089043e01384b7202100ae10681e3021e2f4c8679093087200ac097812d17b20f0459c8b3b1666137401985af07961e8c38b8acf222e2172096c20d021e2f4c354812d0b6a18c430c8b64825f00ac106810f17a61aa409683ff025e16d425d86310c322caa097c20d021e2f4c0f19093025e2f6420d81ec825f08340878bd303c6424c5c884d317b100ae10681e3021e2f4c8498bd9025e00ac0f6841b09a7107c571412f97b216c4106810f17a61aa488881e3212604b42da86310c322d842698ad0805700ac5ec8531087208340878bd32222078c84990cf025a16c45ce812f158e2c1c0a390d1096f3b7c25b412f8b6204bc577856b179a445c0a3888901e202448144531821e2f4c2c3820d0d5206bc2bc4439887208361e0812d021e2f4c2988ad7159e2b4416a8acb01f641241068ac68a6314c40f1812d021e2f4c2998535041a2ca48958b6124022c1a29ac1e30b120b548658b808a670f040f1858921962cea298c3c1168a2f64213802b175604b42d884d30a62175c3ec8e8f213e0b6c88245318b122fc2269cbd9084e445c5d58589165221745f88aec89a3135420e85b2896f009c5d343c18486078a0f4c01904bd078e0f48b7a825b04b416582c916a104b615381e90d9e078c1e084b716ce0d0c8678b7f15ae) (q (ReplayFast.packedGroup 6 0x12dc42b864ea30316bc7034bef805200cc5f74a3f947e32327e8ce65024603e407b8b291fa13a4e7498d3a949b379c5268d3a9d0b0ea41d38d4f15ea484474284b705e22e428bbc07b017145861e880ab008544f603e847a8a1b14344a848a58dc6229289ac4ef0c5944ce03d912b850a488a892c7e9018544862af88faa23f040c1a2511b81fe0afa88cc6f5081d398e15e8ebf178138d63f484949b7731bc0be8cb6869f263c529834f1471340693e83a1212a2aca678c2cd1b75168673185a109c233c22d0ce631c6a1682679ccf31a021364684437fa04e0dfa88bc269194928b6516835714bd444e66182cd1ae9374e6b0879f9a1a0b346e945838b061e7a757c4af24c52e1e5c388dc88d33abc234479f8f3e390a888c60d101a48ba578c4bf15e1443641e8292a20b2ad448184a915290936126898ea207128454550ff932214444864335866a0df2485c117022a242a87ecb270c1933d667a8a7c9a870b9c19781ee99eb29fc288894a992b33ac6a14c5d99ea32540c08c5c99eb060c0be8cf4a1eb180c92450f19cce1262877c3e9088a16aa5cac1dd17292bc61d0878b0ec223bc4fc8af114ed43b60d3819b03dd2e0e2558b82a1cf058c2a850c98d0a1532847c1a3032e07ba7f9c39301fe3fca6c8c6d31b21406e15f91ff0e6903fe07f901a9a73301c41a45138a26423a671cce31a720b346db506da0da2a7a7cbc5b11f2e39ca7f8c6a10c612b0686485a3158115162a28ff0a1c3491430c8ef1820603fc77882baa1a3178c22c437fa0820dfa867c3bb0af143368d9830b2165431e31890bba3fe1c9a2f1c5df0bc542de57b8eb70e2542ce92a895aa163189c29950a98bca17845d0508f938e245428b89cca0f741ec5745069806a41a265cc39319714226917845708aa1a245d04c9f993e05f46845075a45e14fc25b42c1867241d41604ad18b3a165c2d18ad0a10311141fe507ba03a3a62836c95b0a222a9a783c02f1e0d41a6016803118b93f764778a7709522a0a569ce670a7a2b4a7a4c5b100052bf64c28afd132928de2548a369b7f1fa424d462b83e2044c2b2862a99d733ac16a82c919a533ae6df82cd19d508260778208972b07540d84b51883a2d422c3cb950b0d10f60f8843c8a1f143c7a440f189ba03c23c4c67d0f11169e00e85a69d6b07e48344cbb88263ad25bfc28d1975291e5238b7e90c3032443046218c423f72370c6e70dc13db60998f6ca02300d4808453b85460c9229ac53b08e6165c22c80190b32133a114c2230a6908261048228929b05ac4a643c583f244621aec35d078907261bb81c8a0d3143c96643bd8a3a0ef20bac35502e93abe2518eaf129e145c546505d8ac22662824c567131d40b681680da96eb11745ba502ba08e2ba42c581a508f5117e22f8df899b340ac66c84d71bd511ae2358e04a08b32f41668d6e9ff70a8c1928ffaa05713542718cdc9d373a6c23f5029a0520d8c815503185ee45744194e199c320844179446b88d637ca815c36f12f940a64cc836114bd406631191a91001212e8ae884a9dff3bfc80c846f19090c9e193892786160bfc4934a4b9496252a812c3051439408e5098945060a291280dc10303dd406677f8dee8acf158c2b38aa29a7f2ee46748d3f059a36f2515ca2b15451ede37290ed0f6d071650289f1140607144f950139276145452b500b905a14127fdc83b1c213fc608088209fd719045e74fdf923a27b418889ba9443288425b444183f20d8c2204bc58dde1aaa4b5c96b13752d164828bc505aa2d127eec33105753f6e04284549f8f028c054801e9efb3df44dd4ad5870a2b541be4fb793c2247428d89ca935f1b34355435186a226ba7d9c1fd015a03aa4b5c36306c225aa7d5cc31084a38927d4c6e907353e6e1e7842e9f2b41b41c24f89908e0be27c3d027099a35f229ac21d0a693e16306880d1d6d3df64f7891d13da2784909896890c707e44314f4d8aae27a268fc6e50d2a3e1c78c4ce7985a376c0a28ce698d731ac1338d1e98f309a41318c789e8f077404488329e7b00747ed81b49b2f028c0548f32981f4a745ac8263181d364e6418d2d04ca364a648cd97192209946a04f33872620cc00f81ef02060bea794c0ad1e4f2c6468e4d5b963207647708d5a95032a0453e85591315211e42392729e1f2dec2934f0d8a4e10d2783c03318ad380620a8e009e0719242e84c078c92301a77fc46b08da322a263c4c702493bc61c881ee9ddb00741dd4ee5805630bc1e54edf8dde183436692a68efb1df46044ed98d921b6c3064d6b9ad63462609c5c32302427a3bec77d18253b56416803b16f5209e4138d189da31b0c85d4ecf8b3a0ff2764c035169d3b1638c809a9d6b16c475a4ec389a6399275ec197065e0e0275ac027236d1dee946877b04ce09a46904eab8b2a3cf274dc45b0a821212622ce9b1c9a10946224e9b8816103462a4e9788324a023bec263186d11f69358da480eb177403a84890efa11f2749cd9504c6379a6b5cd6b04c6360a745c5e504b53a2663784631aad3a1e2f284b695c7389c5718d60949b09a46464a3f9bce099c6ca4a33962a351c7f74a29872604ec51f8ea8942b167412e47038e0628a41ad8a4c93030d7c1b5836d1301281e320813c860f28cc5038307126d281e5038a149c9f07dc45e4e19976a0bda70bcbb505f5) (ReplayFast.packedGroup 6 0x8d417c5223846a091290fc42f20ca09128f9c7870a013eae91991f2986b30d47d552139db63cdc1494c358842108c61a416987d217fc24a408982d20222905c7db092e17fc1fd52058c42489c68552018fd21f6a8ffd17903652c0e24a849700a248723e3c5170c6e04ac3e384f08a8b0c747528fe68a53191450f40fd81fa2c0a27bc529063913d627b84f50a8947f61748331096d126e43a849a85730e4415c51f582c63f6a69ac01f10ea34d260cccf7059a371a1d2c3a50df110162028c18a3e72a1c2ae8ab0a3df01fc8f2c05301b5477647b89030aae23ea8edc2db0639475e014803317d5475685d862ea0fb3d747529064849b41f41264fdd89e63cda757ceaf1fb947462d285269c2f41ac70b831ca39f077c0eb81b0a397147449051c583ba0cbc17d4c3991e6048441980fb05f524ce20a8c38925b24b41a583631265293e2548a4ea37b22c44a784a912b53abe75788f5094223fa781c48d085d21d6069887495cf014424d43f187e23c0a20dcb991792107420d8ae6987b1b5c2824415884610542108c3ca36f06840ca81eea36b02244164acd81c22b321ecc5c307b1459641982fa9a731a0430f4a818d9a34e2516ca2d06c60d2c520424d849a2a0283eca810aaa158c4c94a5994b2297a83ac9990aae264a824d04914f940b646f90c3100128864ca88bd0952263236bc6cb0da61b5c5104ef19de20af2809c223043a06940cc8aab1ddd2cce0ce8b329ddf06940cc87068f633bbc61f433b931e023c47b41e98bca0cec0f487b09fb71a142a84f1f8096170c78f4cb5996a2a1a784c8d91e1216aa49ec07f12793d1e7328ed9801e4592601c0fb0e69150e27a85428a63005406d80fe83c7078c7a382450a62078c15086f30c1a203476c85b71d1a002c6178c03204514c60f185311e8f190c7368f6b026643e43818e9b8c324b7412247039d0e1b62298c703048a0a6415081e30a621ac674392ee8a63078c3588e03070a0df40b586f30b6e197c1108531001a097477e86309cfb1a8441f470383c61ac438182451cfa3a1c37986271dea380c77f865f0d3e2de425b4e7d848a1c0c22e8de705420a648758e7d1dfe2ba451f89b110ce15d2381c607048a413c3814e8785460c942f985f5077539e6876857c9497292c5244b4b8b822d2a0c3c6e5030d37964f78a5f069a2902381d18f0e0504e609c80d724b9313e82a8e8709d9078e0f1852d189e1ac461c4c4f989e078c1508bee989f078c35892529807070c5a3880d17992fbe91e8a448a8307947a34307860e2fbc49d4307861e0c2c52e41e383c60a84627843483c70c1c0f1929a860f0a8418381e3086a10bc2a087cd0532491c21a82a3180515062a081e31bca275c957860707fe413c3814de5885e10d49238299086a0a8418382a303c6300e2428bd9085e3b6474d86ef070a149c5bd83ef205a43b22a0c2a103c615043e6847f15e30a645744541885e10d492382471db20a8418381e30546150414c824518061b7c5784c038c1a44ac00682208a8310d4242847f17b22ba487d85410506300a6bbcf1721863f6a4b5ce791c290c1e0f1843505420a646bb830712d6313e809892292d74a6c51f89d6860f0c1c21a84850a4e15cc8d28923038623f451f89b11bcd0c1e2178435248e10d462786ef1bca25ac183857d0b050c1e1839013a34a149a6f2c2a3040610bc7688ed9086a25ac6f2802b205a300a6f2c1dd05f2248a4b5ca3f12d6379a627c2a3040609147688ed90c1a17cc6f28e9b0f9a160c64e861120ea404c0408c4e9d3718342f9847f20fa021474d507d885e3b64151901300562dec81681ee9bcb18342f982a304063b6421a929b147e379c2db862f0a4e3a3477c8b7b001a48a49448e9b03dd35de1228299054210bc21a81e315d2327423f8d770f9a491c36f8ae908fe32741238de49e1b00f486f4de585462bc657889d49aef0a640e1860d2256484400680130032020c87e8343234a41f2601cf0f03dd078e15182450072078c8b982a124be0a6476c842f180635dc015872903de1c1c05a848f08f535de787843498070a8c92f803922e610bc01581af236a2dec593905f07092fbe186895c83c710d40f185270542469449141e383c63c32381ce071be635e45f78b4e83c70914150829900720ffc15183250c0e10d476c81c3085e2dec1f784f307ce46d442981e30e0e300c8e281a511fa35dc5e2870313ad35de6f28c211bb635dc0148b4e83c70a8c19280391db246d40e1902d014e20dc0d2847b2082078c22d51b5840646f2809c60d085e00ac5934dff83e622c2493cd5d09ba32da405c80b1bfd1ac628582a1236a46dc93f90c10d62190449390131489471694d845f00724ba28dad1b7236a142c8e290c10c8227428e2d1b724fd46f639492eca36f142c21a4f1f9e3e17528dad1b51be337c42138c22a36b106c20e8c2893ab2e1c52449d380b2212a4e8d29f14d5117e22f8df29357376c4928d2c92cb036c2694175918a274c4b289d513a226ac0f9817487eb351c1fa51af81fe0af28d6c5b520b1467e1d48d4f096d457e1f7805a84ab095414945458a8a07ba7e6c1a9016d0fd68d283f51f9a172c17c5155a14e45543a9809322bd3696301919e84cf32846d282671c4d11f623e8d60a33f03641494af780fa2bda234c4691291464e97e847ea313)))) (q (q (ReplayFast.packedGroup 6 0x125a98fc281048946368c6847e820b132408285a323d14c762218f7a823707740f08b9081f303e408d531b8546225491b831110332064542416382c6133a98ccd8304d231da98bc02d04ca2cd2442c885129d4c560f881f512254c4e0b78f16a62317bc0e740d18b5620f40684a078da61b2c361800b001e281a5cecb9d12793bbe5f28eef016d4c3e07d821515ae067c748530b8b6a448a74bc7511eb91c6e0be89688e330a941d182448e1f11b40708e9680c70edc018820700e2027438c871b0df61c3c03141ed8b62445420981eca61316c4209804d0ff54b8612192e09d4308fc0f14db188ea3a82699c4b7107e3ee40dd4d2f9266408a655ccab1a5e13746994d3199b636c41668d30897f12fc1d0525380961fea8ffd27f24a5466647889b38a4e380a287c9c5138e230c4d9850f1399228e192800f002a419c4514b3991d2419c15f48eb8d064662474d1ff0371236e09785b7167122b647488eb115a218c46d5307a0ce04f2117c22f0549210e421831ca60b0a94981c2870489443610782a5047a443297ec83d054907060e0831ca5f7097c12c859d0bc20e5429952f987ea3e9a97bc2a5063613ba97ac6691fad3526177823a995f35242718cae9a93352426b8cac9feb3afc8138ff4a30710948c150b18446087410890b09e0b3c141364a078e26281a5abc2a916ad18de0fc85170c6e0c44843526b84ba3e5219ecdd105923892041c7d3067a020c2f0914a9f1b3e3493552f388fe4bae57492aea0d33cfc2424f07a0d23c1a972ca4903f2252a71dca490616252a58bc641162d11c62388e3a935f1b144d74ca1a46a4752238ce3f08e23282971c4b705d220e23fdc0270ff54b8611e81e2a5a715cc0dc4ae7a0ca2b9c11d52c9a14e30ea8aaca67018e27da233c4671b0d33a66c191551c290f164ef83c4993f019478e909c991f02b47e845e58bca097262fd2d3139505fe0bf8c5f193d05fe6748c8f02fe388a92dd25b07891aee96486baa5bf01ec7e052d98b2a16645ae4a8b84824742442c88515154b5e1b29236a5ab02b474f4e4987de392274fc1fd1d3d4b4e96989d6a52f171c94b52d3895627aa968cabb25614b365ca87d3172a162a53bcb15027642f40f749f994ee43644fc43c1878235f2925cafb1c6609dc85f4ecf952643645014e49905a39224d3c35506c2269a5bbc0cb019e3b3c5bb51c18a4e492c29643b5876a01348e05151a2a2427a8b3d1670bad4b2657492ac99b31acc32b46bd99b21af25d2d1e9174a1f4a955cbcf0c61408642b83fa95db2c5481083fc90334aac55945478aee160a042c0850a8e2062041c08310321794576465b8ba6196a3f9c7f31d514b167298d82a587084402c801ea57f109471552bd8b6a4bf26f7cdef1bfa33822a3c54708b1490e85f8585083e38ca097c595025d42f60418339217a446a36bd24312f9142636b85089a7b186492a4963a572258c1b089b299e333c469e52b986be0dac4bc52b7a56e307420b8c16a56f109420c8dc6a56739142128c3e88072bec95684030b094a8e15192a2992b42fc2c2840715f52e2e6758b8b19294ac612c825b00263b3a953cf5d0526369492052a39dc2127a8d7cca51c8a11c472d49e99c6642fc2098afa8abb27a42ae89d68d13409c789825f0d1215224f1c985148a278c5374a3593ae28d44f542c183de03fc160511fa35e47a488f4dd79aca34441668dd6a52312fc94881f711b937fe0f88dfe8edf1dbc1cc52a195d21dea94fc137085d4a7683391cea52312fc49d40e583960392473c0bf11cd301e2fa8c0690e73fbc4394fbd87ce38d2527c8dd149e296a30ec8f71f7a29f215cc2b90c39156e551855b15392cce05b803716652c9e44d854a8237064c08d41378da62c5417d8137164d4a360b381b480ef01dc06d40698c9601a2554caa9120d37ae26d8dea95b32b648215263845208ea506c301141915063218540995f1354657410990a604227d5ceab20b23f6a4c9cfab131626642ad89929e4307ec79080e4a0eb23dc7dec4a315153cf671285c31afd3b96090903924c52e061468b809c13382483a4d4b8d9a153a1f4c3e91b7d217e2d8885e92cb048c4b2811c956312a450d45558aaa15845584b039a962c0a6bbce991aed168628585a08583020c1604105899a041275ac3111d69035e06b8fbc898f05c426343f18bfe0fc212ac6e525ad0346068825496ff077c5bf42918bc20a42595c215165521fe19282a310fd365e36d8ee49a3f07f46cb4b698b322da259bc391166d157e0fe8f3c837f157c0df4b6184222d82449c07d11250ade1b18d1e820b041415b5075a0ea263a945d12b24ad05960b288f6a5130914941d06508654a063018c919a6a126e1f5849a98f327ac46584a913b931ae63c8c6b192146d60ee81e52369060e5da85408303335c0c1818118b549d6152908584620a4a4b9c36b210a0d4c4b9526d84823694152526ba25612da88fc2bd223e0aea66bccd71bc605fc6415269a4d20dac1b089baa4d325a41af897ca4c703dc284525f81ee386292ecea90a4d15062a082f68abb15744b4525783d212da878d0f11b4948ee91d89d6a427484c1525255857a0aec0818f16a48f08b4152523f84822c52148c29123d148f614582a4a477232c25789ea98f331e4648523380d6149a36bc6c30dad48b611d8244a44f) (ReplayFast.packedGroup 6 0x32860ec8ca09cfb07648ea4e7983b242f2712c1d923f9382e0ec911e85830764160496583b225926f0c1d92515377e0ec925689eb076427a4ddb83b239e2685c1d9236d150e0ec8542980707646014cf383b239f25aac1d916a907a60ec81e899af07647054cd383b24622654c1d92235311e0ec90d081ff076407f4c3383b243b242ac1d910a930c60ec90a89843076484745e383b2178a608c1d9217530360ec9088972307645c84b4d83b22d325e6c1d917992f560ec8d0a974307645d04b8d83b22e32597c1d9165d2aae0ec8aaa9653076459443cb83b20f2a015c1d90055215e0ec8856907f076441f483983b220e2383c1d90e0d20860ec88208f0707643c147f183b21fc23e9c1d90fa51cd60ec87348e530764394472783b21c9a392c1d90e491c260ec87088dbb076436e46d583b21b52367c1d90d9d16460ec859082030764080457f83b215fa299c1d90a6520de0ec883689a7076426944b783b212da0f7c1d903dd255614192288a2b1dec63c450d93a2143428d85151531143628689549433076450c4bc7a1d64c7c5d2cab922592e662199122970b38946188e0f1e7a2c3a5bcccf30d7a05146234b639bb637846968c2109a2377a534c42908f5272616282d319a5271e4e6830f1229131e00c8fb90c5e131c22d453183b2406c00c8530938b27144e38a6913912d2633483b0968349546194b2d83b20aec9228683002a12dc41e8b2c967b076482980db0fe12cc63658c10893f303424f4b0d83e246ea585c1d903be0a0c5d24b01853e0c5450b894b06362a145418b0103ee23ba580c6e70c7204a48fb8a7c95d70a9c4ec43d98b620f62566c947126f047c67641f583ea24da4a3c1790222242c4a34ab7801e0ac48184aa983b2431a4cbd2eb25251ebe87792008e47214c55b470fa0ca3a9479b469d87fe1a72148d01d15d20a42368c47525d11b2682188ed0a2e4272356c1d919ad1a5616782c305a232a2072c1f3031a1cdc39c872d0e4603940a745af807e00dc24245358d5a1a521c8cc2914f90e3e5e392c283d73e8421741e78f5e2c020f0c985132e24320ecc1e7072207ac1c7903f03b22b545168b8483b340fc0ec81e100761b441c881eb0d920e3c2da905b0f4a1aac7d9837a83b3076481f43959f6a4984554439388e614d2156cb1d055a082a0f0c1e115d508762d78fc883c30784970821d207a022c0ec421d83c24b8481e8b99043a43ac585421d81ba090c10e8393071e2c94328892316f107860f0821d1732088c1c9838f0e1e0e5406e8b250ca20c74122439597322cc4586870f159a087411183950e312b3610e841f0b8600a43038c9f15f2175404987df0e9a4454566470f8e1e0872592c04b005216bc2e1841f22cd2c365ea8b2504864b8481e80dd173208745a48aeb161a00a4025841f22a12c9659281e1262e2d02592c1e1173200bc5ea8b41216a1d2c3d088298b5e20a2387c70f16792c3610e909116c5078658681e116494c5e1348b8489e713cc83b5313996e098c66353118a4210ca966c6f31ec93bde24884808eaf1864562443f8bba3bdc3ab843ea2ef00e48bb4c9f883e2d3a0d8c1ff03612f4e209804d193d14f67898ae90a7a2f4a953ce670a7a3c4a8cfc0390171440e8e792cc9ee70aa46e04f15a4222da266cc5ef04fd1ab63568cd89583013478a4835906a1aaa29ac5350f4a00340078ac0946b28d415193209e0f2abc7194eb3a63e097270bc07b1d6515c62b888de95c3006c57045a98b4616a2599c01d2625034600d80d08237077c08d449b83c22cca00bc017093507a636081e88bcb17947b9488f86ea223a6cbc3c31e0d2e060288b8098731fac70b45c78b8e365a2a2c50b0a89186e8178c388a87150c30d4e0b8b6a382a5b4c38f233d21560fe885495c3004c57045a98b522da224dc00b093507a636681e89fa307847e84cf38b4233ca633cc67124a32126fac443018511262d584491ff5335e49e825c9853440c54f4c25984a37d42068c28984b102c2128c24830339c42d58235057905f60c08cd7191605f467052a1a2ca0c72929c6e3262147d6950847ea35746ac4f544a594ea129454a516f8aa612044c950fd804202c4730506f8de643f265accb52091415625d847e938712144e14a8f82ca44142ab91dd151e12a45564ea39e022ef42f44a7994f23a8c98b4f1580e2008c070820d22dd08ae01390b50e921c042d885c3083e16cc837822b0a3a494a115c5c30096009c85a87471d1e08ac3a487010e961c542d8841f20de019459192530dce3c52826c04b0b62009c21287531d1e1c543d087d900ca1ed42578b22979303848c247c1801a01f48fa43e383be075c0d9420d8f821bf40268489041a0f8a1fbcf5d1b4a0fdc9534bbb905a14225cfc6cd20823ada5abcda904c6359a517c3530315289679b82f494230c3c512484f8f32213c3cd46db9f3e26bc29946c38d861b2c3698d3289ab443c12241e1a09e0e4c5cf904d03c20e3c18e86db03d6047c977903d1f66106e7a0843483c3087411181e11792413412241e1a57a142c20d83931d02078495e8b9909aa0e441c9838f142228bc4d68b5683c341540f0838f03523e5226ac4df09aa00dc89d903917753d367a689ee995f21cc2664bc3995e2f0a666ccaf05a60b1466484d519994c864eb88cb09462772148c4950522)) (q (ReplayFast.packedGroup 6 0x1aa410c8455051a216411b85df108a4bdc0fe8825034a17fc6068b9f1d6e225c2ed81bc908b0a8c192883a846f06541bb845503321a843128627046e17d47fd4237832a189c3128455051a086411b86a925ee07f4432843510892196313862508aa0a340ca92f704321aa479384811e812166313862508aa1b4c11b92aa908b120c95148259f8a02ea2afc7a7001e41da22ac1950d42157c0cf819320a61bb48af871306ee189c22a8641205e1e0c42681e50bd20a0c3e94455832a0de435086a9046e08648af855f033e064c376864125823b443898825108a23cc22a848508664af2422c02b174520960c9819f0c821c0c247802b16991c0e97f90a88abf086411b81950d422e84376915f1da20ddc38990510c820de42af83270a1a2e9c35ed10f0869157e354837720a2374c8878485086a3c9c3634219832a1bb435086270c4a086414686b1046e2e8414b871322be19041398859109a065c0d181a921d61aa4122931f26062aac2f48c21027a397421a88a3088a40ca10cc195032e068c87586a10dda08645d0871317aa091210cc19506f21894313855f064a08622afc195011608dc1bb8379015202b431387a5126610d44128859108a21fc432900f10d508de0ca86a106ee189431386ed0cd2197c41f8e87051a4bdc11b81fd0152028c07390eb032e32a429cc24520622f52146c27310b220f211bc19506ee1a8441f81991d0e1aa431392f703fa069411b8f99205e212414690690bb62e7c240428da0a603743288f41176e28d471985852176148485f924900522f4c57d4237832a1a8441f8e8725ee1aa479341a5801a2dc20ccc2852421065631286270dda00740ca86831f4a066432f8d330e0620f48958a4325ee23cc0fe902083331bb40ca88eb0ae63e948038683033243ac03d81a522562e8425b8713048a18fc870828d166d06660ca90071f4a1a0c0cc8e8111e644ac60a4199832a18940b58683003a189c0d8914f03322e84112c83d043320ec1524199832a05ac8a786ed1f4a00743138bcf177a2134129860d25ed06563768ecd0c4a189c328821909de06640ca91cf25a6089411b8feb0abe26dc887823d25c2443478985391cbe2e144d68e3b0d7914e667a8d070a7226b22afcfeb179e091432190510abe1dec98f8af48abf2af469f42378332065474f422584321bb4313862509de06640ca81b90d3e0074699883d10763a7c1524195a09e06540cc821909de1bb4766801d0c4e23cc97d877b044a26bc36d8e7b046e3ecc9779274846f23cc3768c470fb628d2112c1990c4e00740ca88f325f61dec37685730d3e12dc4248a34832b44240cc86ed1d9a007431386cb0da619044268f9f0c8615cc0ca81a120a623cc3c181e516161dec2f484551da2033c91d41998432007431390eb033206ac36d819d006e43ac358824504621fc407392f683332d4410c819909de007431386b1260a0a949238cdb045e08c436d90b10ae62d5432093068333086431281fd01ce32a414b855f052e028c05481fd0cbe08dc81889af033208922afc6ed179e3c047cf864303322f5211bc01d0c4e1bb432f8d330a661a7c11b855e96a3086412248259092127a10cc2430636459c10c8825186213b2412c6b10cd2189c0bc8825015a415c5db843518be11f43be888d16a2286e9898cec904b198400e86250c4e1bb41528cdd107a447c5ad4219a2ce1ac418d824104860c64334866105fa1bb4766801d0c4e042c4799037227644c40c892fb135e1b6c2e88bc101ee16ec5949291054a49b413983f707fe31e423e877d20da301493e878f0ee2086451b84a906a6209450d421986be360c16c804b043244da8b3c6ed003a189431390ed0636198400e862722ce26bc0dc8e7b11e64bec9428b52a2cf090c00e86250c4e15cc34f8ba1109220f4908877b14690b8e0ef91cf0d5206ca030c06105c51d0603087408e7f018439f41d180c2074235fc0610d7d1f5e03087d68e8b01843a2515f8d4a1a8425b4fb79f6e222455e51519aca139465b51238ae2466c400511f8d3e12da88dcb2b2061440e46589cb20ff12c44f5484f8b86213a264c4cb20fe132285dc8f3023e199432f809f257a413c85d9131035200dc07d840f1d2640c46079022a177413c08f877b033e413c3bd8f3f0cca4af4242849f254642ea877ca75130a159453550ed90761832232c4651cad43461b385f0a18f10a47c54c23819e21547e2446588ca38fa361c6c31b0d2ffe611892517fd42f60388463041942ee40686c6836b05ac1b981b4a1534074152509d89124212666c6cd0a7e1f6a5e1c6bd178633341628173199d424618d9118960f2e6421844c3803e130c58342398472457a80cd01903dd423e14b89fca113085c1354989928e2622812d02512a14216851804d2399319698c8c6499c314f43bd45d19f3e174441a4cdd864a0a9441e8b5299b70a241524cc5a10a0a9262dc11102c2023c918443f998a338466e8c5b087e336a842c601210940fe1b5903d822233b2361c46d18ed07660ec86c2961307645844b9d83b22e7236dc1d90db53bbe0ec8eee81070764041493d83b224f26afc1d91abd236e0ec88da9a6707646994e8583b23a12647c1d9191d3e360ec8f8ca0430764881501b83b248127e4c1d925c53cf60ec90209a8707646a14a7783b229da761c1d91d85) (q (ReplayFast.packedGroup 6 0x85409282e50e2619a444488491ed60a241148f37017608f42408e61049a1dbc51a924b112a30a443192368edf120471d8e0485cb1864354837706ea39a408f832d07fe10fc1a482a703d610a424285830f9a1dbc41d87cd19ca0b941218bfd176e16147198c630ee620a241dc6a90c3207ac21484850b060ddc48583770d5218640f58429090a160c4c4482581763d422aec6270a59089615d80d1087e1aa435286a10c32121411285b71d1a003c8e485b71d1a003c852800d0c3245e410a823d04864b848d282a5221a41dc5fd8069203a0a2c44d8e10844b10fc112855d0d5204cc1bd82bb01a2160c242882505424014187894a904b0a5435286a10c320854313871305421fa41d385308abb1aa409982250c320afc00c8cdf22120aec06886a50d4208542ae825f0b2e1784699455d86f612142c183a3255e25a448b855d1b69089615d80d1026608941cac11f008508961ca837505761aa40688583090a10fc35286a10c3208543e68627044a1c4a1cac2bb0d520344099843f090a160c1ba832d06920a9c74883950ede4abc2c282e51b2e4a947199243217e0f243b9c84f104d1dbe4b48917136a04443b782d6887f20ec82883752096186415e800f04421dcc1968825255e1aa400c8377063e3fd475f8e810c5e3ee405085b51e8a10fa41dd05106ea412c30c82bd001e08843b9832d104a4abc00c8377063e1aa47fa8ebf1d021a8441f80a10db210fa412d05106ea412c3528619057a003c11082151246189c32f8b2d04891dce30c915922f22ca4068432189f2334a15dc0d10d52186410a85b506420afc15d8cdf001e006431787a70656120222ac90f061a241a190c5b50c32085422a883b0b6a0c8222ac61908aa0ac4007910f06ea0cb42da80d10d4208543b9915f0c5e1e9c0dd86610bd2111463c8327255d1dce30c83750b6a085497e44558c3216d4352821521da18641ba85b5042a4bf430c82bd0b6a1a9435082150e263ee465c40d18d4a1a84099861908aa0dd476c82bd009e491c15280690ee616d4068922a8ee704cc22a8ed906ea186415e804f248e0cb41528da5016e43ac354847b00fa40cc21a8619057a45e435486a5048a10bc71284f3024a3ada027c6190266115476c82bd137e02dc1ba832d21d6022c8bc86a90d4a1a841a482150c0e1ac4768915f0bd617e441d85f70b6a399423d807d1f0a43f40928f8709d6013c307c42f09e610d2027c2db08ba0a9c5e68b47195e142c5f7804f0ee6183c16b47738ee61dc439d87310f1e45b47c08934809f22dc4c38909130625e44b68e41022a2e245a7804f19dd115630c81331db20afa195c6a50d421c4c42490b68267186410c832b06f21aa41bb8cdf057e0aec00c8015026611544128c210ae2457c1778ed125962152412c32b06ee115430c82bf00321aa466f8219104a21567dc845a904b0cac1bc83772212186435488e903ae337c15f801908aa1b6478982bb22be0bbc14982a50d4a203236cc619042a451c75b85b50fd11156195861906ee0afc0078221057604cc00a801922121aa435286a106f2115489382e91f923e342b88c211cc21b6466e926d0b6a120c75746d98c320854303883b0bee16d42428e31146a38cc2c29243169e209a2b8c28b0ae248f222ac61906560ddc15d82bf0266005400c86a506f2115461086d922be0be4144923d101a036a36cc32b06ee186415f8019057604cc22a8c210bfe419c35482151b2216d423d45ff8506096222ac32b0c321aa410c8fa306560ddc30c86a9057e003c11083790432186415d82bf0266006400788011f721e9c12f8e310f9a47fc8cc92af10a90cae10c861908aa165c2da85b70656442440082bf0576006409986d90bfe097c412857320ce1dec7ef91ff233221563269265146920962cb8a0b003204cc41281b908f6419a412c4590ae63e7c4d782f920be491a2ffc32b2212209434f8b5b0d8217fc36684550db2165c82f8854904b115419586d92212165c41289af178a06e45ad885589da2d4a412c4550b6e0cac30c82bb05d20afc09980192212165c2b986a3096e4a745aa825f0ef648ec2fb8a348db3186415d81ff0de20c541d845718bee036a195c4550b2e18643418825065607fc14a83151c150cae4128fa508aa16d410c831d065615c412888f300f621ac9698ea51f4e14b41f38b75146a27541af88eb19d90cae412821908aa0c7417485b70b6a165c29388f10db20cac42c46d98d063e945e282990db215cc89685f710a921669488a571276294c52d920d14b90cae10c88f10a4e4a4417e8d010f1e1fbc1958933086a42547c18a6c8ae3216410c8455104a0c741588619099e448c1748ec10ae21a0c5e282fd0b6a0a9c4d68a4f1fc221924d6d2911a021e3c3b891c1126610d44a289cb14d6045444b48eb9296045453e48a38a164aec93f489786be0b5a435c6830ae22f1415248658d8e47049674859904a086422a831d05ce0ac47d286830b6a08547528fa70a5a0f9c1f7801f12aa21648988d0b090a2f1475748599f4a11542db85b50b2e010c89680af05323aba412c6831f4a11542db85b50432209242acae3146920962cb882509de4c7c12282a5225a2ba496c86ef25a60bbc25b85f7193a1f345268a34904b23cc75945ff91d644240dc445584323f5a11bc0e710a908663128627032a) (ReplayFast.packedGroup 6 0x8fc31688290ef60034147905e97133b443348243085e1ef43d3877b001a34a42bf906a8d731d843bf86b891030a8c44086d112663b440e1807d05422e3414c8ae91712199c35883191f0a3fd487b4b8985322ba415186d112663b4403e82a1171a0904192862d0d4a02ec5c48f851afa0dec05792a0971b0a84860927f17de380a5c4c07d22212e1689f8ce496e70fe429083fc9097190c425438fa34a0e3c8f84b71825621f25a9c29f246d1d0e3638d590e8517e62fc85f723a526f661883ba8d2f1ba437389bc895b1b94256869696a341ec3bd4b37803a3cc403d8191033a2cac00f8b730506134a598ca21022646f2596c4451c692c9e676916b05a60b1c6924b0b9c562b0688b8d66944b186405d863094171cfc3b3827c93a706e45ed898a938b0e8c87b49c3a4da484a048c091012625a24dacb47204526b62588a6a934f288463c8365149d264e93f8e02931338046f849878142047c6724983823e02847ef8ce492f337bc6fe8dea8327064c0cf81ee806700d48eb4031806600c48b8496d98c632dc1328cc681f703ec80b492787fe25b44938c4292db0ffc24f49578372264c63547ad9cc21dec57d90bf1c660d2415290a3210a3b1c3d680e1255e1c5c5528c6292a7028c4198c20874b19ac1d24735896e0cc439a49439b7e2c9a493c5f703861b5248cc0e108de026a48bc0870d12399a488c245052e13f679b84fd0e1d186e30d831c92173d344f04909a1f645ba3c2c1650a3a407a368c03b0da119de76c8e9d0ced0ca60af81d10f0a0ca2483c38322fa1a347f28f7491d711fc64e898a8ed71dac35f47b39aa638623d4c29524c506d60ff81b489132b7424487b30f5123a6212909c91c3457c755483d8cc2457c3128627107900be0178029006a2f7245bc115022e242244dd1ab1395222601b84d3258505f60be898a90d7004c69445cb9d520ff42e58a2490cb0bfc488474184321d023f1d10f25c11d0617e84ef060d1c1634f86a3096d1ae60af82490e09195e76990628a9b3eec3a04535889a17a21dfc6e3077e1fbc29a8657100a1ae493b43bf8dc61f8c40183be866b457c19a8ba0824b153409288870d09216600989d28edf02bc053876e90ab1c4c5c6883ba4c60912414cea10489209676b889a8f0f10c42da8b068ee7014403b476f956e007a36cc4b70d0a311a2aec1491a05143e013923889e7038464544dd85460c941be8b3121ed119645e9121120510fe2068ac0880722f477d8902865740a4174c8fd14590afe17881ee8577066439a80190bfe03fa10ac6270c4a20f460a417582220d8467641039e16262a068c29f017618640688215063a39dc1738243020603a4073817501fe32a42c58e651fae40b42d682bb014249a467642bb81ba2234607877d057641c40258d6a8577249c15d8ced09ba388215dd31304c613746d14103842a0a5c0818ae904860c7417382e901a20a8c05d8fb904b61ab4341833903fa11fc64e928f13ae2b8c04f91c10a4e1544932824d150a48dc1c8898b112a0d7c1de4103848602ec3bd82bb0c32442415f8103229e0b964b480a1134e33b215dc68316320d1210ac0bb0c32198437683190429034605d861920061bb433080d1042b0af492a80191bc105d607480e71cf22ca2068c319200502ee05d80d1086a034405d861922f21aa410a85b5057618bc0ba9159057a3afc7fa8b8f001e006400a87a71652120436c915f109a18fc840843282eb1864172862e81a3186405d81750c4e0344172c64306324aaa068c1750c4e086435486a1017618648bc86a51d02456482882bd1d7e3fd45c7832d001e005479e822107b60b9419580d1255a100a195c32b080725a40508cfb13890cae59492ac85cb05d431386a90d42186415e800f07b6414411086a5002a02ec75f9159171e3cf41968e8122f2168448c82e513a22ca420142e58d521a840ba80bb1d7e18648ac8b8f20a2189c15e800f07b63a042d0891904421a9400a8f3d065a08640688403217e23844c18943011e051c6314175817605d4828837524fe0c744ab417582ea457c17482ef1fae16dc1224225874e32a20bac2e5057603440998225017618648bc86a906563f5c2cb84cd024a10fc15f80190db2120c718825f02ea479c956443f865a0dd421f82a507ee3f9c08f92ad014233ec287443f8bee3f9c24292ad26410cae30c8fac85cb18647d686a505ca089405d86a9052e0a7c7f382a30c3245e43178ca10b6a254c5f791ff05ce2c2459490e308e24ab44e142e5844a02ec3548fe70c32085492087e9091a16d4499847b08ca298a112c0bb0d521a9435086190c9a3a947f7915f020e200442b8fb9099e3d44246822505460a5c30242258c9a457c05d8fef1d4a20043548619020e133c7a8848d0d421a945e68013245e18bc2da80d1090902ee05d852d0c32089435286a90176157410a843f0d421494326915f107a1fa409d82a30cd23dac97c88690452041c41284ce8177089421f861922f202ec8758b2905da0b9c12240bb844a1aa4151843f0c3245e410a80bb22120afc66f8d1d001e006400a82e503d60cac2938fb90c9a1e1c8af432b85360dea172c6a90d4a1a843898849065630bc24087a6817710fc30c82b1017613cc791931103d502ee1128377023e0dd419692730d4a1aa415180dd087e18648bc86a10692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c54f8769097e28e41a7833b14a62afc3c9873b02be23dc0fd818502222542283c84922bd0cee19d89e0897f1da4152876914a612fc1af89e0897f05944a8876914a60c2c2838a9f0dd612fc3c6875b01b2180c41189e1048e09b410b8319263d141e28389ad153201ac0b249ad92a2287454f876914a61bac18584bf0f1e1de409882a7153e294c37588f7162212bc24c8a7d08862a744f089ad131e401c5518673056d26b61858c5a8ed323dc4a88cfb162e26b408f89510dea2a7c4c78111063633941808a1d052a27f42f787690fa23ba41118f6b1cda075426683b113c2092451c8375154612bc4528a7d153a4c745884769823e263c4a88111063633941808a1d052a27f405f838d0c862a6409586f50ed207440af816114722a7455b8ec120ee409c7bd8adb0bbe221c2be84430c0926b647b8a9f19be26b267dc8f7153e278437a831b052a44647ad84ef13fa0d2451c8aa30cea092477487630fc23e7267ac5251c0533be1f384431f9d337e18d8d6899bb086429643d980960f6265ccf511ebe0dea3d9c4190f6532d609a8fd0995f0eac1014c1d8ab2023c47d4bc9944e1a0c8144b378d2218b21b7c36f20792c5e6ff8e4e95173efc24f48a7823e229c672449d87ce084203fc07f010e12722fcc30f1c05101e37a85f8880b101c2028c1c880f101c20f8dca93b316dc86d49b988ea12524bfc565011e4782186c6e9061a3ec2488c3ff094d10fe231843e8f6711b45e44163916212c44ad410183de04040b147b187a216a412747af946a4b5c081419383261fe2368c29f124519163d78dbe8c370e9c15245ff92fe32d22fcc84d0cd9172e01d8c8b16d60d1a159c07b1f1908463de842e8393084421a8433079e0f4402c85cf0392029423a92c3052e039c074810104761c3c13a9124839310cc2e78059086a0f441e7821124e60a5c11d81c90b96244479b870f071e2d0c46f87b30192095c32241c9963249cc02c8211019e1ebc2d182751c3200647ab82b3229234d20d5c7b118a504d60d5831b0356067401b87f10432221c0738135207204845e085f90392036476d8787206507260ce80370fe2039c2fc82a4835706ac01b9038835700dc86f81a903560724479831d0c5a00747cf824122c9072614f8135006e17e430d88f1035206743f8904f035618b40e486f10bfe26bc23e8cd7086a440a30dc1a9006e06ac50f8f9f0c5917e6150819d006e1fc409085f91da24bbc120861a826b04d486545e39b2245922b8c9d9063904d62b88135226115c601b903903222ca401b819d0e5206a400e8571162e14b486f8a8b052a2cf421786d1261915c60c88b290936067439481a9035613e42b883ad137214b453483e70bc6116c766908c93730c6c2b8c03703222ca486f81a9033a00ac59b872903de2a2c2b88521137232bc97782a4995f369414c903293730a1c4dc40fd803203f2616ce131af630b4654c5c310bd09961328d64993f090c3bd4bdb8d5e380a174c34905d122d608f88a719da22d41b0c36106be25a245ac8c106d622d25d6cbdb1f7126f610989bc85c7075c1714b8d881a42f2014c029193d1f0631f866c8037006c3e04ae185023a12042c5e301090fa62ca83e88c8b003457045a98c8a16a227ecbad09f917fe03f85fe90b3002c42c450f806a143a0fac1f103e92ade00c8ab68cbb16d432e411b83a6046a00bc015002d17e615185f8830308440c044498a761122041c1d3010525960d18d5e8a8f11742a344cb8ff22592082c1050995236e10788da9713002c7244b5f96be3eaa5b7c6d323e528661cb8d00841b103410647c180261f021f4c59f07d113d627a8a188d6f1adc94042b985720bbc39a4b399672343c67b84d91a092ce671b84e51bd92b6676392ae847304ec11c467f850a097c33f84b686d33d841b48faf05b910b606783e71e9e3d2c2168edd24e52b364c5811f1951275e566898a9283401c151813291cf441c59c4829828e33922a4c125251e20a470182a10a9204942198c41128120a611f82a125ca0a642a482a3024a1ef44938527105213ac1118b8906922e344eb8ad9048e0a443e68b6f13aa0e643c587611d5a239c13c4ad99cc213747198afb15b242fa5c6c1250a92149c768803f1dc92e2609285490a5a18b4377880d171228d23d6c03f0e11152640482a1024a0c1c9478e0289bb42fc957814512d9049611f83d5195e1ef4404852109ba2c647a0854925fe465c7e286d30d8a16d43d3855f001a004462388490afa04922a4c2a3112a0e4408a8ce506162d4a26ecf410f5a0f5465785210de64bc497781c30bea17cc7438bcf0b6a1e9c2af8b8d001a44442a48b9b054234a499084dd1b3d1eb61ea8caf10121ef41ff8eaf090e407491d82910f5932be4a583d508663c041228059195e38ec37a88310f5132be7a08b7c9953251c6724ca1852a08ea3d4c7a90489322e03d922a98fb2fa46048269186d31ae2da92f498d3339416a8de6981b0b4c1678cec92c30c2c186896092ff159c82e9048921f243c185897e84cb328c1328da698071b2c63e8c0305ed301602c8b7297bb033c24983250e4e14cc318402f805e2f8c600802318d12f6e08f821915712f562ca859f0c7e4aaa5e7c5b50c3221125d1c5c10439169e006801311e6169a5c6c7a71172003491790ac97132e2421787bd0f4e) (ReplayFast.packedGroup 6 0x4454654874904fe1c042de85d487b709541ab839717de0f6c3bd85571bce0d2e1cb89cf0696258a2abc3db0ef60d5c1cb85570eae273c1a5c34b128226a23abc35705460f6c3bd88c303f609541cb8bef139a420c3c58761133602fc3038e2b1a8a16c43b7910b0e921c042ea8b230b7a09fa2abc357072e258c6a28357072e258c3ab8e2a87b70d5c1cb83db12c638ac2ab8d450eaf16c43ab476f9c5616c41ab839704aa181c1208be10ade31ca2abc357072e258c12a8bef1bcd0f6e2ab83da8eaf38ac1ab839704aa181c1208c371b0615be8ed8c128aaf05ac0e1834312822ba42ab875708fd155e4a08ae904aa127c980906b23d10f6e1518ae904b6096455d859d0b2e003400983f90e860f6c23f44ad83ee24d21abc2a1148909563798d230546181c43f82a115a24a4435889cf14c21bcc406829906ae149425381c31da24bbc51882550fc617ac3c587610aae12b42b7904120020f045678ebf04ca0c645df876e8aaf283c1518557048a3f544714ad59fea0f02256c525095a40ea568c6b105423072532c11f1bbd155e15186b10de62034532903b0aae1492532c3190aa61bcc4068ff505320d5c1e08a3094c31bcc40682a1054617c2507c29913ed21065388d9114e6210450781f904aa1e343f08367236229aa507c39717de07e412a878f0fde2994507863917562982420c1f910822cda4dac7e30489210653883670de6061c33787130bee127a408c51110211a765748f948c970c6c316421f8266401a107c4431a9637d2100c269192d032687582430192080410f910f064e3922064c0eb053e090c0658ee1043e0324107910f1c921d04368837b0dda1a0c2db864b086a30bc699464b979a26d210fc24321d649cc064823d1c6d03268758b1924e639dc121829f15aa443c1c2837d047a075c06580c9019e2104007821f0c96397434e8d990c611a765ba8ad11495192e93991a505f23dac3258d5b0d3a10bc5f74841819e0324887820f1d1a21042cb8f6d037a115c64e8a4a9cef090c88790eb1c93463c11e8e491be5397e8c78d791be539767eb8f6b2489393e8128a529c930f0c8c0929b1af3037461591851af1390620c841718a91b5e36b8a529c770564594456982be3b9c0c281130ad138de05d82f29c2707f40568f7f16320f2a68fc365012e3c6a611d31512d12166269901687eb0ffc5a383f51c26190c42c915d1a3e3d74611811f047a2d64712d18f05a62fd268fce1307fe2d1c321885922ba0fd406791a51ed6482c939807d1a3e467c1224e1387fe14b44994e11a5d61202705d2a9213d380602c85cf16e52e468969133172241ac175915e92a702a44a944e189c2450a2f2cf510bca3a2c7f14dfd828e33b26f8c4e112a137be70192af22e90e061c0825a85770cb415d4deb817618b21c0c57f0701365e3f192ae9b231bcc691c80d093d307608f89cf0fda0e14676433986721f4a289ce03255e144a5d9c07b20d634a259ec2a3228244f47e64b27864a2ecc7af89be95ff109c0a38f1e92f325e446dcfb911b52bd628f851d20212bbe2da803f0cd20764772852694170a0457a473f871a282a063c38d018e4a1c3b3873e946723cc59e45578aae29aa4e8c52521a2129a440c29920c9058e0b1894490d310a46cb46958ea23cda29dc8f31b2113f621984fd048914965778a7486bb307451042cb964e1a5467282d50596348a1abca6b063e127c29d8ed125de070c2fa85f30a4a43041dd82fd14ea0d5c4348aff1172185c400863114664b1c50982a906ba26148ef856f090a22046e048698a4a3b44860831f048614ec97785f30bea0eec96682a113960df44e88a388a4b149496681c30de60c7c3348def09763e2c4348dea9bdf149497785f30bea4b3418f853b077621a453a905106ae078c90e87e30542414c1be8b2695a32b440de4ded8cc2199c2da87050e4e2ae444385aa9bd7002c41d4c7b85520bfc1a58c7b206937960af81d09bc339b484d42618b6a047c5d688f3129a09826efc7ed19d9374e00580f89b970c649134a5b823e33940edcaa303b509461288f8c92c30a8c52d82a312c136fe123826e86a337941b3835095a711745698d069b6b0c74068923e973b2e747c64da79d4a28cc09d90189b470a8c4a28a4513ee29c4533900d1e210a6e151862d0a060a6c0668ad48c9333b4571814718f9140e3338aa88a0341f42808ea50a0619240ee872493d327a457d90bf210a38ca6cbc2451abe173c79b849904751da614f87689b232eec2934d69850e08ea6afc059086535662da8a249a6b2f3c9774d2b9a8e126474b485f8b86109c42f4d258116038485f4d1d991a11bc7024d0f949a19545854d058e4e4b72681cd2b1a75340616982c519a92b0e6a382448b1b41e42c687d909462b0a50fc29720c9243e1428dde8dff00fc2ed8a1e88ab1154187890e81df03bc37f4cfb8b46185430c914a995b3f6494b4c5b807602d258bc2c5199d2c4623e913f25592b6e85f92ad029a4aba55fc8490a652a8e08a921a953b00747d086150c32184c31691651dd60c7254cc47d225a2b8a51cc47d208e2b8a4d6c5a3088a3ef24bcc6a30c59142628485268fab01f497644bf92f23392018c03119590d3e82c852720d62eea19dc34f04320cea1a7c76914a623dc25f8a39154628ac54f87d50f1a1f8433a8f9c8677)) (q (ReplayFast.packedGroup 6 0xd2414f8e0311e2222c151921522fe1bac1cd878b110a1d8476790d92396423a082c24524f6011409283d1163249cc1608297053e0724290855b1c224abc2398f3f1a9e296c8ef81fd0dba3ecc2b988610fa6041487481088ab703742de42c1808a037416081250ab629342dec9871a76323470381791e91156e0568a5a85830b04296899305830a5c02282450ab603a407382c11c0610cc35788f120ca3a4c09d856f94521f4a160c55b01ce03a400e82970f7a10a405680a50a563b0c76a8ce501423a4c3e98a2905820b2a2adc0dd149a1abc69d8c2b1c0e380c8d384291bed026e6c989aa808b463c2de856f013616f4073829f01d20a5c1228bb7231e49ec06e85cb185637cc8b18045009a37dc50f89530baa156c4c545d5a4f6254c2e780ab014a2d840b7837a8ab703742ad91868b97379c073829f01d20a5c8c783491d26091c96f90471b460a5c122921f145246e22dec23d1be6460472f409ba31e026c11e8df3230235e204dd18f052e03745db802f0b7a4bcc6f98c2b1c0e435c8b187a3000a1c8406e8c8d013605e456645bda31e15be69d89251be5159e4309161003d13b627685e1189d156e0888b848aab0dcc7378f5a8a57205429545398546225418592368a1300fc59544fb8a1a33d2266ce41256512f606480dd1c5630dc6c18b251c2911061c48de4882716c457f902919d9095612a80118afa004433485b51e82436c11f8261974e3404681401184aa16d431486151d561fac83590590f4e0044006800b047e1ef44048f41215a115c80e8261212649749164261972a098212ac255080b18b41f1c6690249095612a908d07c509563de862d0cd209540da890c87c716d47a087bd0372289479783e31e4e1e9c008800d001620241ea82610cbe199429086590abe101411f8c47092e3abc96681c3107509563d38011001a1ef42da880907aa3d0412a85ff07c63cbc13085210abe0f6c202c16d1476250a1edc5550ab509862da905920d6142212acd1d1a22051462941b584aa08fc0da42558ace04920dac57d024a34747a08d1105a6359204cc1cb14e1021e15281b5208d00061ff802d011616c461b80e1013230dc070802d0116085c3bd80010e1a1bf412a84291c360a4447490431c3a13ac6708b51010e179c239845b099a1a2212ac08b1c4e30dc10b80010e2e1f7c3868e8f07b603841ff826104aa19442028ced0b6a0b347eb8dc084ab085c3bd83ff0b6238b42eb88b304aa4c642dd8d5f050208ec41882a4880b00fc3288d0f04823d0408f862d11e615cc54e4261842e1dec61b8649029a379c12093191c5a429c32882730b6a3f5c13043db87b6000478e840487b7022c61b80e107fe00b42d8809987b6434c75c91a70e96001470d871f013210a40bc8e27028e24da202cc3701c200b42d880010e1a1bf420284291c362f4c821865109d62052202c08b042e30dc07083ff005a389c202829f04824c64716812d1c151016045877b1bce09140e4814d155e252c2318e1c8003022c61b80e107fe00b400080650096013498c8e1b048210a46f3814d1c4d0f6e2d8911522162f821abce291c4e387445d8e20861b12f412242558c0e176471540918356274a03bc091012e22f2027c255009e1bbc15180b7137e11e403b880d03862f345a381ca80ef095402782a3016e15b487986b100ee0954151804f016e11e421a407784aa417c89987e300ee0a844c183071d2501de12a82a3009e02dc293847916f61bbc7b289bf101a01dc657824103de056412a82a3009e417c89980b71e8e11e422e87e30aa6022c150835712d227b418689ba86af181c446877d1ad600a47158d1306c225ea12ac04f0dde0a8c2b982990d6209544068eef06ae1ef47874357809e06bc12a8edf0869095602785731515013e02789af20bd013e35086ef009e0a8c05b825506ae0a8c5f2829910ae348c406843512ca13ec1fe43578dde084469142558f7a013e12a8357009e417a1e5c4051b8e370c2098c16809f1bbc40682a3135e013c2fa86cd03960a8c15083cb137e0dec73585cb168d0f2e05781a3032e3e2c1e58b4686af1bbc14c82a31da2070c82f87e305421aac899804f06ae029c05781a3032e14e21abcf9506f607742e582f7243d095635886ef054609540e1905f05420904355804f06970c7458a8137826e205212ac1cb0d621bbc406927f0a5a095482f924118810956377880d04aa0a8c253425585421ac4296927f053209543f182a30406068c4a08a3884ab1ac429686ef101a0a64151825503be01dc717905e84ab1bbc406852d1b4e0c72102c47b15ee12120e5c7e3053209541ab834b128a081453a9217088105560e580df02a90816102894507b60a8c12a86ef128215cc4068f69094e29ac90b852d022a2c4468643db87b62a2c53a43db86ae181c42089ca86970954539420586960a8c12a8357072e2fbc1a485d50f261cec3c78771070a0dec3778d2304aa0d5c1cb8bef130a29ac1028117139629bc44b856d054e0f021a5c35707b60d7c1a543db84aa0d5c1cb8bef0c0e38ac2de83db1d2609043be8d6b0ade16c46a243db854609541ab839717de17543c6875b0b7a0f6c0458dbe8bab3ea41cc81fb11c916f61ed808b04aa0d5c1cb8bef0546230c4e6899b03f61ba484180bf0f163c843b08de71c56181c6a285578b62) (ReplayFast.packedGroup 6 0x385c48b40458dd60e1c04592df13ee17bc80787450dee28c2008c2a3008a117414f8011093e317c93c8d9d019e03fc0fe8fc50152028c14b808b020a12ac4fb900f1462162c4168833204613ea082c04508ba004424f80ff1f8a0a7c04c812512c20412092c0110132011422e849f01fe3f1405180a905460a7c0e481251eba212c5c18104824b004404c804508ba127c07f8fc5014602a41518d9d053e0cfc0b68b09106604920e4c04508ba004424f80ff1f8a0a8c6ce829f046e19045df83f3024b2e0c61240ff85460044092809901fe256c28d8a9e824b011422e829f1cd20a8c008927918be12ac37592b9130a0e7c68f80970f261e2c10b873b0ec20a5c4fb8245044633640e387ed030903fe022845d05460a7c0088c5f0132265404b80ff024a2e0c1eb83f4824b011422e81058f7a463a07fc0110132011422e80ff17be380c20c840d190a202464340ff85460114008895b08ba0a7c18592788023011422e8011024a00e407f91770192072405c87550d9a455c03e829f144e1ef479a40ff87da07241f383eb24f6033c1f48011024a00e4064810501160a7c15181fd01463f1c429829716c23fcc26980ff25be39543688ce505ca1abc49c924f1c1a403c2ae893085cb07241f683e7020a26ca0e4c125020a004493d804508ba0a7c1518819263610b411e82e5039226ca172c0a305c910b6151804508ba0a7c0828819212a225491b81f9146a049410b8d1f02050fb6008804508ba0842092c04508ba00441088105053e04941f3852711e20c1c7014125808a11740928105053e0a8c91b8a35112a040c40c920f18510496008804508ba049410842e5971208da0e4c04508ba0a8c44a8517249a06d62508a8c824b07f414b8011014602a493d824501ce173c02c885316c10416008804508ba084408281fd0152028c14b8125048a039c8328693258504968758010820b0044875804508ba00443de8011008a11741088297048a419432185cf243249ec21a8b73020a0eec008804508ba2ec4732829f0afa0e142ff902908d633b41698d40820b011422e85970b4611442fd91250cca1b62008c12500220a7c082927b001a006456b81fd024a03240e48307008a117494992b51a390496082800d008a11743d3927b020a003400c8ad703fa0b94022845d193a4ad42c14105824a06d4172804508ba28d414f8e9f0a72041494d85b914990b96022845d146a0a7c15181030f5e025c29c8c82836b049414b8b1924e649ec022845d019e3f147e083e905ca10ec1f685831e8216d42af90c90db608fc0da895712d10fb693d80cf07d2011422e8577199a0fb42fd853487db3bb42be42e5852e033c7e08fc51632011422e829f0a564a4c68e853f068a289c6f34125808a0a7c0088125060e4a6a092c011019207247e28297019e3f0414f8125085a0c1c6f74125852e032409280110392033c7e08fc5090e3984022845d053e037440489e91305072614b804508ba0a7c98d899714690046064829724e649ec022845d053e09140e483ed0cb2419421980111a3a197c17285070a7100460648245052e49cc1f6865920ca10cc00881c887db35640e442e5808a117412a40118d52011422e8010839349cc022845d193a160c21a842f0d5214845bb8dda824b0114092930f007e3cfc2c1412581920494939927b008a117414f82f70cb2191c0e481051c324c6c2de9125089a3d0c2a341c9a4e6032409286591d520a5c2cb825d053e23c48cc8527255a3f7a092c297163249cc022845d048a487c01f87a50b2a08ec36e87f8820b011422e8f432535011614f8105060e0112082c045053e0c9c092885b07da01143a081fd05ca190c5df829f020a03242ad837d03922adc2b343ed824a216c4238659053e041405d838485cb049414f81051efe216c32185ca824b041406482e5053e0fb4321812510b613f49118435048a10bc60285bd0b97141c1c245bd819e254c7e244fd85ca0fb409283f514c50fb6022829f0f990b9614f8a4b008904161f68105053e007402282e525aa3dfc2ad83070393211c3218dcb0cb23dac78680fb085e30140e442e5820a07f414f801d008a1f3429c8643019e3f145df86931f8d041627e83ed020a011414f8307053e00743218bbf0c4e047c2de83bb0a662afc36d8c2f0bc214e488783d108f22ccc3bd82e48b7b190c9118dcb1dea49ca27ec3ed020a0a7c00e80450ab60c1c067864317ae189c3df8abe897b4afc61b4105897a13f40828297048a419408f8796897b16f40828651097916f627e86d1008913f627e862c897b443c11e84bc89fb041402284fd047a351416989368ab70a8c866452b853e0c1a27ec643186e38ac00e80451f1239b412292c5024a252c7588ce687db0a7c1938044820b0a7c8144045808a443c08242c187de08da082c10505820a5c14f82a307da226c56192af048e30946d143ed9f8a296a160c04526160416022810501ce0b040928fb314b50b0608280e9008a00ec14b82c11c0623c421983ed07de0f9c93d8245047613f43a882ed0e520e3a160c0dd0f7a10a42958c8f09d633946158df7004a09dc703410585820a5c022829f05462c64082855b255e2ba46a782450b7a10a414885271382172c5bf80eb03fa296a2e5c64d0fe612dc2a786a70df116f614b855b255e2ba412381050582))) (q (q (ReplayFast.packedGroup 6 0x59e00888cc824b004445f41058022235a081c01d0b5503fe00888d081d7004446940e9802223d2073c0111201037600888e281a3004447c40cf802223fa066c01111dd032e00888d48193004446440c3802223da05cc011118d02b600888b08157004445e40a980222372052c0111189028e0088902808b004447d401d864a0046008804508ba02e2008c0a3008a117405281fd002200749398b191f8a03ac8a785a70dba28d406682430ef62ea42848b74803b0074022845d0159028e00e804508ba02b4052801124e63f143348219020a0a6a00ec01d019e02ac00e80cf0192011422e80a503fa0a8c7e280eb112a0e4440c8a35019a147405485270d75007614f801d0146011422e80a50f7a084406e82c10a4d02ae022845d0f7a02a429380dc8147011422e80a51632453c05485270835011600880ab008a19a40558045014a030c7bf8fb3019a037405180110546199c2da8aa8818702ac05cc045014a07f405692a2808b02940fe852d008a4a8c1eb80dc808b49fc2968045014a310470980a31d5502ae0558011018619a405c85b50869030e052829f1f66032c7bf80a9025e205a05cc011014a3ecc0668f7f0546086428140ab814a004415180ab01720a5c10c86690cce041455440b9815602940fe8ee1015b00443de866901b902ae14f80ab014a07f477087bd24de0842055c2a3246e252c53e88191d6a29fc054c0111b6a18b2052c0110546030c05280a90156262c54187bd14fa02e406e8669013e149c54283e70dce10f450b80c3002232d414b80e701d20a8c052829f246e040c054808b05fa0c6440c9095022205d4918838506f6350c5c8815925b502ae052801101860a8c3de80b901ba19a404f852707ce2d4c05282a30022030c3de80dd013e02e4334852707ce040c1c880a91032483c51a40a9814a004406182a3129622544ad80ad04220f9c3de90cb01b90296008812501860a7c052824106f602a48e2904b03ba0c7407483850c4a039c8af80d10d520a5c1e09195171e0564734834901fe022c17e81db1a221b5c1cc87930e760614486898f10c62642054c011053e39a417e86350cc20c7432680a9105e21bc843889e815300440618125053e198418e864d014a039c1bd80ab02de210c0548bb50a4e04162da80dc81530f7c00880c30da6049414b80a502360a7c1c286a10bd23b740828445086e198418e864d0c6a39a417e82a30152286484387931406122c54940a980220bf4151893b14ba295c84a87c6814b0a5c008812501860a7c1c286a501a202940558f95165249ac10982b3015220b42ce85a31862193a092c0ff053e059c06180e701d200441208125017219a400e80a50156149c04f84f917123ccc8254125802219a409241678186004406e847902ce199c0c781db19d9063e8148bc90d55059e008824100220374092c0c308f202940558a9c815302a400840ff9fa2030a067c3a30021030e00880cf0746030c1c240cf8022049412180c3053e03fc0229029019e38aa092c0c301ba423400840dd886a0372082c50b082a10d402240ffa05212f206ec9330089030e58c927300220a5c14f82430482034406e80c31892289c18e84bd05f62c54022861303d603fc968877a81ff1abc2938e268187037414f8e69002203441208297163249cc17e82a306921aa434e831d09020bec58a86350da6030c91b88950206206484b82df249e06d44a440dd8022034414f829716321bb431386610c4a0374354915f0d3a3e547c685e10902084c00692510f4e02e206ec0110cd20344121829f1632312451384bd1c56011421a80cf992600046a240b9968e10bc022c2a3008a29c2056c4ab008902a603d8f8d05d62ca203cc82b21a9011615180451136004414f8045093e01e405192b905462bf417e91b3216607e493e87930e761e3c396878b10f229ac089881114da02a404580ab014a06144168e3a81532c64008829f093e028c95c82a315fa0bf414b80d122aa27dc6d186b9048e4b6c51840a3815a15cc59092bd1e5101e60228a670bda21ec43b801105fa0a8c14f91b3216607e493e87910fca1e2c3b086eb093e12941b3860b14d601e40568fb3052e49cc05e824313ee368c04f824b04fe091c3db92ad0b861dec338851d053616b45644079808a0a8c008829f23660bf485981f924fa1e3425283670fc243bc89c4045853e01147e28a450dd626144a28b1914d6028c90b82af0ab201e453740a3819e01147e28985128a29ac0898011053e39a417e8a4524fa1e3c396881114da1efc4e592b9023e29940648385137a25b203cc5530ac6083c531404590f201140458011053e0bf45318945148a3dfc0fc8f110dd6272c4c292b90f261e2c39d877f00f229bc0b08111030901e624380dd09661eec3e789cb053e298c7bf92b9130a29144a281f90a5e3d544fb818f0aa63d4c5188f8f0ad101160458011053e0bf44a28a551e221bac3c9873b00f201140548985031e158c535407981160a7c03c807d01461d544e589852572278c366854f0aa61fb40c6404580220a7c52a82fd128a3c443c5877f08ba272c05c80ff105a011207fc0cf03fa2ca42c5816d02ce0cfc7b792c321e10116536845d017207f44e58011053e295417e89451e221e3c3bc878b019e07744198a130c7604c41538045203a12641fb86cf254e) (ReplayFast.packedGroup 6 0x2ac05180cf0dc644e42c08807019a1cec0c6808b1026426414b427b863e031c14a827a818f0e5c15a80ab018e030a13dc0eb0492032c1c583490cea0a8406786e31f3a17bc3fe87e10fae1d843bf827b05c2478a10ac0c7015606d40828397056a19d41a48115042a032c154830105ae1db43b8877f1006478c7ce829c842b031c0558115036a0e5c15a81050692190c18b829501d63c5410a82492212331a10ac2f5044619d407582a1019e3e747f6827a818f04140bc815f0672028c35080bb036a02b42e5843b0196190c18b8659042a007409380eb018e03a221dc30107461d0a19cc105036a0ce41b4c2a1019d0ce62b29253052a03aa14ec24901d60a7406741df8c2a3fc2001c42f0006220409d8ea9054220741ea820303be3df409d82990fc64abc35d856e83bf0a8410180590fc60a641f6815906723af474989ef13c226ec48e836912d1000e1ea83ff03c610d42178b7b1fba078c15081c30532000c0ef87570da202042a8845e80071f8c5db829903c6070c0018aaf2156117c2ad843b205612fc2de445f88be11fc5cd8575019a13cc613400382f211ac94d92af18ce28d44f08bff01c2000c2428d0b195511ae2ad8c2108d623f474989b113551286610850887ab17dc82f92f10c590e4e61f846d17d109de7a087bd047e09dc1c98c6f18c60b54649439384ee08fc1ea87bd1e82128463e8c3717fa0e4c38d44a1894209dc11f83d510123d0407084d7000209a48d382d519fd128613b823f1e8238ac68983e385aa359a13bc7e9047e174412a80bb1e821ef473086dd10120f8c13b846f9a260b346ec43e38fd209543548f4118a62ff42378a7d07c6136c625427781c209dc6e682cd19fd09de1a48cbb210a09dc13084a109d60e8c2f347e9847e174412a80bb1e821ef463182cd19010f8e1f1865c8ba31ef46378c0909af095426b86a90fd235942378a7c89af0f542148d5501c21e9c01087bd1e82351426b8dbb0ba2355c0388b8d1d891fa67a08cb704aa1aa46b2846f09b60f8c32e8d5c89af10a47a08d4516a236ec4b4839384aa10a47a082e30b06203c51a41fd8ba211bc6b283931aba30240708f41196e35840a384d703f917465e587bd1d11143e28785d11a6e0b446a045d185aa0b4c6f1450f996630346724033935e1742018c0330a1e00c224ec55d093a12ca3ead04b126625d4532456185923322283c92112b228bc49843a5810e090405b83a5043e0e8c17284b289eb08647dc43a58a0e021c1d280870b360e8c05b81af034612cc30185d701b2126427a89168a0f141c21a8087074600ec20a85d70965141e043855c856703342b080a2810f013c29783a303863b4404386f325de348c40682b321ee34d46174087809e18b2008c011010d01de0088076843f004410f435d80220d7200ec01d0a0d1f3e0088cc48f8f007457741638022058a3dfc01113a11eee0088b268a4b004429247b180222cc229dc01d0a751ebe00e8dec8f2f00445194109803a04223c8c01d157d1e1600e89ac8ee700443ea40b3802202ca3b7c01118b51d5e00891e4880f0074203433b80220cea3aac01112211d160088cae869f00741a747438022229a2f1c01d0bc51ca600888b481fb007407e4723803a1ec2080c01d0201186e008861a8b3700442cd472180221d0a28ac0110a290e3e00e838e8e3300448044707803a2cb237cc01119151bde00889a68dbb004449346db80221e1236cc011138519de008867688cb004423246d7803a20f2368c0110ee5085600e82148267004409946cf8022336a2e8c01d0ba1130e00e84c28d8f00444aa46bb802247ba353c01d0e451a4e00891028a6300442984645803a19122f8c0110be11a2600e883482df00740b741d9803a0762342c011248d19c60088a8e8c9f00449154647803a2eea31dc01d0db5187600887188c2700444b245fb803a34ca2f6c011260908be008822e8bcf004445645e18022239a2ebc01124d9175600892908937004424d45cb802237fa2dec0110c39100e00884028997004426545b98022293a2d5c01d2369161e00e8c90830700740c14541803a15022c1c011247515a600e90e68acf004483a456380222e02234c01108d1157e00891dc839b00440e6455d80221b1a2adc0112025156600e88748a9f00448de4547803a30e229fc01d187914e600e8a808a6b004476c4533803a3c22297c01117c914ae00e8fda8a37007471a4509802226fa281c011170d13f60089104897b007486744b380223aba255c011144105960088164894f007480544a5802227521ddc01d0775122e0088bd888a300448a044458022481a21dc0110b0d10b600884a6883700445b542b580220ad220ac01122b510360088fb487eb00746a643f380223dc21f6c0110e0d0fae0088c78849f007412743e9803a1a121ebc01d10a50e460089066867f00744284325803a213217dc01d10910b9600892ca85bf004493042c1802222aa157c01d0fd10a960089172854700448b4429f8022310a14dc0111d750a5e008903284ff004480f424b803a14ca11bc01d106d06ee00e81ba8427007441940b5802202d2058c011016102de00880b681b7004406d420f80220a92101c011040507f600888ae83f3004440f41eb8022206a00fc01d003d072600888ce836b0044465418f802222a20c2c0111181)) (q (ReplayFast.packedGroup 6 0xce0198041003a024403f8feb1e6e091203fc6b100fd024601980410d6210cc14b407f8dae083a019c6b10c4a189c32f803322be0a3410740338cd2007416186270dda1aac05082c30dda1aac34186270c7626bc334843b003a00cc11a88390595010600e82c30c4e1bb417d80410cd233cc41f868301220284019807f05023e4a050cae504890246020801d0d6219a432f83c30bda1f3a020c2fb0876007416186250c4e086437680410d562e843898feb012210d469784fa812312dc1928ba117aa1c4c0ba809115ce0912048c091040612dc1928ba101b2191405987a7140e07bc1998ea3089a093413280a11f6e34220bacf8b1e5a002c2f4931f1075010617d86b10dda1b2c3418f010082024416b85d68123003400c87a70b0e3e2a020cf010d061a8421d821906320cfc3ea401d8c4e0074746403d8a9e12ac0ba85b8803b0b0c1f9800f008200f401c801d0c82197c33090770b422de4238848512950076376801d048619b200ec03900820b0c2428091003a457c350800d0d620b0c312922f02fe33f4290829682ff086416180390122010400e800d22be48bc718898b007a42e44a3824d1a21024637682c30c4e1894006800f008200f401c817f0cbe1a242dd83f3043219443558681099e2ce42258091188e38c4587898b18ba29ea225c2c3008200e4242417f85860fcc10c86ed0d561e242d0847102fe12144c5433f87e60cfc69c856a85870b0c35483f30432047c224caa319d90b0e22486250c4e0b0c42282af043212aa224c6250c4e0b0c42282af06d60faa161c69f07e6086437684b7174220fc320811f0586380c672811721fd0b0e34f86ed0432047c31384b70c8220fc38983f30c4a112c16882cf05860dac87f84488897086408f86ed0d3e12dc320883f0e26189431382d1059e0b0c55e8449999e1184658443b8432047a1f9c3f30dda10ec2018ba10e2608647278a5a8877189c31282af108a0592206c64111220c921f9c6a1080608641f9440385421da21f9ca53131e047c0ba895087d3308461984828107077404143db85322cba1e1c6270f210ee605d8d3c861b0f6c5cd42398d820c3206ac0d504710e3e27a8ab883f707ec256438b8c7e372a07ec00f01f90a762cb829c87130de43788ecc866b198419a437f898e18b2194c38906510c8619084b686d31bb45a4433987d21122041c11b01050c5e1ac86b8861b1b3460142f580462462170c8a311e10ade1508b00856b184c05b42b38c9a0e3a14ec5a30e0d09ee6198480842b261404780dc839f091414a9282832b1ba4559418787521cd2098c3a7033e080a074c23b1ba61c92063c5ef14ea28c437181ce80f303744fb8a6f1462062c4e54077874630da030c061015a01e407487e305323a4c52680c7208e01dc83540e980c20a8414c80a90baa03ac3168061014601dc18c81050196092463d407785420184056807700f202a42ea806101460db414c831910ce0114339818680ef0184056807901460db46f34061815a0a8405480610156044403b4061854202a41af85d507321e3c3bc8941020a02b4099821900c2039c31b80d11d5244a4065407780ee011421c80c280ef0a84054835f015610341cc87930e7603a42a9856d031a01dc06640e98d020a8437786ab06f602ec14c83c0818f3a4c1868a4c80f3031c17e830b00f20da405440c7818e0e8c05180a91e321e3c3bc862d0cd20c64065827b054e1864731813101a1031e03c80cf0542028c0548f190f161d8403c80cf05321f8c12280eb04463ab41ea80e880f3181c06780c70146033c1b680a9070a02b418582b700f219bc339820f0aa601140618ab919720dfc08a82b31eaa112c45c8ce508a206f2063c295018d018610a86f105420e8c06782b5053a06548038ecd01ce041402286e706a619ec14a831501d6032c2f78060853b0a7405642d78cfe096215ac0ad02660a76055825d823e40fa10ac2150176097413dc31d0cc2199c13d86250c4e1b5c8af8845041d09ee2ea80a906be02b418583990f1a1f84051838506fa05ac3db869b0cde19cc2a98347008a094457485e484bb02a418c80ad01ce090431b8b1501a10856054835f01861ca410c813301ce02b42ea88630a3a0ee406880cb162a090475440c7842a030c13d80c7015a045412e835306d6041410f80aa84bb33b408f904f11e62eb43a084ef04ba04d456c40c7842a030c13d869101d60dd41bc8105018e3ee4055824904b6045c08f8cc684f7181c10742158c0e18b413d8215062e083a10ac607041e030c051862d1572181c1b6827b015a085408a86430dc6221c37a8f5b0156047c2b28593207e344489c80cd21e6200c33681770d1a3b043e2850b0c0a139c22191ea842b03ac082825b202a092405482151b3509ee051836d0c0e18b4065820f053a0414828827b1ee50a76065829d060202b214ec0a3018618b430382b5041e1bd47ad80ab0aca0db46f38e05053a1a3487942b581460db407582fd0c9602a480a8079020a154c56a855e853b181c107829d0c0e028c10786e3110e2ae4061834905ae1b143028f5b01560ad408b91390b02200c40380cd0f8a1cec0c6808b10262ef41e1850b09d10b5e1f984b6853b197c31f863d0c8209ec082837506e60a7406142b58aa611944838402853b02ac05183490aca045c31885b50542) (q (ReplayFast.packedGroup 6 0xa640198481090a2f141e8813f179e19740318f2f173e004c0e0824505ee498a031c69d06f605dc5e84033860e3b4482f857f053215cc10180331e721ab452d8241063a0b9c53b8136806715cc02780331b2e261a019c573009e3bcc3bd89ed12d202444f0402d8fc6359c0328071194a018c0198607013a36a44da8c55005a026403f8d47188901fe22e848701c229e2016c07f00e2329404e8c5500c60a644da80651b5217740ba802d006611741ea83d101c210fc58e8e4d218e0c7c34a88010e1d02760388ca500ca10dc0318033136a0a6462a807f016602940e1809d087e477c1ea8e4d0d2a10a446f870e816700cc377880d00fe31540318299136a01c465280651da2070c82f809d087e15fc114912b24220f3c7268103002639c434a40a580fe315403182a1053226d40388ca500ca00cc768843f1c9a173c832809d07aa0f441e784290d2a3cdc38782b31aa640a412b83811c55027603189b518aa01c46528065087e393407082a11c0e351c2fb92ef058101fe0388065086e11fc0194071854201c403f804f070901fe71582a100e2013c814407180c6381c03882cf1c5501c60318e07035201c203ac2cf185501960328e2b00c60b3c703406580c6381c03282d31a260b1407d8dd880cb018c703806500e30b4c68940659c8a3944578803308ba01940ba91a11249019623b8b3c80c700cc03f806508ea39440328299009e018c52192ef1765018e6d4807f0066019462a82411b1e018c72d847508ba32d4689807107fe01d47268a6909c23962038c07f2616019603180331eee01c4031803309023294032803308ba0a64574824118aa03840f5802d1b52363c8c8804b0b1e0ab41058b1d1bb203b418f90f880e305d45788e5080cb1f8c6b3406380fe00cc12087e308e611e422e8ca51ace39446c78c5501c2012c032807116162c1403185ad2326344a038cc550c0e019404c842321263962032c07f006611cc7288c5508f2329421f8e4d0482363c0258071076e1f8c6b3820701c246741508ed1053211741ff83d1085207240328e5902f21c3438886fb0e3a03b404e811d02ea2c2c68981d901de376203fc07f009e391462a84190396423421a407f848632947228bb7014900ce01980b300fe0e9471587e302ce00ec20a8b5682cf01fc0598167086a013c846407f80fe02cc1218bb71c8a329405980a58482363c3d98c5480ff00cc0598243014a05d458582991a9e01fc036912b1a5209641bb8ba120d501fe0598243037a05d414c82a1161601fc0528ed103b237640f1840501662f9c1208c7500960f540ba8e9919360edc63681cf1cb1078e803857f04b507668ec857f21d1073e0b38027040e0ffc0778f4118c107260118b1a837b02cc121824102ce0f540ba8e9900fe02940bc83ff1ace39446c78c55004e01c402580e1163503be0a380ee80ff0f5403f40a587aa029403fcca508c6394474c817500fd02960de80a5194a038462a41bd8542262c0fa8a490166090c14c83d505fa38cc560824707321e2c3b089f882ff0074814416798aa181c04c8167084639620b3c6070132311462a8607013220240bf40b38c0e059c04c80b318aa32943de817f88323912059c60702ce02644da8c55016639642088e4d00b2351c44083db05c102ce059879d0c0e059c04c88091889059e059816707aa05fc4da41678f7a059a0c7d1ad0e1d05fe65287e3146a118c7838e5082cf02cc5c9817f03c60f54059843502ce3f7414c8f370da22dec2b3849b16aa2ce20bfc0b3016e2e4a0bac7e31c6502ce15080b307fe152424f85f7231e4bbc3e640b383960f540598549086a10bc1508e010f9a381a0b3c607042202643de8b4682a711f450d81491d25042e0a98167052e12cc08f88f3175a042c21781bd209e00dc0ce82450f2e0a1c444410b975a23cc28581670a9e042c2da803f202e03ec86385db03b203dc29d864705ee007433284fd0c62304414a85b906c61b941e241678966054c08f908d026a2c8401f90c70f8d054e14b84b3086a10cc80b811f11e6414c5d680f70e460ff44438219025d04fe08f819f0f2d04960af813f0881036604087568193007429640c1858a0f2a059c54903c502864068754812319444dd86af05fa05e4328862d0dde0a640508091101a181c611811f022e1ba484183610872422c3c7878b19da1dc43b086a906f602ec16c83c113b6246c4ce80c10aae054a050c179030a1ca421c86a906f602ec1e080c881230bf404880a1036a19440bc862d0532308c08f81171376420c1b084390f1e33b439686a906f602ec93383c11235028608b80910a320bf44f586970cb61fd43fb87310f2a0e7405092671225024604882a120fd02860c28091831e07c40488167062a049415081290c7227ac37391f68123063c0bc811f07460dbc00e81c880ff1174020c58300670f5451a401d803a00cc020883100fe02440e7407f80660c6c0198041058601fc34086b10c4a189c3768feb0cda101c8df840d089a12ca03fc033008220c400e86ed00fe3e2c00580911e021ea2048c31b006501fe019831b0876007402080330586223c418905107e63fac4db8bc28083007421d86ed0cd2010467986270cbe092c01982c3111e0da40ea82cb071620e2020c2c3135e007421d80bb0cd20982019c041087600cc35882190079) (ReplayFast.packedGroup 6 0xf540e1829909fe01bc03f83cf07a2013429983d70122027423986171ff502760e187e3009e000c21a80650482301c037807f05320f5421984ff009a0f3c29983ef07a20f5c04880a5013a0282052c3d1079e2bcc05385a91ff502863f1804f000610d40378ed10dfe06e204ec0650fc600cc0e189c481232ba435d8091184209ea048cba906860064548825a80ff1f8c0278003086a0f540198a3500fe168c2cc84c120ae1e942ba830d001a34a4132407f8fc6013c001843500661e9c006803b07a60244314406f8fc6013c001843309fe0f540198299040601bc05b8a350afa17fc13286bb0d5a1f4c0f785a3235101be10187e3009e000c21984ff07de01941208c07086a0f5414c83cf07a201bc3ab85a9020101be1018019127a185c19c84ce80cb1f8c0278003086610d41ea80331da20a64860818f0489018e03d876e809b188c46f88d9049d000e03187e3009e0f5401989b5009a10bc8dc8e010005013602687e3009e018c0328033038610a4579803b20b61eec5e38d551c96242c6fb8da104c6386c89f82d319fd019602680630fc6013c1ea83ff00660a64016860707be170401a842f04222bcc1e780650b62009c83c87d90fba1bf438a8add07ca23b4275807f0fc6013c2178061102a0c2c9778bcf1a61019622e803b15e600b41ef87e300ca029c03787d90dfa4282037c02d0c0e1764328834e80cb2bcc3f1802d0c9e1be47e8806d1aae0834244870d1a362a94653404d8fc600d403187e3009e0ffc01981c3053200b43038065085e01342d8802700de02740f690790b1a1f643ee85490dfa1c541e783d115ba23b40508ae90ef6137486f90f68143322416290db18fd02760378065193101be016804d0b621f8c0278065085e018c4da83d507fe0a6430380e1197637dc1698cff00de2ba457d911521a606143a4831115bd01be01f8e4708c62c142a48afb04d212042b1806f1c3501363f18065009a3552037c1ad09161c22026c2990fc6013c1ff8065085e31bc07080230066013421f92e70e22355c13b871d15d211742398d211aca01bc59a82f50ef605e41c240658fc6013c214806480c719a43f1806281270f5414c86950b4a26d2048d2ef07aa28d40e1912b0ef62f3c87b4065809e0f5421a80652372149c33489b480cb013c21a8033172d000e183800280c3013c1ea83ff053200b430384a50a0626ec0308435085e0194017847f15d216145a788270482380418392f280cb013c1ea8a5300c210bc0198a5f13760a641b6893b022a01fc59b8ced00ca4bba03fc0371fa206743cb4065870a2cdc0cb81a30b8d018602783d51376129401981c307a2294c03192ef127604540308af308f244cc3dd8a591b3e44746884061809e018c1ea92ef094a0f3c1fa89bb053201843bd8cfb0331018602783d5094a00cc03183cf1376294c977893b21b60ffc303802d0ca217643ee871f022a0fd41e88503006a0a641be838502f205ac09f8efd1cc244ac0368061228a315a030c1150c0e00b432885d90fb233541038115058a3394030831910e2282402e82ab0df5018e019862c806b01940198035186e31f44f78363137500d60328035009e0f54019834906fa018c51a84a5217e0cb412a83d5146a42fc123829908661a544da82fd00fe2a1c066865713f101fe03089fb0946024c74186e51529018e0198035009e070c1e7806321b643da031c06300ca0a64574803306fa0cb460f8481035a2ff41668c0880cb0a640328a43225a18342cb85a30801019603180330386019461b877d11fa26c2032c035038600cc02783d5053243dc1be8065079e436a032c2b5074a22844da40638066014e1c29029186d00d601a804f085e2edc1ea83ff0066070c01686070ca24bbc61785d90026015c02990530fba1f7c89580310f421d340318393217e0f2485a8c0080c714246108062806b013c1ea83ff006600b43038c3f181200d4032807100fe26d46058b4f08ba28d4043877c80ff09041838c2a80e30a645d240659812013c21783d507fe00cc14c802d0c0e0e4c4928ec9217e31f460590e90d29013e02785f7005a181c04c84250842070c36a8c5080c70cac61b404f8c0e0264622804f005a181c04c842500661efc61b849f05320e1405380af032e068c3ab8a4703dd013e027842d00661efc29285f1093e1bcc38c86df005a181c04c842508420a6485f8c4515d2351c24089b50aa60bf41cd878f0f1a1fbc3f091ec809f181c04c860d0eaa17d401686070132109402791330efa31141fc922500ae1282027c5f3005a181c04c842500e23112019ced1005a181c02786ef20be15fc40685f500660264212840b00c601940388afb1a5200347c540718bea0fe443590be80cb00b43038099082e2d1c2c2886b07f1018e37780a080671bbc4068033146a007401986ef101a3b442bf905f009e070c14c8065178a02ec038837b00c60f0403f8d29001a1e9c71887cd159a090494f831c80ff09341324071838601945e280bb20be013c76882990e82078c95782410695019682f804f00ca25040cc86a90ef5019601986ef101a3b442bf905f009e070c14c8065069225cc3bd8d7722962f3c5ba88eb06ca2922032c0330dde2034768857f20be013c0e182990d521dec4eb8e99242232745e7914a80670074768905f03861bbc406857f009e))))) (q (q (q (ReplayFast.packedGroup 6 0x48b202dc243004b0224108842f079e31ac3348cb520b62bcc01d80a1004a029c104828300b6412c1098c2080b709046fd805b0cba0422104c2410bc6412a012caf300760904050864f0df219dc20d8f9500da028413989af143635ac3be9029009600947158b671b822d2c1044299944a3e5214bcfd1033a1fc2044c211085e1174050901d15e6091498f81d9052e06cc0bb830501962ac40444297985637dc6fc8e070912365213fc263027d099e08886eb24b5096e13980a0847f028c2588062841f0454185851116e1042e0b2856502d5018625880e6802f0074296801d24fe005c82d801d002612643548d611c7e39640c2845d082e24947dc8a98802f1aa400e810a8027005c00e8fb9025e11dc2b686a30d5201840d8820f0e0a236c00983fb09f2042e93f810a80271a8c34f80170ada00747dc80610362004c10788db08ee1aa402c81390a463f9c085401388b6004c5e6420f891a439473541b1802e11cc21a8061003a06c40cc8d270e0906c635486a3002e15b4030847308ee1a7c00e8fb9036216dc0238e8d091a43720d8c435003a06c491990fa836300741078603091e1c9c411832080c3005c2398b470ae611dc354801d085e0184296842f0216247c7f3887319c1042e57181ea80c300742db862f0c3214b429e927f00c2099c71389a906aa25a200bc6a30d52042c76680b7021600747dc86a30d523b3434f81b108ae08fc12d87050e4e06ec2da827f030a010400b83e70ef6334c78992a705620e5400f425b84b609fe5a88040847f08fc0238f03030906c62278166821700747dc8e670d523b2c08585b70ef60102085c6a90c22116476584530d4600742bb862f0e4e23cc30181b101410006000810a807b000401e41958002065213dc00109390046000801084f300041ae41638002058a131c0010f61096e0008cac84b3000454f424f80020cea126c0010c35092e000859a845f00044f5420f80021452106c0010ded082e00086da83fb000436c41f580021c0a0f8c0010d9d07b60008aa883d7000434941e3800214c20ecc0010d09073e0008670839b000430e41cb800217b20e4c001045d070e00085d6837b000473e41b3800216e20d4c001039906660009296831f00045b74185800215720bbc0010a9d05d60008a1882d7000427e4167800212ca0b2c001095504fe0008164826f0004370411d80020faa080c00105c903fe00089c081f7000491a40ef80024252076c001238d036e000829e819f000414d40cd80020a5a059c00104fd0296000860481430004107409d80022a9a049c001132902460008aac8113000451140878002256a041c001019d02060008a3c80ff0004500407180022272037c001113101960008ab280c7000455a4061803a015e2db8ef90c5d013e17e801d157223cc0dd840720620c9a026c4671b11011e39388db003a4b7201ac5ff1ebe0c32019c08101b500b63be842708f9000615080008007158c55582bf24c500063f18061009e000c21983df086a00d41ea80331da20a642ea806505fa000402392b100e200b402681d900de018c02b81c080df4bbc8378013225501360e18ed115c623c43798d3501060d0a023c0010fc6013c001843307aa00cc02680470a1241bc031ceab07f90136000806505fa17543f18061009e000c21983df086a00d40198299005a4ab464f88f1038634d487b402d87aa0ffc016860713de1b941d08abd0f1e1e2c3e4876113ca267c4ee81b51ef23ab40708b1f1825011e00080650fc601840278003086610d401a83d50066070c14c8af3007604d4023847923be018c47e804d12162af41a88e2280c70a643f1804f000610cc1ea8065000210d401d8047014e1d5c6108057042641bc18e404d9472286c2708d9e808f070c2978a35010e41bc1eb834508d228e2000c0650fc6013c0018433086a0f540198ed107de013428281dd03aa000451a804700c601bc043803b026a1a9a037c7e30066018c1208003009e10d401a802d0c0e209c9568c9f00de06b4730896d028e2bfc4a585b103fa2c7a037cf410365018e1c280b7193d011e3f1804f07aa000451a80031da2013428281e503aa077421a80350066070c14c8ae90aa2018c02389090af6395c03781470f5a3442037c94b121a025c651404785322ba400080031da2013428281e503aa07743f1804f08660fbc21a80330386011c11b803f215a06ca023c7e307aa000451a80031da2013428281d500ca175403085a700063b4414c824705fa1f8c0278435069207641cc878b0f1a1d843ad826d1e8201ba000c0031da2013428281d5024e1f8c027843307de019412082fd0baa01841c38435006a0ffc01981c3053211741e884a700da00041238ae900f612042b4857902f2169c1a481d9035a0e643c9878b0ec201bc63780e10392011c02581d104f2345468b853701fd01be3f18e61048200d402783ff005a181c2d8806f01c22be4889406f805a16c43f18e610482013c0018433006a0ffc303809325de17ac00d918315f2037c13e401b98e20b3462c40018006013476887e3009e10d41e884a7079e14140ea80650482301c01a83d500660a64016806f099640a41c28d45000201fc579847900360d5a03fc0270c0e389c2098c7280df07940ea80a701120f740d2404d8fc6013c001843307de01941208c07086a) (ReplayFast.packedGroup 6 0xa942da80110f0e0a6443481a3014e08da01bc007017a0284000c499000100ce01c8b6c800f08f403e80f508ea00dc0038cf900fa03d423a8007035a0b4c6a84007835a01f407a8477006e001c01982d322a100ce03e80f508ea2edc01b803108ba2fd401983c8800f01f407a8475176e00dc018845d079a001c019caaf006e01f407a8a1b0f361c0423a8bb7048200c46898bfd218a33fc13080330351001e03e80f508ea2edc22e803700620f343d1872b035a11dc04582d316b230246b28b3f028a0b448c385c504e2038c06f800700921d7c08c817b03a106b65578241006e01f407a84750062463c67284771c0a37cc272845d078e1e6c3808c2b176e381c8628df700663a4c13081a98c32069401c8224834b02ec0ec83850333068c870403380b20a1c247803281eb2abc01b828305fa13744b680ad1a4a0b4c63740b18b0a38cc85f90d70f461c5c0178afb03520c3c4764037955e000403e8447006e1dec07a80b1023d03d6557800100fa111c01b8e330ef603d41d4848708ba123c2488afb217e428c37e879921ae16142da92bd03be17ec21940f5955e000403e8447006e0a0c17e877b01424c0c05880f50406134a07ac07d0002111c55780370ef60a0c17e80a1260602c480e8443258616bc879877a816306b42c885af024100de05e80370162028412081c9003e067498184d2814b00dc14b407d847a2abc03e80b70482047c05a407d848201f436981f10bbe172414480a5033207fc2778e7f0e4a12440f7813b0c5a03d412a8f2a80fb01f411e8241034a072c143805109de0ea40e986cb24c6190c31641d3851e06940eb807d047a09040e583a90e4e0dcc2f0828700a213bc0f282f7110e08ea0d2c07d034a30840e981d90a5e0e4413d813c83a701f40d28c210a5e0a541d481d30d960bc493141d380fa0ea412084ef096e074c780862c83a708f412084ef03a618b20d2c28f00fa08f41208aaf050609943a081dd09ba2b6c3168f410b22067c332865f034a150c2c282b9188e35f41be840309b235741628dce851f01f411e8241155e06bc0d680b589ba077203ec23d04822abc3be877b1d2601f405a8037143605140ee41d38cd20e4405e803903a50a0e12092ae8423061422180cc83bb08444a541d58722074e87c826082df01446b440d9a31a10bc24780d8817b32d489f8fd1223244d203dca1b0efa051c0bb403983a60dcc1ba85350a120754149807b1e0200e45e383471062491201cc6f503ba00e203dc1d306e60a4c37a81d50a1201ec0ee8337007305bc19782950cb200e441d407b83a643ac00883730a6a399414981d506ea01ec366868d06621bd420188210af2382455184bf17f20b14668407b83a643ac0ea83a7052a09141118373052601ec008850b0a1202dc1a3883f11420fb40f780bd09261244201842f08f62d1c71c88b70aa602644fb84b50f86336203dc679088a01ec122828f107d09d613a8526846b0c3c4f641d58746074e0e990910525074e7e882830a6a074c22280391d4e106c1a286cb0d821a1c1d8823d03aa0be415e41d3852a0a0c29a82930dea0ec40e981d51f9649144188f6b046a0a6c5218fc3107d0a6e00e90c30d1612f4704850e85270a4c3164283852a0c5443385351cca0c6c149828304860a6c043890d053f02b44af88a512b10a6e81f899906da33b46a282cd248a3702141c29312d20a0c48e429386ea1a0c775821f06ea142414a82931e4a074c7e58f17148611148968705048a16746a4429386ea33ec18a8b411f7244b2141c36f13dd09d622183e7261a12542608f9b055d084604384af015905c60bb84431eb215b485c817119de41da104c64301e908168278244837b3a6c73641b7872e02820d4c02f192a2bec7198ba30b09029614480a480cf429c025806683231b4c14291f881830304482417d9dfe05f20b4c6510c59042e0bb830b03650426490830113e1021695782d312d900f64d1830112390036006838906f213bc0ff80131fa626bc33e803d010a2bcc0578135040a4a342c34085803a3e84590403d86f23e7c4d783890de207fc4498085036d0036009800d15e604240b4810b0b6e00f421a416980fa2bcc1c8860f1049042e0848001001a04cc00e8af304c209048e88434801b042c084800d02d204fc000896d022a05da0b4c10902390036050810b047a413c88782e304422c84149800d1fb1042e10f8f1282130284035801d0266401c78981c30e82466201ec01108f601f400e81090b46185c22d886d06fe28ec1bd8e650079042600e862e80b733643e889e680230044985402583520dc411f401180b6443c21487bd08f204240858025023a04fc0088f9f111e1bc4277800109da098c50d410b821600963de842900b6042488780250239042e3de83cf0852016c084829501420c6c1d681bc821311d423c89b920e6407424b86c50c9e02845ad8cb5081d016e88784290f7a0f3c23a803b00b626e4839901d0a36035c12581cd04ea487202dc7bd023a016c8878429079e0094378801d052a06f202dd10f085200441d1805a8113042c09f40118f7a0f3c579803b021202243de813f08f200440538fd10216098c6884011848a0a5432781ff0f7a11e40b48aab0322065c0b68011039e367a0b4c6d10c9e07fc01d83d7110e2d82084c16920e6407428d80d704ea)) (q (ReplayFast.packedGroup 6 0x31e887860321d612140b340b18162031c94c80c701ae108c62a40d78842031a069c00312ce2ff2067c19f10b1031e14a80c7148a0d9c53a834d2572087c51840c7948a0374028865117de02640018ff90f1a1d6c0638a75019a36940678dbe818f0264028865117de03747fc878d0fc207ec06980c7210d034e04c80d30c12014406e865117de3fe43ca84a9070e1b9c32986bf0ce6299c0c28f5514dd034e04c80510ca22fbc1df40cf8006085410f81010199031e3598f9c816b000c63e8e6100ce4c6468c40b1a0c20142030c25104a60c92028c0b50006091406380a10162018407180c700a2070c06740b58976035c06380d3209e02c412180510006040419680b481af033c02840d3818e028402880031b4a033a063c0c7209e034a063c0c70976034a063c0c701a702c41d1807c818f02c41d180610dea014400185b70442003c06390f9248a39745a383311062215c8bd40c781620e8c02880b597ea4adc163918e8163014426684bb00c200740288003016230d4122831b06be0db452f40b1800609143348060814b08046a8405980060812016c29504860e8c1d5805900ca411c0168a1b07c638aa032d021193d00b68238c0f002200b2030c05100c2019202cc039125d01460018a7300b2086405280a104e602c405a8051181234646b3804b00f6429c5db87530cd24af438a8b3b1ac1014653980590432029405a80b1014209cc4e7805106fa086c06980c7196a028406b80df01c70a1419a40df800638cc03d882681af42fc333866104a1034e53980b50436016405282190162028413989cf00a20c6416680d301be01ec60f86690c32035c62840df800635d433486191b16035e731850c81a70df40508dd921d218849228e331742068c1458dd4818f000c5fe8d1300f6330a05aca7300b2086403e80b184860122052c2190636012418d807d8006091202cca7300b2090c00e804880f7028413985c3225d01665398003048a0c6c050817f04e6014400e838480a3000c7158c371a8a360c716874f214d01260668217000601240508da5048e026453a86e3148a03741b38f051ec5012602c90ef0092061422e805080b301240c2845d00a20a5404c89f700b200e40634059830a12ec4094051a122000c25d852d24fe47fc71f8d8b18a2394c72c4049830a0a5410b910f0092154c875848480930ea41a48a7501321a6c402875d04e2022c23f844300f23d6c10a40378006363472d8e051c86394c6294019977a3412003c24904de0c5c3ac400380a201240018019000e00dc05081f10482076411e82870462098430c80bb0c4245641c285e907d216d40814037847a01241d18051003200dc00382610c3202ec562847e80ab16542ce85c90b9a101c47040518092000c00c845d006e01ec1cb83a300a208f414192ad00aa008401f90bf15b6161414a841d254a38cc05883c90caa41943d182db0e160c4a02ac051009201ec1d18003003200dc0038059025e01547dc8ef321be468c0c1405987520e8c780822904120156650816f00aa064a028c04900f60e9c1d483a3000600dc003805100b201f486f8541194216540ef822880fb012400c8037000e00fc79f848280b3012403d8019006e001c1d1807d00b2437c92e4051801601443f8407d809201ec1d3812f02de328400587f080f7012400c8037000e028414381310fe2016601f847e809301f4001c281047a028412080030092282c5bf807b00b20b2c0f48ef116ba0ebc114407b8b3e168c8a64059925215543fc8123142a08ea024c0590502090411e800300920b2c30c8019006e3e848fa40598502090411e800300920b2c30c80370032007456291f480930a0400182410142012488c811e809308f401b800318fa0904526804915c6343c0a6895c80930a041198241014200642968527009207fc08f40498c9a04ec49e87d30d5a446c51485970f0a1b1a001c28101422b84196837506e609341d48d4f0452046c3928019006e001c23f8481000634ac1e784290af220c45af401980320164140823d048202845708373065a0124895812304c10126024801900b20a040508ae1065a1a5483283750752353c00387db0e26029202cc0070032059c11e8241009200dc24c80b501420ea4832818507ce01640ee8adb00f61b34293801d1e7e00d4132407b89321f6c0f2823910aa149a00cc03700f600dc0b380490502028402c80071576034c0eb81ff1f821f6c0ee801904ae048c366903f229606042da88ea81a70a0405081670482001c79283b10d8a1bd43ed80a5a0d63ce2024c0490522059a024c04900fb00dc03dc23d0ef5012601b80070006059c3908b03092e125406b8241047a034c36980b5085e00fc88d400385020a446a7811b0142093407f83a900062da201bc23d009244fc03d803907460754024807b007200dc003918d08f61aa41c1407b847a012412081cb034a44fc13040498482012405e823d059600e487c90510a6a1ee489a404981420a0411e9303000e3a4c3be849902ee05140528a1a806f08f40038011006e012403e80a1050211f424c807a80fb090402480370022416c11e8039052a411c51c81531b3e37c450d404984821ef401b8011047a012403e80df1062400c13040df8b6a00448328b9880fb0a54024c03b047a001c05081c903b24c0c1408f8b0076) (q (ReplayFast.packedGroup 6 0x446479f806b0c86446c00285af008101ae827811f09de414c4438ca10489017e296865100a207aa02bc1eb00a702c40504045858a3742017c2cd1835008e4d08912804300144c38005003a3f7a002c00300420914022801d003e008402280050116030c011802f0419008e17e85d50186142c0358023005e06cc0b2826302ea02a40ca805e8047030c0638093015225f2002c01f008a175406180210142000c285805308520914011901d05fa001402b81b302ee0594059827f02ea03bc02fc1e71e761e4a029c05300af00740224053808a030c00f8053004602849198167036605dc0b280b3090a031c2a983bc80a7008403e40458006008484682448047007c05082730692008c010800318ca31f456090a71d1e1f643a987150f562c7c637919d209a2c4c05284291931008e1a48021003e0284139800307fe022c1348c7d1a32008c07091531581008600f82430006014c00e8527234a023402b80a10042017c875910f12f2248c0224053811a007c029408d80be090c061808d012a443c316880b049d02562db80c3152d023600f80c30486000c193808393b2378202fc24300b1014e02980a080af028401083850d4a236a022c48502f9007e022800f00be015c201801f003a028c4af8a41011e044c01c811f18c5007e02b8295008a007c038c01d1409007e02f80570b96011400f807700e202fc00e80a280ef257c1ac80ad010e07740c5817112b101c6124835900e21ad42f7832902560272038c24902be0d64001827d0e7e1d8c09389df0f020c5417982a70645017e022801f001e266400e8526808b0a5400f800f0006011404980ab12de149c18d8245042e017c4bb835b1fd209243ff876280bf0c6c055809300be12bc4c5406f8bde0e3437186750ed63fa202fc09301561a4400180390952263426a8812808b172c022805680bb0e8c1218d4480af007c293404586e20a5400f800307fe142c328831b080609142b2821700ae1b8c02e808f011a025c04a80d301d607e40688113025618ac082804505ba062439b86b30e5a1f2427884b9076a053a022c5ef01a207e4371821706e2071c0b0815b008a017c3ae87670fca09b466c860b048e170c10e8f8721863cfc8878cf880bf04ac39788050f96053c34c83b50d6613c202ec56506e209c43ae88052271015e10b856506e20274041806f00e201fc043808f12fe0e3405f811301ca04ac39987390a9a017c02e83170eba05840ad815d010209ac04886fb048e1f647c390c30bb23cfc689403586e22b1c39e897e803f003c01a80930156000c257898b02ca0f9c839829d02720fc421783cf07a2040c32384c5003d00d6290803503ba02b40438295124201dc4a783e704ea0a444ac88a512be015c49883590315015e01c837500ae1dea03bc087095202b201ac521001e01dc1b5803480ef2a840018077234a28741848a5a80ef0e8c12e4035801e044c01a8a5b074624da01bc077185500d600182fd234a1484508400f801e030c848862c801f0e8c1d480d50186000c14a80e3221e08842db800b001e035c3168cdf037a41dc09e81ed1a0a077c78190ab006a30cc06c8574806b121401a8e31006d035e06180d681c7000c0e640d782d2014206ad0eb0186192c03e40c399ba003406180d50142059c277837904860adc06b8011017a00e479a8bcb15760b5498940d78186337406a80a109de0adc00682771939030e058800d093203540b340a98186087c054800509520c1c05080b12466142c133898c818702a41838f110f261cec37585d5014202c428580c302ce055451b80d502ca0014092863281ab00342b9847b00221202061c003240501ce00680728153020c05080b10152030c290824f041e0342061c0a90dd6142c07383111e221e3c06185270ee202a4073831101420454181889715d6032a063c25914a60bf403580050a16099a035c0c7015a01ac05080b10006021c101895d0952148418c86630cd6253c08f81db1b4a2e74676406b814202c40568651010e149c254806b129d031e056893b010e001473484a90dd60e7c3c6875b129e02840018da5048e422498f4005800a031c069c08f0159031e486800581a6023c063800504861d0a069c0c7000a090c61580e101550016002808f02ca00be05080b1000601ac8658244800b0284058800508524074063850b02ca059c09f83cf07a2028480e81b3005e47ec0b5402f8226025410182df01160284058800303660e643c780830e5a1bac43e8811161a054409380d12496032c2a98279127a035429c84c2800b022c05080b1005e0ffc1398003000a1e7436191530725001604580a1016200bc5db8003048a0ffc139800518aa30fc1e487990f363a3c3808c09181638b42e1812d044d001604580a1016200bc1ff82730006001472291531b0d0016050827301620ffc5db80030f6a16248b18799000a3a3c3ba8d8f0222047c06940c780060bf412280a10042014c063837b01ae0c041858683011e25c460a845481af33cc16040c7a1d609cc7158c371926443c0634053a1d60e144c08c93070a26047158053221e09cc063c00319d100862db828d01ae031c05883ff04e6000c7468053070a26047cc80211c5633b40a282c70c32019c6b640d7818e17f430083bb060d031e0638285048643ac51f86a9050a090c8758385147d) (ReplayFast.packedGroup 6 0x55a017c015005e2fda05ec3ff257a02dc00a8217084a108c54d40b78482005433491d08167001402940b1802a30dc16a82c917d902a666082cd1ae5026e21a8052811f0004499406f802e151200ac61900de0052042c5b5013101be562801d1f41016e6fe8c36806717bc02d4015811e00cc10b8295010a090404d801501620ffc0028e81063a199c330890f111a286c23e84e3042e22346b5806f021e1df200ac09b010a00cc04782951d7e02cc92280151d02186410b8bb7063a007482586670cc2221c731890f03860ff45a28431139e02a2059c09b1d0200cc042808f052a026c18e801d1d7e090430c904b0cce19848ac8505121e10d410b80b307ee2d1204dc08f016e026c00080bc8137026c05ec43503d5026e019808f010a026c14a908d026649a4224409b810a090404782950632026c05bc0690161026e10b8bb7011e09cc01981eb07fe16cc61682d50136000465a8be31ce61d1c74786af1b0a4b2471e40b38b66273c6164085811e00cc10b8245045a3a0404240999fae007486d408f811e186404c915901420eac18d8fb90c5a1ab41dc40a999da3a5408b81151c1e03c470f40998132023a04ec00119da0274052c0050a5902764b481110085026e65e8cf719522fca04cc3150141023e0478033042e0284207909103fe13bc3608085048a4424740906b05da3ffc2c54097814a3852047c11f006602166068c68808701c448a40338066000421a80430746015a021c0431bd501e60ec8244808700cc0008217048a3a0441881d8806702ec3168033074601e430c83190cce49143108e63002a10d479e8409013900ce03c8217008609140548295006620c46f54043810a0ea41d38217008601e430c9179048a0a5415d901b10620bb41778fd703de025c0838435011d025e0c3855901f5023e001821720fa140420489c70a25021603c8435012e01e410b80851266058c04d808f124901e605d908d00f1025e05d90e880f3186404b80991c4a01e40028925015211741d380390546178405b40798132389403c4099842e01f404b8e25124a4a6c169846d18c501e630c917901760d2404c80a9074e0ea401c829521f20e0c40081e3072206bc7b380788153085c12280bb070a072c0ec8198814724cc21a809c8137026c6158c3b02922fca04ec0531395026e7719294812f37cc1698cf88123197400e88b880ff085c03f408f88ba0612044c2171392338a026c04d18ed01de03b8cec80ff01fc16a8cf080ff15846764077859a35b2012c29500ed001e001807f048a05e4003802500fe02240478091070a40a4649409182f2001c012807f011200141d18ae30636005a044c005086a01f404483a3017a02dc00286f908f201bc50d847d1be2367a044c535016e0014050843507a21be423c86b7070a02246cf4081814215c44784025804a01fe887800700d3001421a4025800e05e4012807d07460dec12586a101761a9400e800500061d1418e857100d206448af872705d601fc7d0843080ff092c1d18bfb03fa0ccc0f74025804a001a037c47d0efa051c50d4025803a00141b58e27002f10cc47883e7041605da009c2950069001e00380cd00a2194400980170486413c29691ff16ca058a009c0cd0162014c0c280131576000c0bc802508f6121405e8773039a303c3f68a1a804b02c402980131576000c2da80251b6212ec0e6877a804b4c2c24040138072223c0099055002d001e0588035017e01443288053011e06140668025013229d41b888a5000e28c453780391ea63bcc0374025816200d405f805102f212c4012823f010201fc18b86750ffa2b2c12c40818962023c0f98053007208fc0bc8025019a061402881370ca2204c0df8091042246b47bd407f946212c40404077814201c601b81dd010e247403b890d003a01c203bc0ad071215cc447850680e30774348803500ee24c41ba8039111e004c67d8fa108fd00de01b816912b901be0478f90806f00d404380ad03ba0c6c37a8037123a00145de866d10621c9c31a895f00de24c47ad890d053e241c5d79288806f247437a840f121a1bd4002866d0c6a021c0568035011e257c1b8806f192600e44984035836e01fc4fa803513fa00dc0388a0514061b9c490821f0a3a25bc21e89f1062a025201bc99f06da00dc4fe81b713ea00d407580391926023c4b7800f2122389c8e58a02806f27f40db89f5006a03ac03f834906e60dd44b78a05133e023c2b28117031a1cf489c4035924200d4502899f00fe03ac01b84b113ed00de01a8071140627cc00f809705fa0c541d1824313e228e41548353238600dc3bb81472411025e01a8071140613bc4b7830f02220164672403593e6267c1ad807f0cea00d4328805119be007c41889ff13e23e7440187790212488201ac0eb133e025c4b7803513f9025e3488097133e003c501809b061e4964701409b9686071204bc31503890256088830f0117380c0008ce480d70534414405f8b562e3a006c0c11bd10006000805f196a047c006807321190036045805e8003017c00283ff20a6047c03580a1209e2eb412281cb263e07c40ec8e810002148400e8665107e2d343938e55158a1a3c516816d0f0606840ce896b007a026a000c05f014218b40068000811b003424c811c80d7047c277806b0c59022e002804080d7047c82988f300be)))) (q (q (ReplayFast.packedGroup 6 0xe9c122805900aa03a470380310089003600882950012005410b824500060034165803f0002009c0268031202e2af483280fc801b085c00482450006004414a83a700860034014801b00aa03a441880311c0610d44e3403190621aba014c00d000608bc1118035002a085c2858001006200e402790b50e961c5401987650f92018401d82d3061e050466483e11f2e249401485bf0ea213c425780b8807700e400a8ce5007636b2030c04f0072000c00a807126123a5c0144043874e000c00a8061003616d402a901701d22eb492f401b809e006c213806b0085018610b801500020982008c009002a004402580090022016c0008015042e02841228059263e076402989a51c0d016e00a80888023002400a801100b60b3c1628dc080b7016c1648de680b700546dc403f80ea30da013c04d042e00541658245000616c401391150e8e1d2c3a486fd0e2a1c04364803f05920b146ee8b630ea2313201fc027042e091400191150e8e1bf43a587150b621d2438086c9002a0b2c01f82cf1b8100fe00180151b5e36b43a884d1189a36ca008c2170012091400185b1007e005400880010142076498f913f17c642d479f874b0f42014c4d28e031dfe26246f987b51855014e00e8f0121ed003600a821707fe3a5c006404f8072005461582d317d9012e71582cf059236da01fc21700120914001804b0142076498f803f05920b146f3403f802a085c16580010b6a00fc029801d1e02013c1958daa80a700544d28db8809b005470182cf058a36f2025c21700120054008803f0142072c98f80f9019e3e5201cc2c5059a3392014c01519960b4c6d7401b802a05cc58b8e028023085c00a826100130054120801b052a0e8c1d583ad011e0054008807b042e2edc013803506360054103805b0072000465a804d012e4c64571877b0766012c123805305922b4c01485c522c644042f7814b028602fc3d1873f02b203cc5d4806d0011014e00a805304d23202029c0151b81013610b8bb7002a014c0618061124a16cc0268d7509be0b2448f862d03623602030c0151ade0b246bd4053802a01846e482c91c2900e600a821700fe01dc025806100ca00e4823805280cb005403f831b042e01943bd8ae900ce027468386490b89019e00a82d501010186025822b0ff600ee08a85b280230c6c00a802f002233aa017cf4119ae18b408f8573135d004618d8015042e01dc01780110072411c01d805394360b541668dc08077085c00a86af1a7d00be212831b002a085c0178065014a34fc01d80c100e100ee0f08007207e02b2017c5c3009616c40138e73045e3ae43fd8f970e8e07dc3738e8f213e04a431c91f713c1006e120802f003600ec0298cb50161014e00a821700a632d45c54053842e2edc02d8cb5004e005410b807f00ee32a40298067000a34fa02dc3ff013e01ba01dc01b196a018400d83a508ba32d40178241002a00ec60c8069124a44043d187170152085c00a8cb500a6001454d804b00b501a600a8419183100ee00d80a104e60e9422e802f196a090401d809b00d2249204dc241005e006c65a80a104e600ec00a9045195201a603480528077085c018801507fe107c02983d92089006e0178241002a006c01d808f986e0b2460f403b802a00ec03dce2b0592376201dc03b00022f8c10b8bb700de031403d809700ce4c6203dc03b000201bc00a8ca91aea0b246c1406f802a39d420f84270592371201dc01500fe33ac03b80b5083e02cc654401b805e090400d8f3f007601bc000809a80df06ac00d808f124a30fa01dc241005e006c79f800100de026c8d7801b0002023c01d842b1c8901be120802f0036000404d806e80cf0284139884f00f62bd4033406f848200bc00d80011e7e023c01d8be3042e2edc7398ca90e961e8403787e709be3632037c02f0482006c0478ca91b0d00ee10b8bb708e2396471f90d7109e362a00dc061042e2edc00a801b017a00ec05b806f08dd02de00a911280df02841398be300ce01ec427814715ea33e202dc85d1a2500ee00a841d084e306200dcbe3042e2edc00a90930076016c0028e730e961e840378ca9208a006c0868dd680df005460c91af1249016e334801509ed00ee849848501b500be120802f007632d40088015042e34fc67580b100ee16c4213802710be028403d82730ca2019c02d851d0a2e15c41af8a50807700bc65a8061005e416c048803b054a2bcc2a580a1093232d40088241002a085c01380bd0846047410d80c7016e358c0e7801d00dd031e0bb806f028e00740e78cbe816f09cc033807b1ffa19442b8402f8482005410b80b7005e02d40668a8918fa031a066c241016e00bc05a92bd07fe00fc0488217018a031c585821b263201ec3288fa10a522fc2063cf41257a405c5d688f301ee1c8c55e40c5802a085c57180c319520cf2061c0151afe0b246b840b5802a085c69f8ceb0162109c03b8ca9014209cc05a80c18c92051c040c2c919a901de00a807705aa031203bc01500ed00be2da8015005e3d0401f81df1e7e405c08f8bad01ee067c2c881bb01022e840e040819dee0a2c3cb402f805e018600a8ff6805f00bc05b85b50482005410b80bd0182028410d80810ca2007433380df00c20df2060c0c1002a11ba060c01510be444a05ec0150f3d00be1ff92bd017a02dc0178421002a) (ReplayFast.packedGroup 5 0x8e011830b10c900e601c830b141900e649f82ff125500de6728039022a00da01cca2b1bcd00de4968de6806b09cc038402f84e600da016c27301d100ae1399262801300244414029850a00d2013c0091a5900160048bea8007002c01380a100060014046802080071af4013800b01420914001822d005200744d240298012002c69d4027801600a488780a1047a00ac0008005004e148404189e1007a010408e880b1eaa1322013c02900560014887802680571af4014c009001602841be8245263e000c116828900520004015852113c200b432f8665107e3b0430f803d195500b6050800b048a0a2421481f502160052015c0090142000c116800b134a34ea014c009048a000c01480531d02220c48e40298012248c69d4015801234ea005c00b00520e8c0158015005e00741218133005a00040078b8b13da174c117402d801204cc6a2801d23164af401686af177100be32580288057090c0058029005600e400e81eb001e00ba015c00b0056032401cc0290746002c53a81eb006300241b68d4480570024005802b003a047c3f6927f196100be93f801080570024014800b14ea07ac1b6805c8053002c02b4015823e00e2005c24300120054002800100160a5403889e1022a32da00ac02900160e8c00a8243086a04d42da8099063600c200ac243086a002400583a300520eac2d383ad1a8a0e3c04885b50132253412f877b002a0c6c017401581320e3c5ca8bb90a7e2af2005c02900160904334908d02664742005c0290016090400a8435014202bc0538243079e11d424c802b0432199c330804521b6077c7c689c480572c1c18e82130076068c0cb802b1fae2bb200ac00b0f7a10d2005c4350052090c00583d1079e005410c8433007e176c829812101ee2f0444386670cc218c41fe8727091a2f746858480807f10cc00580290486005410c83cf07a22ae4048866721b618c430a8727007e11cc0228043031e0a1402f40458012436c6a2894d1459010e0cd81a7005643d4050403f890206e4820848d21f62712005c243005210cc00a800b07ce059a005c03f0f4e02442da87af001600742ba90af110e0ff4246852a807f002400e8887157216d40818a3b061a359201dc135006204cc2a340398486076c019c009196d00a60048243005200040ed8cb6805300a404284348053090c01483a30636047c0184029805210d2018c0171a7d00a60048243005235140bf801480530904050838506f6007435086a501760c740c88cd6804f49c408e401b816607aa00ac009002e3582008c0091ac1003698f803480130054004800d00960024006805b0002004414a8015042e)) (q (ReplayFast.packedGroup 4 0x2b428f80dc801f001405680030002003c002850b00a20254055400d80020144004c005061e02b2003c0250005001600280070006000400f86bc800f01f4000400580060024002800709de018a004c003000a001c27784b114e90016002800100a21944004808701da17e2004c00100a2194493f80010d22001400884b10091001e0038000800b000c000800f000d00060da80030002001400a8013006a002c00440018006001400a8013006a002c000850b000627b44f7809509de25a2002c001003a27ba000cb370006001400586f503d644644b48691002600bc1b780010ff23c04418802b0409002635782351c050016348862d00060e8c00283a90d22006400181eb0806142c00283a30d22004c017823d022a06f401e808a800b000c1d181eb07521a4400288310f82000c1d183a7002600bc122802d0011001600181eb080600041d18691002600bc08a800d0009005611784b11395001e00389850962024a006c015028a00ca001c00b0036000c88780a28007006c001807d1fbe2f6a001c01b04b600747808057000601e40068023006200e2006c027001a0ba4814401b816600ec014801b21d618b40108073008100a601d823d0166000412d801b0006007433289d925ba06f40238615004600a41a08036807702cc122801503b2) (q (ReplayFast.packedGroup 1 0x7c7018651002d00160018001001a007c002800700b22df2002c005015a0c040018001001a007c00280e71062032a006c00f00020144002800d1c06) (ReplayFast.packedGroup 0 0xb0006000400680050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32024 : (runProg 6 (evenMask 217) (s32024,get4 s32024 0) p32024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R Z5503 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1819 40),(R Z6754 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2850 127),(R Z7679 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4606 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R (R Z5807 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6969 u54 54) u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4899 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),Z6072,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2236,Z7158,Z2236,Z2236⟩,Z3320⟩,⟨⟨Z690,Z5147,Z690,Z690⟩,⟨(R Z1550 u86 86),Z6516,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7349,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3591⟩⟩,⟨⟨⟨Z35,(R (R Z4034 u48 48) u112 112),Z35,Z35⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5643 u48 48) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z1835 40),(R Z6818 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2956 113),(R (R Z7721 u54 54) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z273,(R (R Z4716 u48 48) u112 112),Z273,Z273⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2033 40),(R (R Z7029 u54 54) u118 118),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u122 Z3210 122)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1452,Z6155,Z1452,Z1452⟩,⟨Z2276,(R (R Z7200 u54 54) u118 118),Z2276,Z2276⟩,Z3380⟩,⟨⟨Z710,(R Z5341 u86 86),Z710,Z710⟩,⟨(R Z1631 u24 24),Z6580,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),(R (R Z7459 u54 54) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4266 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5704 u48 48) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1897,(R Z6851 u68 68),Z1897,Z1897⟩,⟨(R u127 Z3050 127),(R Z7763 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4788 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z5915,Z1287,Z1287⟩,⟨Z2121,(R Z7065 u116 116),Z2121,Z2121⟩,(R u127 Z3248 127)⟩,⟨⟨Z573,(R Z5012 u76 76),Z573,Z573⟩,⟨Z1495,(R (R Z6226 u54 54) u118 118),Z1495,Z1495⟩,⟨Z2330,Z7244,Z2330,Z2330⟩,Z3462⟩,⟨⟨(R u15 Z728 15),(R Z5372 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6663 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7586 u54 54) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3703⟩⟩,⟨⟨⟨Z159,Z4466,Z159,Z159⟩,⟨Z1075,(R Z5754 u106 106),Z1075,Z1075⟩,⟨(R u40 Z1926 40),(R Z6898 u116 116),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u122 Z3101 122)⟩,⟨⟨(R u40 Z366 40),(R Z4861 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1356,(R Z6011 u68 68),Z1356,Z1356⟩,⟨Z2149,Z7114,Z2149,Z2149⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z622 15),(R Z5054 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),Z6432,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2365,(R (R Z7285 u54 54) u118 118),Z2365,Z2365⟩,Z3536⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,(R Z6720 u68 68),Z1786,Z1786⟩,⟨(R u113 Z2739 113),Z7638,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5604 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1823 40),(R (R (R Z6762 u54 54) u68 68) u118 118),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u40 Z2865 40),Z7688,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z244,(R (R (R Z4658 u48 48) u106 106) u112 112),Z244,Z244⟩,⟨(R u88 Z1162 88),(R Z5818 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1978 40),Z6974,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3164 127)⟩,⟨⟨Z455,(R Z4911 u76 76),Z455,Z455⟩,⟨Z1404,Z6088,Z1404,Z1404⟩,⟨Z2241,Z7163,Z2241,Z2241⟩,Z3327⟩,⟨⟨Z694,(R Z5158 u106 106),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6528 u54 54) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7375 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4050 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5654,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1846,(R (R Z6826 u68 68) u116 116),Z1846,Z1846⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z7728 u54 54) u118 118),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z284,(R (R Z4735 u76 76) u86 86),Z284,Z284⟩,⟨(R u26 Z1236 26),(R (R Z5858 u48 48) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u40 Z2040 40),Z7040,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u122 Z3222 122)⟩,⟨⟨(R u15 Z518 15),(R Z4989 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z6164 u54 54) u118 118),Z1471,Z1471⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7224 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3417⟩,⟨⟨Z714,(R Z5353 u86 86),Z714,Z714⟩,⟨(R u88 Z1647 88),(R (R Z6595 u54 54) u118 118),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2538 113),(R (R (R Z7486 u54 54) u116 116) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4290 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,(R (R Z5721 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1905,(R Z6870 u68 68),Z1905,Z1905⟩,⟨(R u127 Z3061 127),(R Z7788 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4794 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1293 26),(R Z5958 u68 68),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2130 u106 106),Z7097,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3252 127)⟩,⟨⟨Z581,(R Z5023 u76 76),Z581,Z581⟩,⟨Z1500,(R (R Z6286 u54 54) u118 118),Z1500,Z1500⟩,⟨Z2342,Z7251,Z2342,Z2342⟩,Z3489⟩,⟨⟨(R u15 Z734 15),(R Z5377 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1735,(R (R Z6682 u54 54) u118 118),Z1735,Z1735⟩,⟨(R u113 Z2633 113),(R (R Z7595 u54 54) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4510,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1093,(R Z5768 u106 106),Z1093,Z1093⟩,⟨Z1933,Z6907,Z1933,Z1933⟩,(R u122 Z3113 122)⟩,⟨⟨(R u88 Z393 88),(R Z4869 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1371,(R (R Z6019 u68 68) u116 116),Z1371,Z1371⟩,⟨(R Z2162 u58 58),Z7123,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z6455,Z1516,Z1516⟩,⟨(R Z2369 u48 48),Z7296,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3542⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,(R (R (R Z6729 u54 54) u68 68) u118 118),Z1797,Z1797⟩,⟨(R Z2750 u118 118),Z7643,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1827,(R (R Z6790 u68 68) u116 116),Z1827,Z1827⟩,⟨(R u49 Z2932 49),Z7693,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z262,(R (R Z4680 u48 48) u112 112),Z262,Z262⟩,⟨Z1171,(R (R Z5832 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2019,Z6988,Z2019,Z2019⟩,Z3177⟩,⟨⟨(R u26 Z471 26),(R (R Z4939 u76 76) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1413,(R (R Z6096 u54 54) u118 118),Z1413,Z1413⟩,⟨Z2246,(R (R Z7168 u54 54) u118 118),Z2246,Z2246⟩,Z3353⟩,⟨⟨Z702,(R (R Z5179 u48 48) u112 112),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6552,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z7412,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5668 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6834 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z7744,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1273,(R (R Z5865 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u40 Z2049 40),Z7048,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,Z6194,Z1480,Z1480⟩,⟨Z2300,Z7230,Z2300,Z2300⟩,Z3437⟩,⟨⟨Z718,(R Z5362 u86 86),Z718,Z718⟩,⟨Z1655,(R (R Z6622 u54 54) u118 118),Z1655,Z1655⟩,⟨(R u49 Z2545 49),Z7570,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4302 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5732 u106 106),Z1063,Z1063⟩,⟨Z1913,(R (R (R Z6876 u54 54) u68 68) u118 118),Z1913,Z1913⟩,⟨Z3071,(R (R (R Z7815 u54 54) u116 116) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4808,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),(R Z5980 u68 68),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2135,Z7103,Z2135,Z2135⟩,(R u127 Z3256 127)⟩,⟨⟨Z588,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z588,Z588⟩,⟨Z1504,(R (R Z6342 u54 54) u118 118),Z1504,Z1504⟩,⟨Z2347,(R (R Z7255 u54 54) u118 118),Z2347,Z2347⟩,Z3500⟩,⟨⟨(R u15 Z741 15),(R (R Z5383 u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1751,(R (R Z6695 u54 54) u118 118),Z1751,Z1751⟩,⟨(R Z2645 u116 116),(R Z7624 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4539 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5783 u48 48) u112 112),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1942,Z6919,Z1942,Z1942⟩,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z415 1),Z4877,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z6030,Z1387,Z1387⟩,⟨Z2214,Z7131,Z2214,Z2214⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z657 79),Z5116,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z6464,Z1520,Z1520⟩,⟨Z2384,Z7327,Z2384,Z2384⟩,Z3566⟩,⟨⟨(R u15 Z759 15),(R (R Z5439 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R Z6737 u68 68),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z7649 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3986 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z881 26),Z5623,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u40 Z1831 40),(R Z6809 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7702 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z268,(R (R Z4709 u48 48) u112 112),Z268,Z268⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2027 u104 104),(R (R Z7007 u54 54) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3201 u54 54)⟩,⟨⟨Z481,(R (R (R Z4945 u76 76) u86 86) u106 106),Z481,Z481⟩,⟨(R u84 Z1429 84),Z6138,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,(R (R Z7186 u54 54) u118 118),Z2256,Z2256⟩,Z3372⟩,⟨⟨Z706,(R (R Z5189 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1627 u24 24),(R (R Z6562 u54 54) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),(R Z7441 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R (R (R Z5689 u48 48) u106 106) u112 112),Z960,Z960⟩,⟨Z1886,(R Z6839 u68 68),Z1886,Z1886⟩,⟨(R u63 Z3025 63),(R (R Z7757 u54 54) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4761 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1282 u90 90),Z5895,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2087,Z7055,Z2087,Z2087⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5005 u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z6212,Z1490,Z1490⟩,⟨Z2318,(R Z7235 u116 116),Z2318,Z2318⟩,Z3455⟩,⟨⟨Z722,(R Z5367 u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R (R Z7576 u54 54) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4354 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R (R Z5743 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1922,Z6885,Z1922,Z1922⟩,⟨(R Z3094 u58 58),(R (R (R Z7846 u54 54) u116 116) u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 Z346 79),Z4847,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5991 u68 68),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2141,Z7108,Z2141,Z2141⟩,(R u127 Z3260 127)⟩,⟨⟨Z618,(R (R (R Z5047 u48 48) u76 76) u112 112),Z618,Z618⟩,⟨Z1508,Z6408,Z1508,Z1508⟩,⟨Z2355,Z7278,Z2355,Z2355⟩,Z3527⟩,⟨⟨(R u79 Z745 79),(R Z5389 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R (R (R Z6704 u54 54) u116 116) u118 118),Z1761,Z1761⟩,⟨(R Z2672 u20 20),(R (R (R Z7630 u54 54) u116 116) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4574 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R Z5796 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1968,Z6942,Z1968,Z1968⟩,(R u63 Z3139 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z4890 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z6050,Z1392,Z1392⟩,⟨Z2223,(R (R Z7135 u54 54) u118 118),Z2223,Z2223⟩,(R Z3316 u112 112)⟩,⟨⟨Z671,Z5138,Z671,Z671⟩,⟨Z1542,(R (R Z6486 u54 54) u118 118),Z1542,Z1542⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7341 u54 54) u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3575⟩,⟨⟨(R u15 Z764 15),(R (R Z5477 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R Z6744 u68 68),Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R (R Z7665 u54 54) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5504 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1820,(R Z6755 u68 68),Z1820,Z1820⟩,⟨(R u127 Z2852 127),(R (R Z7680 u54 54) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4608 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R Z5811 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1975 u118 118),Z6971,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4900 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),Z6080,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2237,Z7159,Z2237,Z2237⟩,Z3324⟩,⟨⟨Z691,(R Z5150 u106 106),Z691,Z691⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6523 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7351 u54 54) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5647 u48 48) u112 112),Z917,Z917⟩,⟨(R u40 Z1836 40),(R Z6819 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2958 113),Z7723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z4726,Z275,Z275⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2034 40),(R (R Z7032 u54 54) u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u122 Z3215 122)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4980 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1468,Z6156,Z1468,Z1468⟩,⟨(R (R Z2289 u106 106) u112 112),Z7215,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3395⟩,⟨⟨Z711,(R (R (R Z5348 u48 48) u86 86) u112 112),Z711,Z711⟩,⟨(R u88 Z1643 88),Z6583,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2534 113),(R (R Z7477 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4270 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5708,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1899,(R (R Z6853 u68 68) u116 116),Z1899,Z1899⟩,⟨(R u127 Z3051 127),(R (R Z7764 u54 54) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4789 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1289 26),(R Z5943 u116 116),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2122,(R (R Z7066 u54 54) u118 118),Z2122,Z2122⟩,(R u127 Z3249 127)⟩,⟨⟨Z574,(R (R Z5014 u76 76) u106 106),Z574,Z574⟩,⟨Z1496,(R (R Z6227 u54 54) u118 118),Z1496,Z1496⟩,⟨Z2338,(R Z7245 u116 116),Z2338,Z2338⟩,Z3464⟩,⟨⟨(R u15 Z730 15),(R Z5373 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z6667 u54 54) u118 118),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z7588,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4470,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1081,(R (R Z5757 u48 48) u112 112),Z1081,Z1081⟩,⟨(R u40 Z1928 40),(R (R Z6899 u54 54) u118 118),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3107⟩,⟨⟨(R u40 Z371 40),(R (R Z4864 u48 48) u112 112),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1364,(R Z6012 u68 68),Z1364,Z1364⟩,⟨Z2151,(R Z7115 u116 116),Z2151,Z2151⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z630 15),(R Z5078 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1513 26),(R (R Z6442 u54 54) u118 118),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2366,(R Z7287 u116 116),Z2366,Z2366⟩,Z3538⟩,⟨⟨(R u79 Z750 79),(R (R Z5401 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,(R Z6721 u68 68),Z1788,Z1788⟩,⟨(R u113 Z2743 113),Z7639,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5606,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1824 40),(R (R (R Z6777 u54 54) u68 68) u118 118),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7689,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z247,(R (R (R Z4660 u48 48) u106 106) u112 112),Z247,Z247⟩,⟨(R u88 Z1165 88),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2003,Z6978,Z2003,Z2003⟩,(R u127 Z3165 127)⟩,⟨⟨Z459,(R Z4912 u76 76),Z459,Z459⟩,⟨(R u26 Z1406 26),(R Z6090 u116 116),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2242,(R Z7164 u116 116),Z2242,Z2242⟩,Z3328⟩,⟨⟨Z695,(R (R Z5161 u48 48) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6535,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7390 u54 54) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4058 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z5656 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z6827 u54 54) u68 68) u118 118),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R (R (R Z7730 u54 54) u116 116) u118 118),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z286,(R Z4740 u76 76),Z286,Z286⟩,⟨(R u26 Z1238 26),(R (R Z5859 u48 48) u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u40 Z2042 40),Z7041,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u15 Z519 15),(R Z4990 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1473,Z6184,Z1473,Z1473⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7225 u54 54) u118 118),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3420⟩,⟨⟨Z715,(R Z5354 u86 86),Z715,Z715⟩,⟨(R u88 Z1649 88),(R (R Z6596 u54 54) u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2540 113),Z7567,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4294 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z5723,Z1027,Z1027⟩,⟨Z1906,(R (R (R Z6872 u54 54) u68 68) u118 118),Z1906,Z1906⟩,⟨(R u127 Z3062 127),(R (R Z7792 u54 54) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),(R Z5960 u68 68),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2131 u106 106),Z7098,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨Z583,(R (R (R Z5025 u48 48) u76 76) u112 112),Z583,Z583⟩,⟨(R u26 Z1501 26),(R (R Z6288 u54 54) u118 118),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2343,Z7252,Z2343,Z2343⟩,Z3495⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,(R (R Z6683 u54 54) u118 118),Z1736,Z1736⟩,⟨(R u113 Z2634 113),(R Z7602 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3721⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4514,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1097 u24 24),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 Z1935 40),Z6913,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3116⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4870,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1377,(R (R (R Z6022 u54 54) u68 68) u118 118),Z1377,Z1377⟩,⟨Z2189,(R Z7125 u116 116),Z2189,Z2189⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z647 79),(R Z5087 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1517 26),Z6456,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2370 u48 48),(R (R Z7305 u54 54) u118 118),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3543⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,(R Z6731 u68 68),Z1798,Z1798⟩,⟨Z2806,Z7646,Z2806,Z2806⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5613 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R (R (R Z6791 u54 54) u68 68) u118 118),Z1828,Z1828⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7694 u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z263,(R (R Z4694 u48 48) u112 112),Z263,Z263⟩,⟨Z1181,(R (R Z5833 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2022,(R (R Z6990 u54 54) u118 118),Z2022,Z2022⟩,(R (R Z3198 u54 54) u58 58)⟩,⟨⟨Z472,(R (R Z4941 u76 76) u86 86),Z472,Z472⟩,⟨(R Z1419 u20 20),Z6118,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2250,(R (R (R Z7170 u54 54) u116 116) u118 118),Z2250,Z2250⟩,Z3355⟩,⟨⟨Z703,(R (R Z5183 u48 48) u112 112),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6555,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z7423,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4118 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z951 84),Z5674,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6835 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),(R (R Z7746 u54 54) u118 118),(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨Z295,(R Z4749 u76 76),Z295,Z295⟩,⟨Z1274,(R (R Z5869 u48 48) u112 112),Z1274,Z1274⟩,⟨(R (R u40 Z2052 40) u48 48),Z7049,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z550 79),(R Z5001 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,Z6196,Z1481,Z1481⟩,⟨Z2303,Z7232,Z2303,Z2303⟩,Z3451⟩,⟨⟨Z719,(R Z5363 u86 86),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6623 u54 54) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z7572,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4306 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1064,Z1064⟩,⟨Z1918,(R (R (R Z6879 u54 54) u68 68) u118 118),Z1918,Z1918⟩,⟨Z3079,(R (R Z7835 u54 54) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4809 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R Z5982 u68 68),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2137,(R Z7104 u116 116),Z2137,Z2137⟩,(R u127 Z3257 127)⟩,⟨⟨Z589,(R (R Z5040 u76 76) u106 106),Z589,Z589⟩,⟨(R u26 Z1505 26),(R (R Z6344 u54 54) u118 118),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2348,(R Z7262 u116 116),Z2348,Z2348⟩,Z3505⟩,⟨⟨(R u79 Z742 79),(R Z5384 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1754,(R (R Z6696 u54 54) u118 118),Z1754,Z1754⟩,⟨Z2664,(R (R Z7625 u54 54) u118 118),Z2664,Z2664⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4542,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,(R (R Z5784 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1955,Z6921,Z1955,Z1955⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z423 1),Z4878,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1388,Z6031,Z1388,Z1388⟩,⟨Z2217,Z7132,Z2217,Z2217⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),Z5127,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1529,Z6472,Z1529,Z1529⟩,⟨Z2394,(R Z7329 u116 116),Z2394,Z2394⟩,Z3569⟩,⟨⟨(R u15 Z760 15),(R (R Z5450 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R Z6738 u68 68),Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R (R Z7650 u54 54) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3987 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z882 26),(R (R Z5628 u48 48) u112 112),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1832,(R Z6813 u68 68),Z1832,Z1832⟩,⟨(R u113 Z2952 113),(R (R Z7703 u54 54) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z269,(R (R Z4710 u48 48) u112 112),Z269,Z269⟩,⟨(R u88 Z1216 88),(R Z5841 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2028 u104 104),(R Z7013 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3202 u54 54) u58 58)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4947 u76 76) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u84 Z1438 84),Z6140,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2257,Z7190,Z2257,Z2257⟩,Z3373⟩,⟨⟨Z707,(R Z5317 u86 86),Z707,Z707⟩,⟨(R Z1628 u24 24),(R (R Z6563 u54 54) u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R (R Z7442 u54 54) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4174 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5694 u48 48) u112 112),Z969,Z969⟩,⟨Z1893,(R Z6843 u68 68),Z1893,Z1893⟩,⟨(R u63 Z3037 63),Z7759,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4763,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1283 u90 90),Z5903,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2105,Z7057,Z2105,Z2105⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6216,Z1491,Z1491⟩,⟨Z2326,(R (R Z7236 u54 54) u118 118),Z2326,Z2326⟩,Z3456⟩,⟨⟨Z723,(R (R (R Z5369 u48 48) u86 86) u112 112),Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z7578,Z2594,Z2594⟩,Z3692⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4422,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1071 u86 86),(R (R Z5747 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1923,Z6889,Z1923,Z1923⟩,⟨(R Z3095 u58 58),(R (R (R Z7849 u54 54) u116 116) u118 118),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z349,Z4850,Z349,Z349⟩,⟨Z1341,(R Z5992 u68 68),Z1341,Z1341⟩,⟨Z2143,Z7110,Z2143,Z2143⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,Z6412,Z1509,Z1509⟩,⟨Z2356,Z7279,Z2356,Z2356⟩,Z3528⟩,⟨⟨(R u79 Z746 79),(R Z5392 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1762 u106 106),(R Z6713 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2673 u20 20),Z7633,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4575 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R Z5797 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6944 u54 54) u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z4894 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z6052,Z1393,Z1393⟩,⟨Z2224,Z7140,Z2224,Z2224⟩,Z3317⟩,⟨⟨Z678,(R Z5141 u106 106),Z678,Z678⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z6488 u54 54) u118 118),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2398 u112 112),Z7343,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3579⟩,⟨⟨(R u15 Z766 15),(R (R Z5484 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R (R Z6745 u68 68) u116 116),Z1815,Z1815⟩,⟨(R u127 Z2846 127),Z7673,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R (R Z5505 u48 48) u112 112),Z811,Z811⟩,⟨Z1821,(R Z6759 u68 68),Z1821,Z1821⟩,⟨Z2855,(R (R Z7683 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4634 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R (R Z5812 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6972,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4905 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,Z6083,Z1400,Z1400⟩,⟨Z2238,(R Z7160 u116 116),Z2238,Z2238⟩,Z3325⟩,⟨⟨Z692,(R (R Z5153 u48 48) u112 112),Z692,Z692⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z6526 u54 54) u118 118),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7357,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R (R Z5648 u48 48) u112 112),Z934,Z934⟩,⟨(R u40 Z1837 40),(R Z6820 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u122 Z2992 122),(R Z7724 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z277,Z4730,Z277,Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5853 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2036 40),(R (R (R Z7034 u54 54) u116 116) u118 118),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u122 Z3216 122)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4982 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1469,(R (R Z6162 u54 54) u118 118),Z1469,Z1469⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z7216,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3397⟩,⟨⟨Z712,(R Z5350 u86 86),Z712,Z712⟩,⟨Z1645,(R Z6591 u116 116),Z1645,Z1645⟩,⟨(R u113 Z2536 113),(R (R Z7481 u54 54) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3642⟩⟩,⟨⟨⟨Z88,(R Z4274 u86 86),Z88,Z88⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5713 u48 48) u112 112),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1900,(R (R (R Z6854 u54 54) u68 68) u118 118),Z1900,Z1900⟩,⟨(R u127 Z3056 127),(R (R (R Z7766 u54 54) u116 116) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4790 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1290 26),(R (R Z5947 u54 54) u118 118),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2125,Z7070,Z2125,Z2125⟩,(R u127 Z3250 127)⟩,⟨⟨Z579,(R (R (R Z5017 u48 48) u76 76) u112 112),Z579,Z579⟩,⟨Z1497,(R (R Z6228 u54 54) u118 118),Z1497,Z1497⟩,⟨Z2340,(R (R Z7246 u54 54) u118 118),Z2340,Z2340⟩,Z3465⟩,⟨⟨(R u15 Z731 15),(R (R Z5375 u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1723,(R (R Z6668 u54 54) u118 118),Z1723,Z1723⟩,⟨(R u49 Z2610 49),Z7592,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3710⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4474,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z5759,Z1082,Z1082⟩,⟨Z1929,Z6901,Z1929,Z1929⟩,(R u122 Z3109 122)⟩,⟨⟨(R Z374 u24 24),Z4866,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,(R Z6016 u68 68),Z1369,Z1369⟩,⟨Z2154,(R (R Z7116 u54 54) u118 118),Z2154,Z2154⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z634 15),(R Z5079 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R (R Z6444 u54 54) u118 118),Z1514,Z1514⟩,⟨Z2367,(R (R Z7288 u54 54) u118 118),Z2367,Z2367⟩,Z3539⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z6727 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2744 113),(R Z7640 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5607,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1825 40),(R Z6782 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7691,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z255,(R Z4666 u106 106),Z255,Z255⟩,⟨Z1167,(R (R Z5824 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2015,(R (R Z6980 u54 54) u118 118),Z2015,Z2015⟩,(R u127 Z3166 127)⟩,⟨⟨(R u26 Z462 26),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1407 26),(R (R Z6094 u54 54) u118 118),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2244,(R (R Z7165 u54 54) u118 118),Z2244,Z2244⟩,Z3351⟩,⟨⟨Z696,(R (R Z5168 u48 48) u112 112),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R (R Z7393 u54 54) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4060 u76 76) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R (R Z5659 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6829 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z7736,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨Z288,(R Z4742 u76 76),Z288,Z288⟩,⟨(R u26 Z1241 26),(R (R Z5863 u48 48) u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u40 Z2043 40),Z7043,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z525 15),(R Z4991 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1478,Z6188,Z1478,Z1478⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7227,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3434⟩,⟨⟨Z716,(R (R Z5356 u86 86) u106 106),Z716,Z716⟩,⟨(R u88 Z1650 88),Z6608,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2541,Z7568,Z2541,Z2541⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,Z5724,Z1038,Z1038⟩,⟨Z1911,(R Z6874 u68 68),Z1911,Z1911⟩,⟨(R u127 Z3063 127),(R (R (R Z7794 u54 54) u116 116) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4797 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),(R Z5962 u68 68),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2133 u106 106),Z7101,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3254 127)⟩,⟨⟨Z585,(R Z5027 u76 76),Z585,Z585⟩,⟨Z1502,Z6314,Z1502,Z1502⟩,⟨Z2344,Z7253,Z2344,Z2344⟩,Z3496⟩,⟨⟨(R u15 Z737 15),(R Z5380 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1737,(R (R Z6684 u54 54) u118 118),Z1737,Z1737⟩,⟨(R u113 Z2635 113),(R (R Z7603 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩⟩,⟨⟨⟨Z194,Z4534,Z194,Z194⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5775 u48 48) u112 112),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u40 Z1937 40),(R Z6914 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z3122 u116 116)⟩,⟨⟨Z406,Z4871,Z406,Z406⟩,⟨Z1381,(R (R (R Z6023 u54 54) u68 68) u118 118),Z1381,Z1381⟩,⟨Z2191,(R (R Z7126 u54 54) u118 118),Z2191,Z2191⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z648 79),Z5092,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1518 26),Z6458,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2382,Z7321,Z2382,Z2382⟩,Z3563⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,(R Z6735 u68 68),Z1799,Z1799⟩,⟨(R u63 Z2814 63),Z7647,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3911 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5619,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1829 40),(R Z6807 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7695 u54 54) u118 118),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z264,(R (R Z4696 u48 48) u112 112),Z264,Z264⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5834 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2024 u104 104),Z6997,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3199 u54 54) u58 58)⟩,⟨⟨(R u26 Z475 26),(R (R Z4942 u76 76) u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u84 Z1425 84),Z6123,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2251,Z7180,Z2251,Z2251⟩,Z3357⟩,⟨⟨Z704,(R (R Z5187 u48 48) u112 112),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z7432 u54 54) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5679,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6836 u68 68) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z3018,Z7755,Z3018,Z3018⟩⟩,⟨⟨(R Z296 u86 86),Z4757,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1277,(R (R Z5870 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2083,(R Z7050 u116 116),Z2083,Z2083⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z551 79),(R Z5002 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z6202,Z1482,Z1482⟩,⟨Z2304,Z7233,Z2304,Z2304⟩,Z3452⟩,⟨⟨Z720,(R Z5364 u86 86),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6624 u54 54) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7573,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4308 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5736 u106 106),Z1065,Z1065⟩,⟨Z1919,(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),Z1919,Z1919⟩,⟨Z3091,(R Z7837 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4834 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1305 26),(R Z5984 u68 68),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2138,(R (R Z7105 u54 54) u118 118),Z2138,Z2138⟩,(R u127 Z3258 127)⟩,⟨⟨Z590,(R (R (R Z5043 u48 48) u76 76) u112 112),Z590,Z590⟩,⟨(R u26 Z1506 26),Z6404,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2353,(R (R Z7263 u54 54) u118 118),Z2353,Z2353⟩,Z3517⟩,⟨⟨(R u79 Z743 79),(R Z5385 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1759 u106 106),(R (R (R Z6702 u54 54) u116 116) u118 118),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2670 u20 20),(R Z7627 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4550,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R (R Z5785 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1957,(R Z6929 u116 116),Z1957,Z1957⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4879 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z6034,Z1389,Z1389⟩,⟨Z2218,Z7133,Z2218,Z2218⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z659 79),Z5128,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,Z6480,Z1530,Z1530⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7330 u54 54) u118 118),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3572⟩,⟨⟨(R u15 Z761 15),(R (R Z5460 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z6739 u68 68),Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R Z7657 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R (R Z6815 u68 68) u116 116),Z1833,Z1833⟩,⟨(R u113 Z2953 113),(R (R Z7710 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z270,(R (R Z4711 u48 48) u112 112),Z270,Z270⟩,⟨(R u88 Z1217 88),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2029,(R (R Z7014 u54 54) u118 118),Z2029,Z2029⟩,(R (R Z3203 u54 54) u58 58)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6148,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2258,Z7191,Z2258,Z2258⟩,Z3375⟩,⟨⟨Z708,(R Z5322 u86 86),Z708,Z708⟩,⟨Z1629,(R (R Z6564 u54 54) u118 118),Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z7450 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4186,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5702 u48 48) u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1894,(R (R Z6845 u68 68) u116 116),Z1894,Z1894⟩,⟨(R u127 Z3045 127),(R Z7760 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R (R Z4764 u48 48) u112 112),Z300,Z300⟩,⟨(R Z1285 u90 90),Z5907,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2107,Z7058,Z2107,Z2107⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z562 u76 76),(R Z5010 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R Z6222 u116 116),Z1493,Z1493⟩,⟨Z2327,Z7238,Z2327,Z2327⟩,Z3458⟩,⟨⟨(R u15 Z726 15),(R Z5370 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),Z7583,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3697⟩⟩,⟨⟨⟨Z146,Z4426,Z146,Z146⟩,⟨(R Z1072 u86 86),(R (R Z5748 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1924,Z6891,Z1924,Z1924⟩,(R Z3097 u58 58)⟩,⟨⟨Z353,(R (R Z4855 u48 48) u112 112),Z353,Z353⟩,⟨Z1343,(R Z5994 u68 68),Z1343,Z1343⟩,⟨Z2145,Z7112,Z2145,Z2145⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,Z6418,Z1510,Z1510⟩,⟨Z2357,(R (R Z7281 u54 54) u118 118),Z2357,Z2357⟩,Z3531⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u106 106),(R Z6714 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),Z7634,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4576 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5798 u48 48) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1972 u104 104),Z6960,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z441 65),Z4896,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6056,Z1394,Z1394⟩,⟨Z2229,(R Z7142 u116 116),Z2229,Z2229⟩,Z3318⟩,⟨⟨Z688,(R (R Z5144 u48 48) u112 112),Z688,Z688⟩,⟨(R (R Z1548 u86 86) u90 90),Z6504,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7344,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3587⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R (R (R Z6746 u54 54) u68 68) u118 118),Z1817,Z1817⟩,⟨(R u127 Z2847 127),Z7674,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5599,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,(R (R Z6761 u68 68) u116 116),Z1822,Z1822⟩,⟨Z2859,(R (R (R Z7685 u54 54) u116 116) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4636 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R Z5813 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,Z6973,Z1977,Z1977⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z452 65),(R Z4910 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z6084,Z1401,Z1401⟩,⟨Z2240,(R (R Z7161 u54 54) u118 118),Z2240,Z2240⟩,Z3326⟩,⟨⟨Z693,Z5155,Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6527 u54 54) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7360 u54 54) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z939 u20 20),Z5653,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1838,(R Z6825 u68 68),Z1838,Z1838⟩,⟨(R u122 Z3002 122),(R (R Z7725 u54 54) u118 118),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z282,(R Z4733 u76 76),Z282,Z282⟩,⟨Z1235,(R (R Z5857 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u40 Z2037 40),Z7038,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3219⟩,⟨⟨Z512,(R (R (R Z4987 u48 48) u76 76) u112 112),Z512,Z512⟩,⟨Z1470,(R (R Z6163 u54 54) u118 118),Z1470,Z1470⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7222,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3412⟩,⟨⟨Z713,(R Z5352 u86 86),Z713,Z713⟩,⟨(R u88 Z1646 88),(R (R Z6594 u54 54) u118 118),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2537 113),(R (R Z7484 u54 54) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4286 u86 86) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,Z5716,Z1023,Z1023⟩,⟨Z1901,(R Z6869 u68 68),Z1901,Z1901⟩,⟨(R u127 Z3057 127),(R (R Z7774 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4793 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R Z5956 u68 68),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2128,(R (R Z7080 u54 54) u118 118),Z2128,Z2128⟩,(R u127 Z3251 127)⟩,⟨⟨Z580,(R (R Z5022 u76 76) u106 106),Z580,Z580⟩,⟨Z1499,Z6272,Z1499,Z1499⟩,⟨Z2341,Z7248,Z2341,Z2341⟩,Z3488⟩,⟨⟨(R u15 Z732 15),(R Z5376 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1734,Z6675,Z1734,Z1734⟩,⟨(R u113 Z2632 113),(R Z7594 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4498 u48 48) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1084,(R (R Z5764 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,(R u122 Z3110 122)⟩,⟨⟨(R u88 Z382 88),Z4868,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R (R Z6018 u68 68) u116 116),Z1370,Z1370⟩,⟨(R Z2159 u58 58),Z7118,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5081 u86 86) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z6452,Z1515,Z1515⟩,⟨Z2368,(R (R (R Z7290 u54 54) u116 116) u118 118),Z2368,Z2368⟩,Z3540⟩,⟨⟨(R u79 Z752 79),(R Z5406 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R (R Z6728 u68 68) u116 116),Z1796,Z1796⟩,⟨(R u113 Z2745 113),(R (R Z7641 u54 54) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5608,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1826,(R Z6783 u68 68),Z1826,Z1826⟩,⟨Z2912,Z7692,Z2912,Z2912⟩⟩,⟨⟨Z261,(R (R Z4678 u48 48) u112 112),Z261,Z261⟩,⟨Z1168,(R (R Z5828 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2016,Z6987,Z2016,Z2016⟩,Z3175⟩,⟨⟨(R u26 Z469 26),(R Z4919 u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1410 26),(R (R Z6095 u54 54) u118 118),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2245,(R Z7167 u116 116),Z2245,Z2245⟩,Z3352⟩,⟨⟨Z697,(R (R (R Z5174 u48 48) u106 106) u112 112),Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6551,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R (R (R Z7395 u54 54) u116 116) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4094 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z949 84),(R Z5665 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6830 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),(R Z7738 u116 116),(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨Z291,(R (R Z4744 u76 76) u106 106),Z291,Z291⟩,⟨Z1247,(R (R Z5864 u48 48) u112 112),Z1247,Z1247⟩,⟨(R u40 Z2046 40),Z7047,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z530 15),(R (R Z4995 u76 76) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1479,Z6192,Z1479,Z1479⟩,⟨Z2295,Z7228,Z2295,Z2295⟩,Z3436⟩,⟨⟨Z717,(R (R (R Z5359 u48 48) u86 86) u112 112),Z717,Z717⟩,⟨(R u88 Z1652 88),Z6611,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2544 49),Z7569,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,(R (R Z5728 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1912,(R (R Z6875 u68 68) u116 116),Z1912,Z1912⟩,⟨Z3068,(R (R Z7810 u54 54) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R Z4798 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1299 26),(R Z5964 u68 68),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2134 u106 106),Z7102,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3255 127)⟩,⟨⟨Z587,(R (R (R Z5032 u48 48) u76 76) u112 112),Z587,Z587⟩,⟨Z1503,Z6331,Z1503,Z1503⟩,⟨Z2345,(R Z7254 u116 116),Z2345,Z2345⟩,Z3498⟩,⟨⟨(R u15 Z738 15),(R Z5381 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1750,(R Z6691 u116 116),Z1750,Z1750⟩,⟨(R u113 Z2636 113),(R (R Z7621 u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4538 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5779 u48 48) u112 112),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z1939 40),(R (R Z6915 u54 54) u118 118),(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3124⟩,⟨⟨(R u1 Z414 1),(R (R Z4872 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R (R (R Z6024 u54 54) u68 68) u118 118),Z1382,Z1382⟩,⟨Z2212,Z7128,Z2212,Z2212⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5098 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),Z6459,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2383,Z7322,Z2383,Z2383⟩,Z3564⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1800,(R Z6736 u68 68),Z1800,Z1800⟩,⟨(R u63 Z2815 63),Z7648,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3959 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5621 u48 48) u112 112),Z864,Z864⟩,⟨(R u40 Z1830 40),(R Z6808 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7697,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z267,Z4706,Z267,Z267⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5838 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2025 u104 104),(R (R Z6999 u54 54) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3200 u58 58)⟩,⟨⟨(R u26 Z478 26),(R (R Z4943 u76 76) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1427,Z6128,Z1427,Z1427⟩,⟨Z2252,Z7182,Z2252,Z2252⟩,Z3359⟩,⟨⟨Z705,(R (R Z5188 u48 48) u112 112),Z705,Z705⟩,⟨Z1606,(R Z6559 u116 116),Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z7440,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z953 84),(R (R Z5683 u48 48) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1871,(R (R (R Z6837 u54 54) u68 68) u118 118),Z1871,Z1871⟩,⟨(R u63 Z3024 63),(R Z7756 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4758,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1280,Z5883,Z1280,Z1280⟩,⟨Z2084,(R (R Z7051 u54 54) u118 118),Z2084,Z2084⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z555 79),(R Z5003 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,Z6204,Z1483,Z1483⟩,⟨Z2313,Z7234,Z2313,Z2313⟩,Z3454⟩,⟨⟨Z721,(R (R Z5366 u86 86) u106 106),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6655,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z7575 u116 116),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4310 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,(R (R Z5739 u48 48) u112 112),Z1069,Z1069⟩,⟨Z1920,Z6884,Z1920,Z1920⟩,⟨(R Z3093 u58 58),(R (R Z7844 u54 54) u118 118),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4845 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5988 u68 68),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2140,Z7107,Z2140,Z2140⟩,(R u127 Z3259 127)⟩,⟨⟨Z591,(R Z5045 u76 76),Z591,Z591⟩,⟨(R u26 Z1507 26),Z6406,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2354,(R (R Z7270 u54 54) u118 118),Z2354,Z2354⟩,Z3524⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1760 u106 106),(R (R (R Z6703 u54 54) u116 116) u118 118),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2671 u20 20),(R (R Z7628 u54 54) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4573 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R (R Z5792 u48 48) u112 112),Z1142,Z1142⟩,⟨Z1959,(R (R Z6930 u54 54) u118 118),Z1959,Z1959⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z6036,Z1390,Z1390⟩,⟨Z2219,(R Z7134 u116 116),Z2219,Z2219⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5134 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z6483 u116 116),Z1536,Z1536⟩,⟨(R (R Z2396 u106 106) u112 112),Z7332,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3574⟩,⟨⟨(R u15 Z763 15),(R (R Z5469 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R Z6743 u68 68),Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R (R Z7658 u54 54) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4033 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R (R Z5639 u48 48) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,(R (R (R Z6816 u54 54) u68 68) u118 118),Z1834,Z1834⟩,⟨(R u113 Z2955 113),Z7718,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z271,(R (R Z4714 u48 48) u112 112),Z271,Z271⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2031 40),Z7027,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u122 Z3209 122)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4950 u76 76) u86 86),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1447,Z6150,Z1447,Z1447⟩,⟨Z2262,Z7198,Z2262,Z2262⟩,Z3378⟩,⟨⟨Z709,(R (R (R Z5323 u48 48) u86 86) u112 112),Z709,Z709⟩,⟨(R Z1630 u24 24),Z6578,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z7451 u54 54) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4262 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R (R Z5703 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1896,(R (R (R Z6846 u54 54) u68 68) u118 118),Z1896,Z1896⟩,⟨(R u127 Z3049 127),(R (R Z7761 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4786 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),Z5911,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2109,Z7064,Z2109,Z2109⟩,(R u63 Z3247 63)⟩,⟨⟨Z567,(R Z5011 u76 76),Z567,Z567⟩,⟨Z1494,(R (R Z6225 u54 54) u118 118),Z1494,Z1494⟩,⟨Z2329,Z7243,Z2329,Z2329⟩,Z3460⟩,⟨⟨(R u15 Z727 15),(R Z5371 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R Z7585 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3701⟩⟩,⟨⟨⟨Z152,(R (R Z4454 u48 48) u112 112),Z152,Z152⟩,⟨(R Z1074 u86 86),(R (R Z5749 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1925 40),Z6896,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u122 Z3100 122)⟩,⟨⟨(R u40 Z360 40),Z4857,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1355,(R Z6008 u68 68),Z1355,Z1355⟩,⟨Z2147,Z7113,Z2147,Z2147⟩,Z3264⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1511 26),Z6431,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2358,(R Z7284 u116 116),Z2358,Z2358⟩,Z3533⟩,⟨⟨(R u79 Z748 79),(R (R Z5397 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z6719 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z7637,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z5803 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6963,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4898 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),Z6060,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2230,(R (R Z7143 u54 54) u118 118),Z2230,Z2230⟩,Z3319⟩,⟨⟨Z689,Z5146,Z689,Z689⟩,⟨(R Z1549 u90 90),Z6512,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2401,Z7348,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u79 Z787 79),(R (R Z5495 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1818,(R Z6752 u68 68),Z1818,Z1818⟩,⟨(R u127 Z2849 127),(R (R Z7676 u54 54) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32024 ok32024)
