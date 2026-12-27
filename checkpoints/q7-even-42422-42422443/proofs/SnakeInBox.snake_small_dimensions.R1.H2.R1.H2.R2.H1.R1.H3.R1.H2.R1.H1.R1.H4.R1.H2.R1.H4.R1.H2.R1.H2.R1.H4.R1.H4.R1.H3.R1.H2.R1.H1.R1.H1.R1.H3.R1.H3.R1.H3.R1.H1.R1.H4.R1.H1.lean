import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s32837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275624488) (lf 9002857885863061717048) (lf 57349)) (node (lf 1071961176664260774) (lf 963862687287787560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 12818513956) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 7305658327697637818380) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 109961632350236) (lf 945863679793578052) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 927847081589702720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 122608163848252) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606779068) (lf 936830091722522644) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627475) (lf 13422395464) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 138546787582028) (lf 516155) (lf 516155)) (node (lf 138553499295900) (lf 134155384815704) (lf 138553499295900) (lf 138553499295900)) (node (lf 3522845) (lf 1098969576328445988) (lf 3522845) (lf 3522845))) (node (node (lf 12953329821) (lf 864776898415689756) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852041) (lf 860278797688422412) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 909828284765110280) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 7674692302657953431590) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1204363) (lf 13825761358) (lf 909828287046959160) (lf 1204363)) (node (lf 102816619585683) (lf 1008901982096457774) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898670280) (lf 882796792805621798) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 11274977320) (lf 945864779305205830) (lf 13892968591)) (node (lf 12416639145) (lf 8855446067257749012544) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 122608700719172) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 6936804515414115024916) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 16912449612) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 1008926169741606996) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 936825693675814920) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309873) (lf 891813885987192868) (lf 3309873) (lf 3309873))) (node (node (lf 88859811084653856798556166) (lf 981870486714220572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 990896930777956364) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 891820483057057800) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 1098969576329019430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 107213658619944) (lf 7748515319844572790844) (lf 10000375941)) (node (lf 3422855189) (lf 1008906378532192310) (lf 3422855189) (lf 3422855189)) (node (lf 133605361344659) (lf 105014769844266) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 9002893890470824935436) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 11677925422) (lf 1098989367538319434) (lf 1220629)) (node (lf 138001394393243) (lf 981894675970031688) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 111057050468426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414155484147122316) (lf 14362280022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357748953282) (lf 81370235961352) (lf 125357748953282) (lf 125357748953282)) (node (lf 1990885) (lf 91262015537160) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 936856480001851428) (lf 3440961) (lf 3440961))) (node (node (lf 3825541159) (lf 7084387486198430908456) (lf 3825541159) (lf 3825541159)) (node (lf 59928820162629) (lf 936830092729516052) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 114355115524104) (lf 1957999) (lf 1957999)) (node (lf 3178861) (lf 7231970451485188653106) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740205152082650513412) (lf 131954482479188) (lf 7453376426261984362564) (lf 9740205152082650513412)) (node (lf 30239992635415) (lf 102260219150394) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672078421) (lf 882806688410271800) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329366077) (lf 945832893468000268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 12482936890) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 1080977167783411788) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057741) (lf 122609506025552) (lf 68725987057741) (lf 68725987057741)) (node (lf 3285391) (lf 9002947938064399990804) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 756690504942682140) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 114355585286152) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 1098969576328445960) (lf 7315693605) (lf 7315693605)) (node (lf 3375433) (lf 990906273405468708) (lf 3375433) (lf 3375433))) (node (node (lf 15772115115) (lf 8265042157312772997160) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967755) (lf 105015708942372) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 7453151215494289850380) (lf 16175194321) (lf 16175194321)) (node (lf 3506553) (lf 9002902918560800620594) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 90119) (lf 12215148598) (lf 7748515317645549535288) (lf 90119)) (node (lf 4362461225) (lf 9298167911833444024360) (lf 4362461225) (lf 4362461225)) (node (lf 53331750395977) (lf 120952655151140) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131109) (lf 6789203536828359393292) (lf 8121131109) (lf 8121131109))) (node (node (lf 1207006483456303114) (lf 117658213859356) (lf 990899676335767620) (lf 1207006483456303114)) (node (lf 4362543159) (lf 1008911876090331200) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 891820484734795844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 1098959680723779604) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 119860189937736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 8043744299713359953998) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 1098999268176199772) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 828760191729549348) (lf 3227941) (lf 3227941))) (node (node (lf 15101075617) (lf 8043681221830785957916) (lf 15101075617) (lf 15101075617)) (node (lf 14027399367) (lf 860290892316508172) (lf 14027399367) (lf 14027399367)) (node (lf 16175112393) (lf 990893079265738760) (lf 16175112393) (lf 16175112393)) (node (lf 3293523) (lf 7674728331454972461094) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7158066364012550996100) (lf 14362632278) (lf 9002947957855609290808) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 7379562420672666271798) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898670280) (lf 990896932522786854) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577781943) (lf 828739304498331660) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 138549740404776) (lf 1098987168515063878) (lf 5570207763)) (node (lf 33539064487979) (lf 109956800544840) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 909835982755938374) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 7231970434992514236436) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638229) (lf 123159127523406) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 1135030259721961556) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 1098955282677071880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 990893079265738788) (lf 3359031) (lf 3359031))) (node (node (lf 127005338443943) (lf 8265105201110486532124) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 76973062479884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 107758045659144) (lf 16040943787) (lf 16040943787)) (node (lf 3277149) (lf 891806190613872682) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 109964249694280) (lf 9002893916859104002108) (lf 1105927)) (node (lf 4094107669) (lf 8265105215404137693238) (lf 4094107669) (lf 4094107669)) (node (lf 1089990970752647314) (lf 882803389875388466) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 9002902897670079692812) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 12214435894) (lf 1098992666073038928) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 8265105225299742343240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817037) (lf 111063493083210) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 14630715482) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 105014500835336) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 107756703219720) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 107759387836452) (lf 3178821) (lf 3178821))) (node (node (lf 2751766537) (lf 7896044225443127574568) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 81370236518420) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 115454627168264) (lf 16175194343) (lf 16175194343)) (node (lf 3309933) (lf 8117414167024857743410) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1138699) (lf 1008923977362178134) (lf 891820485607211076) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 8043744288718243676218) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 1098979471933562936) (lf 64327403610133) (lf 64327403610133)) (node (lf 114852675792889672121417788) (lf 76973062422540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10738647188) (lf 12483231802) (lf 10738647188) (lf 10738647188)) (node (lf 12953559227) (lf 119852807913548) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 990907373118521426) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178761) (lf 81371108933652) (lf 3178761) (lf 3178761))) (node (node (lf 1826971) (lf 783712102170083356) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 120959097602056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007269) (lf 1098971775351734280) (lf 2007269) (lf 2007269)) (node (lf 3293515) (lf 115455969345572) (lf 3293515) (lf 3293515))) (node (node (lf 1540266) (lf 92364614500392) (lf 1540266) (lf 1540266)) (node (lf 131405666967695) (lf 107758515421220) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679251) (lf 9002677717688710758412) (lf 7852679251) (lf 7852679251)) (node (lf 3375485) (lf 9002920932959310135346) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 12885426211) (lf 9002893914660080746552) (lf 1138821)) (node (lf 167130062766120) (lf 8264979110216524578862) (lf 167130062766120) (lf 167130062766120)) (node (lf 101553901350691461298487368) (lf 14966161444) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 138554908754148) (lf 7674647252368028483596) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246853) (lf 138548935098396) (lf 9003002007648207601732) (lf 10537246853)) (node (lf 66524816023607) (lf 8265069192104676802624) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 936856487451033668) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007711) (lf 6936777493816350752788) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 138551887888456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575929) (lf 8265123242996786741326) (lf 4362575929) (lf 4362575929)) (node (lf 1827031) (lf 134148204101727) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 909824986230177828) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 981870486714155036) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1004410478438940684) (lf 50033081294923) (lf 50033081294923)) (node (lf 131956832239816) (lf 891816085010481160) (lf 131956832239816) (lf 131956832239816)) (node (lf 3424599) (lf 891803992932794406) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 990893079266000952) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 864791192066850870) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222141603906) (lf 1098969576328912934) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515480) (lf 846753703007846412) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12013707411) (lf 109962840309806) (lf 9002947967751213940810) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 109959216463944) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 990900776048754758) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 7748479269057321205780) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 14362001492) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 9298140915524447191126) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 828743699054886920) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 909830483788398628) (lf 3522871) (lf 3522871))) (node (node (lf 6715398561535624495238) (lf 9298167905236374257692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921869) (lf 105013292859412) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126030764498567338) (lf 936857579513495560) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440993) (lf 936842188229836842) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 123156241842252) (lf 909830486070214716) (lf 11208351879)) (node (lf 7852204053) (lf 864793388137316410) (lf 7852204053) (lf 7852204053)) (node (lf 64327403610195) (lf 1004418177570586674) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846250203) (lf 8117477196528920117260) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237139) (lf 123157516910646) (lf 990907372917162066) (lf 1237139)) (node (lf 9224227823600260169882) (lf 8855446071655795523656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 1098989367538212938) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 7674755343157132083220) (lf 17249050817) (lf 17249050817))) (node (node (lf 778267) (lf 138553498501216) (lf 778267) (lf 778267)) (node (lf 98530627489893313900199942) (lf 97862910623752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 120952453365768) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 108858899480612) (lf 3293509) (lf 3293509))) (node (node (lf 1400875) (lf 7379562412976084877352) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 1098983322371915796) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 134148203937800) (lf 16040943791) (lf 16040943791)) (node (lf 3457393) (lf 7674728338052042227762) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597722763) (lf 1080987066810892384) (lf 909834882774548548) (lf 9597722763)) (node (lf 135802102669491) (lf 9298167921729048674362) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 1004411581171810364) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067049149) (lf 1098955282677858316) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12349341844) (lf 113262583201856) (lf 12349341844) (lf 12349341844)) (node (lf 16980091067) (lf 1008923970718318668) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218715) (lf 1098993765584724050) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326217) (lf 1098959680724369428) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 819740899189112860) (lf 1564815) (lf 1564815)) (node (lf 48933166964805) (lf 7248535560) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958119) (lf 891810587452260360) (lf 1958119) (lf 1958119)) (node (lf 3440975) (lf 134148203937828) (lf 3440975) (lf 3440975))) (node (node (lf 1540236) (lf 1134999473396219944) (lf 1540236) (lf 1540236)) (node (lf 8781650092566125297862) (lf 111063492804644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 882782497342259212) (lf 16443662547) (lf 16443662547)) (node (lf 3359103) (lf 990889780731117618) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 13423108168) (lf 9002902921859335503928) (lf 1138823)) (node (lf 167133284139048) (lf 8265042160611307880494) (lf 167133284139048) (lf 167133284139048)) (node (lf 123709085573321) (lf 860285396503117862) (lf 123709085573321) (lf 123709085573321)) (node (lf 16913440996) (lf 9002812825677532119052) (lf 16913440996) (lf 16913440996))) (node (node (lf 11745222795) (lf 105564391079976) (lf 936857580050448454) (lf 11745222795)) (node (lf 8120639529) (lf 1135012667535818816) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769429) (lf 990899676537126980) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 7674647256766074994708) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 14630469708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 869299194305118368) (lf 1008919574282502222) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106389051217826615441096736) (lf 828739301008310280) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309867) (lf 97863783039012) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 8043708243428550230044) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 936825694683004940) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131956697792680) (lf 103359999082504) (lf 131956697792680) (lf 131956697792680)) (node (lf 3211609) (lf 9002956955159259398182) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 1335416) (lf 1098979471933669432) (lf 4630618117)) (node (lf 7852204083) (lf 900819989085880374) (lf 7852204083) (lf 7852204083)) (node (lf 102158438020456222074355730) (lf 936842187357421610) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259286072) (lf 7748515293456293724172) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 117659421818926) (lf 111057922883658) (lf 12013756563)) (node (lf 103916399648923) (lf 8043708267617806041160) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 936859779543466058) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067577) (lf 9002857866071852417044) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 16912449620) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681079912863791333380) (lf 1080987063925211232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 936830091722391560) (lf 942187) (lf 942187)) (node (lf 3522875) (lf 103361341259812) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707295297670) (lf 819747496258879528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 882810540257738772) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144652) (lf 936859778536783880) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539297) (lf 7674674294856513683506) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 117660831105108) (lf 1098981670956761148) (lf 13356032135)) (node (lf 7852040213) (lf 900822185693216826) (lf 7852040213) (lf 7852040213)) (node (lf 64327135158341) (lf 1004423675128807474) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 936825694213242892) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 105565599039546) (lf 120953527566424) (lf 12282159251)) (node (lf 68723839311931) (lf 113255335444556) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 990906280049344592) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563658807279808) (lf 9002920916466635718676) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1319067) (lf 6862945485923151052828) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 107764957872136) (lf 118211393167559) (lf 118211393167559)) (node (lf 8929278100447367282850) (lf 882796790993436680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 111057922768932) (lf 3227975) (lf 3227975))) (node (node (lf 12550791339) (lf 864783495485456424) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465358) (lf 122606686879780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 6567707499954620760076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375481) (lf 882803390747803698) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11476787339) (lf 95667980976156) (lf 936856480538820676) (lf 11476787339)) (node (lf 135801968418983) (lf 8043681241621995257920) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 103360469073980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664395965) (lf 846758097832935444) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 123158187999296) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 1135026961187029068) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553499295962) (lf 12818677848) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293453) (lf 936839987327189028) (lf 3293453) (lf 3293453))) (node (node (lf 4362346525) (lf 9297996768450533867548) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964745) (lf 860268902083624972) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1098976173398310920) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 6936777503711955402790) (lf 3211601) (lf 3211601))) (node (node (lf 131403384971431) (lf 1008898681950863400) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 114355585286180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 990868890009763852) (lf 16846315731) (lf 16846315731)) (node (lf 3506559) (lf 1098976173398786098) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 90117) (lf 13087604776) (lf 7305793459875714990136) (lf 90117)) (node (lf 1071961176664260750) (lf 9298122875837170237480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 6376063012) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131123) (lf 7453232280287582666764) (lf 8121131123) (lf 8121131123))) (node (node (lf 7453250302387237781643) (lf 10469605404) (lf 8117513256112264724548) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 105558754033728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1098983325056270396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548161054572732) (lf 945837291111481364) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111123) (lf 113263120072776) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 963883575726997582) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 120959097733212) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 936842186350477348) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 9298023790048298139676) (lf 15100813469) (lf 15100813469)) (node (lf 12101460473106039095364) (lf 747674510333100044) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175128777) (lf 936849882931986440) (lf 16175128777) (lf 16175128777)) (node (lf 3195219) (lf 846767996659007526) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335435) (lf 13826023502) (lf 936849883469054008) (lf 1335435)) (node (lf 133603213631667) (lf 9298167915131978907694) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159329751240) (lf 909832139229970470) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880279) (lf 7748461250260765179916) (lf 16577880279) (lf 16577880279))) (node (node (lf 927837190347636870) (lf 123156577386536) (lf 990900775847395398) (lf 927837190347636870)) (node (lf 12953526441) (lf 1008911877701107776) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278219) (lf 1098986074036666436) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7674674278363839266836) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 13825114190) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1135026961187029076) (lf 581699) (lf 581699)) (node (lf 123709890896033) (lf 76971719622664) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375413) (lf 909828284765110308) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120682653817520134) (lf 1008892084881096732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 990868890211549196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 909834881834975240) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 7231925411090868355114) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 109964249628744) (lf 882808886963765308) (lf 13221601413)) (node (lf 7852154917) (lf 100063611813942) (lf 7852154917) (lf 7852154917)) (node (lf 1089990970954113218) (lf 93465736896554) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 7453376395475658784780) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704491029) (lf 138550143057966) (lf 8117513262709334491216) (lf 5704491029)) (node (lf 138001260109995) (lf 1008916274136907848) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 990902981514461258) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034785) (lf 882786896731209748) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615890572) (lf 138552827412566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 109964384813188) (lf 12818087944) (lf 109964384813188) (lf 109964384813188)) (node (lf 1876163) (lf 97859890610184) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 945863679390810148) (lf 3506497) (lf 3506497))) (node (node (lf 2751782921) (lf 7379535391378320605224) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 945860935041040404) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 990906273405468680) (lf 7584211023) (lf 7584211023)) (node (lf 3195245) (lf 7305757427780161077298) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740205152082650513412) (lf 13087211604) (lf 7674737355146901635140) (lf 9740205152082650513412)) (node (lf 65424633258023) (lf 1008908577555447866) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133264076821) (lf 891817741928415288) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329235005) (lf 945832894810177548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416376981) (lf 117660227125306) (lf 12416376981) (lf 12416376981)) (node (lf 8389140541) (lf 113257751363660) (lf 8389140541) (lf 8389140541)) (node (lf 53332555702301) (lf 1098992666073096272) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293443) (lf 945837291514511380) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 8264898035527627112476) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 115461539381256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 828755793682972680) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 114356457701412) (lf 3162443) (lf 3162443))) (node (node (lf 8633913991695749628042) (lf 900812292504485928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 105015977410596) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248952529) (lf 7674512144379207122956) (lf 17248952529) (lf 17248952529)) (node (lf 3539321) (lf 909824987169898546) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155655) (lf 13087719478) (lf 882806687940509752) (lf 155655)) (node (lf 7583686697) (lf 1134999473396580392) (lf 7583686697) (lf 7583686697)) (node (lf 62127843418185) (lf 122610311200804) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131093) (lf 7231925394598193938444) (lf 8121131093) (lf 8121131093))) (node (node (lf 9887797112474035109892) (lf 123155772080156) (lf 107759388000324) (lf 9887797112474035109892)) (node (lf 3825655849) (lf 1080969471202000960) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 909834889686761540) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056863) (lf 7231871355800711905300) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 8265105228598277226574) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1098999263142862940) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 846774590507466788) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 8265042150715703230492) (lf 303139) (lf 303139)) (node (lf 14027399365) (lf 846753702135431180) (lf 14027399365) (lf 14027399365)) (node (lf 16175112361) (lf 101162317971464) (lf 16175112361) (lf 16175112361)) (node (lf 3342675) (lf 882796793678037030) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1089541) (lf 14362894422) (lf 945857082723811384) (lf 1089541)) (node (lf 1089973376620322978) (lf 864791189114060854) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131956429430984) (lf 1004423674323501094) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 100067235512366) (lf 936859779073704010) (lf 5570453523)) (node (lf 32439015923739) (lf 963880277192048712) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 936857580520210502) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 7305757411287486660628) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 131955220676686) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 8265123247394833252438) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 81366276538376) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408183) (lf 101162317971492) (lf 3408183) (lf 3408183))) (node (node (lf 100616656707719) (lf 8265123215508996046876) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388921925) (lf 122604942622732) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 990899676335603720) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 7674755355251759988778) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 981894683016511560) (lf 7674737350748855124028) (lf 2617319431)) (node (lf 7852236857) (lf 8855401025763917086774) (lf 7852236857) (lf 7852236857)) (node (lf 8929206034056095482002) (lf 1004410480989077554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 7674755338759085572108) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 113261912113206) (lf 990906274479308880) (lf 1237015)) (node (lf 9224227824150620029098) (lf 963880279473832008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 111057922941002) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 7674737328758622568468) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 138553095848026) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 122606686879752) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 108856349065224) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 1098986069003108388) (lf 3195205) (lf 3195205))) (node (node (lf 3825541129) (lf 8264979106917989695528) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468997) (lf 990873288258060308) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 1098993765584617480) (lf 16175194319) (lf 16175194319)) (node (lf 3342701) (lf 9002857882564526833714) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2885787659) (lf 117660831383638) (lf 9002902928456405270596) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 8265105217603160948794) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 882810542942093372) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792886373586534460) (lf 1098955282677694476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101165808402580) (lf 138550948364346) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115557187741) (lf 123151745450060) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 1004423677276291154) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 1098959680724205588) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 8264925057125391384604) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 120952655151112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 828760191729549320) (lf 1876165) (lf 1876165)) (node (lf 3342667) (lf 1098993765584617508) (lf 3342667) (lf 3342667))) (node (node (lf 1392780) (lf 1008898681950797864) (lf 1392780) (lf 1392780)) (node (lf 131405532717255) (lf 122608700391460) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 801717702841630732) (lf 7718199347) (lf 7718199347)) (node (lf 3391869) (lf 936846584934170674) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 7674737348549831868472) (lf 1204357)) (node (lf 1369155863667130408) (lf 864786791067549742) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 12396644407632502292552) (lf 134153237332004) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16913441010) (lf 801717705391882252) (lf 16913441010) (lf 16913441010))) (node (node (lf 85771370446980) (lf 95668786282536) (lf 1098986069003436100) (lf 85771370446980)) (node (lf 66524279136297) (lf 8855365002464456196160) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 936856481008582724) (lf 66526963769431) (lf 66526963769431)) (node (lf 974959) (lf 7231925398996240449556) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 13825065036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 8855419053356566134862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 666609712007053320) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 936846584397053988) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 1008892084881031196) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 891789698409218060) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131956832239784) (lf 909830483788398600) (lf 131956832239784) (lf 131956832239784)) (node (lf 3490135) (lf 936839987864404006) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 101162318233656) (lf 4630585349)) (node (lf 4094107699) (lf 900819986133090358) (lf 4094107699) (lf 4094107699)) (node (lf 102157552558725185994768402) (lf 882810541734133802) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515448) (lf 7305793435686459179020) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 11677564974) (lf 945866978328461386) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1135017065582264392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 1004423676470984774) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958079) (lf 846758099712180244) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 15033172052) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 1008923972329013334) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 846758097832804360) (lf 942181) (lf 942181)) (node (lf 3359035) (lf 936852081955274788) (lf 3359035) (lf 3359035))) (node (node (lf 8486322024707362447522) (lf 1080949680529866780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132458688581) (lf 122605478903828) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662989) (lf 108857557303304) (lf 62129722662989) (lf 62129722662989)) (node (lf 3473761) (lf 9002947950159027896362) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 131952334995532) (lf 936852082492309564) (lf 13355835527)) (node (lf 4093943829) (lf 8265006138411358617658) (lf 4093943829) (lf 4093943829)) (node (lf 48933972369429) (lf 105015306551346) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846250171) (lf 909804097791148044) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237127) (lf 131953610063926) (lf 1098993765584666706) (lf 1237127)) (node (lf 1548349) (lf 1008916275747618888) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 945870277333106768) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 7748542319452104507412) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 16107110512) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 122607492284424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 7248052232) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 1098987168514752548) (lf 3342661) (lf 3342661))) (node (node (lf 10994736881380318601250) (lf 864783492532666408) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695823) (lf 1098959680724262932) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 120953527566344) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 7748515314347014651954) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403029131) (lf 123158389522528) (lf 8117477227315245695044) (lf 10403029131)) (node (lf 101717107859607) (lf 900825483691229248) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 936852082962071612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304224719069) (lf 747678904554389524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 12885590080) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 117655797940300) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890977949) (lf 1099000918718709842) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178765) (lf 828753594659684388) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 7084387479601361141788) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 134153237331976) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 936846584397053960) (lf 2023655) (lf 2023655)) (node (lf 3457359) (lf 120953527566372) (lf 3457359) (lf 3457359))) (node (node (lf 1433647) (lf 8265069178910537269288) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 111057050353700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 909804095509135372) (lf 16443662515) (lf 16443662515)) (node (lf 3383707) (lf 97863783350322) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 7674755362948341383224) (lf 1204359)) (node (lf 1466419) (lf 900815591039369262) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 860288695038050342) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 109962437656616) (lf 8117504250012521594950) (lf 13892706443)) (node (lf 66524816023593) (lf 8043744292016778559552) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865737) (lf 1004423676336767044) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105591) (lf 801722103438393364) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 15033172044) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151800) (lf 1080977168320561230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106390194929471084095537184) (lf 846753699786227720) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326251) (lf 1098976173398310948) (lf 3326251) (lf 3326251))) (node (node (lf 30239724216359) (lf 8265069172313467502620) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 945832893937762316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 990895278289027080) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 91266713583654) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 1597560) (lf 7305793462074738245692) (lf 2483200005)) (node (lf 4094058533) (lf 927841584031563830) (lf 4094058533) (lf 4094058533)) (node (lf 133605361377491) (lf 105014769680426) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125068344) (lf 882782498684698636) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14161240211) (lf 119858445107246) (lf 1098989367538155594) (lf 14161240211)) (node (lf 138001394393267) (lf 8265069196502723313736) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1004417079669555274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 7305793440084505690132) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 119861129461846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115941660810297348) (lf 107764958093380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 81369766199304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1098981670956531748) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 7896026211044618059816) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 882786897200971796) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408012) (lf 111056580591624) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162467) (lf 828760193877082162) (lf 3162467) (lf 3162467)))) (node (node (node (lf 891803995751956615) (lf 119859854393428) (lf 990895279363031100) (lf 891803995751956615)) (node (lf 11363464596172407341076) (lf 8043681238323460374586) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 46734814781461) (lf 105015306715186) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732084845) (lf 8117504218126684389388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 109963645616186) (lf 1098999263142838360) (lf 14429642899)) (node (lf 4094124061) (lf 963883575726948428) (lf 4094124061) (lf 4094124061)) (node (lf 53332555767885) (lf 990906273606893648) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162371) (lf 936830092259754004) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 7084306414808068325404) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 107758515421192) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876069) (lf 936839987327189000) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 1098989367538040868) (lf 3260743) (lf 3260743))) (node (node (lf 11745452171) (lf 9298023796645367906344) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 105014769303588) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385)) (node (lf 3408249) (lf 9002893911361545863218) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 8117504248913009967172) (lf 13624270987)) (node (lf 135801968320663) (lf 8265042170506912530496) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 122608163684412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606975708) (lf 882786895388770324) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 131954281152576) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 123153356161100) (lf 16980091037) (lf 16980091037)) (node (lf 123160135155868) (lf 7248535640) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326221) (lf 91265370996772) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 7379562406379015110684) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852101) (lf 666609717040283660) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 846777889042399240) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 7231925408891845099558) (lf 3244369) (lf 3244369))) (node (node (lf 131403384971407) (lf 92367030485032) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 115461539381284) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 76973061996556) (lf 16846315699) (lf 16846315699)) (node (lf 3539327) (lf 7231970454783723536440) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 11678277678) (lf 7453367412465659838520) (lf 155653)) (node (lf 1071961176664227982) (lf 8855446054063609479208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 14965997604) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867093) (lf 7674593209172499939340) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 113260167282716) (lf 945863681135755332) (lf 1155085)) (node (lf 9076653868811560468630) (lf 963875879145537600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1099000917242314812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609204125884) (lf 81369766330388) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627467) (lf 13422461000) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 981897974504915022) (lf 516143) (lf 516143)) (node (lf 794719) (lf 120953527591004) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 93464394285092) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 900805692481929244) (lf 1581217) (lf 1581217)) (node (lf 114912455614661) (lf 860285394758287372) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175128745) (lf 945857082320945160) (lf 16175128745) (lf 16175128745)) (node (lf 3227987) (lf 9002857875967457067046) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597579) (lf 1335380) (lf 8117504242315940200504) (lf 1597579)) (node (lf 133602945163411) (lf 1080959576134516782) (lf 133602945163411) (lf 133602945163411)) (node (lf 131955422773448) (lf 945860936248999974) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577880247) (lf 828739303156154380) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 131952670539816) (lf 108858899628102) (lf 1204243)) (node (lf 105565532897448) (lf 9298167925027583557696) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961242) (lf 1098986069003329604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 828743701202665492) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 117661569302606) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 1080987063388209236) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 990868890009567240) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 936849882931986468) (lf 3424565) (lf 3424565))) (node (node (lf 100617059377319) (lf 1134992876326518812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 1004423672578670604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 936856480001851400) (lf 7181262891) (lf 7181262891)) (node (lf 3178845) (lf 828755795830571050) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221666949) (lf 927851487487967304) (lf 8117450201319434911804) (lf 13221666949)) (node (lf 7852154901) (lf 100063611879478) (lf 7852154901) (lf 7852154901)) (node (lf 981902380672499858) (lf 1098983323848310826) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 891789697939456012) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312403) (lf 105565330604086) (lf 990906273405534288) (lf 10537312403)) (node (lf 138001260109979) (lf 109959216529480) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 990902975072010314) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 8117450179329202356244) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 123159932829786) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 6375637000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 101158828146696) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 107758045659172) (lf 3522881) (lf 3522881))) (node (node (lf 31338833174537) (lf 837761894768394280) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625501773) (lf 945837291984273428) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 114356457701384) (lf 7449731119) (lf 7449731119)) (node (lf 3244397) (lf 7674692309255023198258) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188989886728839174) (lf 138551552344148) (lf 891820484265033796) (lf 1188989886728839174)) (node (lf 93694038668630720082395158) (lf 102262635069498) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 105015709204536) (lf 64327403610181) (lf 64327403610181)) (node (lf 114852675792889672658419804) (lf 9002956940865608237068) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458901) (lf 123157785346106) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311901) (lf 1135020364117164108) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057693) (lf 115461539430482) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 9002956945263654748180) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 756690507358601244) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 115455096930312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 936842186350477320) (lf 7852564517) (lf 7852564517)) (node (lf 3244363) (lf 1098992666072973348) (lf 3244363) (lf 3244363))) (node (node (lf 12684976269) (lf 9298059825442386935848) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967751) (lf 122608163455012) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541456) (lf 666609716570521612) (lf 140753663541456) (lf 140753663541456)) (node (lf 3187075) (lf 8117477217419641045042) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483584058) (lf 8117450199120411656248) (lf 77978150488493595035746308)) (node (lf 7583834159) (lf 8264961095818015064110) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192781) (lf 12818677796) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566549) (lf 7305712370893166362636) (lf 8389566549) (lf 8389566549))) (node (node (lf 1207006483456303108) (lf 131951865233436) (lf 1098986069003272260) (lf 1207006483456303108)) (node (lf 8120639543) (lf 105561169952832) (lf 8120639543) (lf 8120639543)) (node (lf 48934106603593) (lf 909834883244310596) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007735) (lf 7674593213570546450452) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 131954818023496) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 8855401038958056620110) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1099000919389798492) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 882803388063301668) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 927827290380402716) (lf 319523) (lf 319523)) (node (lf 114362699792580) (lf 882810539720867852) (lf 114362699792580) (lf 114362699792580)) (node (lf 15369576617) (lf 1098979471933243400) (lf 15369576617) (lf 15369576617)) (node (lf 3424597) (lf 9002893904764476096550) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 14631067738) (lf 945857084065988664) (lf 872488965)) (node (lf 1089971177395601554) (lf 864791189650931766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728595) (lf 105014501408806) (lf 1728595) (lf 1728595)) (node (lf 1112522164304265398) (lf 7231970430594467725324) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659219) (lf 102266258800686) (lf 8117504252211544850506) (lf 10134659219)) (node (lf 67623924949035) (lf 981894675969966152) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 945864779774967878) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 7453331363877431509012) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 13825409102) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 8855419057754612645974) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 747678904554258440) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424567) (lf 1098979471933243428) (lf 3424567) (lf 3424567))) (node (node (lf 100617059360903) (lf 9298140883638609985564) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140427) (lf 1098983321835044876) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 107759387836424) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 936842186887659562) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 1008916278633300040) (lf 891816086218522684) (lf 4764803079)) (node (lf 3825508373) (lf 963870383869182006) (lf 3825508373) (lf 3825508373)) (node (lf 51133264076883) (lf 909832140035276850) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315739) (lf 7748542315054057996300) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175943) (lf 12214501430) (lf 9003002014245277368400) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 8265123239698251857992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 122609103372362) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050865) (lf 891794095985967124) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 131956428636256) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 93464864047112) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 114354578292744) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 936857579513495588) (lf 3227973) (lf 3227973))) (node (node (lf 12416524455) (lf 837761897721184296) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 1004423673115541524) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 120952453791752) (lf 16175194287) (lf 16175194287)) (node (lf 3285391) (lf 7305793456577180106802) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 1008926174237950042) (lf 7674755369545411149892) (lf 5033271307)) (node (lf 101717107957927) (lf 8265123232001670463546) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 882808887433527356) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067245789) (lf 990868891083964428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12349259924) (lf 109964048269376) (lf 12349259924) (lf 12349259924)) (node (lf 139101174472891) (lf 8053751884) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718491165) (lf 115455969452114) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227913) (lf 990873289130475540) (lf 3227913) (lf 3227913))) (node (node (lf 1564823) (lf 8855220867485170778140) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 122610311200776) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 846774590507466760) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 120952453791780) (lf 3359055) (lf 3359055))) (node (node (lf 12617859212) (lf 1080956277062467624) (lf 12617859212) (lf 12617859212)) (node (lf 113813078204559) (lf 108864469516324) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 828739301008506892) (lf 16577896691) (lf 16577896691)) (node (lf 3416479) (lf 8117504239017405317170) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 891813887195267128) (lf 1335429)) (node (lf 167133283991592) (lf 8265006131814288850990) (lf 167133283991592) (lf 167133283991592)) (node (lf 12396716465226540220488) (lf 134148203995172) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16443654372) (lf 8117369110137863028748) (lf 16443654372) (lf 16443654372))) (node (node (lf 1171471) (lf 100066832859176) (lf 909835982286176326) (lf 1171471)) (node (lf 4362543145) (lf 963875879145603136) (lf 4362543145) (lf 4362543145)) (node (lf 66526426882121) (lf 945863680263340100) (lf 66526426882121) (lf 66526426882121)) (node (lf 909407) (lf 7305712375291212873748) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 688204) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 981897976518230094) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 76968229961736) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 97862440861732) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 85769960652828) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 909832137485139980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 126459139653800) (lf 936852081955274760) (lf 126459139653800) (lf 126459139653800)) (node (lf 3539287) (lf 8117504232420335550502) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 16107462768) (lf 1098979471933505592) (lf 1409392645)) (node (lf 3825623077) (lf 900819986669961270) (lf 3825623077) (lf 3825623077)) (node (lf 102158438002440724053245970) (lf 882798991828877354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950812216) (lf 7453367388276404027404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 113261375242286) (lf 945866979670638666) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 927851480038883400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 108858899685446) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 8117414150532183326740) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 16107044948) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943860034904130) (lf 1008926171352268890) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 882786895388639240) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 103359999082532) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 7084369471799921393704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 860278798225293332) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 108858899480584) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 6936804531906789441586) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 13087211596) (lf 9002947960054632546364) (lf 11208417415)) (node (lf 7852236837) (lf 9298023806540972556346) (lf 7852236837) (lf 7852236837)) (node (lf 51132995625029) (lf 97862910935090) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 9002920912068589207564) (lf 16846119099) (lf 16846119099))) (node (node (lf 1499287) (lf 12214796342) (lf 9003002015344788996178) (lf 1499287)) (node (lf 4362575931) (lf 1080973869785677896) (lf 4362575931) (lf 4362575931)) (node (lf 68725718605901) (lf 114362027802704) (lf 68725718605901) (lf 68725718605901)) (node (lf 17248952513) (lf 8117477200926966628372) (lf 17248952513) (lf 17248952513))) (node (node (lf 778263) (lf 138554572243056) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 105015708942344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 134148203511816) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 936859778536783908) (lf 3162439) (lf 3162439))) (node (node (lf 10994736874783047434250) (lf 8043645199630836695080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535523139655) (lf 1099000914557960212) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 134148204101640) (lf 16040911023) (lf 16040911023)) (node (lf 3506545) (lf 882803389405626418) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11476770955) (lf 138551552344184) (lf 909834884116725828) (lf 11476770955)) (node (lf 135802102669479) (lf 900825484228100160) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1004418178241675324) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 801722100888141844) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107144219) (lf 117660629778496) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 1008926169741606988) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 120959097602136) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195149) (lf 846767993437601828) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 7379535384781250838556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933703852103) (lf 134148203995144) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892551) (lf 97862440861704) (lf 1892551) (lf 1892551)) (node (lf 3490127) (lf 1098999263142838308) (lf 3490127) (lf 3490127))) (node (node (lf 3154468903) (lf 8855364989270316662824) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297806) (lf 122609103093796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 936825693676011532) (lf 16577880275) (lf 16577880275)) (node (lf 3408255) (lf 1098976173398622258) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 1335372) (lf 909828285704781880) (lf 1335431)) (node (lf 3959873587) (lf 1008901980485681198) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 1004406082137194534) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147479) (lf 7305739392490930634764) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 11274911784) (lf 936857581392625734) (lf 11745222791)) (node (lf 106115288719529) (lf 963875881427320896) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526963769417) (lf 107764958199876) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105583) (lf 801722104780570644) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 16107044940) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 1008923970718318676) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106390194929471084095471648) (lf 882782497342062600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211569) (lf 846777889042399268) (lf 3211569) (lf 3211569))) (node (node (lf 30239724199943) (lf 8855364982673246896156) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 105012756414476) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 103361341259784) (lf 7449976939) (lf 7449976939)) (node (lf 3342681) (lf 1098969576328855590) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 7453367414664683094076) (lf 4630683653)) (node (lf 4094058517) (lf 100061195894838) (lf 4094058517) (lf 4094058517)) (node (lf 120410953375891) (lf 990896932791222314) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 8117450174931155845132) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 123156980039726) (lf 990902975944425546) (lf 14161436819)) (node (lf 103916399583387) (lf 927851482454802504) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 945866978798223434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 7453367392674450538516) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 105012755791880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 81371108376584) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 891820483057057828) (lf 3375425) (lf 3375425))) (node (node (lf 2751782949) (lf 8264961092519480180776) (lf 2751782949) (lf 2751782949)) (node (lf 59928551710733) (lf 891794096455729172) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 111057922768904) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195235) (lf 828760195219259442) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188972292462395396) (lf 123156241842260) (lf 9003002003250161090620) (lf 1188972292462395396)) (node (lf 11363716799950966112276) (lf 900822188109135930) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327135158293) (lf 1004406083345154104) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727731888189) (lf 936825695555420172) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12282159239) (lf 12482871354) (lf 134148204101720) (lf 12282159239)) (node (lf 8389107771) (lf 981897974504865868) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 1004423677142073424) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 8117504222524730900500) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 7379454319987958022172) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 108858027065352) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 91265370996744) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 945870276460675108) (lf 3293511) (lf 3293511))) (node (node (lf 15772016811) (lf 900812290088566824) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644899552838074382) (lf 105015306240036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194641) (lf 6936642381429482881036) (lf 7584194641) (lf 7584194641)) (node (lf 3424633) (lf 891810588660383794) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 936856481880997956) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 900825486644019264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 990895278490615868) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 891794094777729044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550643867) (lf 12885884992) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 1135030259721961548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135030266232520860) (lf 134153237332056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3391773) (lf 990883183660941348) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 864776895462899740) (lf 6510092321) (lf 6510092321)) (node (lf 44535120437257) (lf 105012755988492) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 882806686598234120) (lf 16577781959) (lf 16577781959)) (node (lf 3293521) (lf 9002812839971183280166) (lf 3293521) (lf 3293521))) (node (node (lf 131403384938639) (lf 1134999473396285480) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 115455096930340) (lf 44535523156041) (lf 44535523156041)) (node (lf 16309182643) (lf 1098955282677268492) (lf 16309182643) (lf 16309182643)) (node (lf 10940022812) (lf 846777890921480248) (lf 10940022812) (lf 10940022812)))))) (node (node (node (node (node (lf 286725) (lf 13087653934) (lf 7674728341350577111096) (lf 286725)) (node (lf 8781505959233624260750) (lf 1008898683561574440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 120959097602084) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 747674511205515276) (lf 8389599349) (lf 8389599349))) (node (node (lf 1207006482449645572) (lf 10469670940) (lf 9002956971651933814852) (lf 1207006482449645572)) (node (lf 1515577) (lf 981890277923455040) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 891820491177246788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056891) (lf 81371108507668) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 117661166649416) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 1008919572671791182) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 122610311331932) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 1098971775351734308) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 900805693018800156) (lf 1843361) (lf 1843361)) (node (lf 13490512069) (lf 828739303625916428) (lf 13490512069) (lf 13490512069)) (node (lf 15503794345) (lf 101160975794184) (lf 15503794345) (lf 15503794345)) (node (lf 3277139) (lf 7453367402570055188518) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597587) (lf 1597524) (lf 936849884811231288) (lf 1597587)) (node (lf 133603213598867) (lf 9298239972726016966702) (lf 133603213598867) (lf 133603213598867)) (node (lf 131956429430990) (lf 105014501244966) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577781975) (lf 8117396131735627300876) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 11275272232) (lf 1098987168514900038) (lf 3422724115)) (node (lf 1531963) (lf 1080969471739166784) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1099000917779185732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 9002839851673342902292) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 119860592590926) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 123153356161108) (lf 680003) (lf 680003)) (node (lf 1013431976714698912) (lf 76973061799944) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 101160975794212) (lf 3506485) (lf 3506485))) (node (node (lf 96218610196615) (lf 8043744272225569259548) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 105012756578316) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 945863679390810120) (lf 16040943819) (lf 16040943819)) (node (lf 3244381) (lf 7674692304856976687146) (lf 3244381) (lf 3244381)))) (node (node (node (lf 107762072780933) (lf 109962102210632) (lf 882808888305942588) (lf 107762072780933)) (node (lf 4094107685) (lf 8043744286519220420662) (lf 4094107685) (lf 4094107685)) (node (lf 1089988771729391762) (lf 882810542271004722) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 891789699281633292) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 109963377180726) (lf 114356457766992) (lf 10537312389)) (node (lf 138001260044443) (lf 1135017065582329928) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 1004423676739420234) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 882786898073387028) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 131956025983066) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 14965571592) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925351) (lf 103358119837704) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 990899676335603748) (lf 3547567) (lf 3547567))) (node (node (lf 3825541157) (lf 837761895305265192) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 105013293285396) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194347) (lf 1098992666072973320) (lf 16175194347) (lf 16175194347)) (node (lf 3260781) (lf 846774592386596914) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1188989886728839172) (lf 1008923975214694486) (lf 8117459212916736180292) (lf 1188989886728839172)) (node (lf 93696104730989123407855654) (lf 1135009369000869946) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 122607895248952) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852675792889672658288700) (lf 990868890010189836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165808402580) (lf 131953878499386) (lf 101165808402580) (lf 101165808402580)) (node (lf 8389107741) (lf 117653516222540) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556749) (lf 115455096979538) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326211) (lf 990873288056700948) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 9297915703657241051164) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 6376062984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 93464394285064) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 115454627168292) (lf 3260747) (lf 3260747))) (node (node (lf 12617859212) (lf 927833887450169384) (lf 12617859212) (lf 12617859212)) (node (lf 114912858267791) (lf 107764957872164) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 666609717912698892) (lf 1990771) (lf 1990771)) (node (lf 3219847) (lf 909824988512075826) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 13087752250) (lf 882806689282687032) (lf 1106053)) (node (lf 7583834153) (lf 8855256906177794457646) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192777) (lf 7248535588) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554908754148) (lf 7453286323483111211020) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246859) (lf 10469965852) (lf 990899677409542212) (lf 10537246859)) (node (lf 35737953558569) (lf 1135012667535753280) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 1004413780731969604) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007727) (lf 6789203541226405904404) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 13422755912) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 9298122896727891165262) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 134153237332076) (lf 1827035) (lf 1827035)) (node (lf 3162407) (lf 891810587452260388) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 85767544733724) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 882782499154460684) (lf 1663051) (lf 1663051)) (node (lf 16174882985) (lf 882808885621522440) (lf 16174882985) (lf 16174882985)) (node (lf 3359063) (lf 891803991590617126) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 14631329882) (lf 9002956965054864048184) (lf 1409359877)) (node (lf 1089973376418857106) (lf 8265006136212335362102) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033618231379) (lf 1098983323579875366) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305946681) (lf 7453331359479384997900) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 105564793733166) (lf 936859780415881290) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 1008916274136842312) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139083) (lf 108858027212870) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 7674692292762348781588) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 138552290541646) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 981902374564741206) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 801722100888010760) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 882808885621522468) (lf 3506487) (lf 3506487))) (node (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 1098955282677751820) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 1098986069003108360) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 8117504234619358806058) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 13086916684) (lf 8117477222917199183932) (lf 4765048839)) (node (lf 7852204069) (lf 7379562422871689527354) (lf 7852204069) (lf 7852204069)) (node (lf 48933972369477) (lf 936846585403932722) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315707) (lf 909804096448970764) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 117659958689846) (lf 1098992666073202768) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 981894677983346760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 1098989372571549770) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050849) (lf 9002902902068126203924) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 15033368672) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 105015306240008) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 5905874952) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 108857557303332) (lf 3260741) (lf 3260741))) (node (node (lf 12349415590) (lf 9297996775047603634216) (lf 12349415590) (lf 12349415590)) (node (lf 59928551661581) (lf 81371108990996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 7248478216) (lf 16040943823) (lf 16040943823)) (node (lf 3408241) (lf 7453367409167124955186) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033517067) (lf 119859854639194) (lf 7748542345840383574084) (lf 5033517067)) (node (lf 101717107957911) (lf 9298140900131284402234) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045589) (lf 1004410481660166204) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245757) (lf 9003001976861882023948) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12349341846) (lf 12885524544) (lf 12349341846) (lf 12349341846)) (node (lf 12685107357) (lf 138546787287116) (lf 12685107357) (lf 12685107357)) (node (lf 105181121531399715726983244) (lf 1098993770618060882) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293449) (lf 9003001981259928535060) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 783712105122873372) (lf 1826967) (lf 1826967)) (node (lf 44535120453701) (lf 12818677768) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 882803388063301640) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 7248478244) (lf 3408207) (lf 3408207))) (node (node (lf 12617859212) (lf 92367030419496) (lf 12617859212) (lf 12617859212)) (node (lf 131405532684431) (lf 122608834625572) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 846753699786424332) (lf 16846332147) (lf 16846332147)) (node (lf 3539325) (lf 9002947954557074407474) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 891813888537444408) (lf 1597573)) (node (lf 167133284139054) (lf 900815588623450158) (lf 167133284139054) (lf 167133284139054)) (node (lf 12396716473473078771788) (lf 134155384815652) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 138554908754148) (lf 801717706734059532) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 102265856147496) (lf 909835983628353606) (lf 5301985295)) (node (lf 8120705081) (lf 105561170018368) (lf 8120705081) (lf 8120705081)) (node (lf 53332287332425) (lf 107758515585092) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457138689183988937637950) (lf 7453286327881157722132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 14362001484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 9298140911126400680014) (lf 141300197728441) (lf 141300197728441)) (node (lf 106390194929471084095537232) (lf 801717702841434120) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195179) (lf 990889780730806308) (lf 3195179) (lf 3195179))) (node (node (lf 10773348921001831055364) (lf 1134992876326453276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 1004413776973873164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131956832010408) (lf 945859281344233480) (lf 131956832010408) (lf 131956832010408)) (node (lf 3178841) (lf 936839989206581286) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 16107724912) (lf 990893080339775544) (lf 2483134469)) (node (lf 3825623061) (lf 7896107283534492270646) (lf 3825623061) (lf 3825623061)) (node (lf 102158438020455122562727954) (lf 909832139498405930) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872496543863466033208) (lf 7674728317161321299980) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161207443) (lf 11677630510) (lf 990902974870650954) (lf 14161207443)) (node (lf 103916399648939) (lf 7896134315027861192776) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 1098987168514957382) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 846758101054357524) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 983124) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926090784102505085681668) (lf 9298167939321234718810) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 891794094777597960) (lf 942183) (lf 942183)) (node (lf 3440955) (lf 990895278289027108) (lf 3440955) (lf 3440955))) (node (node (lf 8486322021408760414342) (lf 7379517376979811090472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 860280997248581652) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408036) (lf 1098987168514752520) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3514795) (lf 7231952437086679138354) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 113262784577614) (lf 103361341489212) (lf 13355901063)) (node (lf 7852236821) (lf 900822185156345914) (lf 7852236821) (lf 7852236821)) (node (lf 64327672045651) (lf 122607492595762) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298289549712696230074) (lf 7748569336651822268428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1761431) (lf 138550679928886) (lf 1098993765584830546) (lf 1761431)) (node (lf 35738222026781) (lf 1135017065582624840) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398229021) (lf 114355585351760) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248821441) (lf 909808495837659156) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 16912449656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 122608163454984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 828753594659684360) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 990902974870536228) (lf 3211591) (lf 3211591))) (node (node (lf 10994736881380117200906) (lf 8265006128515753967656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 105014500835364) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 666609713080860684) (lf 16040714415) (lf 16040714415)) (node (lf 3252619) (lf 8117450195821876772914) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624254603) (lf 92369446043676) (lf 9002920942854914785348) (lf 13624254603)) (node (lf 100617327796375) (lf 7896107289032050409536) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 105015977639996) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224522429) (lf 828743699055018004) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 119859653066816) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 119854821228620) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218653) (lf 120952655151192) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 882796790993436708) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 837755297698627612) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 134155384815624) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892519) (lf 97863783038984) (lf 1892519) (lf 1892519)) (node (lf 3178833) (lf 134148204101668) (lf 3178833) (lf 3178833))) (node (node (lf 96218744414351) (lf 963862685006069800) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 114362027737124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 76971719819276) (lf 16577880243) (lf 16577880243)) (node (lf 3441023) (lf 9003001997752602951730) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 1597516) (lf 8117477220718175928376) (lf 1597575)) (node (lf 7717969971) (lf 8855446057362144362542) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353737) (lf 882810541465698342) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 7453313345080875483148) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 113260972589096) (lf 9002947965552190685254) (lf 13892706439)) (node (lf 12953526455) (lf 9298140903429819285568) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 107759388057668) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105567) (lf 9002812830075578630164) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186389) (lf 983116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231119008) (lf 117655797940308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106390194929471083827036192) (lf 909804095508938760) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3244337) (lf 882806686598234148) (lf 3244337) (lf 3244337))) (node (node (lf 88858040197222780681601030) (lf 9298086840443081441308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439435) (lf 76972190007308) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 1098981670956531720) (lf 8255283307) (lf 8255283307)) (node (lf 3359067) (lf 990883184735125542) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 7674728343549600366652) (lf 4630814725)) (node (lf 7852236851) (lf 963870381587398710) (lf 7852236851) (lf 7852236851)) (node (lf 133605092909203) (lf 1004423674591936554) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 882782500026875916) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 131953073193006) (lf 9003002010946742485066) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 963880277192114248) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 111063492919370) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 7674728321559367811092) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 131955757547606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 76972189384712) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 1098959680723648520) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 909834881834975268) (lf 3408193) (lf 3408193))) (node (node (lf 22542605918217) (lf 819747499211669544) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 909808494965243924) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788193594314358860) (lf 1098989367538040840) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3309923) (lf 9002839868166017318962) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188989884648439812) (lf 123158389325908) (lf 1098981670956924988) (lf 1188989884648439812)) (node (lf 1499191) (lf 9298059835337991585850) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 882810542673657912) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329366109) (lf 9002947933666353479692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 113262180548666) (lf 1098999263142969436) (lf 14429642887)) (node (lf 68723570860061) (lf 1008919572671742028) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 114356457824336) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 936830093601931284) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 756690504405811228) (lf 1564833) (lf 1564833)) (node (lf 118210990497927) (lf 111057050353672) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 990883183660941320) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 114355115524132) (lf 3342663) (lf 3342663))) (node (node (lf 12550758539) (lf 7896107275837910876200) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 122607492284452) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242064) (lf 7231790286609372577804) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3449251) (lf 8117459203021131530290) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624369291) (lf 105563585773596) (lf 9002947964452679057476) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 9298059838636526469184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 103361341546556) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 909808493555646484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698127515) (lf 138551351017536) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 131949449314380) (lf 532543) (lf 532543)) (node (lf 138553297944732) (lf 134148203995224) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490077) (lf 91266713174052) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 8265006121918684200988) (lf 1319069) (lf 1319069)) (node (lf 48933166948361) (lf 76972189581324) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 891813885987192840) (lf 16577781927) (lf 16577781927)) (node (lf 3342673) (lf 7231970444888118886438) (lf 3342673) (lf 3342673))) (node (node (lf 855780147877691534) (lf 8265105207707556298792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 122609640030244) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 7231871351402665394188) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13087506460) (lf 846777892263657528) (lf 13087506460) (lf 13087506460)))))))
set_option maxRecDepth 524288 in
private def p32837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147e282851ea41f126424789fea41b15dc2ca520b8b92171c2ac427d8616035413e520982f6137c8dfc5050d8646fc903c631240b1ec43eec7df0fb9480e282817b09be146a900c5770b2539561da83cf1ca947fe764908d08a6421a8fec69b0d4619ea223c5fd088d47ee07d808f027547e6366867c888f02f422351f78d9a45dc8f38558a3eb0cb42d78558a3e714340c386cf0a510b3618482cca3e305648f7c16301cd47b60c385288e371cec38d51eb816611228f4c50f0a22110a8f3c57f0af61ad2165c1d90595479619780b3088d478e32582cca2ef1b348bb51e1865e111a377c7ab0ddd477e06a82829c93392472a83d51cbd47760c8857703650b3e18482cea3b70c2432582cea3b31ae43038666840b0c3410251d7860e060418c51d58402474e2ea85d10ab10cde19083368a5b107c369852c863f1b5c18f4e519ca2474c71e83b51cd9474e72891d3076638fa8e9c3b91ca3394c72883cb1c69474606b8484a39f0eec1db908ea39b05640b180e883af063c03781d6a397157c19e47518f561d428e4c15902c603ba8e3c19501a602d40db8549045947161e583cd1a4d470e2a385490cad39762c08e5ca383030c08a51bf8932146a8dec6d703120c723e7c7eb0fda1f3a17cc2f90da20c728ddc6bf06251a16047868500a200a28dcc3210782157c19c51b780d64542330c55d0cc216f28dad11f0e0946b636b91aca36701bc0ea51b183b607741d351af8416083c45751ad8a1a062429651aba35615942b09092a3573d242ae8f4a9def07240e18ef681e303c483e8563219d03c62ae855f20fd03b6076815b01e146a605e844a84d30c0c13451a78dd61d2a8d2c0330671468e195805301420daa8d0c26d1cb9467e83c83cb2189089601480d9044a0a028ced079079e39628cdc0770745466620389128227141428e8113232f1ebc8cac7ed0df9464e06b80ee8c8b191c3228558a323169c2ec41b5832206d2887c077074939760c8910e9c6f392c83e8e3720d9392e72583b7076a3972725d0af079e392a8c7cda51b8a0ed46dc518d860e0c7a8c5c5690b25462632484f50d0138de1de83b51c6d0fd628980a107e9461e03b83a6a30b36946e283cf1a41460e2d58558a303460483e83cd1cb946061e583d11c6d396e72d90cb079e41ea8bfc7430f6b1edc3da517d81aa061414f80eea2f7190c07b82b2a2f30c2432991778b8e1ad28bac50f0612195435a5173808a0d128b8c5fd017a08b20a1c5ed0c2905060a0815902851eee29d87bb0b7945be2b7804f06a945b60df916b832e45a603091678e0e1bae3f386eaa2cb17342f251638082024a36ec56b201615a481986dd1c4a3c9c81a825904aa090c7528ffd1f7602c48b0c041026603228afc0190125457632c84fea2b71b3433d51598e2a1c228abc04122ab04d404951538cbe0f442de5151805a0f24043514f8eaa1d223ddc7c10fca1eea8a6c5a10b71452e2d185b8a29305fc0754fa5867216f43e2c74d0e2b1f5c3e246dd9e4e00dc81a818b0ab615142a08321079e452412c8fbb1d4a0954058822f1ffa0a9c15b8fa500d6168c0eb87150dba1d243e0833d0c1a16f28a4c5691e4e451e1219034a28b18ac07082808ec71d8c3f28748a287176c21251418ac600f4238833ca27f15542a08346a27b18ac0708484a2771d8c3f286f2a273010c1a25137821e0f4404651358b961792899c15d02b608143558282a2631734102512f8c9212fa896c50d0a5902be19680ae8b7f15dc0e6827300aa06da2ddc5bf0a6216ea895c0e52253038c0ba51278b420ee42de40af8b5e02041d240ad815e02b40ba43f58bae0fd2892c30d040543be28985d707f11a1608e8127011e05d405690ee8d071a0c34c8684a1df06440498029023a049c8775107832a441a891c51307e91d763d5875ca2431f943b147558dba1d523b4c3290ed1447e3f28714800f001c00185a303a91e1e06b81748dc31b843c347578ad6446a36fc6df0ead44563b287d70f091b963728718805700cc018802d005644546f8911b1be944762de87630fca1f02388c7e70e21446e194838b068944662b4856b1e951da62b6834683ff0c340ff46e58dca1da288bc7110fce1c5a88ac56b1be11c3e3f2870ea227036c06f802881b3037406c8028a223034c0688028863b0c1c18e510f80b206da886c2eb03020c72518c7330fe61fa24dfc0b104591866350869d03b6080a309c6190a82184a145c28b052e0a2414a89be85174434518828b13b1443614682991369442e49b8933092624c2884c3cb1b85441e05885f3045944160bf910381aa03ba880c0fb01fe0e9a87ed0fd20420f3c80250fd877a0edc8074fbf879e40f20cbc18b032d3ed67df8fb521fa3cec11a8fca9f7f3efc1258233048e3c6a87fc6a10d3203f416650fd8472093c78550f5902e43d441b4fb59f6a3efe7df823f04aa3c227dfcf2d04763efa87dc20d11593ed678e8fb50486400287bd0fb21ee2404207840515bd43ee48e890d21f310241fe8928a1ef102c2068401157543d61068806a1e71a8434f90f180a243be02a8174a1db083446050eb8542035407650e980860d1a873c041019143961908467066d438e87190e5005a00c46eb50e5a1c634ac01b8d12a1c700bc01a803b1a29399e7338e69079a4362733c3cf0796399a870c17d0625) (ReplayFast.packedGroup 6 0x476a94ec6d524454a6e27286bd0a394a663689222a52f076434c869d059e05949365295a4da1a9416752938c820ad23c3c5110f0d4a463e6873ea51f031c0628028a51b1e4423d528b8dae49aa944c04306854a1e3868752a50b13c429452838c860e44253528183ba16c293fc0d9050549f604b83daa4f71b5493552798caa130a935c18524d549de0ae816b01cd49d61a58621019e11ea939c0d5050149c68b181eaa4df193c080822705a149b60ec9124a4d70a8c8c647ef8e021fba934c1e303d5499e0e881eaa4cb0574931c16b01d149862bb81b4a4bf060c896525d81fe130292dc58106d149668ac85bca4af041c32a84c0a4ab0d641fb92538d56121a928c4f72475493e06a82a4a49b45fc28e524b81aa03aa924c6490981491e36d8748a477060c294522d8b9a4492910c5d7224948460e8808503d548262b58340a3ff1b843a751f78f9a1eba18fc307063d055e0ab87bea3bf0d6424351d58d7a139428d51cf840a44c42ea8592a39702640ff51c78b9a08028dfc7390f7146ee05e85fd045d46ce007801b019146c63e6866aa34b06448fb468580821a120fec30d03f9089618582249f4b0c847d242038322080a8c0c191247545de24c91bea2db0c2c8ef5153861a4752089c17b022544de018916ca267064491050e589324822870cec123fd396e01a91368ff715748a947f9a302396a3fbc30924591fd628392108fe70ef48e747ed8c8e45da165c30d05951fae06a91c68fcf0bfc8dd47e58642472a3efc32123491f5e2d291b28fa71b542f247b7865a46c23d5c15f2265074e0c781d283ab063c0ea439b864a0e6a28ec5050a390d3e191834e86ab0c8c1aa426b860609aa0d1c18d034506860c681a0833f06340cf4397864a0e5a133c30304cd0996181826485630c0415847a385fe4382189c2ff06250ce619083388e8f00f4872433586420cd219ec321067910d6193843486a30c8c1a8435386460d4a1abc32306ad10c6193843088730c9c21c4433864e10ca253c507094d0f6628583d88e8b1d1c3a247398e8e1ce2398c7470e61055e3db81568dff1edc37f47758f6e1dd239dc7b70f45003639d800c8e1b1cec38646fb8e761bea378c73b0de11b8e3d586e28efb1eac3be46f98f561be23c4c7ab0f111f463e987d08ee71f4c3b9478d8fbe1e32392c7df0e491e463ef87908f9b1fb43f547a18fda1e8239ac7ed0e691c0e3f987028f3f1fcc3cf478f8fe61e3a3b6c7f30ed91cce3f987328e531fcc39447a98f9a1ea23cdc7cd0f351e9e3eb87a68ef71f5c3bd47658fae1d9238fc7d70e3d1bde3eb86f68f331f9c3cc47798fce1de238ec7e70e391b6e3f286da8f031f943c046978ff61a5a3f8c7f50d2d1efe3fc86968f7b1fdc34b47038fe21a5a29dc7bd0a751b9e3df853a82af1c0c0ab400d8dce0032371c6e300191b6e36d800c8dfb05ec282851d0f5e1fb437e80f3022a1fac32086670f5a1fcc3998245056549160228346855f0c0415742b386020aca15ac3010569129628384a488f3142423c447b8a1211ea1eec50b07b90f6e28583da872b0c941ca4399864a0e621c9c325072510de19384368a37141428d45178a0a145a28cc5050a3146660be9198a25f143c897452d8a1a14b218fc189063d47b628691eca1d30ca487451d18a2247428fac19323e9478e18491e2a3d70cbc8f551a18b0246820ebc5a503ad466e196919aa35317f48d45187865a461a8a0c321228145ee180917aa21f0cb4887516f864645ba89fc043227d45ce1949172a2730ca489c5131861a44c2100c30d0401081e186820687f3144c1fc5243865a43a21a2c329068912ee28784ba86870ca41a1434786520d1a1a0c32906810ea619683a887470cb41d143a1865a0e824dfc195137d0fce28983f287e3144c1f843f78a260fda13fc30b04fd0a0e1858282850b0c2c1424443865e110a168c30905a10b2618482c8836f06440db41b3832206ca0dcc191037108a60ca8228845b0654116444b865e112a222c32f088906c60c881b086d30cac1b444898a221222243c511090d1216288848485030c2c140461981321862886c309221908c60ca823084570654115422f832a08ba0f1c19303c50dae195836a86cf0cac1b3436386560d8a1b2c32b06c90e9619683a4874f0cb41d34449865e1122240c5110901120e288848286370c1c18d4319860e0c62294c50d0a51130e28784c2897f143c25f44bd8a1e12f2260c50f0981440619691008a4f143429345258a1a1492295c50d0a554876195921ca3d30cbc8f442f983020be289ec511227945c60ca9170a28b0c2c8a2475780861d5a2dfc1910b7d49060228768a47f15a4308523d80a206d2101c1b1036e15ec101523b8aee06da91cc0b3019148de01e833aa46b15a42c992338a921842918c0d701d148be39787938f6e1e4a396c7df0e5948b60ec82c8a457035415280eca45305fc074522781fa04ea912c1810639488e0c2831ca443014490d81b4a43f061c07741fd8d6a07f40ba521d80b216041b5521b813a0264014433b86420cea90cc54b003e06d28ccc5050d96146a771c40d23313b06771845108d211947604ee39dc6117422c8ec29dc73b8c2389080888f0cbc223521782f20b5c90ac0f30229484e361849909be480c0bd87b9022a1c063a38700a42303dc321842f0949)) (q (ReplayFast.packedGroup 6 0x1e265bc8bb716fa30bc5fd8be706120c2c186830704524be411580a500422ec42a485e70a9e15042f981e318262f6c6418bed05fa04e43c48c070cbe30325f6cc1317f62f9c5d886590f1330342d1878906422d240c687c90dce16f42db856f0782176c5f68bf719470e242c8478988b61e243a88437228212841da918717e1320e6098bb104ae2f8a5dcc70f03412ede5db85630aba32725dbc30906164ec42af8bd71a1d2de610d8b790ace15946514b79a75e2ee45db93b717724ebc5db825916f12ede5db93b904b20c24185825304524dec9dd8c830272342468753b9807e30bc5a493b9067a1d4c38693bd837a065a9ddc0130042024a5e1c33d0f8a16e25dbc309061608ac6178bc326f62f4422c854f275a2edc2a08549007e2d240de81f5032e1c2c38487510e3e0cec1b685910bb608529dcc46708b633929dbd37b17594ed60108228a76706f45a453b18436328a9d7c30906164be29d6c309061a4e5a684c3cb1a114eae2a7822a9773086c184830b25f2328c12c8bb8a753168c3fd53a7a2b216e29bed37d0e092cf659e8033005a2e3259ecb5900722cf29bed121072d4dce2f891e096934df45a44c63807e00cc5a14c5f80d601b4619938d19152f86019938896ab0c2c18691dd037607349b98be118be2d546318567007e0dcc0cb870b0dde4e7463153a588be30029d1c10b0a014e862a78610a7134e2419d539f8be247929cec04d00c54e6e00d81b899470c241858ca317ae311a9ccc1e303d14e5e03a81e2a72b04e40f4539380d6021a9c8d28706714e3e9c48338a2d301348b4538d86120c349c5c5af0102078a9c4c75316e71bc40314b4f96e62d0c1218b4ea70f00c48b5537d82da057c185830d26fa47729c2c00f06894e0e0078346a70323bc459820d12394dfe2a383a4a6fb0734077537b86120c2c5eb5379886a4dde370875aa2cf459c0cb537587a6450a58dcb1b21f2242a9b9c30b061a4dc62c0805903714dbe2b5838b22e54db62b59244a6d701b438586f901154da61ef80aea6cf12a48c3536580de16941cc536380da022a9b0c56d21d14d662f8860e985f0c241858c2d817a17f41184c278ad643a260fc7150b6d2f5e2f9822a96932d245eb4c1b80d6022a60cc135176b01dc0494b818dee1c225a4cc1b03762d240188b810e16065c2b08c2c97032d240188c270ea22ed460f856717012ed69ac8c1904822ed41219241185d30a6004805c97030dfc19d8b81067130962f88c238ad218525c0c467089e117c2328bb5184a30a461780b30be247ac2548c23076e2e049afc13521cd4d762ba8368a6b717ac0558434a6b30c24185822b25f217cc5da8259185d4d5e0b6815f01dd4d562f891eaa6a705b40af80e898374d4c60c830b060e2f5c11a82a518354d4e184830b04564be42f98bb5185e09645eb52c7883a4b1a9a8c2e30fcd4d3e18086410e054d3616e82e3149d4d2e16c80cf0c42087414482690fce4d26394873ca50f4a1c0cb5347832606441005345887e1222955c5fb25554d0e30f821d051a099a9a0c6410cd13a8e751902904b23c9299fc60720514b86014921b25c106a6892820503ba06a42ac533d830e035c294869b090d4cee30e84950c614abe04b92ae8633061418c5339809600cc03191a7066d4cde0838655097d4bd635e92f4a66b03cc32082b2a3b70bc48ed53338c520a12998c2f5063943ce34e90f304094cbe31080cf04d54cb63968736a6573ce40e48d9ca6531cd43f851f78ace0cea335d1f70cd50ad607982df0c820ad2993c0e1091142f630e8634a0e739443f99073079e42f2992c0bb016e05d2991d0b91cd20edc8454e679cce4222990c4e109c6136c4d2531f929e0ffc496531d861203f40ba531b81fa0b3a98cc6990bc92bfe98c8aff16714c664a7840712594c5e2eb80a107ed4bae06792eaa62b4be47da52b585e64ad215ac73305694c4e48f8b1b87fe10244814aff95fe0ffc58d5311929e254c206891ea61f03f48f1530d85122352985c5f30c29166607a84d32381165e2cb853d0b314af607e92bc8f6f175c91080a1040a1edc0d381a906d20fe2984c09d035a081297dd2fb020608a2983c42525db175c976530583fe4c0e0b58284a5f745c497d822aa6030a7c4df52ff8dae14a297ec2f523794bee2fd84be8ee71dcc3d9517b843a45ea979c0cf25e54be60588228a5ef038424352f58a3647dc33352f38a120c04310821d04d21cc434b52f1a4360812977c32f065a12f2976c0a104094bae3108268a5d318340618eeea51b4a343b852e782ca448a972c29d231a4b8e34d869d25b91bf627286fca5c3076c89252df81ae477a96dc1a5040207fc35592daa5bb069410292db82d60a0a94ac2e925294b660ec92218142488296bc08725ab1bec3a952d38ca6078416752ad86124ab2968c57d06d14b3e88880eea59b14fc2a78614a57f077c95f52cb822e4b2637f8742a58f1b4c89652c582fe04ea961c6cd22c94a5694b81d9063a05640ae9294a5831a9493652bf844200a2928c6cf24a14af60ec91daa52703cc94952bb81f203ec01452b981ae121a949c2df25254ade3d0876ea56b03f48ed52b38c461ad2958c391255f17141ec52ad8c9e0b34955c5f70d694aa636a831ca54f1d0c3da851ea54b00e404552a38b5a078a950c653059d4a7e0ec926d02ca) (q (ReplayFast.packedGroup 6 0x154a564efb9a9e070c77d54c39a5e3552a60c92b129a0ffc48e54bfa97e0c4aa4fcd4d293e3d02a5fcbb70c7152f615c822ea977190497954b98d72181c31a54b79eca08e478954b583863c02a59c7750fc152c61da87dea95f0a8c2cb51178f8a1f920d0d11703411c4e389875d22dd52b613981b6a957010407454a1a94252ac6a483711a9552ae1bc837f1e7952a60be92a6a94f0f9402c8366a94b061c89654a39aaa0dcc7a954a19a9e3d141b98f4ea93f0dcc7a6549d809a2f82a4dc75506a952660178d4884d71f643f187290e8a09ac0a38312a92f1d14189549582fa5232a49c34b08f55246176822ea33305f424e92a6a2ff46648bf87a2a54f1b2c95387a2a91f175c213548d893a522ea01851ea91306949ee548787c202ba7abc6f927913d1e3da85169e7f187c31c408d811a3d1c1dc8f3e811b0ed41e58f56811302340018088a71f00cc9c75485a40a147aa41c7b30fa2177a717c1f90bb138b671783b51c5937ce6f98f3f077a37c26f9c3cf076a37caa40c3c1079237c2718c3b71c6151fe15089bea8fb424c86083b71ce151ee1f0910ea8f3150429e826d277e006c11840bf81f202fa342c1910d09459e0189166a5c34d1c97041a9a3a606a298cc6a5263108962aa82249f4b157c7d254658c4651925c4c78917114fbe0e493eea79700b49e553e3876a4f8a974c4eb25d11bf616e86fca8d31194a345477806e065aa00c03928012f762af8bdca1e7027487952b1812e4ac2941c0f7250551c62b39470a8eb1b548c6544781ba511aa06c4e928194f7606a93dca7c3172c9f05187807e461a9a2c62326894cd616f9334a57b0bc495e529b82f64a6aa39c18723251f5e0c787d68f471b2c3d15471807e0ce2a37c06b28db168c0ea546b86fe119c19d54698ac60dfc19d546789520e9aa32c5570aaa444c014835f090d518e05680c8a5ef18ac97b54618ae215cc35a533183024cc2a2fc61f04d1517603a80712249516e0108013025e024aa2cc0ff097d515e0c18526a8ab09341288d54a8a71aac35285ff241536ce6d9837d06ee41926d9cdb306de36a2a28c16302b604f2a27c57906cd513635986ab0a22037c243944b80a605d287cd0f91236100c4895449a892103c204891ca8932534205891aa88f06ac1415445a88a3a6c11d8e84a88b094c11e8f14a887510c12082591fdd510e77082431d313a5674a824304823b3a74ace9504b23f82a18d06b04863f328b3c1bf22ce01725c4cb891719413e955822ea08b124ca18503da07a0f2c1da904ea07b41141dc903ca88314142848b32a87f087412e543d9dba3d8412c90cca877173c2ac54398d4a448a97fc18925fd50de03f84b1074d50d634e86a50cf550ce0bd8116a8631b0c85e4ae1875e0f54570542f88ee4d6a4fbc9f7092627e2a16c5f30c2126964d289a2a8571e3c3ec542980020ceaa13c1d923b527ce20089f2a84b1d7438554138a22144ca0951b5a36a075aa11c0b10191508613689bea83f1c1c0cb541d831e07d43eb541b8de21d7aa0cc26d0455505e11682d0a82b00840645137809644da9ffc50d0a1e4ffa96ac3d506a5022e19e92d50115504e5ec921d17dd504696a8338a70b1444289938506c9503e615921d19655036286850f09a6137c57a540b8be65026058822ea80f143c289919a86a7013c2b78352a80b1d941cb5403a40a18e21ccc3b50b421e1437087650e9e0e6400187e4a7d705bc0b093eb01d150061db833ca7ff04dc27d43a98a1e144c04085af07514ff62f9822ea7f7143c28983a30742004429f8346a353144428791a8a7f300fc943833ca7ef05bc0b080eea7eb127c3cc874a8def05bc0b080e88ddb1bdc37653f385f61a02994c643265245ea9f8c1470a3d4fbe01693eda2ce019a9f5c5110a1e4fa28f4c5f123d14fa60598444a3530cbc8d449a5934a132c4d053e78caa041c16753e58a5e0cea9f1c5a11787157c5e1525b80b2496a9f0c41b07ed4f7e9028634a7bb0a8414153db809e0682696c1bd1a594f662bb93bea7af1cd41594d2f9a5e090c1228d2a9a5f34bc12c8d42a7ab15d41b353d38c9212ea9e8c549036d4f3e2d783a6a79b0bec0f853cb879202329bac5a1077a0e5c9ba85b8a79301b41de8086a78f13e428093c581fe130a9e1c2b7045d0e5e03685a1072d4f0603683bd01153c661228f18a77f09b40db53b98c9619f21cbc3bd072d4ede136822ca763035c24153a5879e0ce2993c62b264d4e8629f853d07be0d9c9c4c0190749447603685a1077a44741cb5187806e00c468e514183be04141644c8386160c1c0dd82a49713159c01f8b8504762e245f18ba119062e72684c567007e065a641cc830ace00fc9de8b489907117c3858751067a0f2c5d34be386120c1c09b8be2985f17c4609c4a923d52fee362831317ef2edc31a4437815610da5f6c309060e04e45f1c67905f910de2f5843697bb0ed42d085bc976f1d143f14bb18f122f745f68bb7176208f45f14bb78f122f9c5be8bed17c62f74185830718022edc5fb821d05aa28b25fbcbe718022edc18488e0976f0104227845f17f6301c0598bb697db2f9c5be8bed181a157c6008b491686318c025837f03864e225f6cbed17f60c2418393a5180e04e417e8679182611c45d880b321cd2fb62278c0097b714fc9d04bb7826a03225bcc05b0051) (ReplayFast.packedGroup 6 0x370483c856106e62de61da93908293187c0a4497985aa0b84171897895ab064c0f545518712154253dc56127d915462a886b30d4a1ac434e94610bb2154c88880e901de02b40e68b788f231e4453d4ad1852e28e23c8c79115a11b2636286c915a95346ac19585092a123c53a4a919546124454e4a498d8a0a1cab587410fba550431c861d14912a2e54594d11522100454454d1880e103454049b3850e26ca50cc17b29a126ce1708a1892df25bc10689b292d725ac4d755938d661a94358869d28c2554429f85d892d708344b555818ebe1bc4032557da2fe1e8c2628741286a1f74abe538f89da136457a52cb8abe4e3a088c17905c255ac9648110954f05e417092cb2ad52866a548a19154d15462a5855096731acc35286b10d3a5602553cb3929522a9a9f8c5a7074928661068a208f23083450c47718c3a1dc23b9c17d0ee51dc61a583db0ee21db43c887ad27e2524aac8c07300e205d2ac7c89f07fe2272ac6c00f0022028aac5c8a30806227aac4c0b9057208a2a7dc05306cd11ee30e834b29f611eaac3c0b322c1552e27189e8a92f281c2488a008f2b12540a4d28d2a960524a4b8794a89b1a7435592b9289a14a2ac2ca7d091a2a5aac1ca9d14ee126c54a544d8af25132ac0d1e7037154560bd9514aa6b187c14686c30b9623c435288ed093a100ca9a524d89324932a9ac8f30c1654d43f08634aaff08bc142557d8c0218da9a0ca31268155ee85e861f119d55e699682aeaaef0d2493e41158c7e136407a8114aaeb184c86e411389c6044a982c1930322065498255738d56511c8a280e1289e4b9424455718bc244b2ab7cd5b03923be2a53c579294d1dce201834b0a3e1dcc93e556d8c3e552aa83c1870a5a17242e5869d0d564ae4294944daa0e5132ab5c17905c20c4aab4c191039d559e0e48d5ca9df0a5ca7755658a92153c2ec4115822a1fbe3f791d8aab71acc35286b10d56482c8d28193032a556aab1c28104fe03740da555baab60a12ab0c159063954a627595288fe31ae43f8555f8a364bd43d8868d0fba18c23f8c17b0fe115462a885d8aabb03cc16d91c0aab7058c168555987ca121aaabc191032a09faaaad2050c6d1fc617387f0a32f46ec89e47f189ca181c8cb851a8f431e843f855538ae2164aaa8c5710b2150ee2e9943aaa9f1ae430286349c6341447189046aa9b3b0c76683731a75552e0679492aa9340cc80583cf1c491a263ee86890c0242f2a7ec28929f9551e972932693eb27d43ec5545890a120406f8366aa870cbc1958480a5cb065419785fd0ab11eae14e92e5034a1eaaaa0c2911e7d1a2631080cf0d4a1aac3c8872d0d1154fe12b8f70aa7b091478a40f78c8603dc252468988f24bac216821b0bfd18ee2f886148c6f18ec3448636aa7719e43095539830e14b2a26c36306ce48c400d944d02420322a98c6bd2a6154de06b94d4aa6b1ed43ba851724064abc263887f071e548447b53df82f621fa926c6c30c16136c9ef47e789c20b8c92687e6aa0305f41709500aa671f74319553189c2145aa97c60b0c0e27f28cbc7b10f5e1f743e686350d1a476228cd1970a3154b61e88e3aaa13121ca84848095af2b5c3058ac6a56f182c5805283a5064adc958552b8986058c244528d819e4a32a94c6672a4f1fbc08a476f8f9a1dba946c34b0c424a329efd3df0a2d549630f948caa471374479552189ea4972a8fd2f30c694c7e98f891eaa3b22d41ff88bcaa37141c99442658e520992158c0210036028a132c73304ca07d41585519831214b2a8bc0e10509545617394d08cd71b0c303866aaa27033c23c466b89ca4a6c173866aa6530c0c9945443a88654467b28e81286709147895197a32e50caa61c11b2985543e38993daaa1b1af426e851aa51b4a341ed550b89ca0b948bf550981b61122a83c00f06cd541626084bb02064782a80c4e32a01540e3659501a49a1e8a979c7cd0fb53a5632192f29cfb3a5473e54ff89e21302a7ec2e1295153ee0a983daa9f31274a7bc403295153d601f833ca13b42746e254838d8e520c28f54f3817205d28d8d1b10e7d387e87e8e291c360ed470f54f18ad215ac6d753ed80624fb2a77c2e122fd53b6026805ca9d742641b99078a9d30ed43f2537d807e0ed49be819685070384141476187b61db43b04bb997721c12a73c5a3000e16e29c8c03f2721307e60f8708800f1f043e5911f0e1a001c0cb509da0fa0dcc84e53db8ade4f6aa72c0fd045a0b32a71d0071b060dcc809541f8e3a507aa70c17905ca1f9aa6fd3250891537601b8b812725536e01b808917032e040cb4db59a5e373c6da83711b5934be697906906f2422a697c37306fe429208dcd2f1a7e09046bc41198232051408d54d987f644b2a6bc6072536481431952138186484a70bc2431c2d53561a48486a9a70a7c11554d189ca4a6c8cb811a8dfb1af437e54cfa43a468c0ff54cd86ce02740ff54cba98e01642eb944e9e1f000419c4a05851a23124fac729265d27b64fa89ed1409350602a81b68383072c0e08d409cfb3d4c73e82451e1d53268dd82849e933d246fd83b71eb15206a408f49078637ea549ca9329920e041bd8d48a9933d041bf8d4c9527353c7af837d1e892a2e5458aa107fe2a4a7b9c10705a102360468f591e920ecc7b949ed87fe27b2a63c059036953168d38066a95b)))) (q (q (ReplayFast.packedGroup 6 0x10ac2a8867d05a60becabe887f11f623140bd840f2a4915468b5896b0d12154447d88ff081e4cfa2a8c6890aa2187ca4650f9a0462c6e58d90f91201252647e89492b0555b6488895111ae24bc201861f05223cfa32dc7030cb618c2a46c6890cc225ac8b5817d28925232a5fc61f052252faa7bc5710b16171c2e59572a92b287436e8590a62723142a8c55111a5498e303860b12713cfe36294949293243c460894f125a4c4c48f817d0d96147ca7b87ad05a60b8c3b68957256246244a4487b8d8a498c79f81790fc22204444888510f61e4cab6533bab064cecabe88d12b7e222aa7cc2e305c2224299dd33b2b26566c440888b29f22212acdc1792a1652fc30f88d0ab2724bcac98950a677572499d82e32b27244446b8891080653f2ac1c8fd111e23544a7931329f94cee44282e5125d498e36295b3176e3cfa74ac1590a55198636286c111f5197641a820d1025154610688aa86bf142499d421f8ae206ec34e821f01220d7c2c7858b0bc2171c2e5834524be1544524910f2b051546359836329f605fc918811d0f0d0d7e34e821f2662023c2b8855106be48ec3738e9524bd0d7e34e93310d1243d48b58a1d09260d7cadd45518d3a087c998868921ea023c0488287054205fc330835f0a3645ac91d925f026a106493185508a371a7499895bb0c3a146c47d88ef081a154e92688f286bf05fc35592b925be48c41af8553251d146e0be82ff0d86141434e93310d4a170479f95bb0fc21f6430e87b5297e1c0c28d82d3098a19743409191918608344aa4661843e05fc34e933121ea023c04885710b2219842a2923b222204d407446618d3a087c99886609d2b106409c85d90b5207a21a9c373214d087e34e8353043e1784a52421f8546087a5bcc419294922ee95c83e52259087e10f868906a60a1c2b886a50d3a170435586e70542061c8f6912d071210649dd92b90bb25594116935f0b5247340f482d105fa13c452586c5117624d4247893e949723cc24788f49177083487d88ab11723a5445d46e78d121a74355959312d612540c3912d07ca4ae4add421f8d120d4c0e682870ae206ec34e86ab0542061c896875727765734acd836d07121064acf92b90bb24644ab28a4b0b3616a45bc822d0c3a07a47d682d300ca1ba4377911f2b82087c47d95b91119087e191820d118a204447788f10b660d349f686e7043e3c52acdc69d030e44b49dd87570ae2564cacc859112d60f942a0822d2b35573e47d888d2b8f05e4ae3559ba776439cacd55cd915e21e445595bf82f2187cae3496b91da25ac48655bb949622e2ad0c40d11dd0d4e1a982a31492163cac0c68921da45aeadf894ca1db12647cdc8b711e6083449a4a4b91ea083449f4a499492292c485849b1265292e24e849912092926487894f092e24da50ec689143a253424e890c943b56fc24e88ed12d708344584689a1da254a1a9c2a32b76163c2c6836d039a0a1c2b881bb0d5643d44b5838707160a8495c8a1d26221a242ec91910b5207a416983530bba292c4a688fb02fa52fa1a9d0a506a60f5485c468987a60d4c2ee8aa112de20d4469893f0e821a24a1d43539f3642946e7804b2b020d4a50ed0c71ebe370401885611f5a45aa4b5d5bb0b1e0db40e682870ae206ec35582a112d629242ec91910b5228740f4895305a6253447d88d302fa5682524c38d05420db414381bb06b20fac50e895314962a8431c87e30e8a25be47d956b111925ae150858f050e0fec1c492b912de572c4b58a4911f1572e3618f3f0fc21ed428f93df82fa4f7a79fc6391e7e26ce30e88ce92df25bc4d988fcab770a8c2b881bb2b761982ae4c2e11115571e17094beab7f22f410688f8a1db43b447e55bb8b1617842e385cb22be44e488783672b07560c4bf8b1b1201287650e95beab43187ca5f4a1dab8e1e4683c90c7076a42aa330c5710376564cacb95990b2210ac2ad8661121a0f4cadd4661839a0a1c0dd86610f2256fc20695a08cc30f4c50e897f15260fac33055bfab7e571e2ee959e804700540118092ab8b109c1c655c386b6016aae0cf8f212a50747d455bfa0f2431c7af855f2721457e007915eab7b4eec11755bb92fe2a4c1f594490cc154ae35286ab2a5514660798518ab7305e4a5f54bd8d661ac4355828502ea53cca5e4a4f85b6293aa79c6b30d6202d4a79533b8c3a181c9a787d926754fce352869d09ee4fcaadbc1df010556d603e8db28aa715342a985d8ab671b1418955b19fde08ec7b255af9e663f141219054a1bf16d486f55ad876e3b1a78ccf191d0d565695f95951b6556ae2f9822c95431b0c3628aa0ab53090c74e54bf8d8a52faad3c6a503ca0b346d9559f9ede422c2b3959eab4b1584ad1c04d270d56866e090c71ebe408c2b09137039a3e4a5bccd4f1b76373c6d4856116f14df602a8b389f5b01340258f8e8cc3370483c90c72156432401885a1076a4df40cb806f0e123eb438a81e50cc2414a50ec40f081628741068a88ab3f373c7b791371f35292e30e861f1495428e36e95509b9b42246e68373214556766978dceab37528473e94c306e653ae84682431fa936ce2d481e292ff36cca758dc092d725ac4bf55998ad25542acbc56b2aa149a60089268ab2b008411755858af20d8a4c0c01d0032003c0d580d900b525be4b78980ab073d7c86390992156) (ReplayFast.packedGroup 6 0x1a749358a050a320d7c0aa85cb0232292445e94d70b9624a436285c10d5607c4177888b2ad61d0c3ba94d524f929263f4869d24d6281428c835f02aa172ca5982d305de535c3d187430eea1ed40be86c50b961704355851d090e0d2487d88c324fa24ba3f4c69d24d6281428c81550b961fa447f88f911ea181c24990450fc21ed4a6b953111dd1fa634e926b140a146436287e912a224f4303861d29660bbc445957b2ad51fa634e926b0a32281408c817d0fd207c416982ef2b6652a43a184930f6a250c94d88888fd305542e594d68a3305542e581190d3a49ac3558519050e557c502476d8d86124ca4290448d2f190434b440389261db21afc69d24d6035c06a87e9149628149be8155023207c416982fd039e035406b85cb0d3a49ac08c85c101c65144262858f1492100c362956d22fe24f4485835f11c9292e4a7895711fa23a44a088d502fa4d2a3f4c0d5291a0a1c06a80d702aa172c34e926b023217040f882d305de163c524933b08051c8e1b98e3a8107058c0b58083222115c62d383e1074105563f481870d3a49ac08c85c10ae2394439193f30aa20b74320815501aa25be39c81ea82ab1a243308a052626087434b815502a21c9e99f945e8e471a7493585711ca21fa40c3930d27023e6c27485d901861a2430582db01e62814989861f287e087439387230dfe1ca48e0814704d115c63f481190fce54942b847e7830e176615091028ae31a7493586890aa2181c08c8ad521ea551c98686610fd22814abe896f2ad63e6c30980c30d3a49ac0f881eb0b520af42b887e7207115c634e926b030e1acc3588a4b02ea560c2b885d8ab07061c34e83e92259292e06b80e314963baaabec6892626187c50285510c0e1984abdd5330e811ce635986b10b52078cada807902e91a5e180861f051a087434b87310e7255cea2f9571829a0acaaa3c6a50d621aac0bf80fd05de4c6c09d82cd03be031c062928f2222551c98e555fa4e643b60f582b703e11fa634e926b22d6046487687e90aa24f3434e926b0d12394498682db01e6484c7cd5523818203b23f4c69d24d639448b5868905ba1904aaf87e90d3a49ac72895230d8614142e086ab269e187430f95bb2626465c93955238c820b7436185050d3a49ac2e082a12626187c9a787e98fd2548c8ec555f8d3a49ac728864105ba05f48398f9aa1db1a7493590f502322b5435986a50d621aaca9a855121da05fc07e82ef263604ec16681df018e0314888928f02ea551e028809f27ba559411650ed8d12181c8b586c327be4c3427282e72abe1a248b590ed093223ca876c4e521da53baa9ac1192a4b0bc40f8530da61a223287dc4e509c2220a839c6050932137497a4e51a1f6239a3f9ce5120e61fcc1e883cd20e95456279923aaa030b7452854f790460ffc40f45198a32253aa6bc58f163552ce08c81f0a36313b48d84bb7976e18daa41c34b092a520c85e5495976e52e2a45c6ab0909520ea59927ca7af1394173929b0f5e1f348ec868d0d7a535a9a0d1bb264d068e02781a2a61b4c3443f50fba1f6236299fd3d70e55476e9a09292a3234e5c0f450f980ea07a24c1c2db05ba260a43ec2e105aa21f23cac6c511ae24bc4a189110c3e1e52851c4f324b904561738114902b04e491d481184a63b823f3c5b511dd1eee0be851e8edb222447a9501122d182636186a502fa147c3d887dd0c1247e4300957b0c691826361817d0a3e1ee43a292a726a20b54475460389be53ba2a8d19111fd146ead088fa8a33145447e8957123e4c7c0be86cb0fcd0d36365950082331a749358118843f1b0c30e8493291504662a8858f0d1243d42c6821f0ae2021435586610a36281414b9557288e03549398f3f11f622bc8b5933f10fe0464add91d1214603b48e492e5237623c406085a923b6101c87c41198ae2124c30e8297102a20443559557010a17040bd851928761564478859b0b52101c0f4851f29060b4c3d887ad0f5e1f743b691950c6249f495782510c12181c301834d02320ee43dd451982f6021411188ef11b2103427182db0a31146e2a8858f0d12087c28d921f1e7e52369be81ce8a3745ac355851b01ae474407680ef008202cc0bf80c8a1f3545447f451ba1ea1aacadd851b2aae511c06a90f9267f023c9479148a1f31984249861d0c721f8c3a287e10f6a573c99f887f02f643e428f533faad64c3610688788a3756ec249861d0a36572cae790f98bba40ca851c5cf06b2551a373c90f125a0ff448f45518dce154410f8f3f81aa487a50ec0bd08911dce278867a8ee336341b990108dcf087c2a886e70b9653dc2f085c11492100c3b982971439100e47e88ed115e23c447c88f5012e100c3618770943b172c87c4773921e2304496894f12821b2c3b946e7943a45acacc95970d12087c4b586e7052e23ec207842b1e7d3d1ea4f824f20fe427c1b98dc69e7f43241278a9292930bf40f446e78ae252522a8c69d0aa229240c3912d0bc21b9a2a8c69d0aa2061cab88a05043e428a2a8ca05043e15442c585e11291281679f8a0511f93cfe14b930c9293172c34e89491e7e23b446288af11e223e430f95350d86100c31c88ff0fc2548c7a34f3f8d3a172c4a485c72272443c58d901b204e401c1da891b1202232430f8f3e8aa31a242a8829714091546344866122d625acacc86a50d3a)) (q (ReplayFast.packedGroup 6 0x4a9a99dc28d2625297e9a68a5ea033473409e4353a11a0d4c6e847718ee24062106c899041a224a987d25b040a175cac240fb818e0314186921b02ea03ec94752a793f6183450542078322081a94dc2a12209297e53f82d514bd4a66268842f21a94a360e7927d8aee1642917c5490b21481e2468862a3831524a7d51bf86d2014c89151b1808a0d0a393c5ab074105160a381450e4d46963a0873d0e5a1cccab88268a32f0bdc94c51898b06162432247d5a32e4512070c0e125ee44f456594c88e77035414244d58b0a162c32244a78392372a0a7c3910b861aec2da84d50c7e177c3ea873b0eea129c0a783d8a2cf02a40538fd292b7256c4ed82df1381440e017946a959316a45644aa18d822a8287dc64929fd43d62e2927c9f2300cca344dcb8ac251da569c6492a410a0e315828295971604a634a398b4e51ea4dcc0db26890bce179930e90e33e444388ad309162b2a147c9b9051e28e4546428f851e0a6c5214a39852628aa46acdcb14720a4c14d8a288af715eca6548cf919e235251cca39051e29f2729c3e5289d38de71b8e5307820f241d78e349c4343d471083c10792386a710ce21079e401a87ad027201e0f0c7145075875e4012438cf91093221c27c8cac3158a124c55f4ee58b4e0e82729ce5307620f0c83a4e539c7e0eac7294e2fa1c23b04233844f1dc91e9e3d3874c93e7135c2718b2093db01fc25b810893cf27b44f3840d13e51f0e3bc87c30b7538062bd81b29b9727444f18291136d2fde1db9390959315ec71749b993de274c14889b893cf27ac20389e694b70f241d78e4e949311ac19e4a1d889e3daa4ffd18f07560f046de496f8af606d2474cf63076a3d5221bc399086d238e378805e91bf0f049654871891e2b22429c04b22cd103e4388409081e214a438c851081621c246ac9e313c2124c4ef48cfa92e125424e89fe9197278c4ee849913c122ee22784651b9522d63ef80332989223e026804b1c012226026804b1f2122162fe8a1c90fb00ec69a487b8abe46aa3cac4cd15d11b9e07a80f314b51b2e99284448d2f1aac2bc95452b0919a62b393908bb3187c133451986560ca41c644a583b203f417782ce88f3076417881e8880718fc07a84d909490d7ea93866882ab02cc2ff414da53646fc9494149830e1a7435588ba82330b8c8d8956a8197032c0c385d902aa0464065858f2a0e1a74935835f0b9628140a488d911e2231447a88ed043a187c067849525d648bca4941498b96170420193f310fa053423c89071262245c305849b07fa052223cc47910f5053636288df116a249446589031246087430e84950c16053431a44038d8a172c2e084030a161a5c4a188e30a32233a34bc1870d3a53642e085cb0d8a100c93184790c3a142c36282ff0c6a1f843ec87930eea1c0c23d89110c82236a201c92f11be2494a5d88ca823304643558a4906be54d406581550d3a49ac08c8a050b1e541c2e5869d24d6100c47f88f1118a23d4476861f019e1254a49942b2971100e0c3869d29b2163ca8385cb0b82100c4b785c10b9653e43ca8607029211e4483849b126111e6247849512090526362814908f2233c444861f17ee55aa23cc6c5290642f444090f50fc5052636288ab1172052445844038d8a0bfc49789251196240c30385090c3a033c24a90bd0fc21f643f187930e061d1423c863f2ad610b4493888509e64cda1afc1550b9624b446080970196541c4a0858f121e235437385c1251a123449b40cb82320d7c06580d521f6440c0aa85c724d20a843559273288e4f7434e926b0d661a9435886cb080620cc47c88e5111657248c491a50d8a0a5c0bc85f3062619ec3a184c50dfe557449944038d96032c06a90fb02320d7c881869d24d6100c46c887f01e60b6c90988f288071b2c0aa85cb0196035435582a124e643ec8dd913d02320d7c881869d24d61a5c14b94d727be1b0c20192a68d97032c15086ab24e6511c06a93dd06be05542e585c70d3a49ac08c86b30d4a1ac441d894f11fa4c7c87686cb02fa49a488188e9111e46248d285f30cf6131428e87af232a557449b518995aa1504aca81eaa20705fc17d9102a2ff1c94a1f51038e7207b22a9c2fb2311032e87d81550b96046456a869d24d6170450291030aa620cc49488f9117a2344472850b0d8a187c10e82d526522514065858b241624cc305814d0c6a123c49e843b2915053630f86c50fb209ac394873303ea517c0a682ae8197187c34e926b11f21b1406580d728be24f439487d912661826305848f0c69154e881869d24d628140aa85cb0c12535c34e926b118a187c2a988ee8c13440c34e926b140a43ec0aa85cb0232535c0be86c30b961704355917f0c121a5c18994a90e8612643ba8487116e55dc491469785a621f434b81eca2ff035c304c60909261264498460982fa182416992a6a2071a749358a0521f605542e585c10d56253c49688c111fa23a446a931f012e1b2c0be821d05aa0c4c3a087430e5a1dd497583db2a6e250287dd53506bd43d63a2956a9497481c28f496f85de07c234bc17f0e711466171869686bf146408c835f0d3a49ac0f882fd02fe25ba132c73d0e6655c4132451982321aac28c8a498542557a3f4c2b703d5146628c81550b961a749358119140a1fa447c94d70d3a49ac47f81f105de4f5c43f47e98fd2) (q (ReplayFast.packedGroup 6 0x20b44a24b15890612040b586ab07ed2c1628385050a122cac35591d0905b20b449dc5070a1224ea416c82d23a20fec34d94a4928f4b24189482d8a1220b4283893a905b0fec59a882d0e8e142c283894706b22c1458a83fb166a375e36794a4928f061c896869b0d3a1b3c2438dd72a5d20b659a8507105a1b4c205482d966a54dc1fd83350a0e44b4205815f128e172c89183f70a06446419785070a1220b449d847d06c2460c35a49478a16141c493440b9212102c4a3553787f6057489686d32a6d54be28585072a5e2c12a9bc5072a6e2424283840b88162462a9bc507128d54d628295318a0e251259ac5050a0e2c843a385070a0a182c59a52e782d6122225dc4bb097a1a949735279820e49e274ac6cf1d2954be285850716293a562788e9521f55496a9583f0aa4319343288558aa0701349ee937706a153fe2b19524a9f31424282893c909b250c3028940881f103c42654cb8b6a327aa63c5730c4615629e1c6cd0bc92c5658a8605162d4e4e1e283c9068e010c5d14bb580862ed292ccbbb18ab09645f440038a16141c00147c388c232623d2cbcb08d233da3bfc46108de2f222d2c3c717510e6e01c874b0ec60ce2037c50b0a0e01bc2d2839a8eef0e4c3d294ba8827221462a43358ad60cd2208c4f328ad0cd63a383350f86104464f83c9075e2e3c646925917d110463e183350e8e53142858505193e104c3bf87770bba104292cc0772a0653fc049477f8a7e44843c08393191a4d9ca658c9488270cd45c783350e8e53142a0850b0a0a104c3bf86fb17d200dc12c939304aa090c5dd8c3518da312405893c2a373183488e47c3866a1d1ca628c9f19320f1432f850b0a0a17743e184108ef3168c92c4395878a327a001c7590eaa1d943a4839500060ce23a5c50b0a0e53e219ac747298a15048dc8749066a44843a58b71168a0f041c9803f0ef62d7c5b284a923d609645a0474b8e961de42ad850b0a0a00cca9294c70782104a8dcc55b2a5e00cc3ef952523725482a97cb71168a00fc8dc43358e9e1ea419a8b7116d60f0423594ba866b0cd4a93c46508d633da19ac55b2a4e0f0419a55278ab600cca9294c7981e5484a6354bb8a0e1414a5d5521877e5482a92c4592a4954861e183ab2a41549619d91ff27b9548629f8d051752332c9b38ceca7bb141c28485e908610cd6285850508264f7419a5503826a04e45dd825718d953fe02094d784b22eeaa65c5e90a0e142421894c988a2325aa62d4c5192e0e045ad54c586fa0dec5b3477b8a0e142422c85e90ef61f92a5dc65f09dd1dee8ff84308e8f52ec3a3877b298a32925e9c49f009a1e5c3aa83508ef753245e9877b19e233fc634c5090a0a114c24f94f10f021e5a3bdc7470ef614fc68883c9078a0ebc5d78d0b26ce33423bdc77b21d22eba3bdd4cb0e8f2dd4a5d850b0a0a104c3a38c6929761dfc37881cb00010e4e28585070b420e4a3a3d4c917a62dd401794bb0a1614143a381bb039a30c4025841300c21bc43bf4747a976142c28287470eb21dec209474796ea1d1c65294bb0a161424a6b8747194a15aca5d850918ce1654618857522de32da3a3ccff297653245e985090a0a119c9fa8746a9f301b41ca4337807a116c19b91ff29e3141c28480a908651e9689087a4a9af0e1ca6b54bba9762dd2a64d4c926da3292a6bccb729ab01341a854cb8792344260cc0411831532660a8b7529765314a63c50b0a0a51c49ee8412a98b0f0468854bb870233faa5cc6d1063552ce2568449088a525e31192b8a77b159c9de5493805a0182a46c6c70a39522e0be9502a79f02049e7458180b21602a3dc1870a4d43c687881b89c2b51ec12c82431d2537e66fc82431c2916062c08366a90b189c2435483a9860de473e547b9cf60914786546b8a8e14fc2ca5451a55608aa10bd263126d06268de82f7042e0624a28893928d3182c4ab54518c1a181c49b4ad795ae50fe3068607158950ae6ba8d7106e235ba9f9d3f310ca182c43a53f38c1a181c4314eed9dda3b1c1d98ed6a5e702bc10983a4a23317e42fa86b4a1c7188c35a85f9091128c6577860715d9085e2e6850d0daa0c1c9eb8c22842702648924189831214b410b86d50bb6459420e941f2152084c7bb8dd503e6176c187856727e5084e0f9830f21261d5ca158e71009a00b47bb81c904261c84377805c842f28c436a9165083a107c18f85cd03e6176c187943f22323d2c979875722e602bc6fe90e31eb64f2410b871d0de950fe36a8a3122ca107c0f985db061e15849f9942ba9e20d046d753f380624fca518c6d522ca10740c48a310a51507e9ea857529f6016489853f38392507c1094a31a7e61b548b2841f237a0c7c17b9295266228c2979cc67040128c60f581d1015e395426282d32856237426282d3050e28c44c28997132a126c320863725e64762518c91f098a0b4c49086b90c824a4c5188666a8572bbc4c78a6115da19049498a3123b14fce8de831f0b9a0624a2e813903ca024c10080410b7e03a29eec77b0e994f5e2f785ed0d69319e0e6920c98cb319c6328174a6fb06ec2cb534da05640d422c900a81c318ac07051df86b2477c6ebc16b07ed11061cf83f880cf375c1228dea80cb1104261400180ce0004032534b86da4a244bf420d841a22929a2c3632b0a4cfe2be86b4a51b4a342cb52a7aa5e) (ReplayFast.packedGroup 6 0x14d488f81d494d32ee40cb49a9851a087430f86410d72181c4d487d90c65291e0c380e8828b0a3410e814493531ca439995728e6f087499a80c322fe1cda491cacb014216023d2c4e502f64bd22eac0ff030613cc09f4525861a175435a43ef9a2e34a41218d14872b15d41b14361897615b4293815926b2149219ac3fb0f4a0e543d283fb1bae0fbc19a8a470a0e142c1b085091612490428184fe87df26a41b0850b0a0e2b74491919b07dd291e1fd947b0f4926a61fd87a5072b0e5425dc6cf0975149625f86990a491e961b083350a1614242828b0b01ae1e94242892d8bda308a3d2cc2506690fbe3d283ef193d21b617a92a890bb01ec1d247a587920f045c7450381ae48a2205c0ff02fe04f21b0c7a506c221741fd882d0a06141420594491215102e1b0840b066a1b34307485da9f2140e1b086cf0729102e1b0885d0dae1b3c28183350be61a6c30086910a0e052c345850907f6102c5988a9b165e51ec262886d10ce0a1c1489273148d21b6283850905a60b9416c89a721fe29a2433c667252256ca42ec5052a62140e19a85f106c21a7434c869b0a1214141fd885d0a0612fca2c816310ce21b4242925f163a26a42748ce908a6113c5e59241193121b643383610d320cd42f88503097e058c34d85090a0a1214578486786c20fec34c83350be2140c25f81590a4d21761f88b352245140e1b083350ce6184a205c361066a17c41f5c69b23a10d8619a83fb0816219c1b085f10bda0fac28191830909140e19a85f10a062c1458743eb866a0d842f888670a060fec58783eb16290d8619a856907f6219c4968a6b08160d84281850510ba21b2535c32f065a0caca92486da8762134a1c95210ab20e74891817110da1ad2496c40b06c2141c2828b2090cf102c1b085090a0a2c7225dc4f10a490d861fd94a506c20e56309833486c3141c282850906c22cac19a850307f619241ca84bb09ea2bc4535892d10ce448c1f88171166a4f5c8f0801327760d1c71b48678a1214142838b2b15e224b427a89a9066a1924433886907f650ec2f884c30186040c964935f248238da535c3350ad2141c282850906c22cac19a8395097612c457884f5135219249c992c924824c2c1668a6b05b631b41e08c7ea727141c282850906c22cac1ca84bb09ea030c4d452c9866a2f3c1e483c116f616969b08bba8977141c28285091656192434043958a0e14142848b2b0c920cd41fd867909762bc41ca856d24864e4c2d28d04897754142f884baa3bf140499b4b19820e1954166440f99da116c64f440b87f652921b0c3612a6a102c0ae94d886c3102c0ae83fb225a0d821f7c3c317510d8620583ef06c2477c1fd886d07e212a41ce862702e2140c19a93d70a0a103c2b48b18881f0cd420785450c29103e196833507f6103ca1c525f866a33dc1df83c7192e2e7c2b69242a3bf0fbc1fd840b06c22c54436c6a308fa2cd21b0c17102d6140c1fd86b510da0cac1b083350a0a20c42b4952090db122425a83f08e8f1f048a543ef881605ac35583ef090d103e2b68395872a32641e08d04872b0efc1ca440b866a103c20586ab0e8e17c48e847478d56550c19a87470ad250ea205c40f07f60fdc1ac850707f644d420547478a0e14141fd94a510d9174e2b68340881f0fec207912307ee0d643d283410e8e174a587d3d70be2477a3a3c40f07f61e943a3833507822c3a3a3c3fb07ee0d84891839d065a0cd42818505163220742ac874723bf17b40b684849677061c9634b19865a17c425485590a4a2142587c3f706b20d042818b3b27ae18523d2c5690669174e64f8cfb089e117c67684a91a09103e19a8569066a0fec3d285f10d56550c2e785d3081e1562496c3350ada248e4968ccb0756327a3d2c6ab162a12141f59182881f1aac1fd8015103a0d1c207925f225a008c0ad848707d638da207c5cb0d56141496f840e8e8f548435a91230c460e742ac443b870e0d0219ac43b07f6529419a850b12460cd421d86cf0e8e142c3d2492d875e0f0464647a5925e1814496433587f61e9419a882d8d3a1a6c8ef433587f60cd441687a50d36550c426843b0da61642426c5490a9a0d84a1c47a58a12250421d882d066a1d1c285850907f62c649648605109a149489684f102ba2c3c3d29122909b1d1c964843b0a121b3c42647a58f4a5312964c50912612c6621d882d0e8e14241fd869d0a4a13c4426893088772c64964843b06b2540c3a3860b288110ee1fd92c908760e32a81c43b25920fec1c68b1925921424282954488772c64964882d066a142428283fb2a6e540caa283290a12141458e843b10ba50e2a81d53725920db43a3850b0a120e1caaf8b6719ce540c657555f8a12141496495370e8e0e1c1b6850b2abe1e0c9ee8b6517a632b2aafc5090a0a4b24a9b836d0f32127aaa2c359163954dea9b8335105a2c6419492c907f65512aa3c69d07e155162848505106224f41ac843b287154de3a38335248a54da3d2c347008a1dfc3d284a92a6f54dc234845d19cd54de5e48451178954be3bf87a4a98b5314232846108a232642548c94a98b325c22c846b19ce12a467b4b198a1614143a38b070c162c62964c5052592242aa1cd43b07e20fdc1ce816b290a15623e1c7c3192d4b2619a83412989460e0b1816b2872130a59ac16507da130a416c5070a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x307c6e5405d92d20f3c6b7802d178e06ec78684a70e0a1c2c3c086ef086a002c02e4bc7978e48325f1c1b723ba01448924bc792d20f3c5e38d6e97af1c6c0ce4bc7879e25a47ea83c91fa20ef47e793a11e1a2f1c7e6496992d248225e3c37903922f1a4b4c96907920e2c9b68e98978f00dc8b48dca973b4e841ef8345001e00449bf836686ab00d4026837908ee2e7429b835511c7238c3af4b9d815200d40268477086a238c3c5497387be0d9a006c327009a11dc006878b086925c62b5834692d325a41e483411e2609641298fef2a763f124b4c3c907a23c5c12c8ff71fda0e2c2e947cb8be21f0625484488ef315a42b58fda8de7090c12a82591d2116f62de824104a63f2a2deceb904763a7a21bc2a30631045e07982df022d0c869a0914482e322a410788fe814f0ecc1dc908a800f05c467a8cf918020c8463b8007173a079461d80a703a62d243ab8cd5078a15840de81f50bba539a0b8c007173a0c8463b8139086d001e67c8c01006e001c5a48309061a06f46e587050e16447c37c819d18764e2c9e08cbe800f33e43bc8cf50d420c1c1908c770612042c17e8659014e074c5a486a90cf615b4600856102e22e740f28c3b03ea06f40039127248632fa0b8cc010ac21de41838309064231dc08582fd0de633d432c816d02e2057c0b3830b07a2043c2de8bc70f964be43868c531b9608d46418c648ef30c1c1908c770612042c17e867918b233f2379c309061a168c2d08c3b271632fa1a0c56b07160d0221bc30706120c8463b82fd0cf233f467c855d0cb2029c0e98b4903ca30ec60085a3037a07d400385b70bba1d5c66a4321886e0c845e3823d26f6314a251c979130625ca21bc321178e095c67e432198020c2418592f90476314a053c0a719f107b608580c8814f0c241858c5919fa029c5eb8c52814f30040f69353014e30ec01f8c5919fa157c0b6830902e2057c0b38307047608d463b8c6502662fb417e8c8319ea19640cb83cb0ef107b65ce8039079e029c61d855f086e042c0f68b4906120c1c17e86590db60c843e044379692306c3798321a23e06760fa946e814f029c63b823b1801029e1868309271632fc1da8c5919fa157c1908b49031a0c2c0f28b9d007201b421b8bc7014e2f8c251867919ea043c236896912e250040ce924697c7316467e830d06124e2c0f2843702be059ca9d813c89470c2418382fc886f32fc62c8cfd0d52059c5f184c119ea4d5467284a308aa10da62fc54f089131666008309061609641218bc725f2314a623c5490a821652436c51125650ae607982ae830306044364231857208c261fcb4903862d0a619c68d05650c6e36a831a98570bdca5c4c0b8a7a48ca5fbc2dd13512f9e050911929bd2f365e68e711c820f0472f4a319462183495b43c7878e0f1471f4bcd979a0f0c1e790ce979b424c1e4907e97132e245be46f587821bd25dcc13703e12e9670a8fdb04823b225c6c3c3079e3d8a5b6c44f08ca39925acd00b2056116c7524b3da33a0f241e08e3a94b72cf452d90ab077a396259ed0c71cd20ec485c4b358a8e14fc2c94b05960a4192598c54d0a8a164a595c5470a7e1642103c193040d2b8618686d30b9a1ad238ec56b0aea0e1c2ca41d396922d640e1804b0e3a1e246238c9d165630cc2d18ae117ce158401881970e0a447c38781d3043a067a38ecb4916622cac6198c9d15c251bc38b871d0e221c64377808516924f6c6438b3519162db41e48c9107be2d6459e804b00c208541b6914296db2cac6198c9d15c251bc38c86f918be021459e8086966b2cac6198c9d15c251bc38c86f9010a2cf49e44b2b96562d24598c1c316b12cae5958b8d061a0c249c58c8b193a2f9c6e58037165f3d5c3854b2b97ce079463580850f1208ec6234b1580620172570cb4903ea30ca37ac3310ff20f0c1df8e6c8db7168c2de4325931e2bbc2728aea8317302c1928c9b0752062c65943a98a22144c1c383948317062c1928c9b280e331c3ab8cdd1a0e0ea42898ae103160c9464d875719ba177468343a983160c9464d87570d621a7c2f243258316159c5b68b15064a143c289919b198e0ed4683432583924e420c5cb6d174a00dc0c585110a1e2cbc37a8d0d0aca0c9466383a9187e01ac0e481970e0a1c2c3a88b2b19360c8458a833b0db61164052844519d52cae01b81970e161be41d48c3f0a1e144c1d083a31a0e14fc00891b7068a0e2c66e4b0fa5ae1f7a192c6f51a1a15945d281c900da0c9459780370316065c59a87050e16326c36d86ef161e2f342b58bb900c11bd65d280370316143428981c9166232cc19185691656331c0368b3519361bd404383b119ba0e2c21146f5965e1bcc37a86db0dd62c3c0308bcd17730db48b94b2b87522cac61f94dd0ac2341a598c1c9165e00dc2888513243a30ac5988cc7075230fc0fa81a0966307245988c9b166b159c58a8bf6966301b401b856d1662021c37c870b094e341a598c3b1270a0e1466e4b2f8a22144c025804d281d2cae287851307420e8c683853f00220f241e78cdd2236326a58ac36d0a22144c1b9839519652c3e05480a718b246a46754b09881a5232582d0a708b2428254dc6dd206a40ac22c845d201649147524a6b8846062421245318086024a0eac56706fe4e420d0c06b14d614c429781a103a929ae0cb8a690e0a) (ReplayFast.packedGroup 6 0x37e473750d1865a0cbc9e950ab85ee07c2850c6d105da55848f1507381861834a94502b89e63e8a80dc5d706560cb405083f8a01315542a186169fdb4344844845921b53f4e195832f27613f3e24b849b10e53f2e05093989f4703fc9774f7b814243ba7abd0ff24493d2612a8f148bf317e42214ee99cba4bb2752c17f263937ce6f98f489d3f061436a829f23193a6e27589929197232c74d8a07093627e274dc49d092e27ea16cc2d920e53a662ee814c9d233d2c808824d1d9139b675b8f3904b2417a732ce6504aa16f2732ce651d1208fc73a4e65847a095c78d4e61a5da513c1024e15841622c2686d1bd08551c6638c88ee9a0f44642244cfd8da648ea67cc49d052e52a267ac2ef244d2576a85895c99d70414adb49c393862fdc4f24ce5a0f243242388eda9343132427184db13410afe2d682bf03c527a64f489f125d2257a66ec4e109b627f21aace1506a930ee2b38c3a99ab3bac74282431d35331e127824720b132fe34d918c9967083c4794c9d923e245424c891a99371a642ff46bd8d7a13948ed4c91826a515a63bd2ed27e231da645c20f1239321e25780bd817a44f2641c3b5203531de057820098d73d147b3845b1d09319617e81f098b317c42244c5385ea475a61dc03f250e0cea600cc01114d306e0bf80fb01d530064a9820f11f92fb697680ae94ab0b9c52a4a018932122c5004bd78da24ee25e3d00908a240425d2cec908c23b12541ca831dd211947784a8388ce11c486e498196da398422c8e6a92d30f0c01c8338925b12a427e48e3916e0824479475d80da021a0c6c54f03190d768d7835d117d1c6610488b28e2f2a2424c8a8286bb082447d40db86560d7406d8485087e1562388c5cd01951b8e87c81f08bcf453ca38414f8802053a29dc0d51a8112be315951686ab2e947a54323830a492a0e2c1e10ca60b420c6c1dd22a5029616e821d22f64cb4975405d92d20f3c786856112d20f3c6b7805d06da4fba035c45306a901764b483cf077a3f3c1e48fd100d63dec1e88fd700ba02942bb8e93010a0c8c0c68019010206d45e39124831b07140c644358b5612bc1d3418d879e25a402e8e9300d63dec1de8fcf064615dc0da818d064d10861ef8580838b25a41e7806b1ef6017474981c506470734786824d1f6d07161918969079e01ac7bd80591f9a0ef47e783d11fae01742bb8e9303660c9c25481c51fa50c9e9e7922107450c8e4b483cf00d63dec02c83bd1f9e0f447eb83c91fa20174052832d13020634a3583a6831b0f3c4b483bd1f9e0f447eb83c91fa201740358f7b014a3a4c0e98c4b09523f4c0c683df1f9a07167ea845306aa35ba0c6c4b1095e15dc05793f1084a108c89285e30a4643c435a827b02e90296749816b00a20f8c29c93d509523f347e98fd5090611dc229893080d70f3c4b481c51f9a013c193806b1f460ef47e783d11fae16bc04094671fa60f4c2b78f0d037a372c382875517da0d5a035c3cf079225a47e883bd1f9e0c9c1f083d3038a3f34027856f0646063402e8e93006a074c62583d11fae01ac21a85e3033a1c643ae86e306ae02948b384750952108221ac3cf12d207147e6819d03ea1c5c388937d27b5108688c844a864f0f3c4b481c51f9a25a41e783bd1f9e02bc7d1806b009e0c8c0c6805d1d2600d41e88fd7033a07d438c87170dc61c448b393db095206eca3583a0838b06344b483cf00ba3a4c01a83c91fa20f447eb83bd1f9e4da41ef93d51f46012400c806b074612a48b38fd3064e1b8c38c819c80bb0f3c4b483c91fa20ef47e7805d1ef610840e284351f9a0f7c9ea8019074514e603d83e3074510d64b483cf08423dec1e883cf12d23f5c1e48fd103a6312c7ea83bd1f9e14840e28571086a3f4c23b93cf1f4635bc1bc916f17ae1d7a0e2c969079e0f247e883d11fae3f54291852103a6312c1de8fcf095212bc2588fd30a720f7c1f181c48a730f3c4b48c4b03a63f4c7ea85391f9a013c23b8d6f005a0de4471916e838b3f3423b817501c635bc7db802d06f207148b7941b273914e6a30934527aa53ec06f817488430f3c4b483d11fae0ef47e78f7b084212a47e984af0bce0f247e8853907a60f7c1f18fcd0ade013c5f683570ebe1c6c386853b0b2e06ec6e58f0c8a7725a41e78f7b07a23f5c1de8fcf226206747d1938b059a0bbc17885008a730f3c1e4896908463f42210c18d079e0f244b48fd107a23f5c1de8fcf279e13e47d185a30a72178c33984211fb60f4c1ef855d1f9a15bc027853b1fa6304c393c5490a82164229dcfcd064617a429d453992d20f3c1de8fcf279e3e8c2d183d11fae13ec09b84f907923f442b8818d03a6312c21a8fd3064e14e435a866d0e4e3f6c1e983df0aba17a47e6856f009e14ee7ea853b08ee1b7c1ab45398d4624b433e4435a232304a02ec3cf12d20f247e881d318960f447eb83bd1f9e15dc02e8fd30952304c2b885412232178c2c8405d879e25a421a853900ba11d492d8fcd17db11dc7ea4779895e1c9a2f3c4b1024213ea29cc969079e14e42f387788a7315dc29c8590978f521c0f54539879e25a41de8fcf1896074c1e48fd10aee064419685e30bc214e42ac93d71fb6179e2288fd48a730f3c4b483bd1f9e02142d781ea886b0f3c4b485770a7214cc2f385e90ef23f6c78685950b22183c0dd85db0cb2)) (q (ReplayFast.packedGroup 6 0x113484347a189a613ac26f8b3686bb05ec0bc88f8841b0d74106476d898612f432485008c2f24d465988a08aab23bc645889c8a97158c19d432b8c420caa2a1c4df2ab9145e3618516885f192c17891f887af51f472a9077077a390216cc64102fa0b62197d03d20a2411c1d9905a865b18743d087f4865710bca89432982fa0a5c3b6402785c60a5c3d140258536542a00fc2df2429005e00f8fd31056005c2478826802f20ac1948027002e218c064802486530cac415402590d600942aa854306520cbc2478e2f10e647cc307432b90d600947d185550a860cbc30a8827091e21cc43791f310ea4fcc94c4025804a3f4c41b832b10d6217a195c0251fa620dc245848f10e500961959539107e0cac1eb8fd3106e009400b854b012640ac417832d108621243df8844865b3f4c40b88368657009441f801701260cac7e98837107e15542a18329065e04d4928860f102e38bc424432b909e185c7e98837107e15542a180250652005c195832d065e024c09a92510c1e38bc43088650b6a208c1c8883b10ad213e7e98837107e009400b8093205621bc247885a902f125490347bf865a0cbc2178391102e119c7694617907e15542a18329065e1efc09a92510c2e213a3dfc7bf107d20de42c883710d1216641f8329065e2db43df8135201238bc42c4b6d907e009400b9251012529a65e38465089e40ba4d4c17f23de04ea435c48b0926218a42ac37f1b21212e1a590f4908307c40f582e903c520fe7e7885506520cac1978841107e205c1de884b1c712106195832f1082208c1db8e6308ee391a42ac84f091e2152425c4771c65205e194832b065a0cbc40b483f879e0ed441f484186520cac197908508ee41a230bc6171c5d20fe195832d065e390c23b8e4c90772de420c9546906f216424c886a906749e427e482f90b61234425482386560cb419790b508ee425a40fcb6d1c721144720481b88a6119c8204817a0de11dc830480f83924e72405c63f0d7e199a403c62f1c3d05a60b486b49007260471d47478fae0ed488f87468873142428384388f77159c9fc46eb84aa094c77541a1a646068483883bd1c75196e8a38fba8a97009400b915483430ed437540a7806e068200fc329065a196c838801f0a96422c2d085430b22176c3dd81bb014e36a47a287ff806215849d381968f7f009400b80928f770ca432d8da90f7607247a247bb9082029e19583290f76196c19690712b3a0ef471d80a71b9a009400b8093027204d48218ec304a652822b7c56f14d1196e32d87bb803e206a383cf3503923662375c3cf1c9d1b5e2af86f28cb71b5c19583292942196c375851f0e0e0dcc6ae81a30e1e1c149de47078dd60cac7c7832d212a0ca4a5085670cb6007c2a1854b0b22176cace85a1076a4e9c9de46eb803e150c63386ea8de716841da85b88dd70ca419594a10ace196c19686f306e6072484a9015049a093c11a82471d9a429c7ee904d28160adc15386eb1f511bce194832b2942159c32d832d1b76361c0e3824d049e08d41238d3b1ba250ac6cc940b056e0a9c6b386eba36a065a36bc32b0652155412f8027045a528436b942b0a86090c30a8dd08daf0cac1b9855504be009c1168fdd0a86090c30a90a68cb700cc01f8d4e8b670a8411645198abe52c200fc5b30376146400f92190a3f3bec0de95668a3314642d9851f041e20da28fc3fb083e106c41d86d71066208c361851f0536500c3dd451f8d86141436b881f004a0ca400b832d003e205c40383050b8a060404987ff264605ec28f87b10f5a1f74381865b0c6218f441f860105ee47e22d9c6f306da0cac194881f0dd616cc38390651b5201349c38f448e0f15542a1832b065a0cbc1da8dbb216642540268be108b2185485d46eb86da0cac1948dcf214a422c026803300c21bac3838f6f0ace065a39bd14f06751bce401858f106d1b5e30d861d2a8620aa0d1c56f034516f6775845b21a51016351867c87af0cac19685cb083a0fc2175c2eb1ead0c0637985bc85f309d40db401f902e007c1eb421f830a0a7c06a8cbf0501007e00f8833237a0b4c18f82870dae4cc494a82f70ffe203c41f88270c1a1cdc14f880a803f007c2a5832b065e0be43ff817b060220dc20287bf107e30ac17b82872552057489881cd036e4c9c415821f10751efe20292950dfa203a202d01b29ed0c0641d86c7098a0be43ff817b2036208c203851d0f6a170c285832b065e4a544078301080a1efc30f861d10164c9c4154405865a0cbc31e86410c8620fc41786d105ee558426142f9a036208c28584c50aaa009c202880b060620ec361861f05f220dc2e184071fbe1eb4381863d1352203c17594e49fbf1b0c28b84931f9d26a6196832f0c7a190c9e2882e85f31b5417c910d244a26a441f440590760cac19793271056187424986c30f56200c80d882305323a7c41b84072806145a1ebc817080a3a7c40590f91076187c202818910661b0c80d88230a161554013832b065a0be486887ff105e133494e82d329220bb4407821d26523f7c1eb8fe4a1f3101436a9223107e20ec94a89a8a1df3dd41208ff693530b4c40589a9101d1016202901b06520cac97f95c49f9f3f4c4154405a0364bfc41388371046206c202883308523f3c26f84c70ffe3e8c4174fcf9f9e4312737c3b521591af616f86bc9bf3) (q (ReplayFast.packedGroup 6 0x3e443a986f117ca00c42888513075a307490e880f18e10eb6018804b037e018a11ec1cd27b105ce12a817317d620845a38f910ea61bc41bf8033075a504c02fc04d00bd05ce12a825726da2eca0b7d3eb17fe33cc12a8c7482c305bc0b086f7047e08f411d8c1701de15a48f48bb317fe301430a854f168e05cc5ec81cd2402176c60886b10d3e143c28985e506822fac1d0844f00664f8c5fa4173968e14348f48bff0ad205cc356450d8a1a144441e887106f22fba356c21b0d5a05bc0cc828505a61a7c0b0883882e7163c1518173089e49145f54173833205cc35882051f351bde414818b83161bda1d6c199009620c4031418b875a4ffc0c5482993f6317463d8be519022d5c2b080310392065c414870b039a1bbc60e804b00c60db41bc883d18e120a62868511105220ec5008a0693f70a1c9fb49918aea0daa4c7c477106a4ddc9ad485b83e207ac0f082fc8fff07243ff483d8a22144c1ca4839863a0a9241ac47722dd20c64188b47037a2d2a418c1c303922f62414c50d0a2220ec4fd4795892a2c72353c17d0926187460d43ad898a1a9c34f87950d020eb23cac79505f60eb2410cc7b180a0954680481d950e132c54743ad875a1434287881915ea2bf42688aea9033206426e84c715f1206657784cb15d1133626684e515f11e561d6850f10320eee1dd84df0f290eee4c884c7131d0eb640e83bb075a1d5c4108ccd07663282410c3cb0772323a1d6c3ad078a0ee465d43ad999a0eb467043bb90422eac1dd8ccc90430f441dc8b96903b143c289919b27f6207465083d1172120761e583cd17552066286850f1032268c4c984cf13552066286850f281a201457548138932480a406c5d70a260c345f3480999261792400cf1904b256a208cc2970c0e16d408c454595964bda132c569285902568b89278804720242a282650046106c2e585e51012099436a880101292026132858f1072099493d884905a6204c40c8ad5106233e4204881c865337b471582431c110ab612c8e8e84cb2cc4132883910920ab414e880905ee0ba441e8bf710190996ab48b30804720841328835004620741ff83fd106254e440c42658046216c40e402380462b547ab8849032a0644418881305de0bec406883d0c82099440484af105220e4303832884cb212416980950512087413287a29eaf0bd44244801900208244094ad580463d5c56a86d3102a21227abc84905ea0ab2785cc7301d13bee02b944a961313845844ee5874e16ac3404ed39e7609147854ecd813e00a2760c40d0699399614895b29cab0b440ba81f72479393e048808f189d393656583f50b012cbe1e086688a9b00c459784a68a8b15342a285949b9f373c845837d218d390e324867c84d71b1420382910c3e09aa389c3210b020a0a0a0c2fb0281068e38981a29c7700bc0314e2f8af24cfa60dc297292a4d4200bc0171835373600b92f0831b005c0c64dbb802e5482426c017109936c600b94c69b43005c95d44d5802e135207dc01701f5359e00b927e9abb005c8c44ce3802e4b3a041c0170105337e00b92be99b7005ca1d4cd7802e556a669c01728a532fe00b92e08353005c0d44cb9802e4a3a659c01723a532ae00b91329927005c9054c8b802e454a342c0170d09191600b864481b3005c06c4c73802e4442627c017222500a600b80288ab3005c2ac4c3f883220b45bc42698e821cf4396873304d1084e05783271dca084a033c0671bf930e632f85ba986707e40f54bf9877a0f3c7c34be1a25e0bf20b4c16702d1213e172884e8a8705ec2a147f588c21fd25e3c2f1253d2f061698e648deb0fec37a439b876e0e6a5cec03f277905260c38148973301d4ad342258aae08925b6d3b3187d08c605c823095c31b548b24323853e0c8a21dc56b0875040e2868ae080cb040c0324b61870a2e724ffc335178127de19a8c9293e70cd45b04983866a336a4bfc335189d24d619a8c3890eb0cd45fc4873866a2e62437c33519bd21ae19a8cb890d30cd46694865866a338a431c3351955217e19a8cd68d7f005c0f980952435046635f811888f7125423d4859866227fa0a4c1492899209614b95c6844b1894112480589d227ca3fec2d51305197604f95c2880f1b14aa04303a442533a156c65d01290aae7ec805d1c15098e26b928284c31b4ca524207866a31ca0abc52d09f9025604a8805040e21644318426812b201404a840710c620d204ac26110be20140ca819103264d1c8e381ff10021aac2e0869d0d4a20d404a8165260a0b4493586c7102605f440688090a0a098c0ab82ab107a0a24a4584dd10490aae17d87fd0512522c26f882482af0c0c0ca819103263f147d381571f01098e0c982d303d1098642c883082af0aac156826104c6055a431c1910326471a42fc8050322064c8e3885e90c31264a86485f83762cc2203c859100a081c41884071041216e2008820840f02842eb820690b320149a380230d3a48ec56a81932729008e0118ad490af417479b82431f91213e26c880a9093064c0f44269986609a2422c5d727e1210e41d88a6907f01dc8b1483ba41e27da2decec121c238bc2de482792fe208e413882306f60dc46d84837a2c648c2417c2e3132d20aea558092904f208c6d083751b49208e1bc838106fe418a40bc5a300663e923fac46508a2420a3dfc46108be) (ReplayFast.packedGroup 6 0x12122d8cc930b6129964ca8b010dfa29924cbc9971a3e0ed46934997879e0edc6de46098c3a182224ec5152642265a248c497093a12424adc97912b546be4a38b76932f0c9426e84df132d46a626a86b48c4f189c35a4bb78c0e12745db8026a34f53cc1144ef3a31235140e18ef2a33b1b3434046ad876a1ab2700c5cd1c0146260de81c9038e355a8c1c2bb04550e8e03f83a29abf16242ac4d51875e368a4dcc9b91abe06f46a8517f85762d2a8bdcd8703923c9a409c6c30c1655544095179963e308a8b7c64b23f145a632486b4a2cf1a9434050b58d4642d241dcb49107520e62a3854f0c5a20e22a2c545095d456622385bc97132e249a949a187762bd457584d313250eee4d083baa2ab45544af84db12c1455626f954aa2a72d4ca428558a29f188c8255149861205d24d6c04115a9131e26389ac86d7015c06b836aa21b443467150b3989e036455e4f3d98e600a405680ea86eb42cc1ba837b1e793efe1d28e36801b11440064e2d9c5a0ef47df4f579c861402567c4af0b024bda55ec5730c592976a4281b89437297450d8acf25062af2679cf5719e6093c770514786fe0de4a18514398ae0d541bf94c2a27f0614a3a51339fca49ca895c16b0b7e0812894d4c318ae0dfc1c083550eae510a893cfe50509348e0c2830722fa4724691511ba4ca44c288cc47d0d6916c62d885589dfb348c0e749b98392070c77e40dba8ca036c4dc51139402462a888d20d2665443602080eca1ff1b0431c487b8ac6159c43d8f768ca70b4432786528c2315a458f8610a1f3402477750f180ee0fe2871ce7d06aa530ca4e8e459cfa0d541b994c29a4715dc57c47239a461c8c72250b9876642e2870c1f9039d02f605e9144a1a315d4a42504b86121ad441c904aa1771abc0b68486a16b16c46d84dcf9b9e42d46d6837b1b8942d61bf838120f9429e35190a6a1673d141b78f4ea14f16c47f25097816a31ea7b9c6551ee542568a2925aa10f2cc48f0508597560da2841c021014541be58f86150a7a18b2834d39b0459379e3388de6a0b73f9435a50518d460aec1404f09861a0804892805120a1279602881b693c33cb478482451ced257646789d113ca25744f05055982203540fb8284a0a320ec0db504f84ea1ad2825c64f0ab1189e43686270ab133567ec82411d8d315e66a8c572a7a3dc2820c4711cd5233649c8937119a2fdc470503d82d6057407746538ca61562817c18515a940ae65c80ec9daf03ec0744de78cee1ad26f0d5ad1dad377e6ef8de7076a378280dc47108de4222804c46708d2118c8485001972e0d9a7f2c6290c4a15627efcee3298116ae2d586b49fa72a0c8454fcfa2e24ec2752c6b505a227ec3164d919d4a3f3c6c8836f1b1d3f3e1bb837d20753f26514828d14f93f1626a868088ff015c23f4fbb80f2028a7d4c0af1c6d3e9e05781a09f4721243668d5d0cf93e3e34c82cc85f315fc17c476d8eda13ea09fc16502ba04fa7c3c12f024605d27c0c1cd24013d5e6798e809e3305fc3c34ea1a00209647504efb816231ea769c6ef0001089e1138558990b321482a4ea5a09636541b9903e9d1f0fe42134e5584a23cea6d0cda102e9394e05880289c5f15b49ac4e098c8a19ea683cc732291340612682511ee133e634d86ab0bc933ce12682511ec9338645e820911f133368ac8c38997715842b28ef0970300dc5c0875c994f313c241475d806e1d7251bc291146d32867af90c904863faa647c8b111da082444d4c8584b23aba640c25920b131ee4fd822c98eb45b42b98594897312e40b44c719b761302163c2c703c520d623b80a90bd24de441a4c6f860e1b545004c5d8d6a19ec18482fc98af335412c82411fe9314608281010051312e1be81c9165d11fe23f92d0983b36641b9904c982f183424c84dd21b5304618580d502e9301606b801686030c047698e7897ff0adc8dd4bf588be127a5f7c6cf25092fae23e84ab095a1ad45d58e5297cf159ca7a4be580aa01440ba4bdf8ac648da5eccad5023a05d25eac07d02e92ece32082df0f49183e08382cf059a02bc97292788bdf183c5d985ed0bde17842f186b4976748bc307416182c239525d5c1611df52e5e0b08e2e97230584a284b7782c2341a5abc1611d49005e0b080168a4b058429246cb82c21b2a5a9c16121c52d2e0b0904e81f7058407d4b4782c25642598c16122312c7e0b093d695f305848784ad582c2518a500c16128c127ee0b092aa928f0584992483d82c24ab20fec16103f91fb60b087ec907705848f3468582c21a1241cc16122f120c60b0912a9053058489440ad82c202b235ac1610d6905d60b08174904305e416b8947242d203e10488f48def058477d83668d6317743ff46ada2b24532248c491163d0f5696a83d5280a1d6234fc38d0aea164a289c5410b25062e2a4861482c3062c0b043ada83620d20b9c03123ee469c1d6416f879e19a20b0c16f02c205cc5a983a98be6308a0b9c16f02c215a40b9930b17bd05ce0e483a902de15a49f5816102e64c2c2888c50875305bc2b481612616315a0b9c16f0ad205849858c23189644fc0f8416f82de05cc60b8c8504a62f546808b77075214449b68ca68a23113c287c37f187514362278c3a875305cc0e48c1682e705cc63d816f08a205cc288850d18de0ea46388477126114360b98b5706fe)))) (q (q (ReplayFast.packedGroup 6 0x20b6948900b1b0e1b742ca889b06e64a1a0e2c1c1004620b40e2856b0e3a21b41c585e10bc651ac6de88ce90db33e495c8842905b070489f828b0506210a0e2c1c1038a232a3e0cfb71e3e090c80841c581da070481e9131227e4d5c8e48023038a357441685e10712210c3668f19276221b461280b30cf61f048738e1f0e3120b636680ed13b64aac89a8c82838b16240e0903d227e4d5c8e48023105a0fec2f085e30712210c78c82831b7a4ec48b881c5136a256c4de82fd138a522c7fd83cb1ffd20b607681c113b64aac41685cb190520b607689db03824aac2f2884301da276c4168c8293d707842ac49c5938a257c4f886fd13d546de91991b71af9307660e9042a5230db4948841b07162d6680590331e3a3c9c8148c3b16b25522948d0331b0e0db49569023252240ca956c387202a3c74ad28f26a523402c6258f269c7b38f44774b59876a0f2c80e9031233630642548b58a37f071c0e58d4c8b6f157c2db833a93b746fc710813513b548f697b923c98eb483463a49d1a522274414b89e29523233c14c829515224a428dfc227107e3882666c561199a065a503d1bf0729275e503829713ad2506882828a891712642458940a557360c80381d51e4941d6ac788a2983f307c0cb4227844e403c83a9006a053402c3348f269ffb16b432b4fb9a0523ee2663ccc71ff94a860228ce288ff11fc1fc529f830a338a789cf1311393a3e1c48e8ea53315d48425291852a0a6453e5189a302070278ed17b1e3a072c8bd4ef387ee027c93041c19de646240e0528f94021562943c57520294a162b59200a16f0ed485b5283a54215625f1c57717c549fe35a8b970c59497e7f2827ea4a7558c8ee524795960e3291ecd41090d40a681482431e4948de5f292608aff44f472e8481090615fc6a0523386fe0dc46bf4f1d838e353a663ccc71e6a092c7b84ea19d423c727fecf271ffa095481a522f816a08ba66dc6ab26051e8666d83f0898f1e8426e84c6a14f54045474a6785aa0b8c533508f84823f025d2cba508dd321685383689023294c16e8aa48ff3095440846f5990a3cca1e3c7f90dea0f1a71ec8f907fe23c21e3c3c7211e0f2471e522783ba3f92738d4eb1e89390670582431c81385e8498dfb84863f624d1ce711c2e37ea402c805134511767b38e8508ba3dc2912cf55077a3d8a90ed07f2437090c7e84fd7a122090c7eb521984860aaa8e1d1c304aa08ec7ed51c39e9608fc7864bc19e963d142288f4286032f04180482f905e2a3c173897c905f0b844174b8da9022e32853d1c3172d04ee0b1813a9e2304c4092817493b304bc8af49c38d56429a05ac0b513b126de4db89c313c53786367861299ab017466a4ddf9bbe37841de83cf1d7939fe0f5920703e1091673f8f5b048a3c4290bc5b5165148562a783a0a41f519c2a787c0a35f12e48d7520ba1da0bf28a4d5ab0be602e605c80b5229208aa5c6cf41171a37d28b4c6d122d116ae174938a8b4f169c2d54ee39dc6246a222c4a908893b8e771891c9e27228c20688a48a4b08fc12a8f1283fb1494a5681fca40f076417e473987e60fc498b815d02d61ce28a9d0ed045d3e2e929915297f33e2c5fc8dfea3ef42ec313505b8616416a774cee9262d47be8f085bc8faf07743eb51e9a79e2c649c551d587ee1aac35285ff19b5144e2a48512a1a711548694a17942e2772505c20f11f127368ea88a692cb255410588c2829b25945038a0b029a27328eac953041623028c1ccdb07ed43e6659820497034c2465f47d7835e1562372c7d70dca4d9209dc15b02750ec61d88b80a12f0de49ce507381aa55fa07dc17f01f5406e234901a8db705b484b44e38ac21b6a266c4e3099937369a38dcc831b14fc0c6484d8a7a21320d4c0230351322e0118c8aa04f17ec8c1501982f64752326c03f23ed01963268064a01312a429f83a700421504224483b833220ea587c033161d3f2617390728e8f157c3a34ec3817652ca753c17f2031337e0ca8cde9907563c4f549cb893a272c4d147198e32227259ec25304aa3a9a1d5cb3d211639a41e190c6844f089c1e08c82844f40841d59026820304041134ba588be43e2237c46f20122e92237d089211a11bc76149db9f92276a2d8c0230b6143e623290f8a3cf422c83c83c52111476e47188a09d47457c0f54cf399e63a8a50bca17041229d278bc255047e3c5a888cdc303923d824f7d1110b29274e4e98297052a27ba4e9c9d305322a328e9c1eb21da078a812cd8303923c927e4d025077e0f1480748678d72219a6b3d5571acd2b467e4828915a126568e991d714862a34a7e8994a3af0a5c1468a2aa3a72bec14b8a888b6f1f142db51b786f2400a812d027200e0f2c81251b59662121280fc9cb1362139c4d14ba185e2078a593cf1d039235ea167c3b5203d089e4248227059d276e81b900d078240924ecc0b902e927064e083cb079a2e9a4e0cd03079e2e823cac795164d04160108105282d26d64ec89b513822fdc4ed4e439afa0f3c6c54dbd81ae4ae435791529a4f2ac452b8ab317ee28ca4e5c4e909da2ca24dec9bd1412281c5fb89ca90431b144104a21a88a3acc79a82411f8d28463418e4309f528365118a0d14422fdc5084a558d72181c31942cd9b66006459c422783c2089c16647fd8ffa295268fc54f0b5a2af435a4b01989e) (ReplayFast.packedGroup 6 0x20ce41982fc813f0fd4565809e89a7512426952e982e22552972d2652249350e9f480ff1a854b860d38cbe92df16041fa896e87e30fc415252d7a76e15249df4fe5a5da3f921fbcecd07ed4b5675482592091487690e8f40a5a30c24114508183b642027f2cfe510891fe634d87f8990f373464390d4a59f416c15252c9862e1b627eed42b1fab3f541b98fdca57f25e49b8496592ca22a295dc895112e2fdc4544979a44225e2937d30f013a02841b24c8b991649bc840497992f2160429e94cca56f008c78552b3860e0832956cdaf048635ba374c52f29361ba2955cdb125712cde0ae852889af2bf426b8b36a52302541155287838606f46a649598446256239cd38b0e714a0e4949442a46f1efc7cd4dc99ba211646e4522f83a630ec5d851cbab02001a02dc05b00512fb65f6938aa1031afc0ff44d3a1022434206890a899f133c4c28aa909a62ab2267c4cf1582135c4c344cf899e13a44c451c181223c2a841d1b315aa420c06451418d1256ec2478f9a91c32cc447050d5a3460812869d26503fd4246773825921b53f9605791ca9fbf226c486820f11d93dee91093cf1ef53f36019803d1a553b8e0478091005126ae047809102fe32e4785496fa4b644f49b843bb877626ac40243f19fca1cea04fc3f307e2027c4b74d43a3ca4fa42a48c7092f348842c08c8b238207fa494cee31fbe24a24acd14101b105561008c8b03fe1aac35286bf016205523fed1d10d5e350a142c37f06f23f32137c26f04e20a140b4817485bb0b9c16e44a3894625e43fe42dd85ba2562494c92908025302766c09b1d9942364be82db14a125d616a8974a1035124480505994e60b844c2473b8e760a92599c49b091a2cca802d43720091fe63fc84849fdb04ac0744f999176113c2328f989ecf3d9c22c8f7080cb01941144f999f3206fc7b54cef9fd20edc70c45258a4a56ba095c12b024205d24f6c4af13da44f2538c25304aa3b22537d58d02e923868f584ab22321fd2443c8f3110e0b5c47049f188ca113c67745fb9e5e3f041219048858b4be44df85fb26350a160ba82c5245d036606c82848bf319242fc43e984522e4411580b507d255924afc01b277d1fd659891e489d71fd427584e913e11fd64b384e712bd1efe3fa84578f7e29bc235845694df1efc869908c93430b54537481190220b8c16a8a70900b0eec40289a09f8f44f41524d4381ae1214313c69b0c4d2a562498a948feb3fb43fa9091089e43524d5c9a1099e13a44d544bd81fe12f24e5c9b109a226aa192c9cb0649189e35186ab0c4d27b64f688848f2b1e5443849eda7ce46ea42bcf1710ad02ee05d89ec847f355411f8d428a4b1494ad84f179e2e3dd411d8ff69e933f1c82c823f1e9141667fa823b1ee13f1e82c8fc704863cd23fcc6a30d561abc31340b9817208b23cac4910f29115e22b90808deb1fe437a51c5860245c42de47f98ff23d9412b8e80802f035400b45b99e22140219cc3390b71341e8e28dad07a234724d4cd07135148ce1998718a3ef36ec2614a2d945a0a5c1448a44945b28b41468a969d37127474d8afca3cf061c3698528a0834eec8734a4b8d86292a4f5c6c30c6120f641e89eb208146d601e80331a652a76322867c949b29341448a9ca2db2eac0ba86f7013600a203ccbab02ea01e4014514f946629cc1488ab0a22f1b347e2405b98e6016a52bc1cf038920864c2882114ad442e88b85ba9a0f02440478d06a1e3475c5464bd580f22f52820c83d250540de0588b4aa0430d8c1b2854727113f160118fc4a01b13548ad4f0da36e361c786900a86df0dbc69b500587c605d27fec2c31ff936ae1e78daa9fff01c48784bc3879e2f0a69dcd3b08e237426f2d0411bc93fee44c94a911453c361b990149c53390c68c4bc380722f0a713c40911450efe8f383bf0782436263ad58b11350ce63e28338942f285c63a83cd079e40da63ace290796389a167cf0d18ea0f2c1674f0da01e40dc1d990209a63008c9c5914f23e9320e019803f1a8931d680683b920092d665a38092942f403c80683d11c3507160e28a172a72482250bca17038a0c7c548d1c9207a061c608828a942f0714548841f083a2d6429e86dd142e40f40c391310a7603ba50bc31f28e647249ab818706c648dc50b4b59838a2a4420f8c4728d610742f0831f0da6008c2ca920d0aea31d45ac903d2262285e0e091b713c6277c2478a1696b3361c805901506e62d6263ac5750ae64344a84848123ee056c2558528952309840e249b594d24d32467d0d10ab236c48da42159b1a096469841c5838a15dc29d80ef02fe44fc9ab903d01da176c8d99261036e07cc2e6922d24da233c2a085690ad61624a04914524e6496c34d86a3136a27446da94a115223c7463a81e50e46372c384871f042931d633e895b183926d60e2857701da14ec077817f236606dc93085cd207a49b49ab88cf0a8250248a2848b1369233e91681dd0b9a49b40ed913f0046233c899822513f601043668c6493b749b463249b5838a15dc94886dd0b29122e885848b127a123c4a749418b9a2e02467c0230fae48b2436cf0d04723d2a416c82d049e08e46a1482d9af208d46aa41c5a27e20b42b581c5051645b463a838b19f1071641681c501da4a448d8482d838a03b40e0913f105a2504145916d04fa189405890e722a5)) (q (ReplayFast.packedGroup 6 0x2e42075c58f09221b4c93d81870a5213dca9d816d01d61abc0b383090d524d4c9d785ff026e02cc9f482fd088a43ea075c16d0a9e163c24886d3030e14a427b80eb2a760734130920924f6178459d839503762cc44fd85a70c1e2fbc1d08d1d09222cec93d82610da6061c294860f085e2fbc14384c529a20fec0dd86e7100e2aa4267883981862612403c87b17f2265a373c287010a07949dd91c721ce24042de8a1b130e1b143738aa68c1f0bf427f9279015e3dca2d3c49124121b4c0c385292a7621ec59d8395026e16f4871416d8b1e124436981870a5213dc075953b0542482459d839524f6008c2c585850ab218b441c816d01d24d4c68f87ed0b4e0bf409c808282db166c43d85db23ca04dc17e87ed03a6318c4f8816d0c1e07ac0578ba727c62e520b6c1d317862dbc6da93ef181903ae2c784910da6061c011858b0b0a201c2ac80ef02c605ac0b680d51dfa347c91640b7a3c2479405b80ea900f163c24882610da6178440393571661201e41e858f0922098490486d30bc249ec59d858b26ae153ca688023163e27ec8998807146e29a4568848d891a293251bcaed148a07ac05782891c3d201ea688a3703d602bc4038aa9092a2b9a51bc48f14d2126c51b483d8b1e13dc0768491030e1b4c29481390c1f4eec8b044f78b1e12440c386d30046162c2c284f70ab2183c0f881e900ea48ec9a980eb01aa347a307c58b0046161427b85590b1e124436982a103e207a403a8d1f24764d4a27bc58f092209842f081870da6162c2c2854f09ee0a840f881e9275a01d491d80e9239a44ac41e44f78046163c24886d30b0a09842c584f70a9e061c29485e11676183c0f881350491183e54e84ff0c1e36ec82d84d689ef163c24882610da6178458f858f0922061c0b680e90da614a430984f70f2b1e5487381f08f2b4eec0f844918f2a21c42488b32926f48cc64749319262241424a8936a46748cc8ed523ba2c6455c91d528797ca0be2527c275149d413e97685d7209d47c67358ff1079a39c264dc69b1935470e17a81f0907b212468f883d272d41c61dc90709ffb4b547974d7793f63ff435a4d179a2e01746bb4f5788fa15f42fa862c89f73d5c27d4f6790923c2a414c11f10512f0634e86a50cf9287650e8f6717812086943956e899f29cc55884cf1041451e27f947a9f87062c8c54fc181664d7a4f1c64b0d9e19f24efc9df091e278a50eca1d17813b0e99e8ec327612e5e5cb836892f737cc0e485ac92eb25ec17089749b4f11446d34d4b8e4e308a041c0e301053476a5091471a952fe66f983d708ca30ea4cbcbf91be644dc2d648e991d23d022d6c9971a390b1e33b92c882d313ec1e3407d80fa05a42d682c69adb3f046b683731f8546ae1aa9443078220064008ff91eee0904778487b90f646aa860c19100b200a2772cee50d6942e62b6917295f306645a4924b23e22be20c5c53d0315020e0238082959349bc7bd4a4f95921ad24bdca4f12f53b2e1b98eca847f08fc11d82551af1423e9ae8826a08f423c7974fe79b8e35341218d72969f074c003837f169d352ea1594a1255a352c121837106a53be678181f51df138c61e590b8900f068440383d68963387c1eb824f1be50e8e25883a29c5b38b47184f839e72411c6ce81731f052f8699b8be09eb315949c34d719aee354c1218dd49a9735c46a54db7a1823d641218fe69ae335c41218db69fe33fc486d82431ed946fe87693ab23a526ce30f89b2a14f07840f44ef7a09640da76ad26d05f936b6923873a963345d41388b1894cf299c85344cb91ee23e426588fe9aa335446d64d599dee35240de8d589b470f2c1da8ed49a3b36b46d183bd1a393f3e97b8fce903b069497645fba38617ea3d0c3590f41133640e84e1099931ee9688c7aa02345d49e749e5a45a27941004fb7a022090c7db4d759ba235d41218d4e9cd739ac70982431bed2c2e28285090a162c2a812d1bf20494bc606a9228922f246c2498916a5df4994916517faa3214028b4c83b03713a0e58c84a2953f113c74144cd903a132454f44c7899a131a87cc80f117142d60bf8f0aa0df0314342502f83ee3eea4c8c99107193cb609a9040964713242708b2289af4c5412444cd899a135a729c02321f1272e34c89ca97af0c1c8b442ed85da2f5a0c6c023031906560ca8e529d4b0c24752400d8bd20032772c69b20dd036e2a080da82c30c240b04eb98d5642d268fc5a91a3d183e32a860e97b301045ec45ef8ad217ba750c0771dc92ede14b8bb686eb0dd4a4f49cb8d4a45fa409c4991025237e1be88de934b0c1c81744c7934a131c4e54e7780b2073a72ac5870ab1350e6a1854123c9359e12489bf1f690fde1ad83f6943b119450e4cb3854652e259ec2a1249504ee09d9228939f32cc89241ada61206b43558d668d0b06645a4868492cf3cb433490108493259c75c82491caa39e2124c24b04923a224b3cea1167a3cb412b8e7685bb0b744e782db12cd4bae2758324a1df0e241fc4cf38c0a30020d5d201038103760d580dd0cb92a5624c82971529313e213892919e51fe65808c4f0ff1417699d86889d730934123824f1d71320636085de816b02d411446eb99021baca9f8e8489af4e3c26b4f37812601cc03888309a533ad479b825920b932067598c811e69344e68a8d1304b234a2777d0ef1ddd) (q (ReplayFast.packedGroup 6 0x19fc3c481d306163f044f88b4f1875215e8b595bb09261a2233fc67f02660c2c35486b30d421abc1838c5c8cff0c2c33f86f310ad2bbe232800690af02143c488568cff1bcc0e98307061a07d4577808517621a8418586a90cfe2d8a5b4c45f000d2d8e8b5855109ba13843dd4aef837607d418692b28de707d40af86a10eae44b41868007060e56020facb6d06161acc35080850bca1d5c0e98bb110f634243828709223e1c545b18aef0bb62d240fa86f31a06455c03a941d188107d65a48cc91986455c0348075186e07d4a364b63907e4e3409981e895df02145d881d31a121c2438a830b10f61e242ed8aef1a1e090c62d4aef8de60f2c61c914b199e4e346224a618ace0dfc89b430b94c24d5c18591071692066435783070e75298653086af000e30946a591d101d52986920808503760db45a481d3176248bc2b3800708be113c89b8b631f822da251ed25725464972045c0390115111e7e784469357008c4d540a595de2ba45308a3d014a2b9a0fdc1fb03d53866011808f2381368e0bf802323f6470409d4cf5a452034c0bf8023135633d2559cab305c629ca6bccd79220a0bbc1624d7982fe031c0ef8d418046338a162c0fd058a0b22677d26f262d31ae6f681c91a3130a66c682431ad509be4fd826e8887110c8f5923097bf4944309860d21b52cbe34d827118f52c067d081bf1eed282e505894c92ef4b041654923860e001c85d820d0a5a210a196c6430a0e0cb23d2d08d05c20b544bb477da2c603b2313c279039d120631384808e3f098424846ad8ac244da2cfc47117bd15ee1e792ca882f0db42e9441583924e1a1e9cda30b2d0dde2b086ad173908666bc8f1b04323df47fc856110a5086678d83771c3235e40e482190e16372c7fc421986ee38646bc8f1b03921bbc10c8fe1009a524c1bc8ff484331df437c857b1fb60ddc70c8d791e3607241c3858107a6248c7f78ff900ba129c9e585dd0d62105438484170b3e0e0438f8715043216ec17287a4924715ec7ed83771c3235e478d8b611fd215347fc457b86ee38646bc8f1b0392159c684870b0dde1be43a8857b0dd23fbc4918fe112d301643074923809a0dcca4946e986fa25a22bdce191e363fa4677875c86ef35e41bb857b1fc2013478d81c91ff215849c3457b86ee3c6c0e4857b07120e1c7f78fdb165e3fe22bdc0590dd215dc1b4857b039a2c021bbc6e906da0ddc7f08c29039a15ee56589230af607948924c2986ee3f8402c857706da0da43748b01a28a079495f46e98dd20c021bbc37306ee3f6c3ab8fee8dd32c047fc406188ee01349c386e900c12c06580936d1fb52c066bc8ff51e36072458081d498470ddc9c34b998df245425aacc29010d2c0602e83cb076a38647fb8c191fd12be625493ce953f0a9499391bb095d29c634d86d50e7525ce5f29180828718540a185f116010a0e1418acb0641191e323928085f742dc86c42f3953e31aa05fc2fb017e29c2091c08f01223d9a073d0ef224502fe9e6856905f621245aa80e70b0e048c4b9808f012205fc6398615259a17c42f982f3017e00a45cc81cd0d0a069c57c4b99811e21240488c73017e37348c840bf818a02fa091d2cd026a4d4c17d81e916aa048c047809101ce161c2b488490ab21a042f98b9903f631cc7c340e781ce352a5aac0e71f860bec538d3cd01221a0c09a8849011e42d2202c69b08091a06339866d163e4a3a097c091068d039e17d8849025e35748fc80e70aa74d840f840e785f621240978d5d23f216242c792cd03021b3417d884901ce2d54967412fa4a204bc21185530e224f0a2a9cc47184604bc17d92510846062e98c91f8825f0bec0f8818b0b961b3417d9353025e45e48fc413f9e460ed4795412f831604fc9a9812f0246023c2e582fb1092192c32384351f9605d41fc8e4f253105065388ffc827f172c366855305f621243418681028215a43228ea10aea04fc1fc418b8d9a0bec7338d411f8a062a733c2fb0d0604d40f84d41826a4f320c5c569031616525aac0e703020bec3598973054a03549e6813524ca3e1a073c0e705f62f042e385cd03d21b8c0f183a905e5039e36682fb1092039c9e181f11f8a135409a9353100e47e2073c6cd05f605fc5aa856922de47e435186a91a8249cc06a903701cd350629e8a571a8203ba5aac6cd03020bec4248e670c8a39a482d8b549cd31b3417d88491cce4b3454e4b558d9a212454e917905162d5452b4e678aee295a6d1d20d14ad307e2b08c1e9a3f151c29f92cd1c11318e7768da31d8a0ee475e4bf99d2e0ed474947a78f4e0cf240fc03726d651da23fc16b08fd200e40f880297873e1477a82431ef1130624384830d361a8c2608b76974f47843df426f84de02e24afc5410a7a257c9db4a9f974e119c54f4ba79e86114c73d4b95a2e24cdc97d4b6fa5da507a58dc821226a2c6a599c1cd05f12bb66da85ad06f20dfc83083bd1c65149e29385290da61092553d1391d4d2936309866f1dc929161c493d4946f00e4a0892a4943707ac37181df05f91b9e3738e66932f41f483683b920f5261e1e58e6e92e71a748b346e78dce54b4845483da33e431a403c5e122f11f2e076818725411b9e1e683cb1cd1183e2ba838912e5169e2f185e111c113de2f18596899f172c9e14395928e1f2a0b6c6052aaa54320b3c6b504e2) (ReplayFast.packedGroup 6 0x444a4ddc67904c9261e5eb87a492d70f7c8874959877a453240cc46f20362e9423690da81f303e425b8c5f22010dbe1b7837d1d950dbe1b78d38810f00b4043402f97a23a040178d4c89b7136c40c425b8512087412d437ba22e162c340837a919f185c67992e8868f40241a380110026483a45dc6e3012522c601888678392065a424c7550f020d441c88430895721249dd8c5926e612ac0ab815d0a4610ac21185cb22320fe2424c5210ce6140206dc54f01b520de0fa8bd890174ebc77d47d78782261a1fbc6af250d007600e83f689b7136c5914773861e0b0216bc6cf05ad11fe3558b2e88831aac23f42cd83f20b3204dc09b08810146028902e836f1aa44e541b1836e15240c8853d139e06c20d5c1bb03551dbe42489588673157c19c4079832601e22abd0bb1f15036e2ab80da87ef003c1fb468d91763722316c575140d0dee4248a9c869b064c3eb42e59bda19a470d42d78c921dca160c8ed04c60b04485426391da098c4409251069a2442131c96b191e1c4436985e507f610741bd8901004622c448889030966236c16b826312110b5e476817912d6323c38886d306f6244401184b311b60b5c17284f11a3d0b96011896b191e1c4436984b311b613542c588b10bca107448185c511da243c362905b118e187ca8d82e5121112ce2c5830905e210bc7e290a70d010dee476834d92d60b0448586d3287e240417188b1120a139c4878297294a2cec1fd8903069a05e444095151212202c3b792b0869b243c480890509ce219c172863f12110b96487896b0da6061c29484c517de545448288811222181417286c5052e4d4443387410d1a54ca160cc8f12d605f4388890f069a0b04488434d852e25ac9e180bf07f622041a6890085830a5c9a887430f6a21844824231937a124c4dd8a0317ee27220abc0d7168e20da03ed19704620d040ab8e9f0daa08c403e927b030a4cc416083891cba46cc31692c727a90b060c2929d00fa44fc071815706f63a7c118927b0582003c8c0862d2a724b1c259462d864a14044dc88a08583055c1838e9f0daa08c42f0807d1df6184493d81850c5a14b416080c901664ec2316c15706f60c1c89f8e9f0daa08c42f0807d1df6038c308927b253a032425980b3083a120c160415786f60c1c89f8e9f046201f4071927b253a06140ab88cf0a7a28d43168a59808204cc5ac4a3581c60c1c36a85e10c22061451a94fb148a20a400789a4946b10741f381750b721efc7ab91ae8c5b08c403e837b02ae0c1c89f8e9f0daa178477d80e30c2221ec93d929d030a12cc20e862d0fea110c05992b90d4628d4414813707c6497251ad46b236603248c0801125da2102259c5e10daa06141838a6b08464bfc09b84b321061ad4ac68abd1d8605d2316ca1d090618b2467d46b060e1b542f08611004616544678c6f0fea1efc09b84b28c5b12444018d75160a39c41b993ee89670c1c28084ff03124b1c2598a6f2105055e1838e9f0daa178430883fb24f64a740c28023071214b42c185890ab2055c9d880b322c24cc48d9850123020ba40f585af0fe627146ac851f08be26e20abc62d0fea1ad43df8651026e055a1bdc307227e3a7c36a82310bc201f477d80e30c2249ec94e81850046153c2a08b31188e233c296837b0f7e26de09b850086f70c1c3089331058346cc2808325230226e44218ff080fb0c1c36a82310bc24a7474f818500fa2e448139589056e28049188ea480fb08c42f0837b071249eca358c471d3e39745b785750daa4a740c2830724624a649ae927f0c5a01f4160865701fe3a8a1bdc3070daa08c42f086111c8a0c1c36a82310bc218440c2837b246203a42de80d1210d0dee18386d504621784308929d1d3e06141bd852d246226da1bdcac7158a28d41748bf714b108c630982310b121b54a528e9f24f6179467c929d030a0dec38e92b916360ba48d392f924c92c6e36a85e50046334c9988871136f122c62b4871808a48e21bdc6d50bca008c118858906f6334c36a85e50b8e172489a9165253a0614183838d06d603a4059916110e2059408f8ad500222102438d13522ca2eac0ba8fbb03d50dee36a913519f24a7474f8185060e56248b891d1071a2eac4c842319d3e49ec36a85e51c02172489a929d030a0c1c6238595247e15ac43888272b0a1bdc0a4823106f631d490e8fe706fe32821bdc8211ab20dec28f4871a4f61b542f28e9f1c0244d494e88712b0a052458d89b690e33a7c93d929d136e3a7c93d86d50bca380467c82610a3e4ae443849b785d226da61bc58d1ca92ace559925120b115f624284830afa0d9a5e8c031007634e25d0c1f1174207aa4a3cd3f128e3a2245ac3cf1169251e6208eeb1de230dc7648bd118960724770816f0cd230ec6f483b50b7a2e9476c8449a6ce12a42a785390892516c4a34c419dd630dc764837f1a7d30de61b9209070e3b3c1c58ee11a7e3a240268cbb184530de69f81c91d112c3e0048b0e976301341bc841496c708d410c4b4f87024e1a032d171252249e40324a5daa564f141fc86a325cd27c60cc8b4922be014402a8f86840748b4101858503711e269b88a5c8c8f174432346f3a2be498233fc9c324e50c2e0fa80411e6d07d6003867f0de6074c18586a102be14a40fa8fc113e107d60fa830d060e3e6a33fc007010a1bcc5d88b49037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc44be444b853a1734984802301aa05fc76b43f7850e0e3a012c91b0d9a1a6414e8921004a220c25288dd05b224521c7cf1d021232721afc04118c907f6003829d0b9a008c2c4858303fa063452b855913f60fc20fec29d22ca106c2e6838b0712160c2c4836d0bb607f41c7835f13a640cc6c3900b00660ce42cd85a125e640721c7c5cd00464bdc91e89e503ba36c21afc109060b245c48f428fa2f640a20fec007053a17342c1858922ca008c0fe8b1f0ab207744f282750fda27220fec007053a173408485830b12247c011891b122a126415282750d6a35746dd8a3109f2136c86d4109853a1b4c0848189883e4592084cb3b053a227408481fd283e06241478901060a0a740848189054907f62b59173241a446a084c007053a06240fe86d30b9a507c48f8c47113a24041af82a713a604240098343060a061c8bc838f122a126c28f438f800e0144a0c80ad1c890426003829d004606241af82a70da617344e9946b283e22744808b4b02120c142b5920d24bd0c168db917a8213001c14e85cd0da60d7c1538b4b03120c140f881fd03b6507c623889d225627bc0c385690ad64bdc293838f026e479417e82d71bce04241fb851f1ab23e64498438fa3de2452182c007053a06240fe81db0b9a1b4ca3592f3283e311c1af82a7113a176c94481e5060a274c91d838f0f4a4eec6c7932b1b26351c69991b51696168419c82411ad90e3e003829d0da645942e68189017e175453389c90cae2c9c6a3816702350c1614e86d30b9a507c0c481c901aa001c0c3928922f20c14518925110550c1679d8f531e960dcc55941fd853a1734a3592f3113a008c0f98201241a15a40fe84a1060a28c41c786e51b7e07247ad438f9ad2072478341fd853a17349848007053a48b40ae816b0da61734100920d03d207ac52c856b0ad20594a35941f188e0d7c15380ed053a2ccc0fe92b90cae17e4318435f800e0a7436985cd004623740ec926d040225e41af816502ba05ac26881af071e1a8c327904b0ad215ac0f581e914b20bbc9dd92b9089618c62de891489a3237414e85cd03b22f8c100438f835e040c13c816086bf080432a8f7322ea09e478443058da60b5c324856920b50a76182807d123a22cc182820b113a0e3c44184d105a60ba417b88dd12420d7c14e891f17ee23221afc6bb01e6190418f891b02f61bf427285dd2a460d7a268c20b113a10dc182438f860a0cb617a8436860b4e040f0c007122a207c48f80230e32032c2c785850b160b0442a89210d7207841a4891b0da62cec35a904b0c7a36ec533863114262a045288a87060a17145fb84d1065a0e3a318c60b052e18dc3ed87cd23b2134448c438f94562a14150871286932edc47741e1923e215449086b9122a182c40f861b19f218c41fd87e10f6a078448d84dd0a2d078648a881f123e182c42a89210d72186c31887e10eea1f743ec871919f20fec351858f0582162c01180cb1676078417f88251836220c0a588b31226171495787bd071e18fc851891883c31a6c30d8a131502142c2e290f5255e212c9a78349071e2a145288dbd03c23ae242ac0070e32163c1609209123e2454305881f0046032c36687d7017e45e430d8883104a030c8728a89128e2cec8d993d506a5207e48f87190936163c16047d7800e1b348d44645a4224a4a1bdc0070b0a008c36687ed06f509960038585004609942f986450d9a324c25981668d670f7c81046b1830e10aa357c46508ce251a354ce1512191a8603e82a487631f5c85783b321950d1660e830d861a0de41b88d8e861b215481d43098b964c5c77942c985923aa418487571d5e3adc1868ead075e168473c86b11a650c361648ea9061215ac92143099bba34cc73c8eb7094e1c2c37c8eb706123abc73c9151001215841868b4f1d650c360e48e78861339e40e482c91d520e2c38487150e0a448475b8e790ac20c247558b6126ea3ab2184c70b0dde39e401b90971d650b266998e7903920b24759430788d6251a164c00706fe3adc0ea851102de0f2c1da83c11d62377475a8ead08923aba0fac3732b450186018806083a70764645419d85e2278a0afc1d9059205944bb40878b9a523a003c0070d420c34183808702be0e2ca5291ca82bf0c3404380070ad60c241a29139165649a2043c087000e022e2c79208810f001c5b69209061a001c0af8387124501b652b820c800f001c50181f0800f4d4c0fa93af03a61aa418486b30d421abc186830716da067404384c5138221ec62e810b03d64e2c1d8800708be1eec045806d17e1021e0ce81f5275e074c1d88087079e207c68782431819207e9d78c5a87632e145be82431759021e0e9819d16da07d4184830d060e21ec1d8813705fa07ac32c938b103e30345f88bdd00da1f2437c80871685207e1838309026e0bf432c93af16922e743dd87090e2a207c5ee8aef1a1d207e6268243199d0ec635483090d661a84357830d060e3174603810b103e07ac9c58cc2833b2db40fa81d316920c24186953b140e28d46038b9d0ace1c14384911f22421c544e0866906da340c0ce8c3d2716330c1d8937519b128d60e98a0716da2d241e68a350f76001c5a1837f267128d65b481d2940f2e24501c1f526a5273e2bb9252939717f4a1049c98bc6178430849bd88fe17cc13295ab27fa19cc33686b519ae) (ReplayFast.packedGroup 6 0x16e600385b88257001c09547a5800e420a1f4c00707d11e1e00390048e7f001c81b472f800e45e203cc00700f11ca6003916c8e33001c6424717800e4a62389c0071e211bde0038f3c8d97001c6f346bb800e4212308c0070c211ad600390008d0f001c78c4657800e2faa32ac00717c917be00385ee8c8b001c37b463f800e2eaa31cc007172118de0038b768c63001c36545f9800e2d2a2eac007166117460038b1e8b43001c56a459d800e1e1a2aac0071401136e00389fa89b3001c41840ad800e02b2236c0070d6905d60038174860f11b418344a18186182c4a3444b849e251a1ecc00717aa078a1c7c01128290b56a0580ec853b061c1b686dd1b0e03b40779473248a034c805837326ba4052135c023221907f600391130cde48d2012c26b03fa112c5158025017e2a3c546829d055e2fdc52842d1802200841a442b380220e3a0fec1fd05aa248416882b30e821f742258287123e232416dc61f14a90b5605f802485a30a7401282d505c6248495e88dc856700940fe82870f460acc928891a85670094225829d123e24844648bf711ba0abe177814583b207a204ac2ef02bd009644180250cb20aba012c26b004a112c49081fd050e220c46488ef29c21cfc3e683d9123e213c5fb891911ba195404a41178f5e46543d687330c8a045a012c1fd0896051413586cd105e009414e858f0b1607342f191c716de076469382fd03e244e46c84145800e09ac14e81fd004a07348e381d90b1e4bb42c2858b226205940c685cd25e6008c2ac8b3123ee1e948958b6f16a6112c0758144812b0abc32c861304d60abc1ec829d0cb2076491082db09b61a7415981ff02ca0574168859d0942109c29484ff08960252250c659053a07cc2aa84a109b24334a5284fc8b3b1a7414e922107f644b449442b3856600922aacfb30dca42c226dc5d1108a443c50d43d98c0e247a16dc29d03b249b40ae816b013220ac0f542af853a248423c82af11b90ace0e681fc855f2484157844b11910abe135825f05660abc14490f0856705e447742af84d6087416d80f3053a07cc15988ef123e187ca2f95b3268646940a987430e7a066434786430eea1ccc9768919055e244c0e886e507b2471c10083fb12523f9474a42b3843a09ac39587290e6a1cf41598687062623ba225c025054207f2135c025054607f6012829d004607f40e781a70b3a48b40ed902b01da001c0fe80250b1e0a740e781a70b3a1554937922d03b6173493684d104d6112c0d2858b24f606ec8b9916309b607c436693c30fea29341fd94a1132a2a6c3dd900a8b3b008c04c927703ee32e49384555804a0a740e781a5034e07f42c5927b0b9a008c93681a9180a188c3eb82fd0c26135a26dd16318c913460e781a70b1649ec2e6802301da40f4916926d0352076c65c80eb22c6188c0f884078fae0bf2135c44b03fa00942c78ab1155e09ac24c8aa884d707f4012858f24f60a740e781a5229e28cc5398ab1034e0664011840704d61f64169872903d24cbc0ec8aab180a1e92225c025053a073c0d2819903fa163c93d947309a2112c5588a731466453c55589f5080d1346a3980ea889707f4012927b0896134426d82891519136e012829d039e06940fe927b23ad1346012829d039e06940fe927b14560a5c521444b853a07f401286d322ca0fec2c7947324de2cec0e781a524f6176c2258a2b148628ec51f86c50c3a0d2c31c90171afe3c843f087ff0f261dd42ce847a889707f401294731676061c0e7819924f6008c2258a8515e609ac16981f10dc64432225d32f0e5e1ca43c987d924ea2a042038ae287ef001c0bf8da0828b23bc464891f11ba2464a5f864302890e3e010908083fb0e3c076802503fa240421281cf0b0246c441341fd800e0fdc81e80ed03fa00940dd829d00460db4225926d040a069c0d28cb922c607c42c68c65248a28148148c9d28e61b3c52687f514d22452225c3f701da009414e81cf186641bc8b143f7853a076c01080ed0dc645840f5438f81da0a740fe922103b6008c01292ed034e32e48b1881d03760e3c1b683f707f610641c58c9d132a40a21fbc29d244207640ed8025103a4c5c1fa832706da00940dd8c65070e12ec64e8a0520510e3e076829d03fa48840ed8023004a4bb40d38cb903b21e9440e92f9120246c41c7842b09a6240401281bb152649f42b48fe7243a0754650438fa5da069c011922103b646c465c81d9030e51cc93787b7068a2fbc17e4349a5c237320fec29d252a009493586d12516314c0fe8afb262229920fec02524d61b4451880ed053a00949358c530da2061494587ab03764be4309821903fa0db42c69193248a259c1468235147e29042498f7083fb184c28084d30856433448d888309be2332012c29d004a07f41a4855518a64a54615838f1e2627121c7c1fd004a15540c2918d0d360a746159295123e23744908bf7119249cc19194090a8206aa1a4c1fd004a0c7c2aa41fd804a155448f829d053e4a548cb88c912422fdc46e402580fa0092084c56b07164832012c02503fa042414e8349084645921a4c91f004a07f4480810912360e3c14383f7069224821fbc29d24420764480891b258602fc1fd87a5233223ba1c7c38f1139009644e8109123e0fdc64e802487ef0e3c1528109123e1c5c3668a8f07ee042448d891f0896)) (q (ReplayFast.packedGroup 6 0xda66c58d830792346219fcf251bda0f2479542e585ca40cc80b804d00c23d64816863b20710b960188561082a065c004804d0e16404c5cc8e1c816f0db471082e5016e0cfc3348a7b201d0cfe7928f1f1e56157c58788de86230134611421386da0e2c1c481e18426387c50b954903c2386c6f68d190a1e144423284671c4638ac6178dda83c3390c18681e10ace05bc0fa9016861b3c7c1e78f2a84270a3c17280b704263c7c7908f2b042f01342bd42138cd2078680790030ac22ec205bcd7d0cd23512052d4a31e95026e07f817f01ae16743c383e714b902461b483ed0b3901ee0bf809b01220bd417780a503c25454279841101fe1a6c34c8419214612fc8dd80b700f60e942a38213018a031c6a08cab0e75084e05b816b148d02de0f080ff09e6545434c84bf0136029404882f52a7205fc6088687054a144c05b41e1812205fc0f080d7042605d408f91cc8427085c0f080230a82084c2a787fc842705fc0b281e101ae188c2438091087e084c063813300f207aa10bc1e10a060784048817f026e47ac1f585288427140c0f0c09103c204dc93281e1012204dc07681e1012205fc0928c11014a0bd415241e1813651ec20c8025014a024417a953903c249443098217061a4ba41068c01119e084c24790bf21be2cb41c88b0c861b49443098bdf28d2436a10bc4e725d1078604d80a501220bd4a9c861681a70bd414e40a581220bbc928817f0fce085c914850301da49940698287016a26ac753861309e6247c1868a31014a251c10c824103c21172186c17f042e026c8e6922901a626ac2818ea709e6247c92880910c260bbc3f39265016a034418681210256011c19f81a919360e2ca52430d813654e49288091042e140c91480d313563a9c186817f09e6247c30982f5071616f47cd430d85de0bd4090938b2282296a10bc09b012204dca3d838b012205fc09b8133018e031417782170ffe1afc0f58233a71623ba10bc091026e05fc29487e7023e031c6a086190f9902460f4809b2a7207c40488da3192204d40bf808f018a008c63988370d7e4bfc082923b1bc24cf476680af1a864dbc91b412b80461afc0ed812a83df493c52341e1928e086422982411ed504869ca81ea813705fc090809b03c246c428191cd154e14f435d41e182fe0484293947b01360f7c477810582fe008c4d5808f012218fc08e8f0a8137048404d92291d4e034c4d5409b82424cf40bf85270a521a7434c8cfd25fe494401180c5018e46c43098ecd07f2026ca2c87bf279e041407788370ffe07ba082d33d013651648d880c724a2008c06a80e318e628b47ff8727020a285c052409b818e008c0628ecd07f205fc9f480f9013604ae6398174824313cc22181e119ea05fc0f08023018e04dc090910519c6077c1624121826a05fc2798121042e4824071812b0fb6208c29c8aed0049078610b812102fe13cc0f0830f24a208cc09a813723620c44071812b0fb6208c186853915da299a188c2332362085c09081e1061e13cc928817f01de4414069908f0a421c648db8a2d09361232119d209245203549328217024205fc92882330c2602d4a41429da45648a210bc9050242243c24789068243085c090817f09e6247c9288613241216f44824217824207840bf80c5018e085c07187db0d7e1dca10bc1e1061e49448828ad70c262b4481a412182fe085c0908717042e46c409b81e1068a17bc188829c8bdf46c4413813509e605fc07187db0a720cae0d08024842f05fc279891f24a248a40699209211e08cc90485ef0b7a085c1a94233a452034c847852109e6494467a871883c3482492884f312364bf40f0850301da0a1c91480d5046605fc48f80d3211e47342f785bd152e1c5c54c860706a508ce53a8a7714fe29e4514832b0c421e3c3ec954f14f9078648d92fd09e649440bf80c7026a46c40f08917220a247c48c8233104e184c36d423382fe4944279891b25fa031c09a91b103c2245c48c80ef123e441430982330db729d45688a9a84670a748788db5026e0d1409a87230a4213cc0d083cf0ae236a436d82331fa9246607780d30046338c81e89190a421acc67587189233423c1d58a7283c313cc0f089190255078606280c7004605fc07187db1d9a1afc8d8813512364bf427981e1104e23b20f0c539084a06840f0491ba5fa246a095c17f0046038c06280c7024204ac766863f06c9247e9f492650c61110e0bf89190885246e279891b29a2035c24393b10a06188c8f5491d826a2ee248dd4d109e6246606b802302fe48a43ed80c5018e04840298ecd0e5215f42a491ea8887035c24184870c46110a48bc17f2325244e31f93d49203035c0c383df07c63b0c0ba48ef8fe60092470c3cf004923769ef917691931b3439748839bfa043c7ba42ad93c20ab44a383c384820862156c2430559055e0ab83c3079e3e5a0abce0707823812003c00702ad12ae00384aa90ab001c4de484f800e2722224c0070891212e0038a588407001c1014831800e2f52340c0070d01130600384c08903001c240482f800e25ca2d3c0070b4d059e00381669053001c5cb426f800e09ba1cac00707292096003904e903f001c5274807800e201a3ffc00710511fd600389ac8fdb001c6bb47db800e3fb23e6c0071df902d600380b48f7b001c77b47b7800e1fd23d5c00711c1) (q (ReplayFast.packedGroup 6 0xcf459f433f8ef21484236433d867a2e3c2848505173e0dfc24f879b0e9e440c2af8ba8867b21cc10385d3070a2cfc5c986db173d081e19f820707660cf45bd825916fd0cf619e936f07310ece19e875707310e6e285850929a90cf619f839b067a1f0c19e839b2a4e0cfa19ec5ef07360cfc1dc80330bce11643a684ef0b3e152c66583b30679152e19f883f0266095463f44ef87360ee42f780330bce11643a6833f1a0a1184662883f0266095463e433d867e158c19e874f0f521d2489085070a0a167c2778ccb0cc601bc63f81e5188511661cd83b90bde00cc19f84590a960cfc38c8cf68e9b0cfc604859f181d116619f8bcb0b3e2f3a1dcc33f193e0e6c64c83b9191a081c5c7874d107e04cc22c474da4b20cfa2f7c5ef16b50ee61dc87768bdf0e6c19f9527073617bc5b547198b3e33ea2f7cb71067e167c01f8b448b3f158c2cf45e7867e158c1038ba91746167e1e587a72975110e5b583cb16e10e6e1cd8be9067e0e6c22194d688a301dc03a85e68887110c7e0845088870cfc1cd844308b331b412a8be8888711441cd845917760cfc2218c9527ba1e143b281e5186a01bc60c8c8c88b30e6c62a833e873711441cc833f07362d9c0198459179217bc38c94ff0b3e339c3a484a90eaa466c1f583df195d1c661b68373091a32ba22ccb67006633ec19f8fc119ce11642308c19198118de019803d168117d61b6837f06e22d741ef857507461912246c3df0c1e0e8c21185230c7d0e6e19f839b16e210fc19f856308ca12341cd8b5d08a20e64285850516be30641ef896b0a8e0dac5238b06873711941cd448d8a1614242828371093e1e5c3cd87550e9e12322f7c33f19f62f24660803d08e21182228c20708a22e3a2a5c47107371424282839a89ef0dfc59f446188221d8ca744451840e2e7c103833f0a1214142328b3f07373e441bf93f487330cfc1cc8451073627fa228c46910bd0e6e103887307320e6c19f84511f8221a2228c45110bd0e661cd820710e60cfc1cc89f7008621d412c89ff026a508c121897e88bb142428284f70c410e661cd833f10de081c4398875004a0e6443483b510d612a49b3854f23d609644ff43998a0e4f741cc825910d630644ff439b867e21bc4c1839b08ba27dc1e594bb0f521d3c5f3887488bb260c1cd820710e615ac89c836d0a161424282838710be27cc5e9886287370cfc230885e840f0e6c19f886f0a96260c43a885f08ba21a423085ef0f521f1c12a93a90486081c49a8bff12fd152e1cd833f10de217c2ae854b13ee00e41e78465067a1d3c3cd84650a12141424f837f13e5152e22e8869068e21ac43a850b072e1dac37d83bd08ba21a401b825926c617d44ff445d88ba27dc42f845127ba1e0c3cc85090a0a48241b6849e89ef2bac61f8ae688bb00e43bd439b88ba23842a5839a888b142c2828b0687370cfc5f4839b08ba111431b8c8d004a13dc64a83d11932021457c81ea89ef4f7412c878b17761c341218255049e372c6248c6d18c206ec05881b708fe13dc2cb85e108d918de22e83bd004917d60858870888b0e6c19f874d088a549ca9791b11931111622e839b067e1f3431b87d9236202cc3ed8c8d18261c6422285f525711f6e285855d23711f6631b87d908d20d045dd47d9992e46c46018259179118de2328471179202cc1e780390662157428587d90a42183488e8cc1095215c431b47d98aba142c283850515ea531466083970ed61bec88e93630cb24e8a3e6d209088600e42328ce70ef70f3c3bd478f8a121414578477f877a0f3c646474d867e0e6c230846b0efe46c464b46db8a161424282837917a5117622e8c9f0a970e6c904445d87360cfc2b1803919f6119422e8ccb0a961b6c65a454b867e1194284850506e24fd42a546db8a160f7c5b8837f15690e6e1cd838b193e00e41c48cb519f60db419f84650a961d243aa86da87370e2c1cd45ef87a252ea1cdc33f06da142c28483890736325c5ad8c89009a0d443ad87590f361d941cb8c8d0a6a11a422894c5177632549f4949723d514d62848505093d0e6e1c4833f0aba0db42838505007217bc1e7839107361d3c3d48535195e32a423286212976106465884a915e914d61b6803907221d3438a87490eaa0cfc2ae839b079e17bc285850906a20d3c1f580090a6a2d7c5b38a371f4a1fec232810b0cb22dac310841912591c661ef94c5242a304a36dc3eb16e118862858ad88bdf0db419f803929fe33b41c887490eaa17bc1c48cac8bdf0fac5b245e7986a01bc646457b992e14f61bc8b5a891b50a41a8445d876e1d2c3b194008887532464a433f867e344221fc3b500490cfe19f8c148723157c9d2433f96ea0e44652833f175e0f3c21f8cb706e6179c1f5443f867e2ebc1c88ca516ea1584432843f02de0e6c0df8cd112d230c221fcb75072232941bf8cfe87d7142c284804d06e60d4219fc865072232941f58705224210446688b750ac2072419f8cb707be00948cd83cb1a1612a467f851119e110461da839287d72dd4018856110cd0e4643283910eae2eba1c8cb750a1614241c88cb7009a0fac382875506a20de467f43eb894e2dd21c8cb7510ca2d842a68cd0867f00fc2858509039201341b98197284a0d4217dce3120e2422a172c2fb211107f691a867503f902de109836d016e0e1c012833f05ca) (ReplayFast.packedGroup 6 0x2c845368c7f081e119c1548412821b04340a5c4590049043627a80ff027a106c1b684c50216026c19e80350072142c28483df095204342af83cf07221d243aa8a3700120d445de83371959043604d80350662081c30083350d2a1a443458505179e103c5928b290bbe1f3c33240ff813600d4198833d0a16141c2828b1101fe2b7c1e7839309522c1c2078bce81ff1414285809b006a0cf456f83b7177e2c1c2338cc0813700d419e8183082e081c04d85f123ca129c2318183027a142c2828adf15d6043492b80ff24922b4c0b1816502a20fe40a5847d130d05462f891e50d5655620a5c1650a16141456f820707f211f41ac84b9155e19d457d849b18f103fe2318505094e060c086925714c62bac06082070c021a440a8814b0d162bf416f8207013617c48f280b308c6142c2828adf10a2129c07f84ba821b081c04d85f123ca02cc231850b0a0a2b7c42884a7095a043428084bb8d0e031c766410d840e19e40f8409b894e118c0c180c1067a081c282878f15d612ec04d866d0986058c282850b15be120c57d8359021a2aba04dc0c10306118c253850515d612ec2858adf0f1e04f49e385010ca2026a25dd2790a0a298c10386010d2205440a5868b27a612f457e82df85be264a055c6e10155129e283850508c6060c22c8af48903445405544638a16141c231892708c601ec0c381830d22142c0a8814b0d1611645f7898d15b23f24572446388c6061c1038bef0c25118e09e8419030600d419e84170a0e2ba45568af7021b126c0868c0288b300d419e8417876e0f3c66543b980f646ca0c1c18307670d840124183840e04f40c183e10766148439743b3840e30bc01a833d0a1214141d9813d03060f7c1038c2f2761060e1038c2f07724ec40c143b9877204f41c48422877304f41d185230c7e183a16fc2df2a51060e09e80350a1614245858b0315b60ccc0c18ab687672bc458e83cf19da113c67d439386c2142c2828ade86c300d419e83cf079a341209ec33d006a2384437410d99820d8467d4035821a00d420b8206821b129c64f810d17d204f41c98b5a872f15a42f185550b290e4e4fb850b0a0a072444f841d114504f619e810d072627dc10385690b0a17842f185d123ea07aa086c035021a27dc1b68424821b27dc01a836d08560cf4086813d072732343bf8be906c3142c1cb876b0df61d7209ec4f113ee148410383e10c2104364fb8c97006a0cf4283893b12021dfc574849b15ed03e603d842a806b0ecc64f83b3192e0cf41d98393177611641b08481021a04f4277841b08c600d43bf85070a0a03e45908b2509ea485a07cc33d07660e4c5dd845906c21204086813d08c600d410384bb08a613e464a867901f24b1201ac10b006a141c2828af515d6114c64a83b909523232231c3b3027a0cf41c98bbb0a0a326464b8463193e0f4457544ef827a0cf41c983b31776142c2828adf0a0a142c2838b11193e0f443bf8c99095232545838453192d04f619e839306c20ecc22c8481021a142c2838c3f083e494464f813d16262b742da8b16821b2eec28584ef187e107c086898d01862b62086c50b0a0e04344cc899d193e0f442da8c9909e2267a086c2070a16043c0868c9918da24ac33c94cb125d13be103850b0a0a13bc4cd810f021a326463686790a0113be012841b040e141427789af193e0f442da8c99136219e4636825317d113be20d82070a0a043c0868c9918da253433c94cb12a1120622c83610a12141449e81838a16142420c8924827b13cc07f8183027911661c983b317760cf422c84ef1932043c240898489df11641c983b317760cf464b84ef155220e45dd44ef8a0e242425d890488b30e4c1d98bbb067a141c282845900f62b345578ac3192e12ee2298c9509521dfc64f4459876632641c9833d0a0e11640c1813d01fe2ab4240c3d1193d11661c985070a0a102c56643b387660d821decbdb09010ee63a5913b26c50ece1c585d3040d0d861c9833d040e141c28289f713fe0ecc1dc8983021e0ef44c5836113110ef619e8983021e081c2858507077a11641b0899888b30cf44c1810f040e141c2848c3f06c2269a1dec10f0a0a264c1e8886e8773081c2b689ff0ed2174c009801510be31a443485f1068e31649b9886b0f420ee425d8e2e8773142c2828adf077a21ba1d9c85f13fe0cf410385070a0a0ecc4c18c6910d20d1c717886b10de2b4c92883bd15e90ece2628ea68727081c1dc833d0766081c22c84ef09ee0e4c5f444f78a16240a1c9c207076611641ef8c8d193e00dc348850b02a2052c34585610efe0e4c88e8aa90ed61bec7e4936289df0cf41c483b2894f326419e8c9f07a2009222cc38521710ece10383b30873490464443b9a48227da1d9c39907721d7c38683b3193d0ee61cd8b5a87670e645ad8399094e2fa21ccd241040d0cf6103833d16f60e649208b8e87332e7c1cc8ba308be142428283b317ea1e6c3a7864d16fd0ece27b8b9e87332e7c27b839917262e7c19e8b7b10e6081c28485050ad20e242ba83b30f3a127c2278b9b0b4e16421d9c399172615d44398389040e15a459f859500661bc410381bb00c6012c5c1953b039a2e2c5bf8247170d0e6659f8b9f06e2081c284850507d61d6c3cd849f089e30945cd40ab8bd602ac21c433d90e60cf41a08b8e867b0cf42338b9e867b)))) (q (q (ReplayFast.packedGroup 6 0x1b9a0c1c08d18c6094c1974163978210141bd41519c6e00920a5c2a10451050e32e83f6827b109c7d4412382521ffa090c17f024504365d2846f10320c1c77340ff920a24542048932815715f41b2407381c6039441b406f85f60b9201ad16324c9002e1378300800b15a42e885588007002c0018005006a217c0378cf719f600941da8cc10c1e4da4090915e80df009400283cb19f5000e0028003195d002e0028207192e15b40054049a12a4afa005c005000600d4657885f0156325a002c20700e615d42b4800500de002c233803d0a12141443a8b4507120dfc2ca80ff093e06ec0248b730f39001603980050aea081c2b489f3071201bc0058467007a00d42ca81bb16e21eec61d846108862d7c30789d90be90016037800b08ce0dfc00240ff80e601bc0058467007a21d4607860f08c22fca039c00316ba000c037800b08ce00f4284850506fe127c3cd874f0676157c65a400b800600d4103800b26c23222005c00b17d215d4103856900e627dc03780c101da026c2ca826504823122039c00b071227da037c003006a081c037807313fe2eec5de856d01570e1489c407380de00d41038073015601dc03a80e5073211445f48c61191a30d43b5871b03ae0a9c11a940b189102ae01a812722c501ce03780ab006a008c03980ff023a18fc65c40ff80de00d48b18073806a081c038807318221674883939f26c2114464a8481189102ae0018439040d01be01a820700de17c405591e501fe061c08680350082008c05983b90051043603880730b3903fe01a80b3021a03fc09390e6821b00d401180b30082000c0388ecd00521114029845f22ae32c207fc035008203fc039811d012503fe10385f10b3a4792055c9ff00de2d041bf8bcf0156131409e80fe815727fc0558143179e10640868bcb079618820a1c0ab179e27fc037850b0a0a050c222845f01fe0ed456f414380062ef44ff85090a0a0f7c1ac8bbf076a2bc2055cb4106fe000c5de89ff00de00d4103850b0a0a02ac0a18abb07be2b0c08685030955050e5a0837f0156000c5de89ff00de142c283814315722ad408685230a42195a0a1c003177a27fc1ef8bbf179e04f628c8763082102ae0018bbd13fe142c2848ab707be2efc55583b5179d01be0378bc50c6e2d041bf813c813715a42ba8ca280df026c1b6837f16ca000c01a820716ba050c00c807700ea4d745af8b4d227a01bc883876701562d420a1c00316ba15d401180350082081c0a5856902864d720a5d16300ae006c020811d024e1ca204dc14b007e00d409e800508be33a460c8cbd013633b2002c5090a0a001209ec5090a0a113c09e414b8a1214145fe844f168a00cc1bf813d893e141c28487970f361e043a784310a660cea002d3f50c99000e0a88003000a33b207fc035177e11245e54003827a03fc0058005040e27dc42f886913e6157c00185f107d621ac3aa87490fbe440c1e589ff1826260a09ec2070ad2002c002813d0c76325209ec13d01fe0014001816316ce052c22f83cb08b9058e07f855f07d61d543a487df079605441f587550e9200140b18034827b001401a8025027a0ed41e5855f02960fac3aa874902a2058e6738ce922063cb45e24151984a081a0a5c03516ca2dac2248b5e827b03fc10385690016001401a8c9516b601341cd875f0eb21bc43b28451027a052c5dd8e3b037648320a5c0b30d0a458a09ec00b01fe2d6c0058c2107361d7c3868be90ac200c40df819681ff002c2bd837306e22d9a001c50b0a12157c1da8411000644841a887491e1d026e1da84110ec651c2005c2070ada43a401a4005806a081c9b0800b000a325a005c005006a081c005844d08a6026c9208f2d1931002e00285090a0a002c3c1879901fe14f424f40ff806a1d5c36d89f280170014103850b0a0e1424a7884330862002c29b83570eb61e6c29a836d06f2026c85c8b5a813700d42d28206800b142c28385090136113c1b880ff086610c4002814a81ff142c28487830dc21b7c3a7834f06a214bca14409b806a026c22d845517923cb467b409b81361d243aa81628137141c28482a9086610c4002853306760dcc5b34035806a026c0c1815101fe04f45e4845b29e20aa63c186df02c70fac5b3413d81fe060c0a8833d006a00e428585070a12113c1b8813d086610c40a5c00b0a661cdc1a8413d806a060c0a8837101fe113c19e80390a1614243c186e10dbe1d3c9f2834e81ff060c0a88207027a052c1d980ff0a46058c04d8035178a339c23386db16c9060e09e814b076603fc291852107be0e8c3bc863f07121ad20a8c151195d058e25485390729054601a809b177a119c0a8813d01fe0cf4103856902c6106465a83cf0c41058e2838ac101fe0ecc0a582070a1213c42548847077a2afa0a8c14b027a0ecc07f85230bea00d2086c46708be2f2a07fd535004a0cf401a83cf01fe026c198850508b22f3c254840f126503fe0a880ff0a0a0d84086899282a30cf44708034821b026c19e8bcf021e341207fc09b0a0e141407f836108162bd207fc0ff021a058c012809b027a00d4198833d0a0a0edc1e78ccb179e0f7c2548cb5081e05445614163827a00d419e85070a0a2bd456683b7079e332c1ef8cb502a30dc467d410d813600d4198833d040e141c282810d15ea0f3c22c8bcf279e310c27c92b50cf2) (ReplayFast.packedGroup 6 0x44cc8c0882f001e05fc049844389620092084c06f01da10cc8b285cd00fa40f4898922d24da15dc084853b241a076c077817f22c6110c36e832b26d2274410182352941110e2bb853b01de05fc0c391b309221f548c04441a45a07ac0f4815d02d6212a219c06f0b9a10cc63d801b0873460452b443394ae173413b827908da10cc0ec905103d110ce39f80ec88634bdc89e8657110a15144068ace882f0f24012441587820092209c2b318ed0e5e0378396882307241c093ec82db12640b6416198a20582207cfbf004900e601c8033007e345210ac40f06e60852207cd4528aa34aa1a8c3511a5a34aa203d1ad12510fe67d4802487d7010405690c080131584a3b93870e1600245cc43b38836172c3e9439999c2228a1c2c3890b2d0e0e25f912f181636ea1a5d23f0ad21b34404434585d204c644a89cd12ca2fdc44b41259866032a090c34b0ec20e0a075c1670049037e5338811099a132427089a081173a142388f7080e307c40f582ef026e08ca037c02500e207342c7813116de03ac0f881eb024201bc388858b0b0a008c04585af279e2be40409369174236eca9d83b28117022c1a280eb01be0cac6ef8df30b5a04941bf80eb01be0e141208cd4870b0904705434581d607c406f806f1376022c0b1cddf1be609641eb413181d607ac090807101be07340379265226204c42d793cf015e2be40408bed17422cec8ef413181d604940458166824b037c03881cd0b1e49ec1a2412181be01c4388858f0302048407581eb00e207340f882ef17da01bc09281310b1e16140b18b3b0c8a48240b3caed0655058e07581eb00e207340f882ef17da037c03787110b1e161409281310542140c93286bb016a0fe42118a5b2a76520a090c2c1225648a2075c0df00de03ac09c812081d703ac9dd915f0b1e162c89c807d01be01c40e6806f0b1e058c0b38345a2360b020b3c7110b16163c2c2802309fe14046dd86d3167611b41b3847f1d060d120b1c71106c2058a075d15f0b1e162c89c80df00e207340378711004607948e3838500fa0b0441385e301d61354259867902ce3912075c58f0b1644e403881cd238e0b0441385e327761c442c2802305fa412c23f80ea870b163c9ea8b3b0a02163c9ae87110b16008c3eb93c30c1e3ae2142cb3b0a0103ae2c7858b2272037ca5080eb0482080ea1582851fb903aeaa6820306fe0de475d40df80e201bc06f81350615037e2c7858b22e601c40e6806f0e2216140f581f12a7604dc1c280df065616bc05780e501c61e1a06fc5850b1601c40f8871100de07342c791732a7604dc1c285e303d6008c06f80af07322bb41f5912b031a155c07543eb80fa0b021ccc1f1026e46cc9ea40df8b0a162c03881f10e2201bc0e6858f22e654ec09b83850bc60e6443d81eb0376008c59d92ed07d6037c6f985ad07ae11048c381970e161d447c8807d0582101c3d58aec880f06ec2c7858b22e616141cc81370046176c41980e50cb212cc41881e30b36307c6fd40df81be16ac68e82c087d7008c3eb846d1b7613f21c2c1eb19f24c649e187d31c6e3ea450d8af925da0e1206fc6b30c1e0f7c007801b01be108c1d185230e510ef65fc8e9c827f04fc78f43b9983203b21d9c1f103d633e43e99207072501be045806f0e220d82037c071039a1c442c5858f0b0a01bc1e387f30dce178c1d980eb24ca44c469881ea8767038c07291ed08460f8c0ba81eb03e20af45f6406f80e207342c58585076601bc03b8c7707720c2c09981e9279e2fb48f491f504462e521dcd1e7021a01c41d9806f00464034388858f01fe20f42f1842307c60ec41928c570dd604b413743b380464034388858b0b1e16141dc810d076603ac2ac91e701fe140c3fe83250baa178ca1e43b9861633f4185811d0266008c24880e3018a041425d81e9015e13021d9c54f039a163c075927b21d6140c0c693bb058208b4894407181da01c452b43b1a1223db21cdc02507960f047b043998046202c19e87bc872b00c443e4393870a07aa1c8c4db22a50e168fa85af23a617fa1b9c24d08950d961d88996840734d41b88d3680e3163c1b2858b18ce40f403e838500fa163c8d8836500e2162c633820315a2163c1b28372840707c403e81bb0046078438882c124b601640ee81d9180a080a1c2d22d05810dee5688373834a0b021b2c0710b1e06ec8d8836506c60cac2108db529421c8c01291871b960f3c3858da920ca1bbca7643658b16163c633903d239201c42c280eb0d0e07c40f584d1024e46cc0dc436387560092101cdb1080d049e89e8bff228902f61e787ba80e302f48af80bd22c601c403a82030e2201d403b80710b16008c4e1922d0b1e02f463385851a4619fc3de86990d9a16c41118948817b01042c5858f18ce008c0998127023a19541b18685011e393c0f480b3017a1fe40ee878886c7049c09a8cfd0082162c2c78c6700461244671813500ee45cc0378024842f0d8c6fb8d4f1e8a3dbc10b8f4e86c719a46d4908b20ca1584026841486c3232430943578ac629221a8c1c9038639ca1a7c7c509c50886010822103c50cf61388626866f1b9c012433595fe0a5c5454307907606d217dc3a703410b961f2836285bf008c64942a9801e00646a042a79aba467207dc0e301f5000e001870284cb19d4337846c840f178421341d7ab02)) (q (ReplayFast.packedGroup 6 0x375c0778617039605dc30589b522ee275a094c04100e2004c2a4862922a615dc13f40a58082028c0388011001e0294036801703ea087c03880d5001e0044020807101460294036801703ea07ac0f8812707f60a0430d869b0d4618948c580ef02ee04a473f867b23ca148c0e5821313ae300430b8a950c16292a0e5c0a304c6072c4164263808a08464da861683eb028c02081eb03b204c6289940880db06d4420806c814b07ac0ee81b514ae2cd2051c071008a010400a8011039e069403780a30b1a032c05281f103d604c42d788ef2a76110a098c1f103d60afc420905b17421b62092c5af02a102963f38070814701bc0638071039e0694020801103e207ac15f80a3019611544208ba10db211b430d86890aa245ac7cd860709ba2372051c04100e2004402281cf034a0c7c160806f0aee118c22a8ba123a6451492d86890aa2181c3b883a7014901c603881312516031c0228041001e028c0e7857700de06e409282d71cfd04960e78187251616340f581251cfe40f40d486cf17de174401293cf0961028e02081f503d607c41b680e300e2031c09881bb008a004400781cd01460bc48f986cf1bae54ec5bc802517da291443d84bc814707ac2c781f1030e4a2c3098e7f05fa1a247cd82bd0c1605d40518419179a00920fac07102624a2c06380450082004403781cd08aa352c43d816d1cfe098c3448f9b0c16126c7ce8dd110a63dc20b6cba1260e375a038c041008a07d4098806f03d6073403892ed08fd01c60fa8041008a04c403781f103d6004406582bf00e216bc22a88ef02a20db41c482c707f611b430d8045050e06ec02082a30d1245acac08f9b249a085a038c04503ea04c4037804100e20a1c008884117421a248b5855127be05b47cd41f5801e04c40e78577037207cc0dd8041002607d41b6845b03d607641148a05061e30ac30982110e423b4c41641f5826201bc21581f4881f08e46f541f5808204c40e78577008a129c21c800f037207ac0fb81f108aa07d42078cee887304c4037804121560b5a207c0d70b7107d6008840e829b159c0fa41318982003c02084bb097e10e40f882e903d607446159189063e314c09892ed13ce4aec0a644c1801e460225fc4bb0082004425f88410a8e14fc3508592897b16b425e8df2897f003c8c092ed008207ac0ee80450022103c02284bb008242ac309887b00fa52bc1b6800f230207ac1c28025015e16b46f9897b097b4e1c9f7888e89770a9414580450082056c0f544b9836207fa0adc15b051d0bae10681cf0aee06e216bc1cf001e15dc0dc8045008207ac1758d4b05ae011402080250856281471042d785ae51cc56442eb884a0fe20c9c19305d602c48be80e301ca03244df883116ae153c35f884085d70bac25c407580ea12ec0c09162897701040c984b905d60a8c14f8513137d12e68d9942318a23e3c91144b383b20b02256d1b301621fac96b80ee8957160c6af407f9fa62a0c7638469212500e61d38fb8805b00e48c38d49005a37c2014cecd005201fc89143bf877e20f203fc07f02e9129e1e38024890301ec8a342b18b9a172c158447f884e0fe223ec693190111c635c951f0ccd007e32087ef003d045e08b901888df1c9c91f44638ad20d7a0d9c1b315c20a92230c0590479117e4af920086e30dc4a1791ff0c991176309860d128d0c4629d921e851f361c0128311201640cc14783b5079640741dc9030851f38948198461206655248058f270ac238940e4854d051e312c0fa901d08be408c80a8e770c1d0c462318e2508ba0e1c80a8757204640cc6c38f270ac23c74188445d88c611747124463a06611861a084172045117e1b686dd07a5117636e9138867f005c93041e188320cfa0adc0251c3e38849b481e118d6390c0e4830c80ab16fc07685770a7606ec06b80550b7e056c22d935d06be15ac0f086dc82b7056c068805502d6064477187f483c346dc0f0445b8376163405b44599852351201ec03f1f9900ee01e803b293111562a3853f06bd114ea4492e325b609f435581d9040a1cfc93b4451839252d2226c2591ac10eb62aa835e809f013c1bc83ad1c7502ae1f380aa889711a441a4445aa3a22ca15dc46d057617e2005c00b0491110666e8a0909ce27e2219c25304aa251a218ce2711350e9e1278b6286bf165403785908657010c45d4109a62e1ce207dd25b039d0276084801700de173401181eb03e207640ed82a5261203ec17e82f90d962ccc63b809d06550be68ad88ef0c924f3a084c5cd002e01bc03e81eb03e207740ec81db053a0a9493282fd261244c436682f908da1b2c32483a711dd02762e6820502ba005c89580e91ab21734102809d238e4bb400b912b00de008c03e80fb054a042442188cb21a24bdc7e384af0b12291444285fd237647d49e1850124ad042603780170b9a01f4152820502ba471c976852d0da614a413080af16de10c4012816713be241200bc43302121b4c34d806f002e40f48988e5d2572122a00bc5cd2612008c00b81090d3649cc36686d5207a03b493680b106be2e02219c1090d9a1b542f1806f0b9a40f4898922d24da15dc29d80ef02fe10cc81e89da8867079478e895b1b323cd482b90530ac2312c18890430e3a4132084c0ed0866459403785cd004604242c485830716106c52b8441015e076c0ee80052392) (q (ReplayFast.packedGroup 6 0x257438f870685af319c2bb9165252e01bca3c82c50366250400a8300858b184c002c0230d9a0b142c18fa303d20b5c2e681dd00090b5e16b80bf03e20b9603786f285af0b147d185830d9a0b5c011818d0b9a001216bc1f1017e4eec0f486e300460b141538fa30b1201bc16b93c319f236cc42a90a10e750b5e16282371f450b160378c4705ae0b1421142d780460d2c0c542c5817e07c40f486cd058a15a450842c588aa0eb4633864b25da4e5a118c231114d0ab61198024855307fc66d8200839749849c1924680733ee401c94b6835f0ab40d7824f0395049624e901f0249021e04380ca8467064c05f81fd832601ec22041e780a20a720c9c19309d6258427689fc8327064c8aa81e709d227e20f3d15512c6064e26291f2827701444d4411f8446429c25540fd80a205fc70c80fc823b014491440fd80f603f403d813b023a01440bf8aa305de047c529413b80f602fc552811d02860a845518a2f17ee04ea0a1c05125e20a9209dc2ef14a504be0288ea682470144076411f97ee492c517411d80a204ea07ec0bf154903e618583c6818b341c06240df80a20c2a063c0bf0c25028e34680a2818b34946d58dd2817322640cd88ae811f0bd403ccda300a301448e18023018a031c0478ecd02ca05fc02882f5255203e403d8ee30c7e109c03c8596811f047402882f509b20c62028c05100e901e64b8838c80eb07a409981ea80a30314063817f00a204740954051923a031c03a813312e20144119407580a24e2c48e807b03e2023c9cb8a3d017e14fc2a78bdb025e5024012832f01be3c5a028c2ef03e203f4063817f018a35e4071819300f203e403a82a505de01440fe8123017e008c26c8ecd01724b4c03d811f06da050c106411f8922047c211934a83270bbc0f440518046031406380fd1af2136476682ef20de01440f34143804612ac08fc61315ae124408f4123a5ee01e44f64075818e35e4177829f00ea0b1208fcf711ba243743568f9c80eb01d40c940b985de03f406280c702fe1afc25287f71822193c05c40f9865a03e494d80c5018e01ec0bf802302463b3408f8d41028648842eb808101cd050e0378142823f03e407181cd023d048e037807b084e03e42c6817f05ae048c1549193248a2642091c0c5018e1afc091807303e10b5e05f929b00de031403d86d90c26032c2a88f9b22d61a24ac08c7b182e04dc7a44143ab024174147411f818a031c0118ecd028503e601180c505ae023c08e817f018e047c76689130d7e03e41a18d41104e0a8c16042d785ae07c208fc2d701f2047406280c709b205fc6a0808f06320d0c08f82c10256079a16bc133026e03e40638343094d047e2ce8717104d03e603780f8823b047c08e81f0858f0e9c32d41898a8206220d6c44f06e1003e00781ac857b01bc18442bb8ac2452a06dc62301b509fe2bc82e484fb00fc1ca427b8ada18ea00ec01b003909ce1d38fb684c715a434042378bc6201a109c36d211d07f6312876e83f71abc6f241f598f609e415d41cb8472094473a41af928e086411b82ac8313153c2f9913282ef10c444e416d86520e9c2078dfc82531b4c0c441259d360c92077c5650ac2433a052cf971f62507485740a39b52369c6d7409d867e295a038c041002600448a990ed23a6144c40e92f880db09cc0fb8174802b01b403882a1014602740368071008a010400a8013002207c40f581d903ba029406380d501ca39fc07786170252049434d86770cea23bc3df91bb01764152092c1eb104a207c09281fb0a2652f2092c1eb03ba0e4409241298c9219c419388ee824b0db4236905b0c4a18ac2ad91e103fa200c50e93ef0d1a4ab2077c5cd0d9a35742c4905a814701b403882a100da028c038829f0419028e04e806d00e2011402080130022003c0f881eb01de0afc051812519f218ac2c7841f083600940578fa712f6210a092c1eb08da16a42e48711108206d439d40a38022004c020806d01de01c4092806f14e102760368071013a028c092c2a1001e4982051c06d014602740388275008207ac0f880a5008a17340638e7f04ca1b2c17c409d818e0274051806f008207ac0f880a500da01c402280150022003c42d920b1cfe12bc16082bf14e20fc4414856929423474101824306a5027602080a300de02940368071008a004c008809d28d62e8204ec06f03e20bc40f581dd0b9a44c45b78c4706c2059454f907323c202743518c77098600941eb82fb12f6059c23289dc81470294051804103d6031c09281dd1cfe04a49768041002205b421441298082031c052804500da049473f81eb03e2028c0388015002609d40d28c3304ca1b2c47784210252150497b8ba70c2d04a60d781f704da0764704834d1936039405d8c10824b01b403880a505420832077d1530a9e474a052c06d053e01c2051c04100da01c40228011001e07c42538137053e07ac0f880a321da076405282c1211e073425740a58966151484740a3824a129c17e81e307f219c433b882480db01b40518071001e0354052827d05021a6c3518307002e165a052c04121da01b40518c47281101b609480a500da30ac18f804103e201144db84a680db01040f5800f0022011403880a302520294092806d03b207c42538137098a004c73f92c307f219e4338867725da175c084839108da1eac600861b04f6) (ReplayFast.packedGroup 6 0x295c0d181bb231501560388025033a0d046be828f1c8634646c583cb1b120ed46c084491b0a113c1c48d7f06da120c02a8d57131e0ea46b54071804a362c0fc83411afa0f2c1da8d8900e236020fcc025033b360c6c5836907824d846be4071868215a40128e431a3201dc21a8397251900e62bb835f005b02fc29f802d039a00e4930801922be2e8201cc203005a07344af85bf05ee15ac2a0853f017e00e42c482a504ea067436591f3039a0a9413a81f903d6084496f80710c2d089e00a85a0842302bc0dc41f983ca517491083a50373109c158419d8bae07e40f5830b148e056e213928280e32e9c3df80b3021900e60388039005a07341018597244209d436685cd22ca1b2c8f9842280e300b401c8275040615ac0f281f90d960be4038802c8073080c01681cd05ee0a92016c2030ad614fc01c802d00de16340ce81a502b607940129221221e0b3c176822682b707ac2b5803902b506760ce802d840603b4016858900720bdc2b580bf0422005491c402d805a062c10182f7002e0b02075d15f013900b6075820305ee10ac0168fde81d700e402a921e8073080c17b8039005a03ac4e8858918020a5c14c889881d716341bd4039807203ac0d2819d8406163417b832681d700e40dc820305ee06742b585410ab603ac1b6858907120c8407691e50c2e069e4018a1d27de028a01cc20305ee0a2c10182f70b1a2b4403781b903d606741668191007240f407681a705a2005435886f68373080c17b819d017e06e41408325034a0c9e01c82c0864b02fc0ce820305ee06e414080eb8b2e03ac4e842818a8214fc2bb8191186e1624548903d01da14eca04883f05021aac74741b984060bdc2a0853f032206e461b828a8373080c17b81b900de03ac46a41b9840607942bb80bf22be109491081b885db19dc33889f1084a48848b442e583e21b8c3be420383e21b8c10180bf22c60c02101c19d0a8202fcade81f0833b067423c81910a7e150461b926105e207c44f88682833b11e40ce82ed058106760ce842f06da10ac016403986da062c01c8071839a165a01cc03906da00b40c586cf085500e6615802d0682062c01c937120ba3c3201cc36d0316165c01683410072032c236864b01da1cfc939403986da062c2cb833d0c5600e202cc57706bd00e692d8202805b15dc1b6802d0ad60d7a016c36d03160b940e6882700b206942c083f524fa15041b6897908f230ac32c8d67045607940d78039005a129c6098a051b9e26d43e08e210bba442a02cc82706da496c17281cd03164dc402c82f10fa901660e6925b26e2451402c858103e207a422a939719be01c412442e586da165c0c5c18b00de03ac1b692c3159648342b5882685bf463c42c8d50831703ac037836d188e0c9435585cb0b920b7c231856b0316295c4138697085e0bdc172432581d64f0a184c6cd0ad219bc1d642e5a3761cea0b1c73f07e103ae03785e1017e03ac0b182e522be4984a2e916300b6079497242e582c60db417283970cde016a172c16300b610bc1b680eb02c61d5c05f85e10d9a01bc0f282010d4203848af93bb06164d742fc8e4482c7295c0758017017e0b92075c36d08aa01bc075801702c6498400c8ba082c7295c075c36d06120d040f582f906da0c24217805b00de1a841a085e10d9a19c4365855504ea01bc0f586a106da11545f680eb02c60092075cbed01aa039400a80eb190e0f62184c3970cde016c03782fb8ad20f4a003c187000d08b61168f7285af014443842cb8d5e3392162c65908b90b0e17882ca857b0bbc03c40918c7e0242158c9290201080ea508f0d046a080a138c1dd0049036e06d863883c710b48ef41dd9f5207aa0dac01503070144a11411fa5ba489c96d4105a1c24b6a080c3650049036e11482b1016902ee037806d95960af202dc06d2a72016a036c06d017601bc35080d5030e01ec371882b03e101b603786a103e209c40378c4708aa1b8c0f4806d00f6098436985e108da4eec161822e80db09c4002801300da078c2f185e116321fb205dc00500de311c91f80bb060101b637181f1013e0014037805b188e48fc0f481f1002611549cb86f500fa12cc1cc84090049016e03c80db00da016a06dc06f00fa0a9406d8cf903d207c4009802327162ed408f8dac80db0014280405b800a184c3ca80db0b12160c009802300de473463884c700b61c7456589b900d9016e0f8838d0086184c3718023263201f493291cd054a31c4263810100b609b418041018202128c69440db8b0607a437181f10026001403785e3109e106c3ab80af00f213ec092915f036a26e48b1806d830627a2009c01300da108c162806d03d202ec0ec806f25da319ca3c8300817707c4371809e80db004c2f182c50b9a008c0f886e303d20774255806d013f01448b1406d89b60c02009c5cd225604740f8832b0046004c0f481dd09561b8c0f88583058a17341c6806d002a036c8d190d501ca0faa036d26522621184180401380264bb40f8806f057a459494b8c6728f233bc774809f244233e416285cd2256121408280bb00da0394180401399f201bc16285cd225607cca0f84870026124428f8c7521923d7c6e08f932132431c2ae80311f5a15ba009d41f19f21734895848722ca4a5c570800500de319c2b581e9104e07dc16b801b00260a1c0118a5f07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc6f140cf8322378c0678e5f04b237d2067cdf50322378c1d482411c21027e028840a812b02c40fa403580ee027a00fd1bf03d6077c9da4003800601f401a800300b6007a01ac003003e01bc0a182c10006007c2e6806f004600d43668bc70612115401c9131238e2dbc54f926503ca058c3db91b1120a156c0d3403580060b042e68e7f05fa517401a926c803f0b0400b8003803e000c476401f803e226c3548095252a465c167409582a62434354929511b60c7c6158c5312162444440809503a2029e74c86bc812b314c4408c2b12220c7c485929511b6488487b86fc8007243c3b980950006029c488890d055e2204066c1190049029ea1382f10c9605640b2815f252e452433e4003861e02540018fdf059e033c0764095861e3f7c3b981a502a6114a001c01501820c3c7ef877315a22434066863d0d4a231c1a480b1012a243c30f86c90ee60bfcab587410e7a1c9400180a70b86236c96c8902819b1b24187890f002a03043b98ad1118e033410d80b125f21afc0ec84a503fe22040cc956b26921762066c8c7061e2b443b980cd012b220405f8095059d0336364890f0ee605e4ab587410e4a029c46d82650586242408a8910814f0b840bc825b043a03cc1708289061e3f7c0dd877303e6243c364861f2b6604443a0873d04d21cb439980cd04ce029c15c4153853e0a847ef40cf817e007c03782c108f225d4143888103e606ec48788c7121a23b433088db0c3e08740bc831301e60bb43a087430e7a469413489030e5a1dd4399868f0c86054c06785d90572543c1ed83dd08021b92176d2ed244206640e895790bb1007e93586d1086e0b4c94582a318a60ba400f890a859f231c48788db17ee244200fc91111b622040bd84e5121e007c5fb80c10646231a166c08b039209e613c8daf1a6a11a46d442b18b7a111c13142798d5e34ea045c27901163d12145cdf51ec60f447b042818f820dfc22c427b802a011a135c26b004908861109152849b037c0f840598ad601620d9d387009a426a0c8d36d0061058601880fb049a208481282d701f215ac02281bb032215dc2df9285036609b466985e526324f0c18b805101ca0bf48d98160849b03ec01881bf80a208e207dc1bf0062409441080f904f603ec0e4824d1a7109ee0dd8ae1250903ee0dd902510423a0407c8f6501f60a920dfc1bf04c307248128d3901f2093612c8dc6837f06ec7409025104203e48ee8f6501f709b4a1940f19a723a040df8e8c80630934018801701f241fc96180fb1b4a3d040e492a6806300c4130836d01f636942ba918b1e8203c413d91371f1109ee018907901f615d48c5907f1b4a3d040e488a70c5e401c8d0921a84c303ec2cb803101f636941268f41039241e4a0f8b3b119506ae00a819481f703ec80381cd049a00c42ba92ed035653ec102897903b23e246d2804b03e606ec07c80f11e8222c4382870f033e097c83f8697185a486a0d5cda501f6401c07c80f105023d0207dc0311b4a0a1c7a0827b04c206ac07d426184c200c47a0857506b2118c127907e84c300c46d28287039e3d0413d81ab0b0109361308f41049e0934123823520fe3afc81f8fd1281602c487682ef21cd09867a0900701f203c41308da511621c2c37781cd1f12012c0dd8b14850307347c4836d226d0986803907900622b2c7c48f411b4a03e4078913706da165c03e82610732125c8ed41518b5607940a840319e82418c83e85611b4a00c40e4804d11621c2c377882700c509ee2b0907c835707241b693ec816f15dc1af81ab016d09e63578e7b08d23d2a08bc17b022d09ae1358e1b1a3209d61bf828e84d70db450b8e2121fa1234786426583b23dca131c3550d5e315a129c341225908e619581f0846f3c5411c8f70842f03e40764211861a37b20fcc5cf01cd075e03780f914ae005c4e740f981f2184c33c85530c2602fc07c867903ae0c2c0f841d7839615a410895530196072c2b482112aa649948e68613017e03e433c82a30376075c1b68f811ca617c42f991e31fca009451081f9110e0bcc129823b077907e6164881b208e07e47c142118c2603e4339872e83af03e40e580230ad21154237955104c503e60e58d4b0ad2072c7c08023042230940288fc3259a184c0dd82a30ffa47cc11b80f90712109c1b692ed0616075c182821681f3014407c8024846f4904108c56903963e040118211070e0e2c8e6947b04ca06ec309827b017e0e0c11b92ed077624a484d90c31dba3e546e1804f218908de2b482650c2a17b430982a328f64c2c0e5823684cb072c7e142118ad2072c10885130c2908460e592650ad24c2c7c082a30c2618548f985ed046e4bb410881fe846f032cac082651441080e3618633240a14720e5c3a90c2615a403e806f054a03544f780230d9a1cbc96682370b9a072c89341f9876a30ec798403b807639ea0d6c5692519068e012855109da4c320cec929221e0d92038d1091b8901560388d8b004a06741a08d7d1c860f2c1da8d191b12360403b8a39086a01540f0846d0bc619cc36c818504d501560388025033a0e246bf828f0682390c68c8d8b1afa0f2c6c483b51b0211246c280550bda2af40d182791ad606b46a241a380e200940ce83411c8634646c58d7d076a36041e58d890bda015455e825f0ae60e246bf828f0892361423b836d1aae) (ReplayFast.packedGroup 6 0x4f542cb80050509043661380f902860c2c0f2915f021a055c4dc9181053e054a0abc10d1141054e8ed92ef0c2d054600282f70c2d050e07c814325fe0bdc0924143804a064c0f2830b02a20b340a180050c2d054618593bb22be2ed40218151000a50d465f820c82a30bf492b81ef098d050e0128193059a185c09288e3245a1b4c59b402380464a7a09dc0230311047e011811e8053008c0144135804604ea08cc02323a904560118c3681b3008c06c411180461f2a041c0230105043e01192aa8207008c32940f18046460a077c023194d03ae011905a8177008c85940a9804644ca052c02318e501c65808dd4805700fc32f846b005501ae03581f11a8e03e46cf825901be0b22035c06b00e236641c58d8f06da351c6bd81c7049e367c2868c251b2d01c603580a503e21d5c6c786e31b3a351c01283cb076a366c6c9843522ae0e5c03840a580d6165c1a08d8f014a35ec0e68003084a343401292ed06663e6a052cd47050e06b41278d9e80d7351c0358d8f1b2a10546ce406b9b3a3654035936d014901c603882c8814b0b249b0807184b2367a035c4171a35005e81c82431f790016035801705ee30ac8de800480d7072c03780bf01d5005e00b8039aa7200d60c58002802f005c7d180050072295a00bc0bf22be01bc00b86cd0ce2079401a85cd238e11b4599809c806b1b3400b80bf031619c40f2803480d341d4006403580de15549dd935f184e01a401a854f0b8e16c42f284490b7a476a01ac06f0aaa00d403b83a5226a106c2ca40698b12000a01ad3bb26be15542d88035239a1db201ac06f0baa172c103800d088a41d41048e3c80670a5414b88a6802f00cc03780170d06008c15382fa8067005c0e58682802f01bc01980bf2776457c17b8017006a456c8fe81b70e7500d60e58033817e457c52b80178d9a00cc3378017060d00ce011915b1aba00e200bc1cb002d00be79c81f1005e000c79a8d4707021d5c799402f8716309c79984171bdd00ae1a787e4801b00bc015800d00de4c6467c81f1204a208400986f2805f00ac01780f9204900be028800d0de900ae0158217005d004e0818012805f003437a802b801a07c401581350082003445d402ba6da00c401585db1ec2432c68487090e2a1b5c01a90ac80570094037823302c20f2c7b1806f046605841e584c500d500362ed800d0066033c08880691ec60a2c7b08d4d1eca00ac61c87c90df21d441ab8e5b005d01a60198111019e01bc05d80ef02c251dc38586f900d208cc017810f011101a601980bb02220644006943c806700340198331004a01c4034800306fe0efa034c00d00d2009403581e500660f2c7d785a3007e176c8888c1f00de0db461d88a70c0a0444866406b80de432c11981c91b8901a6019800d07363d8a019c00d00de058401982ad1ec100ce037803102c2003401282332512432c6e1836d070e15840d9402f832200bc0b0800d0bb63b747408edf199a251a006c00d00d200cc01bc1911db500ce034803703ca00cc006856700d6072445887050e12447c38a8edb066230643c88567066201bc2ed866902320db484e8e4d014901ae6e08069806e0794019800d0bb601a46e28d391aca064460c85a3066200fc16f8db906720ddc1b688231ab63f044b74069806e04e40378069184e00c48af93bb013a03e487386ae80d300cc01b81c90a1e309c0184037806600342ed80cf022a044405d803701de00c40b081910ad6065c76f87090e2a256476883471db607ac0378081015e4f3c98c8cf907262cec4268842806700340378e8103220cc4019811502223d940f581511ebe11948ed4033801a3a040c88f6303ca306478183310b4601bc2ed8d4d1eaa23a40198747067207cc77c8acb06e90036012800d02223d8c12c90ce801b030403581e50272003413080c10272457c07680f9184e00c41658c3b06da062c4138575050a0d9a006cf03031e168c8af806f001a03e404e400d9ebe030401785db1eca11a40068c27006223a454985b709524572006cf651ebe35348af80c1005e3d7405480f1251214c41c38069001a3d32078cf5f1eca11a4060802f00de176c0188a93013a16dca888659047a2084953406b819e0f3c01880f11a9a48947af83471eba01ac21d8f4c81e3033c1e7803101e20db49044119a29a0aec7d540f181760584018825900de04446e385610e3a568c84f40bb8176033c08c80f1028605bc12c8ede828702ec13040f1823201bc05d8115028609641b78acb01e1050e03781190662176c06788a71b9e159ca3b87090e2a0f3c05e86050b7504660888119019d02ee06780bb022204666e3811906fe432208cd0cf1b8e07240b740bb80de180405d836d188e095408c837f194202c48a941199fce36543f494088177046408a80bb0cd2090c41091dd04da07246b940bb8ace0cc48c280bb226e055a05dc1150176077208cc3310232050c1278e20828740943344119822a0cc452b8acb0c023d1ca7141158b9a2b8408a806f02320cc41c38161025207c400b8cf922560b4c143848710863fea08cd2c30b9a4c6467c84a7020607c400b912b04e202842dc4115804a04548d88059223504560378e37078e07ac0ee841315f215fc6774111875233e40eb40cf9bea348472c81c9019e0dfc6fa8331187619a4288846508ce392c1e38e571cbe)) (q (ReplayFast.packedGroup 6 0x48840f581e9010e458c6274011800a006404c82b303b606c413b8029000a02640ed922d2442004400c8021197e0acc61981e900ee16e40dc4029800a02640ed922d250a0aca002c079000a00a407c8039012e08344e69197053e25948ee86070142082c44688d305ce066c7c240a1812e27341068029237a01e401c8287114621dc40988a0812f01e4014805a8087010c37180a5023a0caa03cc029063200741064039805201e2002c029112600e44608097063622bc14d831b115e07c400288c305c62c9a04fc05504aa363204bc02900b600e6014820d237a22f44e6820d00520c640479197050e0a7c4b28607117e21e4455817b05ce139430f8203246a177482f4029807202840148181017e0bbc04b820911fe236447e8bf7118a038401c8097014200a40c0880f0072025c10480a10052060447e861d017e23fc17788d917ee231414c86410c0e0b4c03d9105024a03ec23884c5013e132a04bc0a10052060401c82ef00f60e6405f88af118622b446086a717ee43e407088aa8053028401c80e50052230404b80ad05d2230414c88c30c0e22bc0bc86b92ad61d043ee87430f6a230446186b9021a43e407a88bd10c2476a056c8c3015a0bf204bc03911820a64050807d05e222bc362956b0e821f7404b91db0c16043407090f8812f230414c807d115e1b14ab5873d0e660bc4456800505a622ac10e8120805300e41048029012e0ba417888fe812f00e405082090052042c14c80e505a6025c081807d000a236446280b9043a176439587350243499c15c4097814200e4104810b01ca0b4c03e88d901e6476c909839916760384a9c88f1101e000ca688025126e171404b83fd024100a601c8209014200a4085c07d11f900a6072810b0d72181c01c82990412028403e880f021a1f843c98775024a1fc41cc8b3b2a7223c400185c5005211ea092c4950926000ca9c8398821b411485e8399092a54e4001410b80720394050807d0c0e0a6432c80f507321fc424c88e281eb035c59d86d32a72061ca8385e50c22479c012800704a611541eb848d074212a424140e5814200e443c820900fa21fa050c039041a0bd417b82e912ca028443c820b111902864e68607041a02b410588e717ee234c14f88e7063e0a0c4a680a1127d02b630388ad17ee22ac14f831f050622f445c80a189262eca01cc0390142083417a8876814300e4453807d10ee02fc177807b1152225c1cc889905b2476a01cc0a100fa00e2009c41b002500e6050810b23b6030c0568b3b0072476c45482c5030e00543d240ada3b6030c453860b02160b4c1cc86c32426126426f920301ea03cca7787b1112e27543c682f103c611ca050c20d05ee0ba41a28965053e229c3038897041a0c7c14188a310862eca04ec2290456006c9e8406d91ea083c49f402987fa009200ec06f0389004ea9c8029099e00742458012803b035c9329254802701b42c183b300de00a42e5801d24c214ec050926d19f24c64076811d05fa004a036c06d14ae03e4a9c8029013a01e428081250761027607d836280db00a4932843b27c100a62e5801d00de027489a85cb003a038c072806f002a00a405680b1014201b453840ad815a00a2081c957025a01f44aa86c1021a1f8c46b81030c3e498c319412d825a25444ab812f093224e2097c8ff12ae1b1408687e311ae040c30f92630c6904b646b88ff00f60bf4096895705a6187c081889102f224e4931849b17f504b6169895700f622440bc8e650e861bfc3a08725030e040c30f89111272184c93180c30b322fec4a3825d1296123c10d82651286005461f87a4821b235c081895705a61d1408688ff2b661e8c0bc895100f62242086c701021a254417a82e9112223ac2a18938821b235c03d88910e621c04081895705d223ac10e945f028e4bfc49c84c52ab9040e1468956807b39fc389812e807700f413e803a81f70404028812d1c31021e0438103020208340f29221017e4ba4012813900a23004303807b1252109c086943d219e07f41e580fa821b031c0804087820202fc043807b2591021e08082ef03ca040c01280bf027204b40e680870a560544910818d184e0672043c1cd01f204040f2810300a20d040868087085608040a541519ca215443448bf705424c4a0a1ce510aa21a245fb9312821b2054080410385ea0406080800527760794185810d184e040c17b802501f207340a190d32356052e1c482b11f35050e178814a82070404178800506164eec0818727045d040e07c9129000504060a88c27004a043418581e522be040417e815701f201bc08180030666084c0a1842482af03e408193bb00de0d5439385b28207163c0e6858d0b0e49948e681ff020645647cd4143a4423e6a080c10d00de4eec0f2810d000e140417e82a1184e009418586d9020248840d1855101961a2463d80f9028504064948427033a04042a7822d23350546151810c8287181c777410d984e050c07c830b021a0bdc00282b10c2d0436086815102a645fc0f2830b02a20ba407c93bb22be144c117926522fa46040ff8965139a0d14a61860708a1054e03e94ae82a3043418581ef0a01050e086830b0286054400285012a3207ba0a8c30b021a03e40a18387071215d40f281530606055c17881510b7a46ec1314157800e14020a9c20d05ee46b42804143a2be) (q (ReplayFast.packedGroup 6 0x47cc29180e900da020c36580d501a248c427892650c6203b407d86790ce216f402385bf157a37342a0810b0251020e6eb91f3011201b433c84f10a4602ac17b80ed24ca48c407491cd01f6020c31880d1008e04ac2de812881570d046eb406da4a208e40558dd723e613c4291806d013a48c4564406d842e01b4367925113c62f040128193277617e4180406da3e6375c0368089080a07820c9cddf1c5a095c1eb40ab9bae47cc29186cf042e278c07480d501560c02083c107284d063e8e78004827f0cc4108813f07963064794418ba24a12e4355927283030294091410b85461b442aa810a80b3000c2bb846300b211540a881cd030206940c4914524b6062a0c4c22103d506060a881cd031207342bb8463000601640c09371031734740434181800601640e6818104d506264df80ec830315dc2318151039a06945028c53252a07ac11581f7035e00544d24179800a0acc0ed81b080db19cc05f872f00da0e3c10b406d908a02d2006c00d00d905de00681ac816f003405b4175801a3e020b9c00d1ca105ae0068334827b003409e4167801a0baa0b1c00d08dd029e00680a68137003404d415f801a4c320adc00d25d10566006905c82af00345054151801a1c9a0a5c00d0a350526006869e828f00342a84143801a134a09cc00d125104c60068512825f003430b412d801a3002094c00d1f3504960068856824300348b5411d801a2a8208bc00d0d1104360069200821700342c94103801a1b6207fc00d125503d600688fa81df003451240eb801a254a072c00d12a9030e00688be8177003450f40a1801a25b204fc00d141d02760068424812f00342154093801a289a044c00d07c215c4278842680fb003422f4075a1da09b404e406f801a300430b860b128e030c02dc877001a2234107887e80ab00349868f9b09421a2201ec00d0b2d00d603a8092803b08ec10c40138dda0222006c01d006a01540378025007a16240068e370fe6178c2f080050d42016c03e80a501ca19c432380ea801b00f40098025003a0a1c01a805500de0d041c381eb03e2003467c8a5b0142074416980050b9a2b848b292c3025244ac0ec80970d6e38f498f84870626040c445873d11ca0ad44a8403d814201f402a81f103d601bc002800303b2062c17e4035803a027c1a080f5002602ec01a803c8177015413d403d813e03d41ef806f007a3dec002403d8216015404f81f100de03d40098c4706820f8c1ef841d073e02ec086803d062a05d425b80ef01fd00f607a809f00aa07c41f1806f007a0012086c3e30b71042e02a809f03e20d042f180f507be10742e5801308da07ac04093cf057e10d425a912b091203fe02a8491066d027e07a80132412015407a8013001a042c0378177188e115407f84a701ea004c02a9437182613641f693b1013d03fe07c82cd01fd042e59d80f482070ffc249892481eb02bc02a81ea81cb54e428040e3847e01aa062ce210049027e38f836280ab015407d805b00ab03b40289040801f003c7da402b80aa360c01583411af901560128d8b07f60f141d783691b120ee46c0402b9b1603146a2802b013e01aa015cd4501c636240f28d63005601546c640e3818a03b460c843f1b0103161988e290049024606f800706da0314048936d01f221ec9f78df281234db406f80e3000e38fc71b80c5012254e41b685151be60e2407c8e4707ae11947c881730e9e381c3cd81cd093e11d423b851323ca398a071c0c5000e024406f936d1c6e0db40c3807b0a2a0e2407c83d710f637cc07184651c6601346f980f910f625ec9c340e3848644dc07280e30556272c6ff40e5876a30ec7018e0f037612b2071ce351c6638e402684770bd2127c4248796818b037c9b685ac8123037c0d0838b14b5001e07280250006024400380df236206842d6837f02ce1fcc062814904fd03166f980f907ae14840c387ab00a609bc90c40078122000c01294a50d3a46c44138e37000e18b2048c003030e0314a3d91b1104e15d422a94370121031607280e300f620fc00180252362061c07a85270dce03141ef837f06f234bc83383d11c6503d622a94370f0e21740ba40e5830e40f403d822681c303ec076402b879600aa029c16b00a5036e1c4848c8197003410640b98c960b0a003c07b000d015607c8054805b15a401640b581960012030c37900c102ae06d83e880a7014c05540ad905a1162048c0910c89029e1fd8406814b014414e80f9054207340378051017e01ec0bf926519ea050c05a92ed02b50286028807d00de0a7204cc0bf243e03b406880150191025e1ae93df1115021e14782c7046d01de1d38281058d01a668083731d0900e61b98e9104a239ea017c5d7167100a60178f2e80331b8c0d54011800a00640ec802900d2004400c800503b204c4002801903b20b7400888a50052079473685dd00721bd2008c019000a0764014801100d34eec9fe4011803200140ec802903ca1734008800f0d4209b4984913103564992007c24909ae0054007819480530014034802915c239fa014c01900522292034c019000a076401c807d1cfd00e68dd92350a26165c1c2940907163f3c2de92eb138e27f44b089f91086045a014c00503b2074445188771152029c44b401983d6001400c922100d2001400c91c70b9a4eec0f485e303e900660088613000a) (ReplayFast.packedGroup 6 0x251c121804f1bb1005e006816d002e01dc0b78098801f003412a801c801b004400780f900320034032806100ce07a40ec81312811019e21981c900d50186030800f001a0932030c00d00c101960078019001a06ec03081e903b20a8497c406190f600ec2198141032e01ac164870b0ea2440c375400f8032003437181e903b20b540074019800a00640068061036a03e415091c480c306ec00c800d01f221ec0e680651876018412a8daf226e3e32030cc3b01f221ec030806a80cb0064032836d02a251fa032c1bb0032003407c843302821bac287806a8033001400c800d039e03b4058868503e10066002800d039e15dc03285f320d20cf4a23801901d9019600687950491018689b8f7e801b06d410b800c80bb15a4086400d81c203b402e800d005e06ec0e4807500c10036076836d02a60174076836d007a06ec006837f039a07ac5ff85bd0f7604a49768fa6801b09e400680bd1a2501860de844d06a100be0178c3a80bb03b443d805d00ca0db489b8061039a01f2032c0ed10f6017445887050e1e072401e81cd00c2012c0a9803d039a07ac5ff85bd025206340a881eb056e08ac12f818903e6067a030cf8d04b23a2a02ecd3504b236ba02bc1c9038e00aa027c05d0049011612c83c2805f07ec0b7807e804f4a5400fc005004e4a2c00f88ae804f00bc00f80451429007e00f8027061e013c03688c1028e03340af404f805e013a00fc07b003e02fc0178a22803f01440bf807b000a196400f8b3d057a2832027c30f0241009e45b804f012601b405d80570142009c0774057809e02fc049404f800a013c04f82a1005e3cfc05d404f81de0a4401780bb00f60284a7087410fba0b6a022c02f000a4a2c45e404381f23d22017c01f000a230c01782f7196500be46080c3115e0a5c01788791d8222ca017c01f017e230a013c4990c05007e00f80271165007e0bd817d003d009e46080c316121ee43a2840d0b6a19ac013801f90f2023c4574013802605dc0a880ed0022007c0a18f3f137d007e04c80ad06fa000a009c3fb00220e342ba80130b1a007c09c83fb00220e342ba80130a8216342b4801f207a048c076835906b600bc17b82e922fa50248c08087038208c2017c00525da175c0168ed4803f46b4188921f1e7e0dac02b92ed02cd004e1fd8011071a15d481e812301da004c03691ad243e51eca528f3f05fa0dac34e92d901ce30641fd81590189004e1fd903d024603b409c801303ca20fc91080b52245004e1fd8011071a052409c835b06b2004c08a80ed002a007c0f581cf005e00dc054813b044600949c584b0805f00bc502937105a2008a00fc28f1c420c12009c3fb01da40f40918139002207e41ce883f02d20092008d209002600441c3838b0ad6007c61582e9066240f4076917d03220b5c30992f90232029a00fd20900220e1c07682d72762010c00f848b051d007e904838b0022007c076804306620644022903d02460e1c2b5816b140a03c406e83f3044a02045da81ea8087048c1c78110806f041408f401f802215ac086903d031d004e02181f0802348241c580f9002600440df86f4802348241c58013009e03e41c3833103220044041801e80230cc400992090716064402780f90022007e07d944321d6007a008c011002603e4904838707160cc403080fb032200dca218fcf11fa23d424980fd11f201b473f40618ad605d402782b3031a0cc4009920907160644169801101f20a1c1c392650302043c15081ff040a510c0f281d90b821a7473f94a5286a13149f8948b00ca253c472894511a204744d9951a809f15ac008801324120e2c19880cb032249940274011854648241c591ad0662004c0b080f9026201840c880d305ee0044a214061a4120e2c00980f90dea4c04292404f82ea473a009c01301f6010a009d36d24120e2c1c380f90ad605d40098d13082e0032009c1eb03e20db4009880117fe013c03890dd2152435c0308f76809f22240338f6f009e3d42033c1c91eb1013e77f8e8708963da2009c1eb03e20db42ee80eb0122315c73e80130c0e022407282f10211004e0268947043209040338f0107920f540e1804f048a004c7b58347110502462ee81eb21da042407f8089004a02bc1e48e48811303ac30380e500da04e201bcf5f2192096401b408386824c5a034c069051d00a6014824704963d2c1bf8d54805301ac1bf8029049e4122009c013292500366ea8d3d04b2354a003c007012204b407a86c7001a226447984990156145c01287b10f5a1ecc3ee879f0fa2022446280d111fe02e404140d1893218142da847d13d502e644c80f5001a23cc24c80ab0a2e082c45787af232a02fc083887f0a862362055c4dd09be23fc05f887e81070014479889911ee02ac47a913d085a221404180f70806236405c88fe81570a64304402d805a0432048c1571131020e0f3887e801b052c47c800781060034003408383de03b2006c025001a01b404180f502b623c40a788f6810710640368481001b00340c39193001a020c7e384a928f60e2499e4083801a035c041400d801a04b2041ca470122487a006c0f500da22640b8800d025e16d404140998f8209cc4364017874e005a044c61f052643fa041c60d091e55d2036d1f3013201b46eb84f1000e106404180910049020e29c83a309b101b66eb83411bae)))) (q (q (ReplayFast.packedGroup 5 0x7a004c009027d01560f98054800b07cc002407983e601e2045c0090115027e0f9817281370aa400f40999cfe007a049c1d3003d0246159801e811f07cc0af408d80122872044c1f3028d021e5c0801e8107055400f408180122e3203fc1f323a501f60f98d2280f7398400f4077801237ca03ad2ed003d01c60f9812880d707cc092406783e60482032c1f3022d018e0048a9280c30024a50405d8012023202dc1a9003d015e984801e809f43cc00f404d840a007a025c1ff003d01160048f208087002478f404183b6007a01fc0091e4900d60048f448067002479540318012353a017c0091e0900760048df6802f00247b7400f8c32007a006c033000d0026007800901da40f40918015002e457c00640178012003c00e903d002207c400b856900ba063a00ec00900ad003645d81e5000a003c006818a8013003c00280250062229c00880f9007a0db401780df00a207c40f5800903b230ec00e860b053e46cc1eb918117d900be007803d06da03e40088031001a0c041aa80fb005d00c6012800d039200c407c80df1ae20fbc00883cf255900c607c800d0392046a00ec8a705a60bf402d889700da03cc4519213025d00261b6800d01f221ec9568045009e4e1c004804d00620e24a1840198bf6038c1bf8f48801f06ec006800f039e00640768fb5003a010406388ba803300640dd800f039e004400b801d008204cc0f2838f00690076008800d007e08d400e80431a2e0092021cd090e161bbc2b38011230e0034021837f212e4fbc2088e0d0136033a021cd090e161d442b3800d1c263fcc2a6816f0dd23f8c1b68fd508423faa00ed187001a35bc7ec8e0b0556372c00e870a807f15a405b401d8df21bbc5aa8e0a8033003c0764017801a0e9c0d780ad01320a3c28789b52b0e005a007c1bb001a006400880f9039a003c2fd80e310f62f0c458803f00961c2c02186ef06fe018a00cc0fb002203e443d81bb001a461c0cb870b0ea2073400c89a31ae2013c0a6801d004a0edc6db80611f2229847d040618756036c852401d802203e400c804f001a35c44d181cd003a47c41e68a611f3d013e0068e16803300640dd801101f20054006804f255a0fbc05e80a301660144064404f8376004400c80f9002a00340278137004a01841e78e6b0a1e48e44c0406190f600347388045055615341e482431762064483b80db20d5013e07c8011001a007402783cb079e37e2027c00d1fae0f44022401d802206ec07c887b230e065c38586f90dde00740ea8b55008b0034720401d803206ec00880f9002a21ec00694eb1cd63fc43dd845729b602cc0f6401981f6003407c80451002) (ReplayFast.packedGroup 4 0x1ac0798031002e00d40178113102d007600080050026001c006858d003e00dc00481bb00220db40f5812700d600c400b8035003a157c45a401f800200140098a05000d002600080050026001c79f8a04800f00441b6802b0066010c01f80091906157c3ef83890ea60114378805e800b03b4000c00101f2001400a8183000e46f40f88f4900e60144873815d01660c7434d91d10915001e0028015000203e400882e905ea0bdc064829f016602344664005800e03e41808001054604c4002802729a5001e00082f502020044000804703d60c540408041256d0006000824d000201440008015002203e40038071019202cc04640078002001c2c681cd002a004407c80750126020c17e81e500da04f40124007800a007c00082a5000e005407c82870022024403a81b501b2026c25786ab03ca013402b8087013205944c880b300da0fec04680a0803f0014000802d01be0262000c0a500de000407c8011039a022c150926500aa007c0268bc11199000600880f900de06ec0e6808b0b1a4994000807100b6013402585f70d3a079403b4001802200ec43d836d29860d5419d87530de20002037c0f900dd0206151800480ef00940408077290e40445f640a380ee0092050c2d3126652a4a4584c5100a122c21e8be0803f051400f4037806e)) (q (ReplayFast.packedGroup 3 0x1844b580fb00160174012400b812e0274291852107ca0f9c00540138002004410a800300d200141bf8038801b0004006800f81f205da006c00103d607c422a8151002200340e68009228601848a98bff0042006c029807f00f500360008059039d00260008002800f00440304005805609d40214001801200040e78005000e002400a800124d601f40078022801300140038131001245f44df4009800a00540008079000e061410f903d2392008c8c6804f02f1001e0038001026a0b92003c00501820b4c000801106da048c0098007001a1634004801f006e01940478067023a007404281e51432022417887d5013e) (q (ReplayFast.packedGroup 2 0x18a002c00700120004001801102a2058c002947f0031001666380290009001e0058001000e000a005c00b0002000c004801100b2073403181e5294e012495f80951e7e45f4081400b8002000c0e7801100c615d41af93a101f6028a004c00900220004031800280130004007800d0002115400880130012) (ReplayFast.packedGroup 0 0x200f40008003002200140368001012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32837 : (runProg 6 (evenMask 217) (s32837,get4 s32837 0) p32837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h26 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3982 u8 8) u72 72),Z7642,(R u1 Z3 1)⟩,⟨(R Z1177 u88 88),(R Z5301 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2033,(R (R Z6214 u82 82) u108 108),Z2033,Z2033⟩,⟨Z2965,Z6923,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4758 u8 8) u72 72),(R Z7754 u108 108),(R u65 Z239 65)⟩,⟨Z1390,(R Z5717 u102 102),Z1390,Z1390⟩,⟨(R Z2236 u108 108),(R Z6528 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3227 u118 118),(R Z7046 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4859 u8 8) u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5816 u102 102) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6688 u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3458,(R Z7187 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z787 79),(R Z5146 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1836,Z6038,Z1836,Z1836⟩,⟨(R u113 Z2636 113),(R Z6821 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,Z7346,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4018 u8 8) u72 72),(R Z7665 u118 118),(R u65 Z28 65)⟩,⟨Z1273,(R Z5504 u124 124),Z1273,Z1273⟩,⟨(R Z2077 u102 102),Z6255,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z3037 63),Z6975,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4777 u8 8) u72 72) u106 106),(R Z7782 u108 108),(R u79 Z346 79)⟩,⟨(R u76 Z1428 76),Z5747,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2295,(R Z6564 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z7107,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,(R (R (R Z4875 u8 8) u72 72) u102 102),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2494,(R Z6724 u68 68),Z2494,Z2494⟩,⟨Z3550,(R Z7229 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z940,(R Z5173 u106 106),Z940,Z940⟩,⟨(R Z1918 u102 102),Z6086,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6839 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R Z7397 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u102 102),Z7691,(R u65 Z66 65)⟩,⟨(R u26 Z1296 26),(R Z5621 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2128,(R Z6342 u118 118),Z2128,Z2128⟩,⟨(R u63 Z3128 63),Z7000,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R (R (R Z4811 u8 8) u72 72) u124 124),(R Z7817 u118 118),Z459⟩,⟨Z1483,(R Z5769 u106 106),Z1483,Z1483⟩,⟨Z2345,(R Z6611 u108 108),Z2345,Z2345⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z722,(R (R (R Z4892 u8 8) u72 72) u124 124),Z722,Z722⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5959 u68 68),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2527 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3616,(R Z7250 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u24 Z975 24),Z5247,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1936,Z6143,Z1936,Z1936⟩,⟨Z2806,(R (R Z6864 u68 68) u108 108),Z2806,Z2806⟩,⟨Z3810,Z7578,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4664 u106 106),Z7733,(R Z164 u8 8)⟩,⟨Z1355,(R (R Z5673 u102 102) u106 106),Z1355,Z1355⟩,⟨Z2148,Z6455,Z2148,Z2148⟩,⟨Z3195,(R Z7022 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1512 26),(R Z5793 u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2362,(R Z6648 u118 118),Z2362,Z2362⟩,⟨Z3324,Z7157,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R Z5066 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z6003 u68 68),Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R Z6778 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3652,(R Z7274 u82 82),Z3652,Z3652⟩⟩,⟨⟨(R u86 Z1058 86),Z5273,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2006,(R Z6186 u82 82),Z2006,Z2006⟩,⟨(R u116 Z2891 116),Z6893,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3863,Z7604,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3998 u8 8) u72 72),Z7646,(R u1 Z8 1)⟩,⟨(R u24 Z1187 24),Z5309,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2041,(R Z6219 u82 82),Z2041,Z2041⟩,⟨(R u26 Z2980 26),Z6959,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z4762 u8 8) u72 72),(R Z7759 u108 108),(R (R Z271 u8 8) u22 22)⟩,⟨(R u26 Z1395 26),(R Z5721 u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2241,Z6535,Z2241,Z2241⟩,⟨(R u63 Z3233 63),(R Z7052 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R (R Z4863 u8 8) u72 72),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5823,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6698,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,(R Z7215 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z794 79),Z5152,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u116 Z1850 116),Z6058,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2685 116),(R Z6825 u68 68),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3704,Z7355,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4026 u8 8) u72 72),Z7672,(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),Z5598,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2081 u72 72),Z6278,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z3062 127),(R Z6980 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4783 u8 8) u72 72),(R Z7796 u118 118),(R u1 Z415 1)⟩,⟨Z1452,(R (R Z5754 u102 102) u106 106),Z1452,Z1452⟩,⟨Z2326,Z6571,Z2326,Z2326⟩,⟨(R u127 Z3256 127),Z7118,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z709,(R (R Z4879 u8 8) u72 72),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5849 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2503 u108 108),(R Z6730 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3572,(R Z7234 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z950,Z5179,Z950,Z950⟩,⟨Z1923,(R Z6095 u118 118),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3746,(R Z7456 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,(R Z4564 u106 106),Z7696,Z88⟩,⟨(R u26 Z1300 26),Z5639,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2134 u106 106),Z6411,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),Z7008,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4829 u8 8) u72 72) u102 102),(R Z7826 u108 108),(R (R Z510 u90 90) u106 106)⟩,⟨Z1494,Z5775,Z1494,Z1494⟩,⟨Z2350,(R Z6622 u118 118),Z2350,Z2350⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4896 u8 8) u72 72) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z5966 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3632,(R (R Z7255 u82 82) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u24 Z982 24),Z5252,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1940,(R Z6151 u108 108),Z1940,Z1940⟩,⟨(R u127 Z2837 127),(R (R Z6869 u68 68) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3816,Z7584,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z194,Z4680,(R Z7739 u118 118),Z194⟩,⟨Z1364,Z5693,Z1364,Z1364⟩,⟨Z2152,Z6491,Z2152,Z2152⟩,⟨Z3201,(R (R Z7029 u108 108) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R (R Z4847 u8 8) u72 72) u124 124),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u86 Z1528 86),(R (R Z5797 u102 102) u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,Z6659,Z2366,Z2366⟩,⟨Z3351,(R (R Z7165 u108 108) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),(R Z5093 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,(R Z6014 u68 68),Z1815,Z1815⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6792 u68 68),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3668,(R (R Z7281 u82 82) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5278 u102 102) u106 106),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2013,(R Z6195 u82 82),Z2013,Z2013⟩,⟨(R u49 Z2920 49),Z6900,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3873,Z7611,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4005 u8 8) u72 72),Z7651,(R u65 Z20 65)⟩,⟨(R u24 (R (R Z1203 u8 8) u22 22) 24),Z5450,(R u24 (R (R Z1203 u8 8) u22 22) 24),(R u24 (R (R Z1203 u8 8) u22 22) 24)⟩,⟨Z2051,(R (R Z6228 u82 82) u118 118),Z2051,Z2051⟩,⟨(R (R Z3013 u90 90) u124 124),Z6964,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4767 u8 8) u72 72),Z7765,(R u86 Z290 86)⟩,⟨Z1401,Z5728,Z1401,Z1401⟩,⟨Z2247,Z6542,Z2247,Z2247⟩,⟨(R u63 Z3239 63),Z7096,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,(R (R Z4867 u8 8) u72 72),Z692,Z692⟩,⟨(R u24 Z1617 24),Z5828,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6711 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3500,(R Z7219 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z6064,Z1873,Z1873⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6830 u68 68),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3719,(R Z7368 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4034 u8 8) u72 72),(R Z7678 u108 108),(R u1 Z38 1)⟩,⟨Z1287,(R Z5606 u124 124),Z1287,Z1287⟩,⟨Z2104,Z6291,Z2104,Z2104⟩,⟨(R Z3092 u52 52),(R Z6990 u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4803 u8 8) u72 72),Z7802,(R u65 Z440 65)⟩,⟨Z1469,(R (R Z5759 u102 102) u124 124),Z1469,Z1469⟩,⟨Z2330,Z6587,Z2330,Z2330⟩,⟨(R u127 Z3260 127),Z7122,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,(R (R (R Z4883 u8 8) u72 72) u106 106),Z713,Z713⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨(R u49 Z2510 49),(R Z6736 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3579,(R Z7240 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z964,Z5189,Z964,Z964⟩,⟨Z1928,(R Z6102 u82 82),Z1928,Z1928⟩,⟨(R Z2750 u118 118),(R Z6849 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3760,(R Z7472 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4606 u102 102),(R Z7710 u118 118),(R u65 Z126 65)⟩,⟨(R u26 Z1304 26),(R Z5654 u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2139,Z6428,Z2139,Z2139⟩,⟨(R u127 Z3164 127),Z7012,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4834 u8 8) u72 72),(R Z7833 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,Z5783,Z1499,Z1499⟩,⟨Z2354,Z6627,Z2354,Z2354⟩,⟨(R u127 Z3294 127),Z7145,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4900 u8 8) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1787,(R Z5979 u68 68),Z1787,Z1787⟩,⟨(R u113 Z2535 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3639,(R (R Z7263 u82 82) u118 118),Z3639,Z3639⟩⟩,⟨⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1944,Z6166,Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R (R Z6877 u68 68) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3829,Z7590,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4710,(R Z7743 u108 108),(R u65 Z221 65)⟩,⟨Z1371,Z5704,Z1371,Z1371⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,⟨Z3213,(R Z7036 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4851 u8 8) u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u86 Z1535 86),(R Z5803 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2377,Z6671,Z2377,Z2377⟩,⟨Z3359,(R Z7172 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R Z5118 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1820,(R (R Z6023 u68 68) u118 118),Z1820,Z1820⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6809 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3683,(R (R Z7286 u82 82) u108 108),Z3683,Z3683⟩⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5284 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2024,(R Z6202 u82 82),Z2024,Z2024⟩,⟨(R u113 Z2946 113),(R Z6907 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3880,(R Z7623 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4010 u8 8) u72 72),Z7659,(R u65 Z24 65)⟩,⟨(R u24 (R (R Z1208 u8 8) u22 22) 24),Z5469,(R u24 (R (R Z1208 u8 8) u22 22) 24),(R u24 (R (R Z1208 u8 8) u22 22) 24)⟩,⟨Z2061,Z6242,Z2061,Z2061⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6970,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4773 u8 8) u72 72),(R Z7777 u108 108),(R u79 Z340 79)⟩,⟨(R u26 Z1409 26),(R Z5737 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2254,Z6555,Z2254,Z2254⟩,⟨(R u127 Z3248 127),Z7100,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,(R (R (R Z4871 u8 8) u72 72) u102 102),Z696,Z696⟩,⟨(R Z1653 u88 88),(R Z5833 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2476,(R Z6719 u68 68),Z2476,Z2476⟩,⟨Z3524,(R (R Z7225 u82 82) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z917,Z5167,Z917,Z917⟩,⟨Z1896,Z6075,Z1896,Z1896⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z6834 u68 68) u108 108),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,⟨Z3726,Z7387,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4042 u8 8) u72 72) u124 124),(R Z7687 u118 118),(R u1 Z42 1)⟩,⟨(R u26 Z1292 26),(R Z5615 u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2109,Z6323,Z2109,Z2109⟩,⟨(R Z3096 u52 52),Z6995,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4807 u8 8) u72 72),(R (R Z7810 u108 108) u118 118),(R u65 Z449 65)⟩,⟨Z1479,Z5763,Z1479,Z1479⟩,⟨Z2340,Z6603,Z2340,Z2340⟩,⟨(R u63 Z3265 63),Z7127,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,(R (R (R Z4888 u8 8) u72 72) u106 106),Z717,Z717⟩,⟨Z1735,(R Z5869 u124 124),Z1735,Z1735⟩,⟨(R u49 Z2518 49),(R Z6741 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3596,(R (R Z7246 u82 82) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z969,(R Z5238 u102 102),Z969,Z969⟩,⟨Z1932,Z6130,Z1932,Z1932⟩,⟨(R Z2776 u22 22),(R Z6856 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3764,Z7571,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4652 u106 106),(R Z7726 u108 108),(R u65 Z130 65)⟩,⟨(R u26 Z1308 26),(R Z5665 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2144,Z6436,Z2144,Z2144⟩,⟨Z3177,(R Z7017 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4838 u8 8) u72 72),(R (R Z7844 u108 108) u118 118),(R u79 Z550 79)⟩,⟨Z1504,(R (R Z5789 u102 102) u106 106),Z1504,Z1504⟩,⟨Z2358,Z6638,Z2358,Z2358⟩,⟨(R Z3316 u124 124),Z7151,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z742 79),Z5061,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5990 u68 68),Z1796,Z1796⟩,⟨(R u113 Z2540 113),(R Z6769 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3645,(R (R Z7270 u82 82) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u86 Z1051 86),(R Z5266 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2001,(R Z6172 u82 82),Z2001,Z2001⟩,⟨Z2855,Z6888,Z2855,Z2855⟩,⟨Z3858,(R Z7595 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4753 u8 8) u72 72),(R Z7749 u108 108),(R u65 Z232 65)⟩,⟨Z1382,Z5712,Z1382,Z1382⟩,⟨Z2212,(R Z6515 u108 108),Z2212,Z2212⟩,⟨Z3222,(R Z7042 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4855 u8 8) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R Z5810 u102 102),Z1542,Z1542⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6682 u108 108) u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3378,(R Z7181 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z761 15),Z5137,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u113 Z2632 113),(R Z6817 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3690,Z7321,Z3690,Z3690⟩⟩,⟨⟨Z1168,(R Z5294 u106 106),Z1168,Z1168⟩,⟨Z2029,(R Z6207 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6913 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3885,(R Z7632 u118 118),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3984 u8 8) u72 72),Z7643,(R u1 Z4 1)⟩,⟨(R Z1179 u88 88),Z5302,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2035,(R (R Z6215 u82 82) u108 108),Z2035,Z2035⟩,⟨(R u26 Z2969 26),Z6924,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z244,(R (R (R Z4759 u8 8) u72 72) u102 102),Z7755,Z244⟩,⟨Z1392,(R (R Z5718 u102 102) u106 106),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z6530,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3228 u118 118),(R Z7047 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4860 u8 8) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R Z6694 u118 118),Z2401,Z2401⟩,⟨Z3465,(R Z7195 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),Z5147,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1839 u52 52),Z6039,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2679 116),(R Z6822 u68 68),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3699,(R Z7351 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4020 u8 8) u72 72),(R Z7668 u108 108),(R u65 Z29 65)⟩,⟨Z1274,Z5505,Z1274,Z1274⟩,⟨(R (R Z2078 u72 72) u102 102),Z6262,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3056 127),Z6976,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4780 u8 8) u72 72),(R Z7787 u108 108),(R Z349 u72 72)⟩,⟨(R u76 Z1437 76),(R Z5748 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2300,Z6566,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7111,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R (R (R Z4876 u8 8) u72 72) u106 106),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5846 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2495,(R (R Z6726 u68 68) u108 108),Z2495,Z2495⟩,⟨Z3563,(R Z7230 u82 82),Z3563,Z3563⟩⟩,⟨⟨Z941,(R Z5174 u106 106),Z941,Z941⟩,⟨(R Z1919 u102 102),Z6087,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6840 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3739,Z7413,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u102 102),(R Z7692 u108 108),(R u65 Z68 65)⟩,⟨(R u26 Z1297 26),(R (R Z5623 u102 102) u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2130 u106 106),(R Z6343 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),Z7001,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4812 u8 8) u72 72),Z7819,(R u26 Z478 26)⟩,⟨Z1491,(R Z5770 u106 106),Z1491,Z1491⟩,⟨Z2347,Z6614,Z2347,Z2347⟩,⟨(R u63 Z3270 63),(R Z7132 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z723,(R (R Z4893 u8 8) u72 72),Z723,Z723⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5962 u68 68) u82 82),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2528 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3618,(R Z7251 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u24 Z976 24),Z5248,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨(R u63 Z2814 63),(R Z6865 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3811,Z7579,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4668 u106 106) u124 124),Z7734,(R Z165 u12 12)⟩,⟨Z1356,(R Z5676 u102 102),Z1356,Z1356⟩,⟨Z2149,Z6458,Z2149,Z2149⟩,⟨Z3196,(R Z7025 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4843 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1513 26),(R (R Z5794 u102 102) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2363,Z6651,Z2363,Z2363⟩,⟨Z3325,(R Z7158 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z5069,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,(R Z6006 u68 68),Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R Z6781 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,(R (R Z7276 u82 82) u118 118),Z3661,Z3661⟩⟩,⟨⟨Z1075,(R Z5275 u124 124),Z1075,Z1075⟩,⟨Z2007,(R Z6190 u82 82),Z2007,Z2007⟩,⟨(R u116 Z2902 116),Z6894,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3864,(R Z7607 u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4000 u8 8) u72 72),(R Z7647 u108 108),(R u1 Z9 1)⟩,⟨(R u24 Z1189 24),(R Z5312 u124 124),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2042,(R Z6220 u82 82),Z2042,Z2042⟩,⟨(R u26 Z2981 26),Z6961,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4764 u8 8) u72 72),(R (R Z7761 u108 108) u118 118),(R Z272 u22 22)⟩,⟨(R u26 Z1396 26),(R Z5722 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2243,Z6538,Z2243,Z2243⟩,⟨(R u63 Z3235 63),Z7058,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R (R Z4864 u8 8) u72 72),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5824,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6699,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,(R Z7216 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5153,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 Z1856 116),Z6059,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2686 116),(R (R Z6827 u68 68) u118 118),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3706,(R Z7360 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4028 u8 8) u72 72),(R Z7673 u108 108),Z35⟩,⟨(R Z1283 u90 90),(R Z5599 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6280,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3063 127),Z6981,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4800 u8 8) u72 72),(R Z7798 u108 108),(R u1 Z426 1)⟩,⟨Z1464,(R Z5755 u102 102),Z1464,Z1464⟩,⟨Z2327,Z6575,Z2327,Z2327⟩,⟨(R u127 Z3257 127),Z7119,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,(R (R Z4880 u8 8) u72 72),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2504,(R (R Z6731 u68 68) u82 82),Z2504,Z2504⟩,⟨Z3574,(R (R Z7236 u82 82) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z951,Z5183,Z951,Z951⟩,⟨Z1925,(R Z6096 u118 118),Z1925,Z1925⟩,⟨(R u113 Z2743 113),(R Z6844 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,Z7461,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4572,Z7698,(R u1 Z91 1)⟩,⟨(R u26 Z1301 26),Z5640,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2135,Z6412,Z2135,Z2135⟩,⟨(R u127 Z3154 127),Z7009,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R (R Z4830 u8 8) u72 72),(R Z7828 u118 118),Z512⟩,⟨Z1495,(R Z5777 u124 124),Z1495,Z1495⟩,⟨Z2351,(R Z6623 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3274 63),Z7138,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4897 u8 8) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R Z5968 u68 68),Z1770,Z1770⟩,⟨(R u113 Z2532 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3633,(R Z7256 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u24 Z987 24),Z5254,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1941,Z6155,Z1941,Z1941⟩,⟨(R u127 Z2840 127),(R Z6873 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3817,Z7587,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4688 u124 124),Z7740,(R u1 Z200 1)⟩,⟨Z1366,Z5694,Z1366,Z1366⟩,⟨Z2153,Z6494,Z2153,Z2153⟩,⟨Z3203,(R Z7030 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4848 u8 8) u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1529,(R (R Z5798 u102 102) u106 106),Z1529,Z1529⟩,⟨Z2367,Z6660,Z2367,Z2367⟩,⟨Z3352,(R Z7166 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),Z5098,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z6015 u68 68),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6806 u68 68),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3670,(R Z7282 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5281 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2015,(R Z6196 u82 82),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R Z6904 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3874,(R Z7613 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u8 8) u72 72),Z7653,(R u65 Z21 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5455 u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R Z2052 u8 8),(R Z6230 u82 82),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6966 u108 108),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4769 u8 8) u72 72),(R Z7768 u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨Z1403,Z5729,Z1403,Z1403⟩,⟨Z2248,Z6543,Z2248,Z2248⟩,⟨(R u63 Z3241 63),Z7097,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R (R (R Z4868 u8 8) u72 72) u102 102),Z693,Z693⟩,⟨Z1629,Z5829,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6713 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3505,(R Z7220 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z6067,Z1892,Z1892⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6831 u68 68),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3722,(R Z7378 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4036 u8 8) u72 72),(R (R Z7680 u108 108) u118 118),(R u1 Z39 1)⟩,⟨(R u26 Z1289 26),(R Z5608 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2105,Z6310,Z2105,Z2105⟩,⟨(R Z3093 u52 52),Z6992,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4804 u8 8) u72 72) u102 102),(R Z7803 u108 108),(R u65 Z441 65)⟩,⟨Z1470,(R Z5760 u102 102),Z1470,Z1470⟩,⟨Z2331,Z6588,Z2331,Z2331⟩,⟨(R u127 Z3261 127),(R Z7123 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R (R (R Z4885 u8 8) u72 72) u106 106),Z714,Z714⟩,⟨Z1723,(R Z5858 u124 124),Z1723,Z1723⟩,⟨(R u49 Z2511 49),(R Z6737 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3589,(R Z7241 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z965,(R Z5190 u124 124),Z965,Z965⟩,⟨Z1929,(R Z6104 u82 82),Z1929,Z1929⟩,⟨Z2765,(R (R Z6851 u68 68) u108 108),Z2765,Z2765⟩,⟨Z3761,Z7473,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4610 u102 102),(R Z7713 u108 108),(R u65 Z127 65)⟩,⟨(R u26 Z1305 26),Z5659,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2140,(R Z6430 u108 108),Z2140,Z2140⟩,⟨(R u127 Z3165 127),(R Z7014 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4835 u8 8) u72 72),(R Z7836 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,(R Z5784 u124 124),Z1500,Z1500⟩,⟨Z2355,Z6631,Z2355,Z2355⟩,⟨(R u127 Z3298 127),Z7146,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,(R Z5980 u68 68),Z1788,Z1788⟩,⟨(R u113 Z2536 113),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3641,(R Z7264 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5259 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1977,Z6167,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R (R Z6879 u68 68) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3830,Z7591,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4716 u124 124),Z7744,(R u65 Z225 65)⟩,⟨Z1375,(R Z5708 u102 102),Z1375,Z1375⟩,⟨Z2159,Z6507,Z2159,Z2159⟩,⟨Z3215,(R Z7037 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R (R Z5805 u102 102) u124 124),Z1536,Z1536⟩,⟨Z2378,Z6672,Z2378,Z2378⟩,⟨Z3372,(R Z7176 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),Z5127,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,(R Z6026 u68 68),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6811 u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3684,(R (R Z7288 u82 82) u118 118),Z3684,Z3684⟩⟩,⟨⟨Z1129,Z5288,Z1129,Z1129⟩,⟨Z2025,(R Z6203 u82 82),Z2025,Z2025⟩,⟨(R u113 Z2947 113),(R Z6909 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3881,(R (R Z7625 u108 108) u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4012 u8 8) u72 72),Z7660,(R u65 Z25 65)⟩,⟨Z1235,(R Z5471 u124 124),Z1235,Z1235⟩,⟨Z2062,Z6246,Z2062,Z2062⟩,⟨Z3018,Z6972,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4774 u8 8) u72 72),Z7778,(R u79 Z341 79)⟩,⟨Z1412,Z5738,Z1412,Z1412⟩,⟨Z2256,Z6556,Z2256,Z2256⟩,⟨(R u127 Z3249 127),(R Z7102 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,(R (R (R Z4872 u8 8) u72 72) u102 102),Z697,Z697⟩,⟨(R Z1654 u88 88),(R Z5835 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2477,(R Z6720 u68 68),Z2477,Z2477⟩,⟨Z3525,(R Z7226 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z922,Z5168,Z922,Z922⟩,⟨Z1897,Z6079,Z1897,Z1897⟩,⟨Z2700,(R Z6835 u68 68),Z2700,Z2700⟩,⟨Z3729,(R (R Z7390 u108 108) u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4044 u8 8) u72 72) u124 124),Z7688,(R u1 Z43 1)⟩,⟨(R u26 Z1293 26),(R Z5617 u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2121,(R Z6330 u108 108),Z2121,Z2121⟩,⟨(R Z3097 u52 52),(R Z6996 u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4808 u8 8) u72 72),(R Z7811 u108 108),(R u65 Z450 65)⟩,⟨Z1480,Z5764,Z1480,Z1480⟩,⟨Z2342,Z6604,Z2342,Z2342⟩,⟨(R u63 Z3266 63),Z7128,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,(R (R Z4889 u8 8) u72 72),Z718,Z718⟩,⟨Z1736,Z5915,Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R Z7247 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z970,Z5241,Z970,Z970⟩,⟨Z1933,Z6131,Z1933,Z1933⟩,⟨(R Z2777 u22 22),(R (R Z6858 u68 68) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3765,(R Z7573 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4656 u106 106),(R Z7728 u118 118),(R Z139 u68 68)⟩,⟨(R u26 Z1309 26),Z5667,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2145,(R Z6442 u118 118),Z2145,Z2145⟩,⟨Z3182,Z7018,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4839 u8 8) u72 72),(R Z7845 u108 108),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),(R Z5790 u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2359,Z6639,Z2359,Z2359⟩,⟨Z3317,(R Z7153 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z5062,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,(R Z5991 u68 68),Z1798,Z1798⟩,⟨Z2541,(R Z6772 u68 68),Z2541,Z2541⟩,⟨Z3647,(R Z7271 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u86 Z1052 86),Z5267,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2002,(R Z6174 u82 82),Z2002,Z2002⟩,⟨Z2859,Z6889,Z2859,Z2859⟩,⟨Z3859,Z7596,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4755 u8 8) u72 72),Z7750,(R u65 Z233 65)⟩,⟨Z1387,Z5713,Z1387,Z1387⟩,⟨Z2214,(R Z6516 u108 108),Z2214,Z2214⟩,⟨(R Z3224 u118 118),(R Z7043 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4856 u8 8) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1546 86),(R (R Z5812 u102 102) u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6683 u108 108) u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3380,(R (R Z7183 u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z762 15),Z5138,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1829,Z6031,Z1829,Z1829⟩,⟨(R u113 Z2633 113),(R Z6818 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3691,Z7322,Z3691,Z3691⟩⟩,⟨⟨Z1171,(R (R Z5296 u106 106) u124 124),Z1171,Z1171⟩,⟨Z2030,(R Z6210 u82 82),Z2030,Z2030⟩,⟨(R u113 Z2956 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3886,Z7633,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3990 u8 8) u72 72),Z7644,(R u1 Z5 1)⟩,⟨(R Z1180 u88 88),Z5307,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2036,(R (R Z6216 u82 82) u108 108),Z2036,Z2036⟩,⟨Z2977,Z6925,Z2977,Z2977⟩⟩,⟨⟨Z247,(R (R Z4760 u8 8) u72 72),(R Z7757 u118 118),Z247⟩,⟨Z1393,(R Z5719 u102 102),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z6532,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3229 u118 118),(R (R Z7048 u82 82) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,(R (R Z7197 u82 82) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5148 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1845,Z6050,Z1845,Z1845⟩,⟨(R u116 Z2680 116),(R Z6823 u68 68),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3701,Z7352,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4022 u8 8) u72 72) u106 106),Z7669,(R u65 Z30 65)⟩,⟨Z1277,(R Z5506 u124 124),Z1277,Z1277⟩,⟨(R (R Z2079 u72 72) u102 102),Z6270,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3057 127),(R Z6977 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R (R Z4781 u8 8) u72 72),(R (R Z7789 u108 108) u118 118),Z406⟩,⟨(R (R Z1442 u90 90) u124 124),Z5749,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2318,Z6567,Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z7113 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,(R (R Z4877 u8 8) u72 72),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5847 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6727 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3566,(R Z7231 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z948,(R Z5177 u106 106),Z948,Z948⟩,⟨(R Z1920 u102 102),Z6088,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6841 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3742,(R Z7429 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4560,Z7693,(R u65 Z70 65)⟩,⟨(R u26 Z1298 26),(R (R Z5636 u106 106) u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2131 u106 106),Z6346,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),(R Z7004 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4827 u8 8) u72 72),(R Z7823 u108 108),(R u76 Z486 76)⟩,⟨Z1492,(R (R Z5772 u106 106) u124 124),Z1492,Z1492⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨(R u63 Z3271 63),Z7133,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4894 u8 8) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1761 u102 102),(R (R Z5963 u68 68) u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2529 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3619,(R (R Z7252 u82 82) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z978,(R Z5249 u102 102),Z978,Z978⟩,⟨Z1938,Z6147,Z1938,Z1938⟩,⟨(R u63 Z2826 63),(R (R Z6867 u68 68) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3813,Z7581,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4672 u106 106),(R Z7736 u108 108),(R (R Z166 u8 8) u12 12)⟩,⟨Z1362,(R (R Z5678 u102 102) u124 124),Z1362,Z1362⟩,⟨Z2150,(R Z6474 u108 108),Z2150,Z2150⟩,⟨Z3198,Z7026,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4845 u8 8) u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1516,(R Z5795 u102 102),Z1516,Z1516⟩,⟨Z2364,(R Z6654 u108 108),Z2364,Z2364⟩,⟨Z3326,Z7162,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z5071 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,(R Z6007 u68 68),Z1813,Z1813⟩,⟨(R u49 Z2550 49),(R Z6786 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3665,(R Z7277 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u86 Z1110 86),Z5276,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2009,(R Z6192 u82 82),Z2009,Z2009⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6896 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3866,Z7608,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u8 8) u72 72),Z7648,(R u1 Z18 1)⟩,⟨(R u24 Z1191 24),Z5439,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2044,(R (R Z6226 u82 82) u118 118),Z2044,Z2044⟩,⟨(R u26 Z2984 26),Z6962,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z4765 u8 8) u72 72),(R Z7762 u108 108),(R (R Z273 u8 8) u22 22)⟩,⟨(R u26 Z1398 26),(R (R Z5723 u102 102) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2244,Z6539,Z2244,Z2244⟩,⟨(R u63 Z3237 63),Z7061,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,(R (R Z4865 u8 8) u72 72),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5825,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6700,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3496,(R Z7217 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5157 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6062,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u116 Z2689 116),(R Z6828 u68 68),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3710,Z7361,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4030 u8 8) u72 72),(R Z7676 u118 118),(R u1 Z36 1)⟩,⟨(R Z1285 u90 90),(R Z5601 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2083,(R Z6286 u118 118),Z2083,Z2083⟩,⟨(R Z3068 u124 124),Z6982,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4801 u8 8) u72 72),Z7799,(R u65 Z434 65)⟩,⟨Z1465,(R Z5756 u102 102),Z1465,Z1465⟩,⟨Z2328,Z6579,Z2328,Z2328⟩,⟨(R u127 Z3258 127),Z7120,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,(R (R (R Z4881 u8 8) u72 72) u124 124),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5854,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6732 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3575,(R Z7237 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z960,Z5186,Z960,Z960⟩,⟨Z1926,Z6098,Z1926,Z1926⟩,⟨(R u113 Z2744 113),(R (R Z6846 u68 68) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,(R Z7469 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4574,(R Z7700 u108 108),(R u1 Z92 1)⟩,⟨(R u26 Z1302 26),(R Z5641 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2137,Z6418,Z2137,Z2137⟩,⟨(R u127 Z3162 127),Z7010,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4831 u8 8) u72 72) u106 106),Z7829,(R u15 Z529 15)⟩,⟨Z1496,Z5779,Z1496,Z1496⟩,⟨Z2352,(R Z6624 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3292 127),(R Z7140 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4898 u8 8) u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,(R Z5971 u68 68),Z1782,Z1782⟩,⟨(R u113 Z2533 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3635,(R Z7258 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u116 Z1005 116),(R Z5256 u124 124),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1942,Z6156,Z1942,Z1942⟩,⟨(R u127 Z2841 127),(R (R Z6874 u68 68) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3823,Z7588,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4694,Z7741,(R u1 Z201 1)⟩,⟨Z1369,Z5698,Z1369,Z1369⟩,⟨Z2154,Z6495,Z2154,Z2154⟩,⟨Z3209,(R Z7032 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4849 u8 8) u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1530,(R (R (R Z5800 u102 102) u106 106) u124 124),Z1530,Z1530⟩,⟨Z2368,(R Z6667 u118 118),Z2368,Z2368⟩,⟨Z3353,(R Z7168 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z752 79),Z5099,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,(R Z6016 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R Z6807 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3680,(R (R Z7283 u82 82) u108 108),Z3680,Z3680⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5282 u102 102),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2016,(R Z6198 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z6905 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3875,Z7614,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4007 u8 8) u72 72),(R Z7655 u108 108),(R u65 Z22 65)⟩,⟨(R u24 (R (R Z1205 u8 8) u22 22) 24),Z5460,(R u24 (R (R Z1205 u8 8) u22 22) 24),(R u24 (R (R Z1205 u8 8) u22 22) 24)⟩,⟨(R Z2053 u8 8),(R Z6231 u82 82),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6967,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4771 u8 8) u72 72),(R Z7771 u108 108),Z300⟩,⟨(R u26 Z1405 26),(R Z5732 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2250,Z6547,Z2250,Z2250⟩,⟨(R u63 Z3244 63),Z7098,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,(R (R (R (R Z4869 u8 8) u72 72) u102 102) u106 106),Z694,Z694⟩,⟨Z1644,(R Z5830 u124 124),Z1644,Z1644⟩,⟨Z2454,(R (R Z6714 u68 68) u82 82),Z2454,Z2454⟩,⟨Z3517,(R (R Z7222 u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5163 u102 102) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,Z6070,Z1893,Z1893⟩,⟨(R (R u116 Z2697 116) u124 124),(R Z6832 u68 68),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,⟨Z3724,Z7379,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4038 u8 8) u72 72),(R Z7681 u108 108),(R u1 Z40 1)⟩,⟨(R u26 Z1290 26),(R Z5610 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2107,Z6311,Z2107,Z2107⟩,⟨Z3094,Z6993,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4805 u8 8) u72 72),(R Z7806 u118 118),(R u65 Z446 65)⟩,⟨Z1471,(R Z5761 u106 106),Z1471,Z1471⟩,⟨Z2338,(R Z6595 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3263 127),Z7124,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R (R (R Z4886 u8 8) u72 72) u106 106),Z715,Z715⟩,⟨Z1733,(R Z5864 u124 124),Z1733,Z1733⟩,⟨(R u49 Z2514 49),(R Z6738 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3591,(R (R Z7243 u82 82) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z966,Z5236,Z966,Z966⟩,⟨Z1930,Z6106,Z1930,Z1930⟩,⟨Z2767,(R (R Z6854 u68 68) u118 118),Z2767,Z2767⟩,⟨Z3762,Z7567,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4616 u102 102) u124 124),Z7717,(R u65 Z128 65)⟩,⟨(R u26 Z1306 26),Z5662,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2141,(R Z6431 u108 108),Z2141,Z2141⟩,⟨(R u127 Z3166 127),Z7015,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4836 u8 8) u72 72) u124 124),Z7839,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1501 26),(R Z5786 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2356,(R Z6634 u108 108),Z2356,Z2356⟩,⟨(R u127 Z3299 127),Z7148,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4902 u8 8) u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,(R Z5982 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3642,(R Z7265 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R Z1046 u22 22),Z5263,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1978,Z6168,Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R (R Z6883 u68 68) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3831,(R Z7592 u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4732 u124 124),(R Z7746 u118 118),(R u65 Z226 65)⟩,⟨Z1376,(R Z5710 u106 106),Z1376,Z1376⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,⟨Z3216,(R Z7040 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4853 u8 8) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1540 86),(R Z5807 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2384,(R Z6674 u108 108),Z2384,Z2384⟩,⟨Z3373,(R Z7177 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),Z5128,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1823,(R Z6027 u68 68),Z1823,Z1823⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6813 u68 68) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3686,(R Z7289 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u24 Z1130 24),Z5289,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2027,(R Z6204 u82 82),Z2027,Z2027⟩,⟨(R u113 Z2952 113),(R Z6910 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3882,(R Z7626 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4014 u8 8) u72 72) u102 102),(R Z7662 u108 108),(R u65 Z26 65)⟩,⟨(R u26 Z1236 26),(R Z5477 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2064,Z6252,Z2064,Z2064⟩,⟨(R u63 Z3024 63),Z6973,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4775 u8 8) u72 72) u102 102),(R Z7780 u118 118),(R u79 Z343 79)⟩,⟨Z1425,(R Z5741 u124 124),Z1425,Z1425⟩,⟨Z2259,(R Z6562 u118 118),Z2259,Z2259⟩,⟨(R u127 Z3250 127),(R Z7105 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,(R (R (R Z4873 u8 8) u72 72) u102 102),Z702,Z702⟩,⟨(R Z1656 u88 88),(R Z5839 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2478,(R Z6721 u68 68),Z2478,Z2478⟩,⟨Z3546,(R Z7227 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z934,Z5169,Z934,Z934⟩,⟨Z1911,(R Z6082 u108 108),Z1911,Z1911⟩,⟨(R u49 Z2701 49),(R (R Z6837 u68 68) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3732,(R Z7391 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4046 u8 8) u72 72),Z7689,(R u1 Z44 1)⟩,⟨(R u26 Z1294 26),(R (R Z5618 u102 102) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2122,Z6334,Z2122,Z2122⟩,⟨Z3124,Z6997,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4809 u8 8) u72 72),(R Z7813 u118 118),(R u65 Z452 65)⟩,⟨Z1481,(R Z5766 u124 124),Z1481,Z1481⟩,⟨Z2343,Z6607,Z2343,Z2343⟩,⟨(R u63 Z3267 63),Z7129,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,(R (R Z4890 u8 8) u72 72),Z719,Z719⟩,⟨Z1737,(R Z5954 u68 68),Z1737,Z1737⟩,⟨(R u113 Z2525 113),(R (R Z6746 u68 68) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3614,(R Z7248 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u24 Z971 24),Z5243,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1934,Z6135,Z1934,Z1934⟩,⟨(R Z2778 u22 22),(R (R Z6861 u68 68) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3767,(R Z7576 u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4658 u106 106),Z7729,(R (R Z162 u8 8) u12 12)⟩,⟨(R u26 Z1311 26),(R Z5670 u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2146,Z6452,Z2146,Z2146⟩,⟨Z3187,(R Z7020 u118 118),Z3187,Z3187⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4840 u8 8) u72 72) u102 102),(R (R Z7848 u108 108) u118 118),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),(R Z5791 u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2360,Z6640,Z2360,Z2360⟩,⟨Z3318,Z7154,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z5063,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R Z5995 u68 68),Z1799,Z1799⟩,⟨(R u49 Z2546 49),(R (R Z6774 u68 68) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3649,(R Z7272 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u86 Z1053 86),(R Z5270 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2003,(R Z6182 u82 82),Z2003,Z2003⟩,⟨(R u24 Z2875 24),Z6890,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3860,(R Z7600 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4756 u8 8) u72 72),(R Z7752 u118 118),(R u65 Z237 65)⟩,⟨Z1388,(R Z5715 u124 124),Z1388,Z1388⟩,⟨Z2229,Z6519,Z2229,Z2229⟩,⟨(R Z3225 u118 118),(R Z7044 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4857 u8 8) u72 72) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u90 90),(R Z5813 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2398 u102 102),(R Z6686 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3452,(R Z7184 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),(R Z5139 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1831,(R Z6034 u82 82),Z1831,Z1831⟩,⟨(R u113 Z2634 113),(R Z6819 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3694,Z7331,Z3694,Z3694⟩⟩,⟨⟨Z1174,(R Z5297 u106 106),Z1174,Z1174⟩,⟨Z2031,(R Z6211 u82 82),Z2031,Z2031⟩,⟨(R u113 Z2958 113),(R Z6916 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R (R Z3978 u8 8) u72 72),(R Z7638 u108 108),(R (R Z3978 u8 8) u72 72),(R (R Z3978 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3992 u8 8) u72 72),Z7645,(R u1 Z6 1)⟩,⟨Z1181,(R Z5308 u124 124),Z1181,Z1181⟩,⟨Z2038,(R Z6218 u82 82),Z2038,Z2038⟩,⟨(R u26 Z2978 26),(R Z6930 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R (R Z4761 u8 8) u72 72) u106 106),Z7758,(R (R Z270 u8 8) u22 22)⟩,⟨Z1394,(R Z5720 u102 102),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6534,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4862 u8 8) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R Z7201 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5150 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u116 Z1847 116),Z6055,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2683 116),(R (R Z6824 u68 68) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3703,Z7354,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R Z7671 u118 118),(R u65 Z32 65)⟩,⟨Z1280,Z5507,Z1280,Z1280⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6274 u108 108),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3061 127),Z6978,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4782 u8 8) u72 72) u124 124),(R Z7790 u108 108),(R u1 Z414 1)⟩,⟨Z1447,(R Z5750 u124 124),Z1447,Z1447⟩,⟨Z2319,Z6568,Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z7117,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,(R (R Z4878 u8 8) u72 72),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5848 u106 106) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2502 u108 108),(R (R Z6729 u68 68) u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3569,(R (R Z7233 u82 82) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z949,Z5178,Z949,Z949⟩,⟨(R Z1922 u102 102),(R Z6094 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6842 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3745,Z7437,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4562 u106 106),(R Z7695 u118 118),(R (R Z87 u68 68) u82 82)⟩,⟨(R u26 Z1299 26),Z5638,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2133 u106 106),Z6410,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),(R Z7007 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4828 u8 8) u72 72),(R (R Z7825 u108 108) u118 118),(R u76 Z496 76)⟩,⟨Z1493,(R Z5773 u106 106),Z1493,Z1493⟩,⟨Z2349,Z6616,Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R Z7135 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4895 u8 8) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5964 u68 68) u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2530 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,(R Z7253 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u24 Z981 24),(R Z5251 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1939,(R Z6150 u108 108),Z1939,Z1939⟩,⟨(R u127 Z2834 127),(R Z6868 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3814,(R Z7583 u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4678,Z7737,(R (R Z167 u8 8) u12 12)⟩,⟨Z1363,(R Z5679 u102 102),Z1363,Z1363⟩,⟨Z2151,(R Z6476 u108 108),Z2151,Z2151⟩,⟨Z3200,(R Z7027 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4846 u8 8) u72 72),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u26 Z1519 26),(R (R Z5796 u102 102) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2365,(R Z6655 u108 108),Z2365,Z2365⟩,⟨Z3327,(R Z7163 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z5072,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,(R (R Z6011 u68 68) u108 108),Z1814,Z1814⟩,⟨(R u49 Z2551 49),(R (R Z6788 u68 68) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3666,(R (R Z7278 u82 82) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5277 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2010,(R Z6194 u82 82),Z2010,Z2010⟩,⟨Z2912,(R Z6899 u118 118),Z2912,Z2912⟩,⟨Z3868,(R Z7610 u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4004 u8 8) u72 72),(R Z7650 u118 118),(R u65 Z19 65)⟩,⟨(R u24 Z1200 24),Z5440,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2047,(R (R Z6227 u82 82) u118 118),Z2047,Z2047⟩,⟨(R (R Z3012 u106 106) u124 124),Z6963,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4766 u8 8) u72 72) u124 124),(R Z7764 u118 118),(R u86 Z281 86)⟩,⟨Z1399,(R Z5724 u102 102),Z1399,Z1399⟩,⟨Z2245,Z6540,Z2245,Z2245⟩,⟨(R u63 Z3238 63),Z7095,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R (R Z4866 u8 8) u72 72) u124 124),Z689,Z689⟩,⟨Z1606,Z5827,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6710 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3498,(R Z7218 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5158 u102 102) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6063,Z1871,Z1871⟩,⟨(R u116 Z2692 116),(R Z6829 u68 68),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3716,(R Z7365 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4032 u8 8) u72 72),Z7677,(R u1 Z37 1)⟩,⟨(R Z1286 u90 90),Z5604,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2084,Z6290,Z2084,Z2084⟩,⟨Z3087,Z6984,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4802 u8 8) u72 72),(R Z7801 u118 118),(R u65 Z437 65)⟩,⟨Z1468,(R Z5757 u102 102),Z1468,Z1468⟩,⟨Z2329,(R Z6583 u108 108),Z2329,Z2329⟩,⟨(R u127 Z3259 127),Z7121,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,(R (R Z4882 u8 8) u72 72),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5855 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6735 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3578,(R Z7238 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z961,Z5187,Z961,Z961⟩,⟨Z1927,Z6099,Z1927,Z1927⟩,⟨(R u113 Z2745 113),(R Z6847 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,Z7470,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4596 u102 102) u106 106),Z7708,(R u1 Z104 1)⟩,⟨(R u26 Z1303 26),Z5653,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2138,Z6423,Z2138,Z2138⟩,⟨(R u127 Z3163 127),(R Z7011 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4832 u8 8) u72 72),(R Z7832 u118 118),(R u15 Z531 15)⟩,⟨Z1497,(R Z5781 u124 124),Z1497,Z1497⟩,⟨Z2353,Z6626,Z2353,Z2353⟩,⟨(R u127 Z3293 127),Z7144,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4899 u8 8) u72 72) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,(R Z5978 u68 68),Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3637,(R (R Z7260 u82 82) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5257,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1943,(R Z6163 u118 118),Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3827,Z7589,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4704 u124 124),Z7742,(R u1 Z213 1)⟩,⟨Z1370,Z5701,Z1370,Z1370⟩,⟨Z2155,Z6496,Z2155,Z2155⟩,⟨Z3210,Z7033,Z3210,Z3210⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R (R Z4850 u8 8) u72 72) u102 102),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u86 Z1534 86),(R (R Z5801 u102 102) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2369,Z6670,Z2369,Z2369⟩,⟨Z3357,Z7169,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z5100 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1819,(R (R Z6022 u68 68) u118 118),Z1819,Z1819⟩,⟨(R u49 Z2610 49),(R Z6808 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3682,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3682,Z3682⟩⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5283 u102 102) u124 124),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2022,(R Z6200 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z6906 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3879,Z7617,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4008 u8 8) u72 72),(R Z7658 u118 118),(R u65 Z23 65)⟩,⟨(R u24 (R (R Z1206 u8 8) u22 22) 24),(R Z5466 u106 106),(R u24 (R (R Z1206 u8 8) u22 22) 24),(R u24 (R (R Z1206 u8 8) u22 22) 24)⟩,⟨(R Z2054 u8 8),(R Z6232 u82 82),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6969 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4772 u8 8) u72 72),(R Z7774 u118 118),(R u15 Z320 15)⟩,⟨(R u26 Z1407 26),(R (R Z5736 u106 106) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2253,(R Z6551 u108 108),Z2253,Z2253⟩,⟨(R u63 Z3247 63),Z7099,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,(R (R (R Z4870 u8 8) u72 72) u102 102),Z695,Z695⟩,⟨Z1645,Z5831,Z1645,Z1645⟩,⟨Z2475,(R Z6718 u68 68),Z2475,Z2475⟩,⟨Z3519,(R Z7223 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R Z887 u22 22),(R Z5164 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1894,Z6072,Z1894,Z1894⟩,⟨(R (R u116 Z2698 116) u124 124),(R Z6833 u68 68),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,⟨Z3725,(R Z7381 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4040 u8 8) u72 72),(R Z7683 u118 118),(R u1 Z41 1)⟩,⟨(R u26 Z1291 26),Z5611,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2108,Z6318,Z2108,Z2108⟩,⟨(R Z3095 u52 52),Z6994,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z7808 u108 108),(R u65 Z447 65)⟩,⟨Z1478,Z5762,Z1478,Z1478⟩,⟨Z2339,Z6599,Z2339,Z2339⟩,⟨Z3264,(R Z7126 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z716,(R (R (R (R Z4887 u8 8) u72 72) u106 106) u124 124),Z716,Z716⟩,⟨Z1734,Z5865,Z1734,Z1734⟩,⟨(R u49 Z2515 49),(R Z6739 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3593,(R Z7244 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z967,Z5237,Z967,Z967⟩,⟨Z1931,Z6110,Z1931,Z1931⟩,⟨(R Z2775 u22 22),(R Z6855 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3763,Z7568,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4624 u106 106),(R (R Z7725 u108 108) u118 118),(R u65 Z129 65)⟩,⟨(R u26 Z1307 26),(R Z5663 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2142,(R Z6432 u108 108),Z2142,Z2142⟩,⟨Z3175,Z7016,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4837 u8 8) u72 72),(R Z7842 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,(R Z5788 u124 124),Z1503,Z1503⟩,⟨Z2357,(R Z6635 u108 108),Z2357,Z2357⟩,⟨(R u127 Z3300 127),(R Z7150 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4903 u8 8) u72 72) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z5988 u68 68),Z1791,Z1791⟩,⟨(R u113 Z2538 113),(R Z6767 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3644,(R Z7268 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R Z1048 u22 22),Z5264,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1989,(R Z6170 u82 82),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z6884 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3854,Z7593,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4751 u8 8) u72 72),Z7747,(R u65 Z227 65)⟩,⟨Z1381,Z5711,Z1381,Z1381⟩,⟨Z2191,(R Z6514 u108 108),Z2191,Z2191⟩,⟨Z3219,(R Z7041 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4854 u8 8) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1541 86),(R (R Z5809 u102 102) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2390,(R Z6675 u108 108),Z2390,Z2390⟩,⟨Z3375,(R Z7178 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z5129 u102 102),Z758,Z758⟩,⟨Z1825,(R Z6028 u68 68),Z1825,Z1825⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6816 u68 68) u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3689,(R (R Z7292 u82 82) u118 118),Z3689,Z3689⟩⟩,⟨⟨Z1167,(R Z5292 u106 106),Z1167,Z1167⟩,⟨Z2028,(R Z6206 u82 82),Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3883,Z7629,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4016 u8 8) u72 72) u102 102),Z7663,(R u65 Z27 65)⟩,⟨(R u26 Z1239 26),Z5503,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2073,Z6254,Z2073,Z2073⟩,⟨(R u63 Z3025 63),Z6974,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4776 u8 8) u72 72),Z7781,(R u79 Z344 79)⟩,⟨(R u76 Z1426 76),Z5746,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2264 u12 12),(R Z6563 u118 118),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3251 127),Z7106,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z703,(R (R (R (R Z4874 u8 8) u72 72) u102 102) u124 124),Z703,Z703⟩,⟨(R Z1657 u88 88),(R (R Z5841 u106 106) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2479,(R Z6723 u68 68),Z2479,Z2479⟩,⟨Z3547,(R Z7228 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z938,Z5171,Z938,Z938⟩,⟨Z1912,(R Z6083 u108 108),Z1912,Z1912⟩,⟨(R u49 Z2705 49),(R Z6838 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3733,(R Z7393 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4048 u8 8) u72 72),Z7690,(R u1 Z45 1)⟩,⟨(R u26 Z1295 26),(R Z5619 u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2125,Z6336,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R Z6999 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R (R Z4810 u8 8) u72 72),Z7814,Z455⟩,⟨Z1482,(R Z5768 u106 106),Z1482,Z1482⟩,⟨Z2344,(R Z6610 u108 108),Z2344,Z2344⟩,⟨(R u63 Z3268 63),Z7130,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,(R (R Z4891 u8 8) u72 72),Z720,Z720⟩,⟨Z1754,(R Z5955 u68 68),Z1754,Z1754⟩,⟨(R u113 Z2526 113),(R Z6747 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3615,(R Z7249 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z973,(R Z5245 u124 124),Z973,Z973⟩,⟨Z1935,Z6139,Z1935,Z1935⟩,⟨(R Z2779 u22 22),(R Z6862 u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3773,Z7577,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4660 u106 106),(R Z7732 u118 118),(R (R Z163 u8 8) u12 12)⟩,⟨Z1341,Z5671,Z1341,Z1341⟩,⟨Z2147,Z6454,Z2147,Z2147⟩,⟨Z3194,Z7021,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4841 u8 8) u72 72),(R Z7851 u118 118),(R u79 Z556 79)⟩,⟨Z1510,(R Z5792 u102 102),Z1510,Z1510⟩,⟨Z2361,(R Z6647 u118 118),Z2361,Z2361⟩,⟨Z3320,(R Z7156 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z5064 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1800,(R Z5999 u68 68),Z1800,Z1800⟩,⟨(R u49 Z2547 49),(R Z6775 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3651,(R (R Z7273 u82 82) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u86 Z1057 86),Z5271,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2004,(R Z6184 u82 82),Z2004,Z2004⟩,⟨(R Z2880 u52 52),Z6891,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3861,Z7601,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4757 u8 8) u72 72),Z7753,(R u65 Z238 65)⟩,⟨Z1389,Z5716,Z1389,Z1389⟩,⟨Z2235,(R Z6527 u118 118),Z2235,Z2235⟩,⟨Z3226,(R Z7045 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4858 u8 8) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5814 u102 102) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6687 u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3456,(R (R Z7186 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5144,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1833,(R Z6035 u82 82),Z1833,Z1833⟩,⟨(R u113 Z2635 113),(R Z6820 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3696,Z7343,Z3696,Z3696⟩⟩,⟨⟨(R Z1176 u88 88),Z5299,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2032,(R Z6212 u82 82),Z2032,Z2032⟩,⟨Z2961,Z6922,Z2961,Z2961⟩,⟨(R (R Z3980 u8 8) u72 72),(R Z7641 u118 118),(R (R Z3980 u8 8) u72 72),(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32837 ok32837)
