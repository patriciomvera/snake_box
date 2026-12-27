import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 9932406804) (lf 57349)) (node (lf 15570616456) (lf 1008919577168183374) (lf 134155183489116) (lf 15570616456)) (node (lf 59929625469003) (lf 8265069185507607035956) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004101) (lf 3260771) (lf 972875381952888868) (lf 13490004101)) (node (lf 133603213631667) (lf 9150404794865009737744) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 9150593969139103825978) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 14967079004) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 7231925411090868355114) (lf 5570453523)) (node (lf 102816351084699) (lf 900822184887795740) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072629275) (lf 8265123241897275113548) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056435) (lf 8707628889501600137224) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663781805736280076) (lf 878307492667850806) (lf 1044953867785797692) (lf 85837127663781805736280076)) (node (lf 113812943986823) (lf 837765193840148526) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 9395757068) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3342661) (lf 9932603412) (lf 1597575)) (node (lf 7315218469) (lf 1008926174237950042) (lf 7315218469) (lf 7315218469)) (node (lf 130306960629957) (lf 9150666023434607001652) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194667) (lf 12819251250) (lf 7584194667) (lf 7584194667))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 1062957271447273508) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 927820693713305616) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 13724918087123332661300) (lf 5460866824533992112136) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5704491029) (lf 112161125400604) (lf 7748524317148222898218) (lf 5704491029)) (node (lf 4094074909) (lf 918844280247222300) (lf 4094074909) (lf 4094074909)) (node (lf 53332555817045) (lf 1117012562409111636) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058959936815324) (lf 8560172030501967134728) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1269911) (lf 927848738104918074) (lf 127556503011396) (lf 1269911)) (node (lf 48933166964745) (lf 8265069182209072152622) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 801717703512834060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 7748542319452104507412) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 927820693310242832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 8855337975369133785142) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 13153894463) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3416479) (lf 1044953867785797668) (lf 1171471)) (node (lf 134152566751380) (lf 810743593928343580) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061472918) (lf 8855446067257749012544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 7231790284410349322248) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 819750800632234030) (lf 107764085456946) (lf 12282159239)) (node (lf 680003) (lf 1117005965339246620) (lf 680003) (lf 680003)) (node (lf 794719) (lf 105012487553032) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 120955406614536) (lf 2105591) (lf 2105591))) (node (node (lf 794657) (lf 963877535526600768) (lf 115462009143366) (lf 794657)) (node (lf 128106595131529) (lf 7084387492795500675124) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 105015306240036) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 9002893890470824935436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 9003056024455457079316) (lf 13355786375)) (node (lf 1974465) (lf 7379508356586416799760) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 864793388674187322) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723048) (lf 1004421477447696454) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 819744752043212816) (lf 107763280150566) (lf 10035172900632860393480)) (node (lf 450613) (lf 918833285130780700) (lf 450613) (lf 450613)) (node (lf 66526963769417) (lf 1117002666804412488) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554777) (lf 972852292208590856) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959644179) (lf 1080971124630487086) (lf 13288128572) (lf 3959644179)) (node (lf 125907571875973) (lf 7084360467899201519662) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 1098983321566609416) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034785) (lf 7748299120674179547148) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368103) (lf 1008916280780783688) (lf 134153975529546) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 7527172400960118521908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 122610042732580) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375405) (lf 8117513225325939146764) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 1044916484390027284) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1117005970372755534) (lf 8117540285406610391122) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 981883680853753908) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 1004410480452206634) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3211625) (lf 491556) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 9150422809263519252496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672078421) (lf 900825484228100160) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880243) (lf 15838576735) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 11408998442) (lf 12013707411)) (node (lf 1126004372998078618) (lf 1008908577555300380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003542139091) (lf 963883575726997582) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 882780298319200264) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 107214598209590) (lf 1099005860212703292) (lf 270359)) (node (lf 118211393151111) (lf 7600923345159537033262) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925283) (lf 945860934504169484) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7305793440084505690132) (lf 1335443)) (node (lf 4093943821) (lf 1080987066810892384) (lf 4093943821) (lf 4093943821)) (node (lf 1062970472097464516) (lf 9150422830154240180278) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177963) (lf 1099000916571226162) (lf 16175177963) (lf 16175177963))) (node (node (lf 42333143965709) (lf 3424627) (lf 1062958370958917668) (lf 42333143965709)) (node (lf 4094074901) (lf 981863889644453904) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215052822) (lf 9150512907644345892928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 6567671468958578475016) (lf 16712114405) (lf 16712114405))) (node (node (lf 98966046916740) (lf 10939432988) (lf 118758665027626) (lf 98966046916740)) (node (lf 516143) (lf 1008916274136809500) (lf 516143) (lf 516143)) (node (lf 51133398294557) (lf 8265123247394833252438) (lf 51133398294557) (lf 51133398294557)) (node (lf 137455329968348) (lf 7969885227341442498568) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1237135) (lf 1008908582051905594) (lf 8117513256112264724548) (lf 1237135)) (node (lf 57729259970569) (lf 8855446057362144362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 891817739512496148) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 945832893065166860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 127553281785876) (lf 13221568645)) (node (lf 11745419407) (lf 1008885487810871312) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998018190) (lf 9150503894947532996662) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 1004421477313478724) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3506559) (lf 1062977062656868388) (lf 5301739535)) (node (lf 3691405351) (lf 900815587817930780) (lf 3691405351) (lf 3691405351)) (node (lf 5973401685) (lf 918844280784126024) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 7748299118475156291592) (lf 16577781943) (lf 16577781943))) (node (node (lf 188437) (lf 864786796906020910) (lf 120958225186866) (lf 188437)) (node (lf 1728707) (lf 131948912214044) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 105012487749640) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7969939270536971042824) (lf 2056439) (lf 2056439))) (node (node (lf 12953329809) (lf 1080969474624847936) (lf 129755660517446) (lf 12953329809)) (node (lf 1044945627757707400) (lf 8264979113515059462196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 107764957872164) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 972868784883023908) (lf 13355901063)) (node (lf 1466419) (lf 7896017190651223769104) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 8855301948771138011194) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 1098987173548294214) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784712) (lf 864780748316999696) (lf 108862791794726) (lf 1224996691971784712)) (node (lf 532533) (lf 981883680853491740) (lf 532533) (lf 532533)) (node (lf 123709622509769) (lf 8265123239698251857992) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238745) (lf 6272640657369000624136) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111123) (lf 900827139937992756) (lf 13556596796) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 810743596075876398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 122604942032908) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 9002677717688710758412) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282355879) (lf 1117002671837872200) (lf 8707908148962381332554) (lf 12282355879)) (node (lf 129207314784459) (lf 8265042163909842763828) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257865) (lf 129755190755364) (lf 15638257865) (lf 15638257865)) (node (lf 3408175) (lf 8560262104693537964044) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 91269397528596) (lf 1106053)) (node (lf 129205167022219) (lf 123156241842260) (lf 9003056058540317540434) (lf 129205167022219)) (node (lf 12249124504285601153036) (lf 8265105214304626065460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 11409285162) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3539307) (lf 127550328635428) (lf 10403029131)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 8855337980866691924032) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1004421478253002834) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 107214463729692) (lf 1062942977796046890) (lf 12013756563)) (node (lf 4362575931) (lf 918839882200645660) (lf 4362575931) (lf 4362575931)) (node (lf 138003407855819) (lf 8855419053356566134862) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 1044909887320457224) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 1080971125167358006) (lf 8560181070686570725444) (lf 188431)) (node (lf 8486430125394151096454) (lf 8855301942174068244526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1044940126306500620) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3162443) (lf 8117450179329202356244) (lf 872488965)) (node (lf 1351139265865924644) (lf 1117024662070427760) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8707854107422429315212) (lf 864791189650931766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1564732) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787531) (lf 3309941) (lf 14764703780) (lf 112709673787531)) (node (lf 7852171285) (lf 8265105194513416765456) (lf 7852171285) (lf 7852171285)) (node (lf 135804250415303) (lf 1080969471202066496) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117027414004498612) (lf 7453115184498247565320) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 119859854393372) (lf 8707809052178392956970) (lf 98966046916740)) (node (lf 1564847) (lf 112155823800348) (lf 1564847) (lf 1564847)) (node (lf 53332555702301) (lf 8855446081551400173658) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 9002902895471056437256) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1116999922454822970) (lf 8560262135479863541828) (lf 8191210140627507527822)) (node (lf 119310502125765) (lf 7084369478396991160372) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 1004418175557320724) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 1098955282677465100) (lf 3424537) (lf 3424537)))) (node (node (node (lf 882786900221427845) (lf 3391829) (lf 8117513229723985657876) (lf 882786900221427845)) (node (lf 131403384971407) (lf 6715398548333900709904) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834460741651) (lf 1080963973643927606) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 89619861569552) (lf 7969759143044550311974) (lf 11745239183)) (node (lf 100617327796375) (lf 981880382318559260) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 8855355999663247949896) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147497) (lf 9002677715489687502856) (lf 8121147497) (lf 8121147497))) (node (node (lf 5972860937) (lf 918841538044854318) (lf 9002983983354093436978) (lf 5972860937)) (node (lf 46734143692805) (lf 1117010363385823260) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843297) (lf 909832137216704520) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 8560262102494514708488) (lf 2023663) (lf 2023663))) (node (node (lf 303139) (lf 918844286085726280) (lf 8707836089169320017990) (lf 303139)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 111063492804644) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 8707773006888699510796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1140924423) (lf 3440993) (lf 11408850980) (lf 1140924423)) (node (lf 92487031301390908245950482) (lf 9150395787665754980368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9150485882748046737466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 1004421477716131914) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 918823943845543952) (lf 127554489745446) (lf 9731940489)) (node (lf 1531963) (lf 864791188308672540) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 9150666034429723279432) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410315284696) (lf 9002758780282980319240) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 981886983751221386) (lf 963877534721294388) (lf 14496235580) (lf 981886983751221386)) (node (lf 47834058006599) (lf 8855247898978539700270) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 1004400582834143244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105537) (lf 882782497342259212) (lf 2105537) (lf 2105537))) (node (node (lf 15503646887) (lf 981896882039767116) (lf 129756465823826) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 918833285667848244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016101) (lf 1004410480183771174) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 9003001976861882023948) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 93468420816916) (lf 1597573)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 8855419039062914973748) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 105015306321970) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3285391) (lf 945863679390810148) (lf 13624270987)) (node (lf 7852171315) (lf 900799095949033488) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 7896125303430559924288) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316468) (lf 1044953873624399960) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 105564055535644) (lf 7969876238833885413418) (lf 1220629)) (node (lf 4094124061) (lf 981890277923356700) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 1080981565829988436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248985325) (lf 107761266884616) (lf 17248985325) (lf 17248985325))) (node (node (lf 1319063) (lf 878307492936286266) (lf 8707773037675025088580) (lf 1319063)) (node (lf 48933166964805) (lf 900815588623450158) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1098983321835044876) (lf 7047258149) (lf 7047258149)) (node (lf 3522827) (lf 8117333081340843999244) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 7748524305053594992660) (lf 1409392645)) (node (lf 1433647) (lf 837748699420655632) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 8855301946572114755638) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 129755190755388) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 3449251) (lf 972892974139195428) (lf 918813498284261508)) (node (lf 64324987297813) (lf 9150566924451595370512) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 9150548936441364922432) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 8559919828922833928200) (lf 7986667575) (lf 7986667575))) (node (node (lf 712727) (lf 131954482479132) (lf 11945869362) (lf 712727)) (node (lf 1597507) (lf 1080976068271767580) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 860264503768612872) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 8560199052099731406856) (lf 974959) (lf 974959))) (node (node (lf 4362346525) (lf 918841539252813888) (lf 8707854102468317904964) (lf 4362346525)) (node (lf 119310502125705) (lf 7896026217641687826484) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 1062954525352886292) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 7969876222341210996748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 9002983966861419020308) (lf 4765048839)) (node (lf 1974447) (lf 9150368766067990708240) (lf 1974447) (lf 1974447)) (node (lf 63228026183699) (lf 9150666024534118629430) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 14966898758) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 810727101253836816) (lf 945847186716327974) (lf 11745222791)) (node (lf 1107989974220161190) (lf 819754091852234780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 963880277192114248) (lf 66526963769429) (lf 66526963769429)) (node (lf 8658034793) (lf 882780298319003656) (lf 8658034793) (lf 8658034793))) (node (node (lf 10330573015638220111880) (lf 963877534318641198) (lf 972885277557686332) (lf 10330573015638220111880)) (node (lf 97926681115941660810297348) (lf 1080987063388209180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695200) (lf 972882532000006152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 8707908112678497615880) (lf 1958079) (lf 1958079))) (node (node (lf 1368227) (lf 109964249694280) (lf 118760812511306) (lf 1368227)) (node (lf 50033081278475) (lf 8043645206227906461748) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040712) (lf 1826852) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260711) (lf 127552744914956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 1044928579017981988) (lf 9740205138888510980100)) (node (lf 133602945179827) (lf 819734302656217104) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369429) (lf 1080966172667183162) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332435) (lf 14094426194) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 107212048072720) (lf 9002956955159259398182) (lf 1204243)) (node (lf 67623924949035) (lf 1008906378532012060) (lf 67623924949035) (lf 67623924949035)) (node (lf 1117015867454570696) (lf 1008918473160163404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 7305676339897124077576) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 1116991671687872547) (lf 16375513148) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 8264961095818015064110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 891817738975625228) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 990868890009763852) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368201) (lf 113262784577614) (lf 129756868477016) (lf 1368201)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 1004418176765280294) (lf 16175145161) (lf 16175145161)) (node (lf 3326259) (lf 801722100888141844) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 945837291111481364) (lf 90117)) (node (lf 1400875) (lf 1008919579315667022) (lf 129757942218856) (lf 1400875)) (node (lf 51132458688525) (lf 8855364995867386429492) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 860285396771553322) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490069641) (lf 3309923) (lf 1098976173398310948) (lf 13490069641)) (node (lf 133602945163411) (lf 837748701165731856) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 9150666026733141884986) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 15570821224) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 1008913528579162128) (lf 7305712387385840779306) (lf 82814444134824463330082835)) (node (lf 138001260109995) (lf 918836583665713180) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 9150566957436944203852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056427) (lf 97865662087176) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 900827140072210486) (lf 1062968266563715132) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 8264979110216524578862) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 12818939916) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 747674507984289804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3162439) (lf 972858889278554132) (lf 1204363)) (node (lf 4093992973) (lf 1008926176385433690) (lf 4093992973) (lf 4093992973)) (node (lf 121509793800333) (lf 7084387493895012302902) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194661) (lf 14966734898) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3482023) (lf 1098986069003108388) (lf 1155085)) (node (lf 64324987412517) (lf 8043708236831480463376) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 927847081992372288) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 630578717038575624) (lf 16712114419) (lf 16712114419))) (node (node (lf 5704687637) (lf 112163272884252) (lf 8560181056392919564330) (lf 5704687637)) (node (lf 532543) (lf 927851479636181020) (lf 532543) (lf 532543)) (node (lf 53332555817037) (lf 1080987063388209236) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754267570412) (lf 9002893888271801679880) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1269903) (lf 107214866645050) (lf 129755526299716) (lf 1269903)) (node (lf 57729259986953) (lf 1008901980485746734) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 105013293056020) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 97865930522636) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 115458653700116) (lf 4630814725)) (node (lf 11745452199) (lf 79170474573840) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 9150485880549023481910) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 13154902084) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3359103) (lf 1062968266563715108) (lf 1140973579)) (node (lf 134152566751380) (lf 819750793317302300) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 7305577260705321746440) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 7969876243231931924530) (lf 14429642887)) (node (lf 1614019) (lf 117653516222492) (lf 1614019) (lf 1614019)) (node (lf 778331) (lf 1004393985495842824) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 127552476479496) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 981891934036115520) (lf 118760544075846) (lf 4362346513)) (node (lf 128107668906121) (lf 7379535397975390371892) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 122607492284452) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 108861046964236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 91263491948580) (lf 11208351879)) (node (lf 1974417) (lf 7527082309176361648144) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 7896071256936496496698) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200706664) (lf 1004423676470984774) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 878301992559493136) (lf 7748515307749944885286) (lf 10035172900632860393480)) (node (lf 532535) (lf 927840484519739420) (lf 532535) (lf 532535)) (node (lf 6510288969) (lf 8265105225299742343240) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456473) (lf 1044909887320260616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644171) (lf 1116999921649516590) (lf 972886377069330492) (lf 3959644171)) (node (lf 125907840311429) (lf 7379508373079091216430) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 860268902083624972) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 7969660049559096819724) (lf 8658034753) (lf 8658034753))) (node (node (lf 10846928735012479320070) (lf 1080973872671359048) (lf 8117513259410799607882) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 7600959377255090946100) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145191) (lf 120959097602084) (lf 16175145191) (lf 16175145191)) (node (lf 3391789) (lf 8707809035685718540300) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 1062930883167944724) (lf 155655)) (node (lf 102816082649227) (lf 117660831105108) (lf 9002984000946279481426) (lf 102816082649227)) (node (lf 59928551661581) (lf 1008905279020630068) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 891817740988891178) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3260777) (lf 115454224334884) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 7379562399781945344016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076821) (lf 7896107289032050409536) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315731) (lf 15839518828) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 95668450738204) (lf 972870983906459690) (lf 14161191059)) (node (lf 1126004372998013082) (lf 1080966172666970140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439131) (lf 981897974504915022) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 891787497708158984) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 963877534855512118) (lf 108864805060676) (lf 270351)) (node (lf 127007486173319) (lf 864786791604420654) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990851) (lf 1004418175020449804) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8707610877302113878028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3342663) (lf 107762072190996) (lf 1597587)) (node (lf 7315365925) (lf 1080987068958376032) (lf 7315365925) (lf 7315365925)) (node (lf 990904631520952460) (lf 7379562420672666271798) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726093) (lf 107764957872188) (lf 15906726093) (lf 15906726093))) (node (node (lf 5167521805) (lf 3178869) (lf 13556596772) (lf 5167521805)) (node (lf 7852236853) (lf 1008885487811330064) (lf 7852236853) (lf 7852236853)) (node (lf 119311441748167) (lf 963875879145603136) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114357) (lf 630578718649188360) (lf 16712114357) (lf 16712114357))) (node (node (lf 10000416900) (lf 13086916636) (lf 127554758180906) (lf 10000416900)) (node (lf 1581247) (lf 1080973869248479260) (lf 1581247) (lf 1581247)) (node (lf 51133398229021) (lf 8855446079352376918102) (lf 51133398229021) (lf 51133398229021)) (node (lf 140753864851676) (lf 8117459179931387346952) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1564823) (lf 1008913531397734458) (lf 8560235113882099269700) (lf 1564823)) (node (lf 57730333745161) (lf 9150593962542034059310) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 1004411578487455764) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 972854491232043020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 129752305074196) (lf 10000375941)) (node (lf 16040452263) (lf 1080943082922541072) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 9150512902146787754038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1044942878508122180) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 107214597963811) (lf 1099005860212703268) (lf 5301985295)) (node (lf 7986405415) (lf 918829986595848220) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348809) (lf 7896125307828606435400) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 8117233999950018412552) (lf 16577650871) (lf 16577650871))) (node (node (lf 188425) (lf 878307492130979886) (lf 127555295051826) (lf 188425)) (node (lf 1613893) (lf 136347495596060) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 882810539452432392) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431))) (node (node (lf 15100813457) (lf 1080971125838446656) (lf 134153707094086) (lf 15100813457)) (node (lf 8560262138234951729288) (lf 8855274923874838855732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 122608700391460) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 111060070252556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 93462515236900) (lf 13356032135)) (node (lf 32439284441139) (lf 8043591143241168617488) (lf 32439284441139) (lf 32439284441139)) (node (lf 981902380672499858) (lf 9150449853951027707962) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177961) (lf 1099000917913403462) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971768328) (lf 878307490117713936) (lf 7969885243834116915238) (lf 1224996691971768328)) (node (lf 991285) (lf 1008905279020367900) (lf 991285) (lf 991285)) (node (lf 136904298930391) (lf 8855419050058031251528) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 7231871349203642138632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627467) (lf 918841538447507508) (lf 945866977925742652) (lf 12550627467)) (node (lf 1026930679425286276) (lf 7896017207143898185774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876647) (lf 1004393985764278284) (lf 876647) (lf 876647)) (node (lf 2105593) (lf 747674506507878412) (lf 2105593) (lf 2105593))) (node (node (lf 11745419399) (lf 927853686511222860) (lf 118761349382226) (lf 11745419399)) (node (lf 120410282221707) (lf 8855337974269622157364) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803301) (lf 134153237332004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440943) (lf 8707836057283482812428) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7748380189865518874644) (lf 1138821)) (node (lf 837765199679471754) (lf 123158389325908) (lf 9003002018643323879512) (lf 837765199679471754)) (node (lf 12249124504285601103884) (lf 8855401024664405458996) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 1044940128319766570) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3178861) (lf 129749620326436) (lf 11476770955)) (node (lf 4094074931) (lf 8855301925681393827856) (lf 4094074931) (lf 4094074931)) (node (lf 64327672045637) (lf 9150485886046581620800) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 1004423677276291154) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 107214597963804) (lf 1098971775351881770) (lf 14161240211)) (node (lf 35738222026781) (lf 927847081589604380) (lf 35738222026781) (lf 35738222026781)) (node (lf 120410684874907) (lf 8855446074954330406990) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846332141) (lf 1062924286098374664) (lf 16846332141) (lf 16846332141))) (node (node (lf 778255) (lf 1116992774085738550) (lf 111063828348996) (lf 778255)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1044957718492545036) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 93467883945996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 1351139264657915916) (lf 783705503086903312) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1062970472097415308) (lf 7896071254737473241142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152652) (lf 778300) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112709673787525) (lf 3342709) (lf 15570108452) (lf 112709673787525)) (node (lf 33538661720085) (lf 8855401004873196158992) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1116998268757901376) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 76974940848136) (lf 2023543) (lf 2023543))) (node (node (lf 12080816260) (lf 123156241842204) (lf 8707836073776157229098) (lf 12080816260)) (node (lf 1581121) (lf 963882476215304220) (lf 1581121) (lf 1581121)) (node (lf 51132995575837) (lf 9150593986731289870426) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 111059801817096) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 900825489529700416) (lf 8707836088069808390212) (lf 1318945)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 1099008067021611204) (lf 972882532805312532) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473689) (lf 7453367388276404027404) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3424597) (lf 8560235087493820203028) (lf 1105927)) (node (lf 8781505959233624260750) (lf 783705505637187600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026200147) (lf 1116992771199762486) (lf 63228026200147) (lf 63228026200147)) (node (lf 8855513644349823500462) (lf 1099000917779185732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 107212047613968) (lf 801731997163995174) (lf 13892722831)) (node (lf 135801968418983) (lf 1008901980485435420) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 9150503904843137646664) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 747672307484622856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 729109) (lf 927848737299611694) (lf 891820483057057852) (lf 729109)) (node (lf 55531042086981) (lf 1008926169741606940) (lf 55531042086981) (lf 55531042086981)) (node (lf 12987084341976450695256) (lf 12818907144) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 8707836055084459556872) (lf 2023647) (lf 2023647))) (node (node (lf 319523) (lf 918844288233209928) (lf 8560280150977884684358) (lf 319523)) (node (lf 50033081294923) (lf 7600923348458071916596) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 122609103093796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 115458116829196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 945849385739436068) (lf 1140924421)) (node (lf 92487031319405306755432466) (lf 6863008529720864587792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076883) (lf 918836584202731578) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 1044946177043005514) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 918841536031588368) (lf 129753513033766) (lf 10805715085)) (node (lf 33539064487979) (lf 900819985864507420) (lf 33539064487979) (lf 33539064487979)) (node (lf 123159866687688) (lf 9150512914241415659596) (lf 123159866687688) (lf 123159866687688)) (node (lf 1121531563521933528) (lf 6567806576947399835656) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537050976269) (lf 981891933230809140) (lf 14764703804) (lf 33537050976269)) (node (lf 56630687948871) (lf 9150395804158429397038) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 105012756185100) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 9395535884) (lf 17249018097) (lf 17249018097))) (node (node (lf 15503515783) (lf 1008918479804039244) (lf 134154512400466) (lf 15503515783)) (node (lf 8634004080183119200394) (lf 7896125296833490157620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 1004413778718703654) (lf 15638241481) (lf 15638241481)) (node (lf 3162419) (lf 8707908114877520871436) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 8707628896098669903892) (lf 1138823)) (node (lf 8633913991695749628042) (lf 1008923977362178134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306960629963) (lf 9150566944242804670516) (lf 130306960629963) (lf 130306960629963)) (node (lf 9224444023324234301610) (lf 122607492366386) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3375473) (lf 972885277557686308) (lf 11476885643)) (node (lf 33538661834789) (lf 9150485859658302554128) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 8043699256020504772672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724918087124272185396) (lf 1099000919121363032) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1946329107) (lf 107215269134364) (lf 8560172049193664806954) (lf 1946329107)) (node (lf 4362575925) (lf 1008911876090232860) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029609626) (lf 1117010363385823316) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248985309) (lf 7748515291257270468616) (lf 17248985309) (lf 17248985309))) (node (node (lf 1319055) (lf 900827140340645946) (lf 115461874925636) (lf 1319055)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1099000914021089292) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 8560054939110678544396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 864770297587531792) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339945998) (lf 9150449851752004452406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 134155384815676) (lf 7584211023) (lf 7584211023))) (node (node (lf 112159850864778) (lf 3473785) (lf 990907372917112868) (lf 112159850864778)) (node (lf 134702322573461) (lf 8855446040869469945872) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 8265123235300205346880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130803) (lf 8707493781512778776584) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 136352529055772) (lf 945853783786094642) (lf 5838921751)) (node (lf 565315) (lf 1117004865827602460) (lf 565315) (lf 565315)) (node (lf 14832853197) (lf 1004379691844468744) (lf 14832853197) (lf 14832853197)) (node (lf 909407) (lf 8707773004689676255240) (lf 909407) (lf 909407))) (node (node (lf 6509830173) (lf 927847087293972544) (lf 9003002007648207601732) (lf 6509830173)) (node (lf 128106595147913) (lf 8264961099116549947444) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 8117450174931155845132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8560280123490093989908) (lf 9597689991)) (node (lf 12953444497) (lf 6715425569931664982032) (lf 12953444497) (lf 12953444497)) (node (lf 102157552558725185994768402) (lf 7379562422871689527354) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 945864786217418822) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 810737552788455440) (lf 972868784883204134) (lf 13892706439)) (node (lf 1107989974220161174) (lf 837768490630152220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 981894675970031688) (lf 6510288981) (lf 6510288981)) (node (lf 8121032793) (lf 891787497707962376) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 981891932828155950) (lf 1044942872669356092) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 1117015860944044060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450662432) (lf 1004421473286946824) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 666609713080860684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1400995) (lf 963880284506996808) (lf 120959835799626) (lf 1400995)) (node (lf 58829174300683) (lf 8265006135112823734324) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196222757368004680) (lf 115461539381284) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309863) (lf 129751768203276) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907719) (lf 3162467) (lf 1098971775351734308) (lf 9731907719)) (node (lf 102816485367955) (lf 7896026197850478526480) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995625029) (lf 1116994970223018042) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 14966997074) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 963859940119330832) (lf 8560262118987189125158) (lf 3422724115)) (node (lf 94902964506261946789871642) (lf 1080963973643681820) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354476007624) (lf 1080976068271833164) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255332411) (lf 93467615510536) (lf 8255332411) (lf 8255332411))) (node (node (lf 85835946946058649289785356) (lf 1116991671687995444) (lf 1062964968028782652) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 8855256906177794457646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1004411577950584844) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 1044912086343516172) (lf 17248821441) (lf 17248821441))) (node (node (lf 1908903) (lf 963883583041880142) (lf 134154915053656) (lf 1908903)) (node (lf 51132458688581) (lf 9150503893848021368884) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016073) (lf 1004421475300212774) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 882786895388770324) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 972858889278357524) (lf 155653)) (node (lf 3959808043) (lf 1080977171206242382) (lf 134155988795496) (lf 3959808043)) (node (lf 59928551710733) (lf 9150512901047276126260) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 105014769451050) (lf 7181262891) (lf 7181262891))) (node (node (lf 900799099506311300) (lf 3342691) (lf 107756703416356) (lf 900799099506311300)) (node (lf 133603213598867) (lf 8264979093723850162192) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 7527172407557188288576) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 15571083368) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 97867943788586) (lf 10134659219)) (node (lf 855786745484361882) (lf 927843783054671900) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 9150593979034708475980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056411) (lf 8560090965708674318344) (lf 2056411) (lf 2056411))) (node (node (lf 85837127663781805736230924) (lf 918841538581725238) (lf 1098997064119550012) (lf 85837127663781805736230924)) (node (lf 118210990497927) (lf 9150422825756193669166) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 9396019212) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 91268860657676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1062930883168141332) (lf 1335435)) (node (lf 7315365931) (lf 1080983770423492698) (lf 7315365931) (lf 7315365931)) (node (lf 130305886822541) (lf 7379535399074901999670) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 945860937054306354) (lf 7584194637) (lf 7584194637))) (node (node (lf 42332338626571) (lf 3506545) (lf 13288128548) (lf 42332338626571)) (node (lf 64324987412501) (lf 8855364976076177129488) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 8265069192104676802624) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641320629) (lf 6124949611188743929864) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801187861) (lf 113260637044764) (lf 8707755008982864412714) (lf 46732801187861)) (node (lf 516155) (lf 109956800512028) (lf 516155) (lf 516155)) (node (lf 53332555816989) (lf 1117015860944044116) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754267570396) (lf 108860778528776) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 1564827) (lf 963877535123947578) (lf 134153572876356) (lf 1564827)) (node (lf 57730333745221) (lf 1080959575597416494) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 122605479100436) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 882782497342455820) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 118757188632596) (lf 9463472261)) (node (lf 11745452175) (lf 963849490866077712) (lf 11745452175) (lf 11745452175)) (node (lf 999912930287337614) (lf 918834385179476022) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 14966882372) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3383707) (lf 1098997064119549988) (lf 1140973575)) (node (lf 16376045716) (lf 837765192095219740) (lf 16376045716) (lf 16376045716)) (node (lf 1777753) (lf 9150666030031676768320) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 7453151213295266594824) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 108863597101106) (lf 14429905047)) (node (lf 1630403) (lf 119852807913500) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 860280996443275272) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 129751499767816) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 1008911880586788928) (lf 120959567364166) (lf 6509830161)) (node (lf 1044953874296258756) (lf 837768492375031860) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 12818284580) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 7969885229540465754124) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 891803990382395428) (lf 13355835527)) (node (lf 16174817425) (lf 7600869285471334072336) (lf 16174817425) (lf 16174817425)) (node (lf 133605092909203) (lf 8043645209526441345082) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 1044943978019749958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224988445433233416) (lf 837759150552727568) (lf 7969876236634862157862) (lf 1224988445433233416)) (node (lf 8120705079) (lf 98961684070428) (lf 8120705079) (lf 8120705079)) (node (lf 8120967257) (lf 8855401035659521736776) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 1062924286098178056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 837768497676632116) (lf 1044943972181000252) (lf 6107389979)) (node (lf 1026932878649893058) (lf 7527082325669036064814) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564909216) (lf 1004384090159480844) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969249) (lf 8117234002149041668108) (lf 8657969249) (lf 8657969249))) (node (node (lf 10847144907794593103878) (lf 1080973874818842696) (lf 8117540281008563880010) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 900818887158333492) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835915977) (lf 122610311200804) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 9002956940865608237068) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 1098959680723779604) (lf 155659)) (node (lf 129205167055019) (lf 119857706909780) (lf 8560280157574954451026) (lf 129205167055019)) (node (lf 59929625468941) (lf 1080962874132299828) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 909832139498405930) (lf 15906726091) (lf 15906726091))) (node (node (lf 80396297311661228071944203) (lf 3309929) (lf 118753161871396) (lf 80396297311661228071944203)) (node (lf 8929061900174174208146) (lf 7527136352371890192400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610181) (lf 8043681241621995257920) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 16376127604) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 107214061027356) (lf 990885382684377130) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1116994970222805020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139083) (lf 1080977167783460942) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 9127297032) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 981891933365026870) (lf 7969885260326791331908) (lf 778273)) (node (lf 8486466157489772093634) (lf 8043645202929371578414) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990819) (lf 1004421473555382284) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 6567806579146423091212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7748515297854340235284) (lf 7158066364012550996100)) (node (lf 7315169293) (lf 1117015863829921888) (lf 7315169293) (lf 7315169293)) (node (lf 1062962225558880396) (lf 7527136373262611120182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 122608700391484) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946263557) (lf 3195253) (lf 14093533220) (lf 1946263557)) (node (lf 3557072917) (lf 1080943082922999824) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415315) (lf 981890277923520576) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641205941) (lf 7231754255613330292744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12080816274) (lf 117660831105052) (lf 129753781469226) (lf 12080816274)) (node (lf 1564859) (lf 1117002666804314140) (lf 1564859) (lf 1564859)) (node (lf 53332555767885) (lf 9150593984532266614870) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 8560181037701221892104) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 1080966176089964602) (lf 9002956971651933814852) (lf 1826967)) (node (lf 12101460469257547055112) (lf 9150666020136072118318) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443613413) (lf 12819005460) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 990868890009960460) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 134150351650836) (lf 13221601413)) (node (lf 96218744414351) (lf 1116971880478375952) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 963870381587464246) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1062957277017636932) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 107215269134371) (lf 7231889380094826070054) (lf 9731956875)) (node (lf 30239992635415) (lf 927837185984806940) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 8043699260418551283784) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 8559955857719852957704) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270357) (lf 900827139535339566) (lf 134152364916786) (lf 270357)) (node (lf 46734412161093) (lf 1008923970718318620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 891817738707189768) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415))) (node (node (lf 15101075617) (lf 1116998271643877440) (lf 7969939304621831503942) (lf 15101075617)) (node (lf 1044953874296258696) (lf 9150422829054728552500) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 108864469516324) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 7969903243938975268876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 882798990016725028) (lf 7305658333200028598407)) (node (lf 63225878437907) (lf 8264952072126085890064) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089988771729391762) (lf 7527172404258653405242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952557) (lf 14966931530) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 900809545336029200) (lf 118758396592166) (lf 9731956877)) (node (lf 991297) (lf 1080962874132037660) (lf 991297) (lf 991297)) (node (lf 136903762043081) (lf 8855446071655795523656) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812360920) (lf 7748380183268449107976) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111115) (lf 927848737702264884) (lf 1098989367538040892) (lf 14698111115)) (node (lf 1026932878448541828) (lf 8043591159733843034158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 860280996711710732) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 801717702841630732) (lf 2105585) (lf 2105585))) (node (node (lf 15503581351) (lf 112163272949836) (lf 120960372670546) (lf 15503581351)) (node (lf 129207314800843) (lf 9150485879449511854132) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145189) (lf 134155384815652) (lf 16175145189) (lf 16175145189)) (node (lf 3457327) (lf 9002983962463372509196) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 9002758786880050085908) (lf 1204357)) (node (lf 1053944579064422562) (lf 131954482479188) (lf 8707908156658962727000) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 9150548929844295155764) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 1062954526829281322) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3195245) (lf 134148203708452) (lf 13624254603)) (node (lf 3557187621) (lf 9150449830861283524624) (lf 3557187621) (lf 3557187621)) (node (lf 51132995510293) (lf 7600977398250670227520) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306159701) (lf 1062964973599031378) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161436819) (lf 102265520603164) (lf 7305793452179133595690) (lf 14161436819)) (node (lf 4094124085) (lf 105558753935388) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 981902372551442516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846332125) (lf 7305793433487435923464) (lf 16846332125) (lf 16846332125))) (node (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 7969903274725300846660) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 7527172397661583638574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 1062954524816015372) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 7748398199865981878284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 9002893894868871446548) (lf 2483101701)) (node (lf 1351139265865924620) (lf 810727101253779472) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1695823) (lf 8043645207327418089526) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1826876) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3252619) (lf 15838576676) (lf 79174300680324)) (node (lf 64325524299813) (lf 9150548910053085855760) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415255) (lf 8265105220901695832128) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7748263089678137262088) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 123158389325852) (lf 8707908131370195288106) (lf 1237015)) (node (lf 11806492703664705601568) (lf 981896874993221660) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12839352759550854397980) (lf 9150666044325327929434) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1007735) (lf 7748542312855034740744) (lf 1007735) (lf 1007735))) (node (node (lf 270365) (lf 900827140743299136) (lf 9002983993249698086980) (lf 270365)) (node (lf 110514274869385) (lf 7527091336166825705524) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1004421474092253204) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 107761535320076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 9002956945263654748180) (lf 2617319431)) (node (lf 1581231) (lf 8264925050528321617936) (lf 1581231) (lf 1581231)) (node (lf 50033483997203) (lf 8855446061760190873654) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974385) (lf 1004413780866187334) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 882796790993616934) (lf 11745222795)) (node (lf 135801968418967) (lf 1080959575597105180) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 927851480038883400) (lf 8120901719) (lf 8120901719)) (node (lf 8121131113) (lf 765686706262540296) (lf 8121131113) (lf 8121131113))) (node (node (lf 270345) (lf 95668451049518) (lf 13153894460) (lf 270345)) (node (lf 97926681115943860034904130) (lf 1080983764853276700) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517664) (lf 14966390792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023615) (lf 8560280116893024223240) (lf 2023615) (lf 2023615))) (node (node (lf 352291) (lf 927851485340483656) (lf 8707908146763358076998) (lf 352291)) (node (lf 58829174317131) (lf 864790090139303988) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 1564708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 118756651761676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899020805) (lf 3490145) (lf 972870983906312228) (lf 4899020805)) (node (lf 102816619602099) (lf 7084369458605781860368) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369477) (lf 963872580610719802) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 1062960575552520266) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 927831143100301328) (lf 134151559610406) (lf 10805715081)) (node (lf 33539064487963) (lf 918834384642424860) (lf 33539064487963) (lf 33539064487963)) (node (lf 136354476007638) (lf 963882476215369804) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410315186392) (lf 765686707470549000) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129237020685) (lf 1008913530995081268) (lf 15570108476) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 7084369475098456277038) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925349) (lf 882810539720867852) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 945832893064970252) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005875364007) (lf 1080976073842098252) (lf 120960775323736) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 8043699249423435006004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803273) (lf 12819152934) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195187) (lf 9003056020057410568204) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 97866467393556) (lf 1204359)) (node (lf 4093992997) (lf 1080981571400237142) (lf 4093992997) (lf 4093992997)) (node (lf 121509793849485) (lf 8855446060660679245876) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3408241) (lf 990899676335603748) (lf 13624369291)) (node (lf 33538661834773) (lf 918813494458548240) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 8265060184905422045248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434528969722038816768052) (lf 1062977068226936936) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5704425491) (lf 109962102112284) (lf 8707746001783609655338) (lf 5704425491)) (node (lf 35738221977629) (lf 1080969471201902620) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 1008926169741606996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248919773) (lf 7969876220142187741192) (lf 17248919773) (lf 17248919773))) (node (node (lf 1564833) (lf 918841538850160698) (lf 118760409858116) (lf 1564833)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 105013292859412) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 8707628891700623392780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 8707754996888236507156) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 900799095143366672) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339913230) (lf 7527172402059630149686) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 891820491177246788) (lf 7584210991) (lf 7584210991))) (node (node (lf 112159649513604) (lf 3187075) (lf 1062964968028782628) (lf 112159649513604)) (node (lf 12148162708) (lf 9150593946049359642640) (lf 12148162708) (lf 12148162708)) (node (lf 8191327264458147414166) (lf 8855419045659984740416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 9002641686692668473352) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 810743601377476654) (lf 972875381952970802) (lf 12282159251)) (node (lf 581699) (lf 113255335444508) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 860268901815189512) (lf 15101305037) (lf 15101305037)) (node (lf 115457138689183988937637950) (lf 115457848393736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270353) (lf 927848738507571264) (lf 9003056050843736145988) (lf 270353)) (node (lf 128107668906181) (lf 8855256909476329340980) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 122606686879780) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 9003001981259928535060) (lf 10134560903)) (node (lf 16174669969) (lf 6862999522521609830416) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 7527136375461634375738) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792662171752) (lf 1004418178912763974) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 810727102260609040) (lf 990883183661121574) (lf 13892968591)) (node (lf 1107989974220062870) (lf 864790088797028380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 1008916274136907848) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943320) (lf 9127100424) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959660571) (lf 1008901984982138926) (lf 1062957271447273532) (lf 3959660571)) (node (lf 125907840344261) (lf 1117024657037197340) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 1044940126038065160) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473))) (node (node (lf 1466531) (lf 981894683016511560) (lf 127556905664586) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 8855301945472603127860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044872) (lf 122609640030244) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326247) (lf 134149814779916) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490004103) (lf 3195235) (lf 97860561813540) (lf 13490004103)) (node (lf 133603213615283) (lf 8264961079325340647440) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045651) (lf 9150566947541339553850) (lf 64327672045651) (lf 64327672045651)) (node (lf 111830139851395719213236274) (lf 14497079384) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 8707836071577133973542) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 1116992771199516700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1117004865827668044) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 7969759126551875895304) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127537679366701088780) (lf 878304194132918326) (lf 1098993765584617532) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 9150404811357684154414) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 909832137485139980) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1062926485121433612) (lf 3162371) (lf 3162371))) (node (node (lf 15637733513) (lf 981897979403911246) (lf 127558113624156) (lf 15637733513)) (node (lf 59928551710789) (lf 927840484922605620) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 1004423674323501094) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 891794094777729044) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 990873288056274964) (lf 286725)) (node (lf 58827831861259) (lf 1080977173353726030) (lf 134156257230956) (lf 58827831861259)) (node (lf 59929625468997) (lf 963869282075836468) (lf 59929625468997) (lf 59929625468997)) (node (lf 109412288176133265261412394) (lf 882810541734133802) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812045835) (lf 3178857) (lf 108856349261860) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 8855274904083629555728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076869) (lf 7600959383852160712768) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880275) (lf 15839256684) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 882798990016872490) (lf 10403094675)) (node (lf 1126004372998078634) (lf 102260219002908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 121510733439179) (lf 9150666036628746534988) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056379) (lf 8707664918298619166728) (lf 2056379) (lf 2056379))) (node (node (lf 270363) (lf 927848737836482614) (lf 1062977062656868412) (lf 270363)) (node (lf 127008023109831) (lf 7379562416274619760686) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 14966423564) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 7969741114352389636108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1098959680723976212) (lf 1597579)) (node (lf 7315218445) (lf 1117012567442522202) (lf 7315218445) (lf 7315218445)) (node (lf 130306960629901) (lf 8855274924974350483510) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429734148749317144652) (lf 1062954527366152242) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1946296333) (lf 3539313) (lf 972886377069330468) (lf 1946296333)) (node (lf 4094074917) (lf 9150512881256066826256) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 8855365002464456196160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 6272523563778688778248) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840616371454885892) (lf 113262784528412) (lf 9002902914162754109482) (lf 83418980840616371454885892)) (node (lf 516151) (lf 963880277192015900) (lf 516151) (lf 516151)) (node (lf 51133398294605) (lf 1117024657037197396) (lf 51133398294605) (lf 51133398294605)) (node (lf 140754267504860) (lf 7748524298456525225992) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1826971) (lf 981891933633462330) (lf 7969939303522319876164) (lf 1826971)) (node (lf 48933166948361) (lf 1116988373153251374) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 1004410478975811604) (lf 15906709733) (lf 15906709733)) (node (lf 3522835) (lf 9395732492) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 120956211920916) (lf 10000343173)) (node (lf 16040452267) (lf 981863889643995152) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998050958) (lf 7896125297933001785398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3408255) (lf 1062970465587003428) (lf 3154255887)) (node (lf 1499191) (lf 864786790262095900) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 7600977402648716738632) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 81372987424776) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 878304193596047406) (lf 7969885250431186681906) (lf 963870385950048390)) (node (lf 1663171) (lf 123151745450012) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 860285394489851912) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 134149546344456) (lf 2105535) (lf 2105535))) (node (node (lf 6510092321) (lf 1008913531800387648) (lf 127556637229126) (lf 6510092321)) (node (lf 972888033719779464) (lf 8043618184630142189620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 14965768228) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11140382756) (lf 11208417415)) (node (lf 131954281660560) (lf 810727103401459728) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361344659) (lf 8265006138411358617658) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194349) (lf 1062972120894373958) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 878304191582781456) (lf 9002893904764476096550) (lf 1224996691971784716)) (node (lf 991287) (lf 963869282075574300) (lf 991287) (lf 991287)) (node (lf 8120901705) (lf 9150548940839411433544) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283609) (lf 1098953083654012936) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 878304193998700596) (lf 1062958370958917692) (lf 12550627475)) (node (lf 918844288368394372) (lf 7600869301964008489006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 105012755988492) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 8707529812508821061644) (lf 8657969217) (lf 8657969217))) (node (node (lf 10847144912192639614982) (lf 1117002669690388552) (lf 8707854105766852788298) (lf 10847144912192639614982)) (node (lf 113813212455051) (lf 8043681235024925491252) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712016103) (lf 127556167467044) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 8117540246923703418892) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 129204361715851) (lf 119859854393428) (lf 9003002015344788996178) (lf 129204361715851)) (node (lf 12249124496039062568972) (lf 1116991671688134708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 12819185706) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3342697) (lf 120952453562404) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 864770298930003984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 8265042170506912530496) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 16376389748) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 98966985670684) (lf 1044928579018129450) (lf 14161207443)) (node (lf 35738222026805) (lf 900825483422728220) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733373595) (lf 8265105228598277226574) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 972852292208787464) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 1008913531129298998) (lf 8117459212916736180292) (lf 221199)) (node (lf 7896134315035445444742) (lf 8265006131814288850990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8929278100447367282850) (lf 1004423672578670604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 765688906493804556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3490121) (lf 7969876226739257507860) (lf 1089541)) (node (lf 7315365901) (lf 1117015865977405536) (lf 7315365901) (lf 7315365901)) (node (lf 1062970472097464460) (lf 7600923349557583544374) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177933) (lf 108864469516348) (lf 16175177933) (lf 16175177933))) (node (node (lf 5167620109) (lf 3277173) (lf 14496235556) (lf 5167620109)) (node (lf 7852171301) (lf 1116971880478834704) (lf 7852171301) (lf 7852171301)) (node (lf 119311441748119) (lf 1008911876090396736) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 7305541231908302716936) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966046916740) (lf 119857706909724) (lf 134151828045866) (lf 98966046916740)) (node (lf 1564855) (lf 927853678659469340) (lf 1564855) (lf 1564855)) (node (lf 53332555767837) (lf 9150666042126304673878) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 8707754990291166740488) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 1080971125435793466) (lf 8117540277710028996676) (lf 1564815)) (node (lf 12101532535098123534344) (lf 6863008549512073887796) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676933) (lf 14966489108) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 1044912086343712780) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 7969939277134040809492) (lf 13221666949)) (node (lf 131403384971431) (lf 6641611572038928285712) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 1008906378532257846) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 109964249595939) (lf 7305676356389798494246) (lf 9731956871)) (node (lf 65424633258023) (lf 95663149137948) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288983) (lf 8265060189303468556360) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 8707529810309797806088) (lf 2039929) (lf 2039929))) (node (node (lf 172041) (lf 918829992434565166) (lf 8560262125584258891826) (lf 172041)) (node (lf 55531042054213) (lf 1080981565829988380) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827023) (lf 1004411577682149384) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 8117540244724680163336) (lf 2056383) (lf 2056383))) (node (node (lf 123158188531856) (lf 1116999922857476160) (lf 8560262136579375169606) (lf 123158188531856)) (node (lf 1044953874296242312) (lf 7379562419573154644020) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076870068535266164902) (lf 122608834625572) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 8117477196528920117260) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3408225) (lf 891806189405683748) (lf 1122313)) (node (lf 92487031319406406334308386) (lf 8855247882485865283600) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 8855337977568157040698) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153054011731837160) (lf 1004418179181199434) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956873) (lf 900827137522073616) (lf 120957419880486) (lf 9731956873)) (node (lf 1405189058732671028) (lf 1116991671687872540) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 136904298930377) (lf 9150593976835685220424) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315284712) (lf 8707610875103090622472) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 107214463991860) (lf 14093533244) (lf 14698373275)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 860285394758287372) (lf 942187) (lf 942187)) (node (lf 2105569) (lf 76969840771084) (lf 2105569) (lf 2105569))) (node (node (lf 12282290311) (lf 963882483530252364) (lf 127557442535506) (lf 12282290311)) (node (lf 8634058124478226456770) (lf 7600977391653600460852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835899593) (lf 1004400584578973734) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506479) (lf 8707854071681992327180) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 7305676346494193844244) (lf 1335429)) (node (lf 1053937981793255562) (lf 136352529055828) (lf 9003056064037875679324) (lf 1053937981793255562)) (node (lf 130305886871749) (lf 8265123228703135580212) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1098983323848310826) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3244397) (lf 13153894436) (lf 11476787339)) (node (lf 3557187605) (lf 7527172381168909221904) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045589) (lf 918839882737614912) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 1099000918718709842) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 107214866432028) (lf 107763548586026) (lf 7748434236364146507923)) (node (lf 33539064504349) (lf 963875879145439260) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191345281055680184474) (lf 1008923970718318676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846266589) (lf 7453367386077380771848) (lf 16846266589) (lf 16846266589))) (node (node (lf 1319067) (lf 864793393975787578) (lf 8117477227315245695044) (lf 1319067)) (node (lf 1646665) (lf 7600959373956556062766) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1062972117002059788) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 7969759128750899150860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 108861583835156) (lf 4630585349)) (node (lf 1351139265865875468) (lf 819734300642738192) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 61028197556295) (lf 8265006136212335362102) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 127556167467068) (lf 7584211051) (lf 7584211051))) (node (node (lf 918813498284261508) (lf 3424633) (lf 16375513124) (lf 918813498284261508)) (node (lf 64325524299797) (lf 8855419019271705673744) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 8855401031261475225664) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 7969624018563054534664) (lf 8121147447) (lf 8121147447))) (node (node (lf 450583) (lf 131952334995484) (lf 882803388063383602) (lf 450583)) (node (lf 140750441922720) (lf 1008918473160097820) (lf 140750441922720) (lf 140750441922720)) (node (lf 123709890977997) (lf 9150666047623862812768) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 8117477194329896861704) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 918839888039215168) (lf 8560280149878373056580) (lf 2214830097)) (node (lf 128107668906183) (lf 819754093865517108) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 1044940126843371540) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 7748515293456293724172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 8117540251321749930004) (lf 4764803079)) (node (lf 1433745) (lf 8855220860888101011472) (lf 1433745) (lf 1433745)) (node (lf 63227623530515) (lf 9150593966940080570422) (lf 63227623530515) (lf 63227623530515)) (node (lf 62129856946281) (lf 13289119814) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 11140562982) (lf 13892706443)) (node (lf 855784546461073558) (lf 1116988373152940060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 9150512912042392404040) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131097) (lf 74770817515528) (lf 8121131097) (lf 8121131097))) (node (node (lf 729097) (lf 107214061338670) (lf 945863679390810172) (lf 729097)) (node (lf 97926681079912863791333380) (lf 1117012562409111580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471084095537184) (lf 945860934235734024) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 9003001974662858768392) (lf 1958111) (lf 1958111))) (node (node (lf 417827) (lf 927851487487967304) (lf 115462277578826) (lf 417827)) (node (lf 58829979639883) (lf 7896071253637961613364) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 778276) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 120955675049996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 990885382684229668) (lf 4899086345)) (node (lf 100617462112403) (lf 7379517363785671557136) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610195) (lf 1008908577555513402) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896979) (lf 1098989372571549770) (lf 7986896979) (lf 7986896979))) (node (node (lf 720655664502898824) (lf 927848735286345744) (lf 7969939287029645459494) (lf 720655664502898824)) (node (lf 32439015923739) (lf 100061195714588) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006221000) (lf 981896874993287244) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410180968664) (lf 7231889363602151653384) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 51131384569877) (lf 1080971125033140276) (lf 15838576700) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 819750795330633774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 1004410478438940684) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 972854491231846412) (lf 17249018049) (lf 17249018049))) (node (node (lf 8486322024707295297670) (lf 1117004870861127756) (lf 127557845188696) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 8265060178308352278580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081641) (lf 14966636582) (lf 16712081641) (lf 16712081641)) (node (lf 3277107) (lf 9003074034455920082956) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 7969795161945964691476) (lf 1335431)) (node (lf 2885984269) (lf 1117010368419266646) (lf 2885984269) (lf 2885984269)) (node (lf 130305886871693) (lf 9150593965840568942644) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712141) (lf 891817741525762098) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624500363) (lf 3441009) (lf 1044942872669356068) (lf 13624500363)) (node (lf 64325524299827) (lf 9150503874056812068880) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400518164) (lf 8855355995265201438784) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724904574675183108148) (lf 1099008064269221996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3557007381) (lf 109964249595932) (lf 108863060230186) (lf 3557007381)) (node (lf 4362575901) (lf 1116998268757737500) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1080983764853276756) (lf 1810525) (lf 1810525)) (node (lf 16443613405) (lf 8117450172732132589576) (lf 16443613405) (lf 16443613405))) (node (node (lf 1826977) (lf 927843788759089210) (lf 120959433146436) (lf 1826977)) (node (lf 57730333745223) (lf 9150485876150976970798) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 122605478903828) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 9002776796880513089548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 111060607123476) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 918813493921284112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 8265042165009354391606) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 1004411581708681284) (lf 7449960527) (lf 7449960527))) (node (node (lf 112159850864772) (lf 3219847) (lf 1098993765584617508) (lf 112159850864772)) (node (lf 16376045746) (lf 9150666003643397701648) (lf 16376045746) (lf 16376045746)) (node (lf 9076798002144061571222) (lf 9150566950839874437184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 666607514057605128) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 878300895061114926) (lf 1098976173398392882) (lf 14429642899)) (node (lf 614467) (lf 1080977167783411740) (lf 614467) (lf 614467)) (node (lf 123160135155916) (lf 1004384089891045384) (lf 123160135155916) (lf 123160135155916)) (node (lf 2105595) (lf 118756383326216) (lf 2105595) (lf 2105595))) (node (node (lf 532513) (lf 107215269298240) (lf 111063962566726) (lf 532513)) (node (lf 119310502109321) (lf 9150404814656219037748) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 105014769303588) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 8707745985290935238668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 8707908119275567382548) (lf 11208302727)) (node (lf 1581201) (lf 7084360451406527102992) (lf 1581201) (lf 1581201)) (node (lf 102158438020455122562727954) (lf 7600923351756606799930) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723052) (lf 972886383981690950) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187857) (lf 878300893047848976) (lf 1062940778772791334) (lf 1187857)) (node (lf 9076653868811560468630) (lf 900818886352863260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1080973869248577608) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 945830694041714696) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 1098986069003108412) (lf 6107144219)) (node (lf 112713432342661) (lf 6715425586424339398702) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 1062954524547579912) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034801) (lf 81373255860236) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348927598900822020) (lf 1008916278633300040) (lf 129755928952906) (lf 10773348927598900822020)) (node (lf 99740291233316286277107722) (lf 9150449850652492824628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860028488) (lf 118760074313764) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326251) (lf 7969939272735994298380) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9731907717) (lf 3228003) (lf 11945787428) (lf 9731907717)) (node (lf 102816619585683) (lf 8855256889685120040976) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 8855446063959214129210) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 14967046232) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 981891930814890000) (lf 801734196187250730) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 864793387331960860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 9150548943038434689100) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 8560054936911655288840) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 864791194952532022) (lf 990910671452045372) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 7084387489496965791790) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1098955282677268492) (lf 3187075) (lf 3187075))) (node (node (lf 1908873) (lf 981897981551394894) (lf 129757136912476) (lf 1908873)) (node (lf 42336231399437) (lf 8043708256622689763380) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1062972118746890278) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 909808493555646484) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p38717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12048075333863e4cc6297930ea65f06e4189815d02fd4cb624291a8a657126424291aa83131d842a2931f089e217c43088c5118221b442b818925b54ca60ae8545263e113c42f8861118a23043da885702fe06260c484a6a64f1d8426c852f263206ec992c8790f7e05fa991c76109b24c640dd887926421efe40a87bea64305fc117817ca61f071c987531f82ca1bfc2278502a63b1c1c18350bb814e4a6c0be509da17642647fd847f2139156e2a0855a86d701241b5531b8c8a190c2c748b7917222da98cc541037614bc2ab5317996232dc2278cbca62b090c10a5313a06a46d423c91aca62341748dd8483241d4bee3a087490e4111b6347846ca1f34bec58f83111619439e2a686c70706130280ad01521f2120c873517d9b763a5c2418e52a04f409c8be848322bd11b608a846ca61f15043b48557251a0cd2986c9cf062626c2985c3470c32163a984c04b24bd49ae026926a86130cb418447df900e1f7a1b6c41506d94c1e085846ea60b15342a484f4a6070a3c016820b02d60c2a980c7430c121c9a97fc54b0a9a11a297ec5cb0b8e1d6a138c1d704e14bee18c831f18d54be61a4810b08d93d3e38383089e933d247a584791e9d3d26245847f1e9142ee85d900308f6401a85dc495090642ea943c76d250d4bde3b88336a5eb0d2423652f3911a1e564358794a4a71dac95392cf0b1e182439147e7a4a61f9a978c0c704810c2e196830aa5df0cb4383830aa5db186404f8218a5d7165c2ed52e98c9e192c2c745658ef215928e7ca97014e2c828d8d1cf23620e8c8c651cf87520e748e752e7957a029c5ad4fef89ce338a7e7c4d5099e134c6774fb39f663f3c7dd83fd1fdd3f3e7d98fcf07f63efa972c3a90b2e0d627e7c4011f673f447e784071f652efe61d92e517620bb45df52e585c60b9c5ef52e38e921cfc37a51b988060ffc8dc52e18b3a0d6a40fc86b103d1eb643587aca5bf20843d7c8070f5d3d5e7a58f5709023c7a96ec12502fd4b6e26c8556888f15240698446a5b30cac3bd81cd066d4b5e3bd8562a5ab1dc439352d38c7a0ca4063823ea5a315043b28558a59f4a9c3b5875aa59b0d142a7854d07294b2e3bd92ca8fe722f43f952cb8a9207342b252c981a603da963d2c72346168490352c78b3616748d252c58d46163a238c11508e14b0e3c98818a58300dc1ab52bf868a019406e8394a57b07540eb9104a577467420391f4a57300b4918828305b54ade8ce840b1fa94ad604a83f0a56723143f352b1833a06bc07b52af8a8215640be92ad90de1ede46087b6a5571d942a0863b087a4aa63309253107d4a9e38187010b1d02fe3088652817702ec00980bea54b02541f952a3a542468c94b9192a5434a841ff83fd1fb54a868ef840b1f954a7e30a83f307de0094384858ea53b3c647a283fd1e654a6e0c780e6a533057c2825297880a0ff47da52578a9e037492b5295812a0fd2949d293234610247ed5293880e10347da52919fae47fc205919ea51f169c3068632a51b204443ac87710e94a2e025923f00594a2637f816505f94a1e321875aa50b013c1b452838d1e045414552818cfe163c35e86b0a4ff16640ef527d8b7601641bd48bf80f21f343c9c8bf0f251a5e0e887cb102e221c0ef83590d2e176a37bc7070eb51bce37b87410de549ee3bf8816a4f3011407880b8a4ef206c44bc8b5112d49d615a869e8f0f1e1c457869ea4e71b2c0a282da906320c445e87caa4e3009c009836aa4df1684020849906b549b62c5857724d7108c1b65269890a03f409352678d96051425f5265837606542ab87c1118a21b23d5c7cf11321eaa931c6df0dca1d6a930c04d06d104ce3828518825b04cc00a812ca4bf024c05a525d8a92159292dc6e30dd61d6a92cc34724b104a691f81288873477c21c91c8a4b3186404f83f2a4970d0c1de836aa493024c1218216a48704a4011923f01e602d291fc107020a06c291dd243247648fc01a9249068600bc1b680350b5e42d23eac7f3117a22aa003c5b9000e176c92587d4a487037c921923aa4af1944223472b8a9e1944225436786860d9a394c7290e7e1caa913c1dd0576489a3eec54f088d1e3e3c787dca4ab1f6c414c86b1051494e462889aa4a322f4418524f8daa176a411c34306d91dfe3bf8822800f001c00085b903c9493601880331ebd492e45e8886a493109485a5243806a00bc9219247844a422291ec343247900260048001248b16dc1bc488988420db23c1c78311111fde3c387f6904b1e0c4125243816a024c838524186860daa91fc037006a425a3ebc8bf0fad48f62d8836ca47700d40188f72906f0424098478b8f1620da91cc8bd0fa948de075923590e61e8645187a0a46704fc0a1802ca463050409e802ca45f031c074433586460cd2916c07b00fe00b2070c0a701c130ee17582e905c230ea126c1d9049a084a915c31518c148a62038f40a44f0424342828aa44b34142678cfea4470764010858103ed3ca61cd83a9074a3ca289fc1d90afe0a040fb5083a10644fa90fd21f05260a9c83f521fa2720a54844513fa43e425414a913ea1070aac14982a72105488622789eea43f0a64157907ca43b018c03381b0a433013490c521b809604c27adc475090e4142750d21b1d4200c401a8f5a9d43486c75f803b1d41486e0198039007e3a8a90cc41906d9) (ReplayFast.packedGroup 6 0x3da9b8d37126f54e561f1851aa727072c2b1537f83764dfa9c8c3e701414e3e1f19256a71b0714064863b0cbe229443a87a3108e156c074843d098a01bc1b783c6a71705bc388851aa7130df422246638ea2130232ec6630e6219729c3c1b925e31d9c19a4c1583964bc460a5385840a08fa9c1c7a3102108de19a82370fca203a9c0c76906694dfe968937da55a06029bdc769066a4a342ac5379819210ea9bbc7650c764d8c3305375910619829b9c15d03014dc62978c0ea6df025405e536d8e0a146a9b5c63b06e210f29b4c813114d4d9e3be8816a6cb02bc3128236982b06d40e5925d0ac613142748539181e305460d81210272057c227817f0f721ed442c885f094e1cd42815363a6ba156a1d7c371075d4d862278502a6bf15649aec87511494d6e96280e8a6b320fc3cd53578c8209029aad2c50cc14d4e07587bb8f421eea9a4c3ff212d4ca691a80e8a647207c3e0531f90fa21b298ac78d10d94c4e04b809f0fb948de0e280ab246e1562981c05b00ba06c2978c51f0ac54b963c487c0a5c348dc96852db832a21fa96bc0e70cbe4b163d288a6a583191c22452b98b424d22957c3b309814a7e323866ea53303240745293822a1a3c146413180220074098529183ba4c0a34bc5a10d2d490e0259242a50f14a499450bb836e42ea93fc04b016949d619792b8a4cb16b496252498a8249920c4c6b5031149162979322a37306ec95748c9a0264c4a463c76125b523162d1927491874a4c94840e1836e0382460c543263d22f620291b8917300dc97248b58e064a1a457c1d926290db61a3836c91530ca497848a38a924b5a450c33b25c1226619d92c09123150c94c4885867a491243bc1d124fd21ae1a3929e90cb076c924423f865208fa104c1d504110f8619f83e0902b070c91745598a8215621bac33d06e90dee19e837a83cf074c0f341e583a607920f1c1d303c50906194824084770ca411d43dd867e0f7211ec3290479077e0e881de84e7075c139426f83ae09ba1abc33b06ad0d5619d835486b70cec1ad445d868211721bbc33d06ed0de619e837888b70d0422d45058a86141221dc54708751e6640a879882072054081408d902a0232409c81510251fc640a87f08f4b20543d2419590ee06523dec8770f7920f643b883c908f21dc423482f90ee21923d1c8770f45201e43b882e801f201c00747d3900e1f4a3cbc8070f2d1fe640387f88f1321ac3c4486990d621a2426c86b1099220e45188a0908b228c42247ed91461fb23f2c8a30fc919f645c867c90a722e4429485991722162416c8b910592186460886090a32304428483b918220ea3ffc8c10ffd1f8e46087e290fb231443e478d918a1e3242fc8c510bd21564628854907f231441f47fd918a1ff2440c899115d1fee44c87fa906722d441947c7917a1f1a3bec8bd0ef9212e45e884a8e7b231c39e487f91921cf243ec8c30e7919f6454867c8c0f22443034571910215c243dc87f0ae11f2643e85708f8f21ec2b847c5910a15c23e0c8830ae106563e381948f4f1f140ca47998f9206523c6c7c10329040e3d38102811b1e64046400f8f1a003a3c4c789001d1e163c2800e8f031e04007477d8efa003a9a8c04f10450bee19282fa85fb0c9417e42ff864a0bfa281c5430a05129e2a284a6894b151425244a98a8a12a221ec54708790f7e19f83de88bf0d0422f45578a82155a2a9c5410aa515562a085549eb7123c7ad534583b64d12444c34311114d062a59340a66f071c99b531d865a4c721b5c34306d504ce2a581328acb15242b252f786564bda980c74b260149ae1a1926aa617076c9854f4f865a3d3a983c349260d4b460e292d0a56b0d1c95a44718d1e11c294ac347252949be19d926ea5130c9494452a5868e4a9293ec33d24f949b6026926ca50b0d0c9425261868649829a7c5ab2495094e19882528897153c225421383b6084a10bc1db042d08560ed8214a4330d1c90c436986860da228ac54b0a290d961a1836487ef0d1c1fb43f1868e0fc21f7c34707dd11162a784448887153c22144498a9e112216cc32f05b10b7619782dc85bf0cbc16f4469869211a2186c32d06190c1e1968306860b0cb418241f783b207da10cc1db0431093604b824c850f0774143428b83ba0a2a235c34908d50e4e1a283928987153426144c18a9a130225fc54d097d0b5e19782d685b70cbc16d428f83ba0a3a144c1dd05110a360ee828c8437076c10d4395868a0e521c8c34507210e361a2838c871f0d141c743f3868e0fca1fac34707e911be1a4846e8977153425d44bd8a9a12f219bc32b066d15862a485608a3b152c28e45198a96146228bc54b0a2d146e2a5851a8abf15242af45638a92158a99ec34526794bfe1a492fea5db076c97652678a9a499a941c1dd250549ce1979272a69b013c91e47b191721ec23e1c7c303294d2e020835890bb21dc42e53498d3a4d1e1ac9015903e22c2807d00f20294d161228097042d172e2e585c30ddd22262d78888a68718a4316858ea68305b4099533f80be01ac1e5533d80d617341ca533b83ba1c1c380828e81b3036406a802ca6734ab498c435986760d6299bc5410ed2155a99ad31b0cdd404e80984770922123481650e386264cc2809d013090a12048175013a09e12648d3446d869211b2807d00f20261264871500f890a)) (q (ReplayFast.packedGroup 6 0x53fe36984910d3953f62d8926aa9f71f3c4408698a9f30cbc198832b16eb0b9c5ba54f7884a208aa7ac3bd29e716ac1b254f1865a0cbca77c1150d1e0a3aa76c3c129d701241b454e98b560ef493054e7809a208a9a7c04f269d53962128368a9c73314a70c2e71871537e196833129b15376196833127cd536e3428288a9b3024c10954d78b5e10841b254d5874616dca69c05706f553462d8836a8f571eac0ef54cf873616dc97554cd8cde532e198832b04cd532625592f8a98f12ac1db94c58b820e4aa61c67b02021172a60c047297f042c09754bd8b6252ee1df836aa9730cbc1958bb397660b8c5e754b7808e16c41df9240a96b22043e754b1878252c2a59c6750d3952c62d5836aa95f1a0c98354ada46a5232a55c63d0cbd522e26a948aa9531d9c9c1c1c32705529e23284c2a8131a34a0454a5815206dc0c054a38b624982a50c7792725527e35a84d10db9527631e8660a8931744a2483caa81b032ca065455838a0324a2a855aa93705bc3888518a9331dd43785497819a033c0164bcd8ede2f32451c1cd1145525629183d323b5524e0e5925ca9231da4a46548f838a50d2a46c1c50ab5522e09c86b5094d52263ff873ca90f16941ac5485821e00b2a41d231005a09dc16d54818c76197a945c09303b64a2aa3fc1bb02be14949bed37d0aad50fe0dd943e9fdf135426f8d169f9f3f3c7f78d2ca3cf138c8f34f6382ee05e47b1547da5da076c28e809b02d208642c3802ca8f7051426151e7899e139467351979f6622f48cb840b23cd043e089810f036151e627184db19c129c606d864714e1507e89f941ea8ef07a41294bed842e19245f654758ca20374224539181ae4e429d5c311040a4eaaa39c5fd040151c6027812ea8df0bfca36c3350ffe202a9cac0930fc11f969ca83568fc3183c10b42358c7a0c4410282350fc21f94959880f047e062c9785381838e4e02a35c7fd05fd51a637f93a6a8cf1a14358546582be14a496e53ef87d605bc9f7830aa87f057437f852505fe50fc0c0529b836e1e8c3de929aa8c748d407354318eca0714a185461a83a039aa2fc04501694d4e9a9817aa62b15042678139262a156aa2ec05503cd516e08f81b502fd51660238084a8af04f416b54558876514e4228872a8a30424143544f828a13021f5c3eb02da146aa22c3e32889513605392d6a8971e64424544980de03a2a23d35901d1511639f87430a36068c3ee543f8f7a2012a15c15f0a0550a60d1851aa817058417e478590661e129cac5db26e31e0c40c536789b64cda610c09f042d307e0268888982b0cb4a054c0f80920d9a5fdc31f28712fb630c87dc97bf1c149ca4aef8212096e023812e82372bbc08d937117f650a412d8c1f0ede303c9b38bdf063e30545f6834d27a6455212dc11b037650ac5ef826504b63082a14d37117f62bbc0578c0f025a04847af425b823606ec12d537195de046c9b8831f28514fce2ba85850d614dc6577811b27a2307c0dd936726e22f7a9f7c217042618649d8536784be046a60dc85910e130169f9843a94e30e04224497b8e0e25e6101830a823729c457781b7014e046c610876d12f22f7c18f8fa7017618bc4bd8c1f0a7a1c9c394874b0e0219bc5b9c5a90d6125ee9f7937a92f350fc08dca7115de029c0db897b12f219545b98bdf04ce0c7c3b393871f4e4e0c40880bb031e031406180c90f461ef41fc943902f63014075803324ae0f8c20f8419183645dc8aa85291142046c9b34bcd8a7a158a5b9c2550ee229c457780a7036e2dcc06393c301ce2f343cd92b325a6080c9779443832e0cdaa20c12102f950fe1308c20a87b48d49f8543b90c221baa1cc335030250de3de8810a86b03240735433a7920d62a18c63b01924b5aa17c3d124ad50b642a886d0ab550ae298831f26f550a612f8bdea84f1f9c32f425b8eca14c42ac88731106096c5b9863d284b189432f542386224f82a10c68325f1507e168828aa83b1e843d3541b90c22102a0cc5b10d61501631e80c710da21cc95987a111064b4ca0280e6a82f1d043a48726a82b1dbc3838726a8271e6c31d83d3107e10eaa08c6c30eb5503e1e9940d8c8210eaa05c70b06125026344875aa80f190411f5405844e197aa01c5db28031e0c3e653ff902221d42ad53fd8c2e086a9fdc70f06154fe638285390e4d4fde063863d25ad4fd60ae831303014fce9ac80e6a7e3031c07353ef8a3e1494393870518354fb610192d2a7d704cc9418f4ea7d31de42b153e78c1e08529f2c34d23254f8e2d89240a7c3070c0559382a7bf081417f53dd80ee03a29edc1c726f54d8e9b1865ea7b318f49da53d787a210ea9eac0a727854f4e0268366a76b1d9c9da53d18ede14f49c953cf8f621e7a9e6c26905f94f2e0ef93c98fa620829e3c07709c603ac9e2d2350ab54f0e063820501ce4b4c9e0d2b30f354efe37f83d30a094ef691882dca777032c21e53b98e2214729bfc1bb014e4b449bf8873031e1e8407353798c764de29dbc0c9087a0e8c3305383866a4e0c07353b5a70e4da432f53b390be1ed29d8c16f0a354ebe3db87c2a75b08b47c953ab82ca1bfc17f4f979f2e08b489953a983021eee3dd80e6a74f059428253a584fe0b5a9d1c21706194a6e94d8180a74316bc1b2539fa7060cd29cec63b08754e6e242919aa73317341c953978346) (q (ReplayFast.packedGroup 6 0xdec03c83571b82371406484a103ae4be46ed867b02021f1c139877d0c7e081c1ed86fd05ea029404686068d2b195c34a8d5d2a2607e46e68dc91bce0e6c1e494b89b531d1c3aa86ee9a8f010c6a381de9af31b546b04d6f8daa046a34ac6571aba35e434a8dbf1ade36a4a6e8e129b5336a471b4d6f80860cbc19581df0f9a1e0c6b794ce9b7f1a546ae951329ba382ca898e2f1b530cb4197832b05e62f041718bae9af3544c71e8e4b1abe16dc197832b006a0e8c0ef87cd0f06176c6b7c6cf177d357614892251aba37041498dc49abb0a4414a8695a44a5374701821d1c31195e32b8695055e375234ac6572a261a5471e8e4b1b9216dc0fc8d4b074600d40ef87cd0f06493a34bd4010bad1a5632b86971ade357434a8de90086077c36a8d478f9a1e0ca6746959aba1a546ea46978cae3a0ca8986971b9a387c02194f11cb619cc240952103bd1a5e1cd8d4729e21a5c6f48e9500861204442d43303bd1a5ea78839b0b6e0cec196832f06621a546ed867309021a5c0fb857d0afe0a3c0118109043636746df804103aa180c99183588d2f0e6c19d832d065e0cc4029801b003a017c1478d410b0a22e410d88171b7e07546bc4695808607441cd85b70676077c34b87d10f9a207c3c1835906ae533c2ec86950c3e1f1a32bd513065a0cbc4428e831cca38941488d471b52007402f828f0d0a39447348d611bd63a7c01b865703bd36a671282911a8e39cc196832f066207dc2bf828f021253c414895131cea38746e68e5b1c4e36a273acde91d2a36e4713c04310ee120ca194e1d865a0cbc19881f70afe0a3c084857d052238746ce814f1c29387602188770cae39d26a3d5131c3a387c6e08e270086351c43b4e25865a0cc49128dc11c4e545c2be82211c49351e32b81f91a8d545e196832f066207dc00d82212a2d4896196832f06623a7614482870afe00740fb4e739b9239341158e2a9ccb544c6becd7d1c7a0e8c6af4d7daa260e6c1d49224910b22147258d5d9bce3a740fc8d5d2a2639941ce80431afa39cc1fe889910421f4c14a81de9c2f024c10d4d7d9afa08847094d518afa16d4952843506f122164428d511c2d357e0fc8d4a9aa335446acc1f91abd3546a928d5903f235426accd7d03f23562a92c3d125795476a89832f066216d42db81f700be353295ec74f065a1d6419783311cea15f430d81f70036084a912c1f91a9939d619683310442085472bc1f91a89385e4428e1583f23502442c8851adf544c72b4885910a375232bc03707461f4440f889908160ff432b48859c8630141d188851131301601a85b70746015c198832b104220643cb878300f2176406f865504cd221601a8d6f1d0e102c1fe865710ee0a6c1108e048caf16dc1d180570f961f443e6877f0f2a1e0c44280790bb206f406486571809383643b829b1c7135be6b78d7d1cea0ffca6f8d949afb0cb41988619013e086a6b7c40b07fa35bc049809f1af935be19683310425311e6fa9513065a0cbc1988c470ae616442ba85770b5616c42d781f700a6006c00e805f043635bc9128e0d1bd63a7c1108e169c1b0cb4197828f0662086c7068dc11c0608847134e0d9cae3a0c19e867503ae0e5c1968331043616dc95e877f0f8e35e44428e15086a18041f98e0ca57b1f2c6ea8035054621da6bcc5b7067a35e2912cdf5188e0cc4197857303ee00441b34d798efe1f1c44286050c0610d41f98e749adf357c6a08d598442351269ed4010bb1311e6fa8d79188e35643aa951303561314260832f0662208c0088015009e01240fb8d3d1a9a15fc97a8d57094611e467a4d6d83f637d21b4c01106d135666238df51ab20d941df8d529ab307e46ac4c479af237d46238d6d1add3a6674c8c489b6700544114d6f8e8e06741978755066249746d98369002207dc2e186f51ade39f26d9c06f2a2654726b7c4a109aa48926b6cdf52a261d640d7832f066211246b688230022004c0fb857d07e535b66fa951306ca0ef462384a100de0cb41978331104600440098015005e013c02681f70afa15fc2da821b051e4bd46b68d6f01120cfc72b80571b5a4af47418e791baa383c71080fd001e1664302867b0f89311e6d98d791bea0cb419783310656208c1b28011002a013c0fb857f051e311c27682bd177d3a6617182e71941311e197832b19320b8c6234db39bea0cbc1988db30b86397e0fb8011104536ce6bc87551bea544c0d584c102ae3a6472f83a30b6e015c1bd882b0fa6208c67a8ddf005e013c43b81231b6535e66bc8df4aa47168c0ef54038b32500c43b55218f0e1f3aa8fc5a30546077aa8ec1fb0799546e26a84e515612ad655a84cf157954662a380cb032920964128780aa2f084c7014e25842a380a6bcd513065a1d640d7832f0662208c1b2801100260054017804f009201340fb857d0afe16d42f4821b1af211241f94d79865a0cbc1478d6d1ade0cfc0448dad1aa6395c1cb8dd500ae0cb4197828f03a235e43bf877d06f603f407d84a125ea38926bcc791015601e26b7ce0d043e37426b6cd911ac635e46b78d7d1a72359c6b6833d03ae0a8407d8057011621dca8ac7890fa1544e19783312a23173403581f6aa1f15f400d81f6aa1b183494a550b810a006c05b55098fa6077aa1bd43702fd541e36784faaa0b12aca81c06107255406045860507bd) (ReplayFast.packedGroup 6 0x2ebc1888bb09aa3012c69cc10b0255180e27f845e85eb1e3c41041a59baa06942d2859f1aea39346a882f4834b53c4196832f0c06069472180431aae35846c48d63090635b46cc8685051e0ab400a801d03be1f4440f8359029e0e5c0428d389adb390c0d286031aae35846b194f11b12010c6b64d619ac253c46d684831cf136b602182ad03be1f4440f835b1b470fe405d4d9d808a542a6bec015004602da6b0cdb71b4609cc1158db89aaf06946d68e430086180ca7882ad03be1f3c440814f1afa36746b0848301e2355a6b0c043055a077c3e8814f103e0d6c1fc80f1065a0cbc6b08685051e36fe00a802301793676a78849901e2355c339869d065e0cac6c8c2e705da30c26bec14f1b2207fc69c4d6d8572077c462c673090a5482139c331065619ac13341a5834a16144628d751c5635b413948c5865e0cb4a288291008623146bcd509116535b619683311c2d359e00481e10401231619781a50ce2489c6b38e8d118a38c26b3c32f244e53c473c84811d19180ea78832d065e390c0218603244e0694a288671052221dc3e788811cf23a342408d5f8daa1a72301c6031b5935760f0806f0401180e721804329e2357443b87cf1102180c24c8e79117319cc34f46039b06180ca6f8e0e8c07010c43b94f11cf21f4440f833b001216e4196832f01fa120c1ad88b907f2180c1478015004602dc0788d528c0719c434286029abb0cb4197829105720a243428e8c8c070cec00481d30f961f4442587c7103e117c301860506b613f474f8e7707f254326acc41f2a19354619683310c1e385a103c7d310ed023627f83de801337546fa8009008600d46ac8d5e801337d40468d5d040e37546a8859900120fe47438e211c1e489410f82911b0621dc21281f90fa2390c6a9881f07520d5a6aecdd51bea08840468e0e840f37546fa808d040e360c10f8e0e840f37541038df5011a00242128e870442383a6accdd5001237d46ae8d6d084a106495e8d589abb37d40468dd5043e395a602c6db0bb5081e6fa81f91ace390c6fa8dd51aa2166400483f92a26081c1ab8d5310421f4c6fa808d1ace37546a885992a26301443b8e0b1aba08847064d6d9bea07e469c4d679bea07e46ea80351aa535466b68e829a9b1d643a394cc9a9716dc2ec4d418d064bd2623c5a924951f9e0ef93c906ad00266fa81fb00111ebe61582e719251bf62c2821a8d4b1ba42fe4695855e077a32bc8290f810f6e40c878305ce4baa103c39b07523532046c32d065e0cc410a950f042500266238009011a16642cb8dc8811b392c2d28de680130024741405f8d561bba004cdf5188e002434a86571aba0234103833b0086077c3e887cd103e1e0c02f88b909020f6a303c84510b50f6e349951307b616dc72d94f1057d0f6e1d486d525d5017e32b8d5d0012010c0ef87cd0f060cbc198951d07b6017c0fb85730afa181c32a863287b71a4ca898d4d1af2351a103cdf5188e0f6c10381de87b737d4a898c471c7a16dc3e6878307b6181e36a85d687b71f343c18df52a26311c71e85b7065e0cc432a86d50bb60e8c6a5805f03ae07da1bac2c5034a0afa046cdf5188e544c6be8df5188e002432b8d5d011a223c3e981df0086537417ace07043a38aa046cdf5188e544c0468e3d0b6e17646fa8c470012195c72885ad0caa38ac319860f04e708747034207806a357a046cdf5188e002432b9513011a5374705821d1c5d02362db808d0bb1075e2b9857d0c6502366fa8c470cae35740048d470b6e010c0ef87d10f2a1f2c3bf861d011a07e46a941a5865a0cbc052c109051d02363af805700f20de431d808d05da53e2046d4ab0fce22a2004c6950cae3574a89832f065637246f38dcd06760e6c0468009014a1dfc40b82071b3a09cc6f5871f1bc607e46a088b91132121c296847b299e377c6ed82e705da1a0c97c8c2b09d230da052c6571b9235746f395131b9a0e6c0d28d9d0082081c41087af03ae378c24a8de31b3a0cb4197833105ea07dc2bf8dc502ee029409342f59b3a017c0a78d4083af195c0eb86570d2a37246ae808d1bce0024139d51304e637320d2c6570d2a37246ae808d1bce0024a898dcd034a378c38f82f4834b544c6e681a505eb37ac139c6d5299d069613995131b9a0e6c2db861d065e0cac17a88210f2e07e46a0805706f2533c2ec80790db218ec17382ed02aa0324616840925ad0026a898dcd1bce0e6c443888d0efe207c1038d9d034a378c17a8deb09260d641aa803d00120fec6b384351ba2183495242f5aa2637341978331244607642d6827306b20d5c23d83fb0812376c6e88d670d06042c30680950096163c01680531aa109ce01b8e14834b544c6e68de70736223440f82071b3a221c0d281d78e3e37aa0d2c77f2a2637341cd85b706761d3c0d2832f0662075c45c835906aa3504000803d0012017c1bd8d6703ee12842bf8d510daa4be46e8851d07a634820ebc77f067612046ed94f1021637040eb86750f8e09cc1ab802f025509cea898dcd065e0cc413981f70afe4be498384a10a0e0dd41ea8dd084e717fc029801b06f210d41ea83f31ba1081e0208359093212546f5871f1bc5029607c80fb051e3702046c6cf2a2637346f3861d0e8e1d5437786a51c2a0e6c2db833b006e015ca67814f110e22346ce877f0fe61e5440f82bb06f2)))) (q (q (ReplayFast.packedGroup 6 0x37ce2dc85b70ba2223c6fd87530e8a1bd4a1c488580860e944424da19b423ac46d74da1911e16dc2dc81531bf5350e2a6854f1bf24cf472e488f911e36846a18de58b6e39626a1c5b90a9a153c99e8d8f029e350a6a7c54d0a9e353c99e8d42911f16e42db85d1023235a4a5c8d6b0a9215346f284f3072e223c6ff8df3008600d46f883b1296e353a6f9c3970b6e159c0ef87d1103e37cc6f883b11cb137ce2b3854b0a9e0d5c1fc83fd256a37ca6f2c5d11ba71d142a4854d0ea61bbc27a4d6b8a9a153c6b54dbda4721e426b8c043110935a62a6854f1b7935866d794b91d0a152c7588d711bba35a46ac93990e3e374c6e58de50b2e0fec23d8355102e212c6b095131b85545e0498216aa2736bc913947b297235a43a681ad034e1d4c16e830b1d27183c4324d719ae2223c6d794b92a2e012c148812f0212386e14a82a71c3535c64478daf2972013c9cc8d709cdf1e5c4154d71852204bc14a81091ae1223e74285991b5e3ac4a5c854b1d26010c44781df1ab21f4440f835706b21c7c737847b1d0139de2728e769d2736bca5c8e932a2635da749d3991c8939be74983fb1cdd545e4478d76aa2736bca5c93991b0d53962d7804d29c9543e0269240aa1b152c2a784192569542ea7c8354aa130e7c1cd8e48a5c3071497054ff8046004c09554f9a6e24baaa7bc6730d3937fe2a6854f0b7216dc6ff4e67875222626ffce67267a37fa1edc3a907b5512e5a580a7155d50762dc85d89b9f183c10c4dbd8b7216dc6de933d1b9d36aea0e80e888b31df422c87c69b4315342a785b90b6e368499e8daa9a43512c6904e619cc2512e6928525169539ae59d85251a0939562a4854d09e537ce2a6854f0b7216dc6f9933d1ca938fea25843a9b1f15342a78d8e9be315342a785b90b6e37c499e8e3e9cc73ac47234e618a9634826fdc54d0a9e37ec99e8e609c0315342a78e01267a39aa6fec54d0a9e16e42db8dfd267a398aa78c5490a9614a42978d00a99b4d7432f54b99bb208a471a4d6189fe3582a3dc68502120aec1465451883639caa1cd4390a9215349e5d3cb1a3550e62a4854d1fdd342626d8d08a867107495a540780b216ec1bc5401809a16bca7b53cb899e34927f7c4e51fdd4b3603092cca73310949a6539788424dd62d79350a6470ffc1ad52bd813e18641fb524f8d0a0a32925c4152445489600d80b4a447152c2a783f107de004c2ba8822a3d315342a58e94a3ab006c1fb4e7580260fda72dc2db05ba09e46cdc1f10b1d364e06594069b1f0ee47324d8b837635942ac4d7f8eca4b446b2d35d0cc134ee9ba880e911f364c4478d8d0db6223c6c68d651b16366c6c98d3b0b2e396c446881f06aa0fe47398d7f0e3e363a6c5c4751d62362a6cdc88f1b1a364c6cd848d0da634ec2cb8e5b111a207c73a83589acb364c4478d65008234ec2cb8d8d091e0d6440c87831cb61b6c6c64e7789aa3042447cd931a76165c4478d650082475473b488f911e04b2758c54d0a963ac2447ce75111d39de73b8358911f0a446c98597260a1b3c72d888f2a1235a28eac4990906366c6c58fe98d064bfa758c10b08d53abe36784f49d3f0d643c3c78710393a561a484709d070ae40ef4e7790321e0c72d8d7b8d9e4c126b5cd7b267a35aa73ac0431ad139ce2a5854f1cd318341f74d3b8a9a153c1cb83a9073634ec6bd8e6580c20e3a72dc5970a9a153ca678d7b267a35ac2dc85db072e0ea41c780611a7535fe1fd84091afd395e388816f0615394603593989c9b1dcc37a46f78eda1bda725d3710bb138f61d28597180938c608792f49c5f065c9cb4ab5aa362ad2715c59529fd389e02c81e4811b0224201808c9c4b15bc22f4e1f8b820e4207fc0ff07210d86024804f06c23b1a70ec7730dda23163a8866e86c30d8402488c51db9386638285149c2f1eb4458869e918b00bc4624e158c1e18ca462c8c50572548a709c2430fc123162d182b91189383e30683f29c0f139467c43638c320fd21b0c0491e8d081e0268049009e16c42d7836306c216ac1038e071c1e12147ee4e0f9c0e121485b8e07090a0f76116920681ff10d41ee4087868203fc043877c9bd713ec35f84f2840f37ac1038e078ae23d7a2c8c5b900aa07922b8d04b045a400222ec2a320390f76044860107b9081e2ba85910ae600bc00980111c0e053c76e867301fa0d040e882b91c1e3aec103845d08be128427e839307ea3abc75885b70c021e1c2b842078572081c4274e0f845a3d12706c5b70746015c1bc47c58e0e1c8a3c7c78f0f89382e2db83a30bb51e063eb87809c0f053c7a343dd880a0f726f5d0491bd648147039215218208b47f44e078aea16442b9802f1c0e43247ac8ff30572383433980fd005e004c008845d08be128427e839307ea47548f480570112382a703ce071fb13836a84884e9c170ae40e8867301fa0d043be800f1156213c7014e07845a42ca701c45d0d3a12846fac6cf09ed37ae0a88f591dc608b475c4de78732102c1ab4de38d5e1c8a6efc6cb28f5376e00d83f29ba30aeca334dcd83be079c6e4c7d70f9936e62738b5a9b6f1da42ac4dad8b4a366602181de9b131fcc3e54d75837250e26b6c6750d3d358e2d2804327951eae3d581269ac3040433d845e97632ec47184d57aa3221fa5d8cdd5034a0af47108009065a0cbc195829b0592) (q (ReplayFast.packedGroup 6 0x1754ad855b58a72146a8d8d33d07913c768d88f1cab673b7484b83a9216556c627095a2ab5f16dca0155ad899e3462ad5c04306b55636ac68f44ab5348fc0a355a7860206c2ad2c4e309ca324aad1c7652a92156aad0c37d0ca5567e08881b0ab3b034c04880952496558c222559b82de059c2375599828a0b72acbc4eb0de9565600e8084900f201c452559381263beaac8c39d2245563e271948cab1b468c1ce91c881c748d40714e278b76389aac5c19924b9562688b911f073a3beaac3c3a1238d5616087846e8307060c0c381849bc71d2c3a18de2ab0705749934d2f9a6e133c6975581990a0bb4669557f99220b8c620557d82ce48b2abdd57b05ce0bac52d557b95020b8408d5579aaf2046c1738bbcaaf30bac1708c58aaef0bac662557588460d9aab9cf291a4d55c62278d68aadf14ec390556d9e52349c26d8d36aad7330cab4c4db1965559e0b7830caaaf01549614f519dba555c84b4f2989ca137c6914f1d9ea23ca478e5565a5ea1462ab1c06909660e4aab0c4e309ca33c2aafc74b0e8614f4390555d8d6e04dc96d555b8ec20704272855aa44b004491242f585ea3582aacc7db105249f2aa1c0132a85555e1ce90a4aaab1d0c3a886ad0be21bbaaa9c37109514c7e37f931eaaa3008c05a554f83d20b72961c03725850eee1dd80611c3d4b0e03c92c31131553620e92a4aa9722dc44f554990e6220c32c5547903e399aaa2c0930171550e00d80849b7b00dc1d480550b2236f403c5541808a02e2a9fc0610721392e7258356aa6303ec6f2424f849e0852718cfe91c614c560e09314a78f06f49e352758b1649d2a8dc6c32a61357e2ca8d5e9bfb14846fe48858b2e22126f3c03d1bcd351e2cb8d46a83f019ca0f53ef8e224fba0c4c4cd03114ede2de951aa5ff4edc97f4eaf83763aba696c4df1a5939760e28e5caa7b03c4a2f4d69899a35a26d0c03f1b414c8e01e93228c0711fc3014d618b2e358237bc32d0ded38f62dc8e3caa330ca4a8c547989ca51e2a07c0cb281d4efe0b293beaa77070c9f8537b838a4dea463c541118d54de2d29536aa130504a845539863e4e1aa78c53329e1529e36194a697bf14ec5ef52c181a64b02a9bc04306ad54d62db85b921d1399e2cb8e66a6df013420c936eaa67141c1fa55318b1a162c919802d070a13029b3c52126cd54be1f380d7088954b62cb8d98a89f1b2ca27552b8b7a16fc3ad54ed8b5653b2a94c5ab24c1549e2ac94530879549615682b11dcd548e2c085790bf95486034838eaa3b18441fb551b8c12169c2c755138b8a0e42a86c065036154260f782dc8537542480f829b20095426159829d210152e6a5c9509276e0e8c8d05509a5fe3c62a5cd4b925fe3c52a5cd3b7231552de1cd90a4a873472c1cd9204a85b3acc7a2822d1db94fd607d87aa88bb117415082b92299117622e904ca76f0ea41ce91c6a5ff3d0c1cd8f24a59b5024146524b8a9e034c0d8517d83b20d142e692a69d5f14942ab4e9b9d36048408f8bd49d372b740918b149a5b136c2648d2c9d2318ec0648811101e1e8c4238883276e03a2741c6490b1d39c629b83e3288a158c0cb819b0a361d2c3ee4e5d818e518c9684bfb83761da45fd4e47819218ec21e477b839a1dec2b04e35813a143c1fa4e2981260862712c7430e961c82700c76b0dd937fe38382750612068416b4d6f88f212442478d6f1ca537f626388c1287615526fdc1bb02fd37e60dd81809be706e49fa4db388d615dc6d94de58cea09c26b4c761038250b4a454d6187364d2a238cddd08e23fa46f28d6929fa35826f8c5b129cd3586a868e811ac239ec27f8e6c9ac339ec2a6854b094611cc68a460381fa180a238cd6906de17446b084711b5e3ac46fb8df103f20f2a6f8c7530ba21d1437a95091cfe153436d8ce7094639ea238c47103f237da238c4711ac235a4a84836f0a9215342e883cb1bca37be66c84cf19b937966b08e7e9adf3fa472347ab807e1eaa6b0cd6f1c8a37940a78d691bca0e8c2e88d611d1637641158e349bcb52f46aa4ddda972361a6c6c76128fd35be6b48d6f1b19374e0498243042536366ec839b0b2e223c021835910321e0c6bd85da9adf11c46d793051ad71aac096408d89fe389404644719b1a0ab42388fe91b1a16646b485490a9a35ac24784831ba63a426b5cd6b1c8911c66c68d6b023215342a58ddd1ca60ae42428e47069211c472987450ea6174416186ef1add37766c685991ad604646b485490a9a152c24c848f22fa3a6c1a484711c520a846e9ceaf1a8d36366b585d11b1a377472984911ba639226eec499091e374c74d4d8d9b1a3fa46ee4d8d9ad6120c6e54d6b9ad615dc97f85b11cf612147474d6b9ad652ec73f849108f239ec7f48e8e9ad735a46b5926b1aaa0464750924b1bb2015c1d1833d1b19368615681de9b1b16640e8888f02a2048c08e81df0f961f343be87830bb61b3c9828e71011236326b5cda11ad63a026d0cfe91d02125c7474d6b88fe39ea6b4c54f0a9a37dc99e8e589a9f34f40ef4d43807e3a0a44bc4850d39223e2da85b90b6e223c6a792cd1bc9223e2db85b9111e06b42a687530a9e225c700814f1b5e35a414a8de5267a0b749138dee912f223c1578d689037206c44b8626911f16dc2dc888f1bf652e46b58da11a8637cc239847508ee37f46f894fd1c01) (ReplayFast.packedGroup 6 0x1c7c37796f3102221d499b8c56ae032eac69b93d916b55bfe72d96212dee5bd2b7ec01700520774b6556fb87920f3c7d984f4adf31c7c21083cf0c121d2c3a18725084213d47d983c8adef02c405992309cb7588472d4d9bac420514acc96031b3558be98e962f1e9d5bd60cc81a901ed36de30482630c665554b74825f0c3a18d43a881bf05da36dcb7955bf8ed2156a6dbc80f110636dcb7887690cbe56fc5ae56f3837e5bccb2c90f927024bc469b56f3adc2315c18f93809b6f20444078875110636dcb78d6e71a6d5bbe16d82d9033207e407b5663858a080415f804b05a2598c05e56ed89ca2ca2b74c26304ae18240e593d10c6659ac35780d32dd65ba496456eb80fe583c16256e9aca20b12b73c7670cbd5b9618f8b5c87970d141a183caadc70d141a183c6adc30b8c57e4df3aafa0a3a0c2cdf3030a048463d4b0d905e1ef4b708b41161a2cec9df8b56adc331f40c056d38e961d0cb37968b0e455ace03f96b298af0b8c62b4c2985c630a2ad0c4c52da546665ad8df31901465e1718c529f671714ad048bd9f66465c45e840d08124662b6fd6971e395b761e98fcaadb74a4c6ef56d980b2079ab6bd0e70b1d5b561be84c2ada757fc7e756d18a4e1cf2b67c44f209d0ace159904c947706fc0da8a3aad9b47ec36a91f6ad9704ac15e56c9838e156ab63c5312d695b16abe802cad87045423756c18a721c82b5fd6bf05d20bac54a56bf82360bb452f56bda34a472c1ce8f46acaf09d4b2b8308950301140424a7595020bb41738a7495032a541718a80ad77065c2b14389871201b2b29d4792ca6139c26f8cdcabb70bac5e74af795ee576ab5cc19905b95ade13c8690ad6b05746fc4995939e0b8c4ca56b3a4621d643ab875105be5acc0d8557d8eb21d5c086959e945b05acabe49df89ca139c4ef49e793ce138c51656b383ba044491656b18b06162432956a5868a5a92b57c5af079134be69784e509aa34aab56c4ab07915aae2e28394ad530df427a56a78d0a0a2ab52c3472c4e5a8e0698444acef1d843b18cc0a9c70ca4b3b46598cb2538ab47d68f1e7d5a8679f91c3074647dab4fcc912d3b0bb4678569baa12520ab4cd18122b20ea47874cd989be135466c569789a6139c26e8d1aad2b3cfc8ce839d2385336e292852f19b55a4e6578cbb8a5232eab48cf3f233a0ea48fb568f829e4112b46d44f1f9d5a2e2d49618ad1316acb0c5577aaee2f72b43c1c119815a162e2838cacd715ccb355683803e006c00881ef246201b2b40c121196159fe0b8924aacfb40fc82583fd205559ee0359512a3cf0bb46774cd785da335a7e7d1e71f9d59e6a849274abff5824aff56778d6a1cf2b3ac1b5163559ce2cb92c2ace31d8c3b38cf0acdf169cb0c566d8eb21d2c3ab87432a565864b35c5750ca531f60af815d18f959a62ce92c2a90b1d643ab875100da130c1a49484ac4f1604b13565b8eb21d2c3ab87432cb5599e30883f2accb17547aa91d3a3a60e748db56638eb21d5cb30c091011e06c2b2fc04d016959763098216acb74bf40fb413b899a04ecb2452878d6a4a1ab2cc2751e9e595e0d082daa55b4ab49b956558022006c05e5653a8f2349426e8ceeaca3012cb27c0bd004604aab26c4e509be32bab25c01b07214c7e2a0931f1d5d5926292815f249157beaf78556ac8f0b9c5af56458c260852610c6131841590e02e8146ac8318945f8812115c12bde08f812315ed58fe1df8428ac7b1d2c3a18723084e1c92b1dc53123714c9e0909326905b0b9c4c043ad86e204e426e93bb10861ec4416885902b20eb424184a4ac730dc42ad9453277558de00f8390ac6b395c29f56338afe1614329473d8a8e4efc37f873cac630ba408d562f82d6085a6abc1370d6e355ab16c62f0e4158ae0d08132ac531d643a587570e861d44b1082dd29064bf4b13c5870ca54b760ae831725b958962779492ac47181c9b5562183b2077416c561f8c26545ab0ec74b0e861c8ab0dc4df2916127442888568e7b218439e56198b7a17f2b0bc6090c653a0e3268e82ac2b053c800561384fa0c22b08c019004e02f2b07c7590eae48fc095560b83d2582ab06c04b0255582e13c82d8ac130d241a284baac0f07741a4868f0b1d58162fd86f4ac0709e416d56018dfe059428155ffa4661302afec6830d6157ee0578df2abf314ec28d4df99bf21552ae6c4c12b9a12eaafbc097042d57d697a851cabe747dc8ce839b2385506e9df941b281d57c60918121158157be43780af0f6e4dcaaf6c7ff0f8557ae1a68412830704840c155e98ec2156a956d2ad0aa9579e13a9272abcb44ac1d49116abc7051416f55e1839a2f32aefc13b094d5776aef95dd15d9577e08f8121181957760918b48abb72b640908bb6abb32d6c5a5c4db1695117622e90b720020a9483f4df9a55a37e2aebc05729aa39be7378078abab3f6436a8fdcaba73acc7ec83a91f6957463a187510ddd5586aac8e2698b3113c2534807aac233b42738d368cb30bb41718c5889a3571c85943af8ebe17542688659100e0ebaae7c1c12b45573609f846eab970d342998fbaab93447c1cd9116a87350e48d255c7a96e425aae2c2751e9d570e057853126e706ec18c9372ab83146c28a816925e956c62ea81c72b6156fe2988d06ab7b1ad425455bb8eca156aadcc7650aa5560e18c9582ab6f))) (q (ReplayFast.packedGroup 6 0x4a246415701863e0c4458556ebac3e028cb2a86350ea25964977965b02b608042e882ed037e5b1c32c87672e1235d43128b3aad8f0c7cb704af3802e009405e423595e6339cb298234a30f5c048c3423595e6339c131825f04621d2c3a182352d8e5b9628f8726ad8f18d4b4587512d322ca46768ccf2d3b02bc3128fdaad334cdc43c881305da5bcab45d187191e32146488761038259fe3129362acc70c44987423595e6339c13182310e961d0c11a87210d5e1a9cb4584fb06ca080478e81d91d0659ea11acaf319ce098c12b82352cda59ac27d83652d21558e1028d92846b147c5798ce704c6095c12f82312ac65b4c11a5025ac8a409211ac6491bc6573cb228635046a461a956d6632b7508d607b823503661d8495685572cc717546b2556384c65b4c11895631bc60d92ad2c5d50cc1558e5798ce70462097c12b84fb0c92587435795cf2d32528e17690f899cf072c07b4cd999b233842648ce698930b8c6244af395e65944b2984fb2d1d40968c396c72e36070495690250c4a32128c3d5a522cf32843128cc4a04b5c6c95685d523ed315e1768c5695e7095cb0f80f304c6097c11880df0e861d44a4985632ca213dc29c84a12caa587435786a729465a2cac295632a2652e42618ddf03424bbc3d7969d15e65604312915d1e2640948b391870082575a579d0f905ca0c7c57955638c92573cab155858eb21d5cac255638eb2192432692952b3a111405e9563002a59fa4cad66313295ace828848120615a06b408b1cace7015cb3955578b4a555ab31c2ed1059586e090961a913b20ec44e535dab724c969ae865ca4a704240954ca583b208025c8c5c70b1d0ebe58e8c692b0632c211accc12dd6330a118d6630c624f4412b82632d4a08c412f86090c3a18d43a892532cb2366c72d96212dfe08540cc81a92dee01bc0fc807f010607fcb5996e5046a0f9cad28fcf075e07043b093631722324465b9639194d0ebe6608c8f196a0ebc6525253acc64f4412b82630462097c99281ff24a617ecadf970309ca55a2b81c5d10c3a18d432c87650cb6229443a96f9263232cc1738c30adf32c7cb78c2e715e1573eb1795b703ba3a0aadfd7151985494e2de86312d4a18243a187512cde1aac37895bf24a6182410a8635098a174430e95cf17222c7463482052d270c6488452538d561d643ab87512c5e56dc0ee9252ab7f18242de86530ba24f44b52861d0c6a33045c789c5186e2c6c9db95b718ce081418c815d036a4f4465781212b7e196c39682ff100a1ef40bd817f01465c2cb4955bf91364acc3fe823d05920beaadbc27d2c5d4c96b31863127a2095c13196a50462097c304874b046a56dc04196f92b7e5bec21284171c5e146cb818cb3198a2c7c66196f118fa136c090852f03821d949928556ae07098cb3193d10462097cb81964d0ec2070411a861d0c6a4d8c32c5703acc64f44118825f2e2956de11a966327a2098c118825f0c3a18d4adb95a5998a330c0e095a52e2d56de11a966327a2098c118825f0c3a18d4b8a81c10cb256dcb8856638c12098c31985a72aaa08c412b825f0c3a18d43a897132cb20854b3196c70106187430486330b4e085431a96c70b5e5beaaf7cc9f163a5c0caf78c68ad8f5c34b8e8b1f1942330c87c8c6b03825b1ab8ed71b03821d849b192ad993e2c74b818c69015e4ab2b8dccc12dd72e3c6478c670baa08148955663ae26182413186330b4e1abc12b966b03965bacb3192c8ae27182413186330b4e16bcaaa82570462097cb759712a9c35384b86d7012e195386a708cc519865c660e097178eca4d8aa70d71503821d849b194e0ae2b0b9c61b56eb81ea095c131966b01a61abcb7557138402596c03583c929721ebab88c2e718555c3e48c8e8316255c36ad28cc2ae07327c2988b1cad8f02bcb63570189ca139c64756e9836a5102b72ce5b2d3606840505331838e4a363b4855b251a4e026dbc31f1a370c445844c7f884e03da118c2632dd2097c30e86350ea20bb463f82310ba217ecb79880f1106346c69b8b5d2dca36dc26d8d269b6f4cc46934d1b8ece196a118c7510c12095c13196a51b6e18c463f80832dfe0bb4b7482351a3608c412f825704c65ba46db82ed18fe020c3a886092d4a18c4b7f8d1b0ed208d4b79881110ea5b22adfc7590e961d5c3a195beade308d43ac874b0eae1d0c87c95bfac5e09f40ee858f25fa080268dcc57046b1d0c3a8805e846313141e68fb31a5a133c68d40ad975634dc5ad8c810ece196c1028235047a08c405693ff8b72500a63fcc7f098a098c3a1875127fe59bca3cc6ab0de14ffe3a8826318fe131417696e904be18743a186350dea5bcc407888328f25bc263fc2ed04be5ba40df825704c618743a1875118fe07fcadf86ef2e025bcc3b493feae031d0c3a886ef2e0131feb7481bf1b6e18c412b82632d4a18243a587430ea25bfcb81966f0d5631fc392570b9c5e2f7ab84c7670cb64da49784c7f8ba2187431a851f057e0b140ee8119276e09f463f8769266e4c3c43988830cb60c7c1718afa98ff5c1418f8c7f0ece5c1e1718c5498ff0cd4408880f0f7a220c997865b18fd5c161718af8ae071d44304825704c65a946db86312dfe0bb412f96e92e0618743a587430e4a56fe0df87510d565bcc40888752b7e5c065ad831f2e015c0e3a187510a3e) (q (ReplayFast.packedGroup 6 0x5614231851308465a6c32984fd27620a3c01685ff00a61e1404585930006209c2db837b10561f4c76e8da11d8d209e77c82211db5000e67b95d729aa000c01a8033104e3ffc41983de99ef33dc01a80331ff933de03c87930f9a21dc852408b99ee3cb477f8f051d9a3ce4771833d011533de67b8d3b006a00cc8044d3b80f21e443c9877f0f9a0dec2b381df216533de0a7903a8f0b33dc69d8f3b1dca3c047838ecf067e022e04583df03a203ec01f87849a77346caeb80350066402a68dc14f207933de82f814f1eb1336e27a96b12c1e13ec1c2802d2afa0af25bfcb7f1635336605680ed04621d2c3a1837d088a10743934cbf8b3a00dc44c96691042015c02a87d303be419264fc05700aa43a264ec3131355317666484df19a530d635785b2830b0614587831918b530ceb4b8cd8961b06fc6194b018e961d0c3918de30d4e3a0a056c231015a1d0c3a58ac78d561c8a402c7671a764e1a1d7c52519ed061618f8311160102b613182572d4a1d2c05681a304ae0334b2e830b04c603b412f82310c6a2b1c40283af19422c4464e8c5d2c9a0c640c243af875e18d4b4e8b0c875f33146609681075d2c366198b1b163a3ca45c64805958e02b40d180cd01da1d2c12b965d061608c45aa851f161a4c5c65f880496ab1d2c3a18726961b02b456381bf03460334076874b04ae597418582630c6a147c5868231262d2c3658687670c4a346c32f4b0dae024f6c5ac4ac7815a068c0cd81a9019a033c06980ef01da336c3a582572cba0c2c131966b2c66599c060825f04620a443a1949309d2158cada84c52d5611a428f8b0d186a2b1c5aa8c9718ba326c64c812106324a1a5aad63308d259ac95183bd10464d440178b55015e189475d8f9d1efa3f8c7e88fc91fe63d9c02b81d510ee0d0407e808b2a2930be1738c2e958f2c743af8ac6961b18d4586931706462cbc5818b3516664eac2a38165037e04e4af64b0da62e327c5868b5c99b7095c131966b2cce097c11886352cda544c6f98cdb230e5a2c27d96a099b71d2c3a884fb2ca60d9478e91e72d32147c28d88bd19b62c826f9d51304ae098cb1996670e961d0c3a894932b6a13dc261846f002a59b4b149488815b098c12b825f015a01fc04180f103fe37cc9168635230e13ec1b3902509f618d48c387512cb2538495b956aa45b13ecb29922d294645c2916d65309f61d44b2c924522e137ce05680f5010601fc0fc82310e861d44a49960f09ee56649168df2a7572c0c59a93ab159537ce3a587430e460af43538df2a45b1d4405681f90462020c3a1949309ee566407a807f2c1e0d9c078825f0e960af40ee957d145a48b4185809f29c64a8cab5cca12ad30b9c61654e3a54631261768c48a48b0c7c8b3c2ed2dc13416a718d049e535934ab44b8d8eca59fa0c2cc33030a1d84b3f8c97162231740ae93268cb71894b73423590061fb46c940ad8e961d0c11887231bc61c9c32d826304ae097c29f8b8d015a08d4633d64d2ad508d66198635046a330c66291672e2d08d66198635030a1d7c11a8c971622327462e93630242057492242358c6a08d4619c1c12ce908d611a862522ee4d8c5bfc31918cd08d6b3f8b1a830b3304b4396772bdd02b612b82630e961d0c11887231bc61c9c32d853f171a147c11a839704be1d440df8b7f2de643e405688112bb21ef40c280af1a0a136c67e4b7f96fe196c12b82630e961d0c11887231bc61c9c29f8b8d1e5230caa71c4df19f1346e45288a710ea204c2ac92f12a72346a794c2631e52095cb228c9f197e4c5e18f919998ca45ae7d3901b845a422265fcb371973136c5984c9f8c4a31967ed9177044644b2619c2630cb608c412b8c3316fe1d0c3a587270e46378c29f8b8d2c8a318e7ea9129043e42ba619c65b046a097c12b8263072e1d0c118874b0e4e147c3918de30a7e2e3426282ed015b0a4431a87512de643e4404880b101e4c3c95987e31106341469b862501592e3635387590e961d5c3a187511cae59640ed965d0c263a0c00d86532cb654ac1004b7f8e961d0c11887230e4e196c29f851f0d4e378c11a826304ae097c3a880a301e6587c57994fd2caa594472b8e8316fe0f3c1e381fb2d5656646f982bc96ff1d4426282ed2de643e4408930f0f7a4662402cb372cc62c0a32dc23504c6095c12f82310e86072ca4984e901ee158c2628539100a196a5aacc9f194e32f498b968107a6410232dcb5515e6147cb0f80a32ca259543a587430c6a1d443918de30d261a9ca7e8e83256a5aac1e485d103f60af41348c35186637cc16e813519721d7c563865b171a326c0da8b7e971b1d7c0da8b7f195a2e346328121040a189480d4b7f82be06043dc87b5116e1ff436e92890d6a318a32dc65b162f0c6462e465b962e06d432d4b178632319232dc75f02be150c18c862516fe317c21c865b0652220c3d34ac78c6a5c3c5638aff16322c44a718b169973327c58e8ca7197a31a498b83d3063245aa619cc350e961d0c39186930ea259646194c35996632fc8b38c35197130ce61996f0986b113c8f84c3385ce30d46188c33089e586aa44d65b04012d563ac8757169f043c2354b0d8ec60c8c5aa8ad5169e2c2c2a186ff27561ad4a44480595e6147c05196510e961d0c3918de30d4e3a0cb7582bd04d20bb40df90f9161a201440892f11a6a) (ReplayFast.packedGroup 6 0x3ade29585311a3937e675b8f3b1bf2088c7ba84811efd3cee114821d1f2a12047cf4f39843e44223f3c5a500861f9a797c4851f6d3ca65c08b8b06262b3a782cc97063e2cc275bcf051d6d3c1e908848320c13c1610e82291f210dee782837b20193c16240849920053bfe0208043200136de2d0804109324d1c3504c21984236da77ed1ef23820e8c79e4ef982420f4c22790409ddf1d94a6695b89dc7136cad64ee18eca4d7c32f4ed584ea4c7265fccbf04424eb265fccbf1ee533de2cc83a300ae20aa610cc2119ed36de8998feb043e430a5bfcdb716fd3b3e76792f09da31aac27d4ecfa6d25b9a75dc4790916483a75cc491091211dc8284eb7a0da088c7b84e6f843a3a9a6fcd07b20da12048394df3a682383a6f1c49308f63d3269dc1c925ed346e1118ed4986b16bcb0b4b918b42432a563c2c524a60afa412c72329fa1c9a289d0b507fa42aa1c2c3851d823b242408ed0870b0e1424c84831e990e1679184851e350dee24190be8463130c27a40f9a1323fec24290a2817f06ec6fc40ad8992338a045d5e51df501ee786917507524552001c25704c602fcb5280f501de020c11880ad00062b1c9e8965300fe01ec045960f057a2094631809f085a378c1b540bf84621d2c3a1872704c6095c0458231015a000c3a880f92dc638bc05f835f06ba10541c281d903f6171c1e6837b00d6596ca4180cd01410e1628980ad0462000c045825704c603e405f841506ba0e5c14880df17220e142de83b32d46194c3098c35045a089c0ab8ed4870b5b8c1cb8291079a17141c28c3519b708b465fc22720e130d67b982211d4e33641108f809723144c05682310006022c12b826301f202fc20a8e2f2dea097c56393d10e9618d43a882010ba216f41d996a309822c3463386531a5e184cb84830b1fde43e2580c21f22691d5e02a882a8a2702b411880030116095c13180f9017e10541ae80df0a2616f41d996a30ca6184c6314513adc60e5c14883cd1722171465f838583b60dee30982152b6e163a05fc3c7017e10b207cc0ad00062b1c9e896530a26171c0fd80ad0a76098c12b808b0462000c14880df01f20d0c20a96f516020e141bd96a30ca6184c66d8cf7117e08b402b8fc486f71d440358e512cb612fcb01837a870b07ec1488751242a3fac8618f530b3220ac10f80532266596c3099659115d03e628981fb011608c4056800307f2037c61a80f91e3a0e143ab4c2184423e5a1c2c1fb070a098c12b83f90522037c3a896a5085a184461096ff19b6596c02988bf2586426a07cc0f92cf5144e0568003158e4f44b29826304ae022c11880ad00062b1c14880df2d4a144cb448b01172232fcb2e80131bc6490265fccdb197e33de7bb822720e932fe66c8cbe99b73adc1138efc99b3015445f4cbfa1a2087c7c34b91a42a43f48618f5300aa16644154b01ad423f542e291f9044e2e440ed86131602194a5c8c22d20e9144e2168c2118c50e162cf8593218102fe2e280f9017d022e05680b3016208c400193d107f2037c3a8825704c603c407680f32c3e5a94563838503b207ecb4d965b2c1e014c03583cd2bfe568404596df0a261d5a563c7430ea251e21c2c0df046202b49e88003016202cc12f825704c603c407680f32d4a1d2c3a183850e4d22fe2cf882b806a22fc0ef4785887e02fa1c2c2010ba2587c1fc87510a76108c20e87852c665ac4b36837b2d360e5c1e3960f057a209402983851056144c6968c671fde465a289c5132cd2053c817482b872e2b1c41590a1223a08748ae482b8c6a20941c2882b2ae62c3463397091fde5b1a563d0c323663d4caab90fc8f0b1114b698381104a1e12415c475217a44c410e917a904f08748c1482583ba5b123c2d60f05791d5e8d991d1242a59cc7a945139dfa0884770437ba60e5b0c15e43778082126495c400384621d2c3a18ac700050db634796c281f310fc2164003815a4f44001808309f5033e2cf81de8117106492084452cd5000e1318257046202b49e883f90522037c3a884fb09ea0e5c25096a500065bd404581fb0b7a17cc1db83bd098610cc216853b0c2202fcb0384352b9e591415e8d39295e00bc0678825197e03e4113822d20d903e67c882211ee1033e0678ee51e02087c75d40cf819e03e402b8e6f06ed03e6892821f2151033e7e48f7d1fee3efc02b85a32585022e056823127a213ec00196f504ae098cb5284f509420e5c06f875101160d7c1ae83b109860db406680cf01a65974b58949701f2118c085951d2d36596c3ab837a86db38bc12b82632d4a08c405680df0ea234e41b68445085e144cb19853b2d8611bcb778f4f01f20074b22965b0eaf1d5c3c288259d66089c77d47858f0a4934aeb47859f86089c88f47578eae3cec7808ecf1d763bbc797833f0112075401c8059104a49f23abcd1b2bae00c40198f6686db1d2c3a1861106da1c84353820103b22e42289c26304ae037c3a88445085e58cc29d846f2d86008c00e96ef2cba596c1bdd20306f63bfc1138eb886f70dec02b8fd9006201e43c8877f24fa43c21bdd123044e3f1a045d6fb0c2210b2001c25704c602b411893d109f65a9427a80df016203b407980b319b25ac4919800303f60edca4240038eb21d5c27a96b1246606c4b19960f2c3e128427d839707f20a443a5875119b6521426183c90b8e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c9c35481adb649caa35c0b518c94f5e40888470c7603249eb80c91022203c3d1888301ce5204051861d085d50462a6941090c751ac3da4845a8120a3a282c0af1ae9062e1e986ff02ca4efc28288630316211421d42fb82ba0beaa23c1450d9607a416f44b989720e52223c1cb012a111c3a187590c9a5674a4940eb808e5382072c0e5031603aa428c327026e1e6224fc557093e2144437543b83860324a238e468a0b1564a1d850482771d8409d56138e16584ab92c70725a94c9699292d0ae47031c31e88a9278203a2b90c6ab0de55c7e36086f4ae3b138c2ad571b8eca5c56a029276a7ab06dc9ea57138a1211a2b85d70b1fb95c461b68ddeae1f0efc60749b7937226dc016570d83f23f42b18c2ed2c6119ee227948a8203040433d5349a69242aab85d1a50816481ab83d1a10816480ab81c60d07e930b661682e117a15bfe2f385f10b1d56a6ad481b0a38f10ac8e38432adf70db4a5782be9723165c5c856f388ea12347f256f1a3f247642028fd499ff5bc426f84c919fd5bc667a84d519f95bbe2be85750bf944960ed9124add717dc726559f865e04f4acf96e18d820b6a13bc27705ad1e063c081e4a64703c454042718b720b242ed888724721fcc0f3800b04e140562409323202a22e26bcc5a31af222e2b6fc71f1f59117e339845ea8cb01dc0ac542b8a5250aa9d9c52928ca4ecc46056d7818e518242bc72f0e5a113c253850310c2215ab69c3310c9e1d6a9bec1bb26f95b1e3278266ad8b18bc33756c38b820e32b5dc76f0a72157ab3bc539026505b60b69676aa970114aa556b18dd213eab55c04f02555a963b6866ead3b1c34aec851aacd313ec27a837d2cd21122b4bc16f277211b4b4b569982de5a5e3888308ad17204c19a55ed878a57b41e652198b624862b44d70719815a1e19b8266ad03097c51f567f8b620d92b3dc64d070e1122aecc3470b5a5762b3bc169005959d61f4853b0c5610a2b39c37f0c9a1122b37c0a91ae959b604196f4acd7110c22287512cd306a426156638e0a1472a14c443088a1d2ca1453b982de4ee2b2dc1a3088940263b785392d764022386c7090e1a163ab16c76d2c5959360698448ac6f013c9205629ac3217f4b12c5c10891586e3a8843f0985583e00b80290255582e2df86c30b1d580e25585072a66161423455ef8eea157aaf6c04910455796305860d0a295766306858eabaf199c3ad484d909a22c2a82c3b92a09573e3b794929abf0ac46af55bd8ede157aadbc291025956d632387730cdd56b635f86ecab4b025493c559981e22a04ac8c01d025556161dc9458906320c41f0557d883e55ce04a80b8aad713a4965555781e23672aa5c0950059547600e92f4aa2b023c04a87dca9c7109405d54e1821600b2a66c34306ba5b5aa53c7790abd528e3bc929e8cf719ec13843df8c020f7a1edc5b9102e0f6ca2ed23928b9362e31d852f1b154c4e32393130fc1417e065905ea93b14e445154898d461aa47415485865e1b043ad4363813e0d8a9e5c06b279551ce35f86eea8df1de4323856303361122a26c017004a02e290ed21d03ed507e1d49590a237445488d83a31ded4f2e2e68390a7771b1c26053b1a8120a22343c68b0d0e1d6a340c6c30eb61a2c261467f8d0219fc3ad53ad836e51329d5c1c3273f0c4419a535781964d5a9b4c5a70bf94d7e35e86bb0b1d4d1e3b38815258a52729a0c76b262f37ac37752b98c1e38a2956c77326861aec35186eea50f04e426a95bca247099c06e8651224517be2f285eea4ef1d94a4645ef8bde4a9a926c76b0e4149161be9474a45b1d7ca46887110e622dc44186dd0e721982915c6a31c01485635f84c088cf119c28e52118eea13bc2af51e5809a47462d59240a38f18341fb51b38b921d6a8cbd52b0bf92e5e31d863d172d461e217842b226b16bc920513188f6124c908512583b2094a891d257223f4bb4129406580ca0e3a88ec1c3066943f60e187671d220cd2878c75f2b4943a61029060a0bf1904a06905f048143468db847f235543260ec85830af651ca832d065088542f63418468a153428418d8311178942869158bd49e0f3c1c8de509b8b0658da84cc63b1d9d42469cf80eaa0f70324a545025a04a1982839c225212141b61c69065872601943ee4dcd85d20b8c6e647ff809e0d9a3f4c61507dd17ae3af92ac8bc317ac2f092a6830f0c4410287670c7a061c11f818b031e51ba0c3c7e925661ffc40482ff030e4bc2830cd93281a417e42387eea0a3178c2f692a688e311c474250418eea49726c5c7651b1540f62de86a49f8b0d147e24b198a5e148458c5025aa961b726f3c59d1bcd402e086941e831314840c44a3b837a28ea804c7052b693ffe332966e9ffb1b14b014ffb8d8a582a7fbc6412775093e309824e9fdf00d443b4fe38eea58927e8c6cb2b313f2e09f94a688b30d0422c4e3f8a8e38fa7e4c71f05893f162e2858e9f7f1d842ab4faf8c4e49dc1aa4e6ba35e3f9c1ff91e49a0739ac6814d2d9a5a3fbc9e54c65997e31927cfca1d144a113c50a4f9d8c220fba580d0c916023fca7cbcf9723160e7c8d04f97874a0e648e34f95a33a10247ea4f8780c2544a7bac5bd0ca53dc64649013091e11d482a4ee39dc6348a7b3d0911f5e087c8874f59995e2c542928cac9ea74bb42154f4d8092222279dc3fb1f95) (q (ReplayFast.packedGroup 6 0x3be4044894b137a032c4da89c70a820ca409c878c9df326e44e1815f123526e629d877c90c30d141a396a2879726d44e385410112252c19489bd019621844e1877d11d6246c28f815b03760f2c2aa886d0f1a260409c89c0879723ac0d089bf136a271c1a28349098a131c1e54861936a26f44e380891296148c1e9940f108220fc430886d123622443969738936b04740158019068a0d1c1a493d10ede504c4dc89c31ee226d4a4984e9137e5a8c09589c1137a3be448d4f71a826270c08e93d113720d141a383972d4626f44df83d327c90476044826700560084013834300320d1c08e89b70c5e10b400c80270169047608e97a891d70d1c1a49662823b047447589c6933313147b848eb91d60714044894b068e0d2405593f12f1e1e6c102883f1332503cbcf411d87f2512408e89bcaf57071407357a9a89226f2a31c1c528c61562bd2c63d1dc126061a283491bbe04dc4c0578bac224a8aa24c345068e5e424e5c61d0c5e272c31d8ee0a84b020c1e453e593720d0c1a393e51369504e29c877c8113095c04453af838a3b829c6c633254527761a3834913364ee44ee4eab836e280c4d58a130a8e0324192815d1d563b269d794409d570d141a4813702723a8e4c78ddf143539be4f788511acb377c4c248fd91c6377c47e49cf9aca154a466c8cd145e1d9451848cd8ebe1d8451548b7a3fe467c44fc3fd23b5022612a8088905b244c6ef892c8f033aac7378ea28efb0d1c1a48e188dbb18ecb8b45eb92563b2448f45158d7e5822265c8730f42523a254c22f291d022612c808888a3009c1a18019068e02d421543cb897a270208ec9b911d6009c00c83472012246c05b89c301525b72044c089137204744da8451069a26fa08ec11d011226e4bce89bd139618ec47583cb037a12a44529424895303243d180e70152246a1e5c0c90ebe273c27785fb0796246c03781b70a2a03a4a0989c288a326e44e585790b0e0d0c31986252345047604489b911d65e744de89cb0686271c3b2811d0c4a4e3208ec8eb038a18ec4da811d139e0dce27085ea823b23ac4da84cb13821d9431d80210686006435f9609010a131403b93c728aa0ffc78c408993965e744de88eb2f1612a4bd289c70eca071403783f90c76233419c8343068e0e5c36e86cf0bf60f2c26284ed0ab64d8ca2a89c1137e21c443688730c3a01c40398853107e1e844418e47291e19841b980a30112164c2ed94f90862221c28f877d023a114424d46dd939e271c3b281c50c7603241a183450692556c43987a111061984a2484f51bbe20b2254c06f2f3a26f44e5863b0192233411c833906860d140de97a52dc60f2426284ef09d217444e789bf138201c4039875f02721ad4330889f114a216445b87a3108e12a4a4586dd01ce4e741b98451132a1204044878103d24382bd2c07713695e2e4e5802100325e2c3b2875f138e273cbd280852f4713bcba0578b91d6272cbce89bd0c7603241a183472f46271c0de853d01d21e8c452978b0cbd5e8e28a89c301925e8abd2c53d2f495e9e35f84eb2c115e961a183491e323cf47a0847b137d5e8e0e280e90f4221cc96897a18a4226fa28ac34706921c1448d85150a3e14ec29c89b9138e02a4970579d8ca25e72bcfd3b913855e761a2834701ba112abcdc19b04a55e66906848320b55e5e1a283470c8e112abcad209235e12049094ec9872e00841a1801911a602147645793925600ac0108343003252844699793123e02140958ec980ee3b247a58f1f09063b2a7a5c47f08f63b02764c34306923b247a584951e355e4e3bc88a30abe246c27782ed1275463e1d1918e917b15e42c38343068e22f44f657918c8e110abc7d48f2782364abc2c345068e031c0649784af1b0d141a4813702725e1a395c0dd0e555e2e30e8428af1309d4b7050158b424052bc3c9891bbe282abc2c9f90e56255abc1c259042d5e069279293022204cabbfc68b08d15df685b82a722f15dee2d686328a231d6c288972aaef31c7438b875aaeef139c2728be88d5b1ab4379577585ba17243659502917b18cc45e577382ba14c418c80af26f95dc68ce91fb09324112bb7d04d090647cabb6c5230a6214b45a2576b8ed613cc37a57698b921afca81576783964102bb2c6090c161d6aad3c2af054e4612168c2d12b4d5d8e3b586f4aec30454933574fae9e0b8c1708bdcaebf136c695575d855a123c6b85747827e5d1abadc68308dd5d663a887430de95d5e35186a90b1d5d5686086d521895d4e3bb971eaea30b845be47c58ee21f12ba7cbbd05d230e2ba6d035091240c27efd6f31fbe12047f6574b842e084c30b8308ae93172435f8394ae0f5c1c7ec57478d7e12faba2c345070604fc25f84650b1d5d0e2cb85b91c955d063b7853d0abd5cfe1fe91f8ae775cec8ec573d8d065762b9dc3ff1fa935c62d28d70a8a74a4c939420786ce081c1b244cb8192132c9b5945324ed5ce60dd85250ab15cde79c9088ae6b18942988ee0abd30714af446078d6a135409c863b019210ec30384a684e319d414c8270abc71b2caf154f9875253e473357338a0e0db2b98c37d2c9930162dc8c04ae5f173493981f68a1b185428683f4ae5b027c30c8216ae571a1c23757298afe15dc2fe47e98a1a1fa2b93c6832db7141c237509183860c7c0539090a7ef06dc05493f6a9c3) (ReplayFast.packedGroup 6 0x24ec31d863d13f2254c0c4808912c70b94b71493b919a0f5c1a283491276258c4d8c6b50d6e5e1a4b1c3250a2a4c7c495493b919a0f6436886ff0a860c941eb8515068a0d240c485210aa621b443e86b7127617442ea89592dd6377c4ed495986860d14a12493b8a2a273a368c6ff0a860c941eb88f9031223f435b86d110fa21b4aad46d18c7618f447b979d11ad0f660b286ff0a860c941eb8515038a49dc43683d90d6a37f436843d98a2a49dc436854307ae0d141a483d91416377c4c486b70da321f431d863d27ca27e21ecc51524ee21b42a1852107b21b4435b887d0c7618f44fd979d12b11b4628a927710da258c43e86d11afd0f6628a927710f221b40e2834506920f644b1887d0d66130c09a8799018e032449d49638c7618f449dd6e32f3a58221ecc51524ee21b435b887d0c7618f41ec8345068e0d24b3589529213438c08e449b8c7619044b0418b8936148c0c5449b864a0f5c75196d114250f66172808887af0f641eb89f713d228bc1a28347121214fc513849b25825254504449b92762424513815f093627a45178a1707ae27dc29688cd024246e2484c93b13d228bc1eb89f70a2a0d1c1a493b9136224244669772921326c424d89e9145e24ec0dd83d9142e0f5c4fb852d0a2a5ad4132930c893724ec1eb80af13ed0f6648489e9145e0f5c4fb8a170a5a14540e2855510e61e8405593f112c65e74a478a0887af27a45178a1706860d1cbda8a31119a26e451385212f6e21cc44183d712c60f644848e5d2f6652aa1ecc3d712c65edc439888310da4acc4dc8a272f6a28c44e189e9119a28bc28a88611412197c6c98225044e51fc49d43d7af6a28c4bdb887910260224a9c893a8063071c29096e7291e032472394551afe03a42db83d707b2164c01883a300ae176ca7c8887029e116424d57b793d228bc50b89b9144e1484bda88cd0a2a154abdac9b92f695ece30e97b2af6b289c49d89e9145e06ec50b85210a2a15540af89e9145e06ec50b852110de1edc090862f06860d1c0be97b3814610b2bd8c53d08a3528422857afa056120482657ad8692410a795c0a91f6927a650b8027068600641a383491e565eb44fb893b13d2242405b80a925463f4c7da871f143f12047ee49e9a826289c3b797ad13ee285c1a18345068e0d24b51949314120f4c8c991d7069a113c4f484e9143d5eb629e8f2b86860d1c7958f558856009c00c93d101693cae50b8027003227dc3b794132726289c49d80b71212149c0548fd69e3f3c7c795839b1ea95ea64c1807711c53abe3b08eaeaf430c941948946af3f032406389272f3a2432b9dc99b00ee239ab8dc1c52e355bae4c185d5132158e632096389d470d141a486b50d6e3a8a50cc5450a862862b71c3450692261c6ef89fa91fb0d141a488fcac130d141a489431bbe2562860c34506921ad435b882c9f7314544ee80271f71145626285152181503e23c91a8a1834304a07543788e640b264ec0c9270514561a28349097a0664b0487410686497428a83c503fe0f1a4f0cc9d12691456a1b84c50a2a2782b6cc7670cc1473631d863d14065e744af49c78192031c4e350c1a182132426989d8a18313548e684c52181562e1a183450bf20f124f0c9e109ca27a2a3cc25d120550de262851509c6139c517540f9416131426f84dd143e43044ed516d87fe45b29f2d79d12ad47362648a16a31b50dc88e50fb81523972860c343068a430287bd58b0979439631e8a06a18317ec1e250a78d821bc2834c0a71ae93ee6a9e8c209ee308b48464d899fbe3ee23fac7f505260a5484647f58fea27747b8906903f23622834cf710fea27741a281ff20d21f2c4438dad214e533c8605069868a0d2491c87f3137a04048e64f7193ba0b240fc90e503fe43ea6c4c34920d243dc2d281011b1236623fac9dd06861fd41648f708feb0d0c1a491a7068a46344ee81010fea1f5c4de8f70a32b1b0416c50eb8592465408050e586860d1483490e51a8e43aa8cac7f50fae26f28b1d16307364602764c00f10720f82071c1c501c61552735ce6b1d9246542018fb8a23347ac24190449f9b0d0c1a283c49ee307e48724ec987f610247e649dd86860d14b4a83451d920a444ee8f3f215e470c2d287e707f2009c00c834700ae20ac06f80b92e75399e3b280a723710f6e1ed8e6693bb3b241a48343234e0d1c8ca96e3004e161c7b88089023a2534130825f042e27944779119040a277427f92d922b227841118e5c9ee35b8c17182ed130627a436089be9df31b04b754ec9adc625a476482611df13b26b7189691d920ba40444ec9adc625a476488ef04be3be6174811c9d935b8c4a689e501be099c0de971b259627824e5c63d0c76271e4a8979d13d5270e31e863b14125e744b149c18e921cfc37849bf8ed651e24dec5bb2db126de82c8483241526d637789818e921c8a4a5c3290196592248dc2610239215e12f811c879718f45c6411d936a271c2a0811d0112252c194802b0042009c1a18019068e21844de83cb019626dc77c89c3123606ec4e58857085a270405189811d9226fa42bc9c31ee221b442b49c3804200640158027023a21841e589b71372270c4da97a1138d215e4da89c7099e04e401080190056009c08e8861079626dc77c89b91386155c42b89be9ee3008400c802b004e047443083cb136e))) (q (ReplayFast.packedGroup 6 0x9744e1826507a655c4b71426587ae20b428a82ed011204744ad8265121223fa428ca2307a6280a416c79907f215e42c38343068e4e323dfc34306921ada3ccc3f92c211cf63be857925de065c97b811d07ae162c3588ed505ca263235ac343068e0d248f191a907fe3f82282c345069226946ef897c89371d2439243258a5a149c511425d84ba0d241a3814913464ee41fc83250a7e584445e43258ede09740a489a30e0e0fe42bc8587064a18cc39343258ede09740a489a30e0e0fe42bc8587064a18cc391432587f20d0c1a3871f2f1509761eb825d0ec60d241a3814913464ee4507892b05ff057c295831f0a0909760a489a306920d1c9dc8a0f07f2047413288f904ba24ac05494492dba27e212ec027003202e211ac49b21ca254a118c9770c7625b20c5c31306690526118818b02921df428f88eb02b626e4a09851504c6097c466811d062635d498780af13e508c60c581490efa147c4dc941304c6248c49a893910c2249c31d85150c4a3bba0c5c1490efa147c475815b28260c941eb8515031624d44698761038a155c43c979f0a820d141a4931510a220b20c5c149137223ac0ad9413064a0f5c28a818b046227cc479876103764c644e388790a820d141a493151cdd08c60a4877d0a3e23ac0d1941305e20f5c1188761119a5e5c11a4231829223ac0cb823125ee047211ac90301523aaa118c31302921df428f88eb02b6504c28a90692ee6240a0c5c1490efa147c47581a302b6504c19283d70a2a284c47c97850ec25e34924417f87ae0b9c4c4414983160524451811d02cb0bb41eb414983160f6411881650dfe0f5c28f86b5029227d4491944913d605fc4a88319040a08d417f417f87b2248c044825d0ec60c4c83488f282931ad4118834706920524bce8089066605fc503891b07a63e7c8eb417f87ae052404487632f3a1cf428f818b07b208c4013834300320d1c12e80b725461c7c0bf892711a60324a11417f87ae02243b181b90626231c408833482931ad428f818b046205244b0890d2892254c9df88670f7e4b64afd811c82931ad428f8231029224e4a24941b124d052639e86b50a3e062c11881650a860c941eb92d9023a06e4189887f2892246c46089fb277e032c43387990f7e05240bf48c18ec62304b45886692370d141a48ddf132921fe08e83130ec605941a2834710fe5a8ca0d8a0690ff0474b3789068e7b1ad428f818b07b208c450a89ed125651244fc93bf10ce1efc39e941b12ad1cf6afd80888d6b147c0c583d904620f5c1a283470ebe1ad443f873d0c6a18ec22189f890ff0f5c1a2834913611cf64f686ff0a860c94013834300320d141a3887f10fa1cf4417889b13f24e9cbce96a312ae02dc94b94aa8d6b0f5c3af851f03160f6411886ff0a860c941a2834706921ad449190c1123621fc39e882f124e2304b35892c92370d141a386350c76110c49346b58caa062c1ec823107ae15e42c38343068e246c0449611271a1ad235bcfb5143e3f4a35ac75f0a3e0f640b286ff0a860c941a283470692272c4a886b5105e23044f78ddf2cd626144f581b51aad1ad63af83450692272c43f86b50d6e35944f748c786261bfc1a18349118d246e189851f270e20443de8121265d231e3de882f265e50ac08c8485204d08c60c58027068600641a383d913e208c405e92a2846308c40c583d90af2161c31943d986860d1c29e8f548463283c0c58343068e24c418c97b113e2584429980af25465b7c7ee834306923e942408fa883170f5c1ec818b141e288c3b0851506860d1c11889f10c5e10b421480a31262147c0ae831926f908c63b085150a5a08c447f81c51212156c4ad88790112204c9d5423184ca047418893da8317062c1ec8231118e246a484c1c52bd202aca1e48c79212145499b886d10be24ec9df9449118d24ee1eb8345069227b40c489ef1bbe0b944c249098a42148c4f648c787ae27e40c48962831708c41ec89f3118e0f5c3b18a130a4e512450193bf0316219c320881312be4eaca3c48c793e6284c293808912be5124a0d8a0284630f641eb82310c5e05941788343068e10a4216851f126a028c463876313c235d2463c347068618bc21680270032047413280b4846318bc1eb851506860d1c118892b1d5e149443787b7085a028c9b942318a420f5c0c4876128921bfc2a18325068a0d2411890c1124e24b46ef891305ca0224486864110fa21b40e088c68463145411890e3011108c628a83d70312512431782f1004e161c10d8fb9121206ec1eb876102ca1bfc2a183250462099449d42318a2a0f5c7578879037605942a1823112a65824064885084630f5c3b083250a2a0d141a480c72c9204d44e796e30c824c7c3598230939f14547578879037605942a18850927723dc46b88fd01961904aae43d987ae0d141a38349119a0f6450a8a2b144a062450e8ddf132224ec172808912c21904b358a0692770d141a48189143a377c4c886b7064a145498f893887b3233428a83d9141e288c49d89ff2f3a21844ad971b11fd24ee49d92b30c76273c28a96c910f2204c0e3939e939f02244ad80cb270924ee28a886d263224c21ecc8cd064a0f5c1a283490a861bfc1ec8ea31426473443f882f1386263c6ef8a1b089e24ea4e1c2e707ad24eea1589348da3113caef43d9919a0f5c1ec86d110c2) (q (ReplayFast.packedGroup 6 0x1ba44f2863d048226f43ed87d90ff60bbcb6c88a5032a05840b1878884832764015834300320d24095900e80eb00c40a48231232a053c16380270b0e086c47388ef11ae01d42c5802b051a0a441a1834506920814120834f202e448488a947b224e41bc2408d78869f0a440a486cf068626f41ce87d90ff60bbc188910684830d0c1a2844a8463009c01885870436008400c80850b1600ac1a18581068a0a3c0fb8231069e239c47788d7040a09041ec82c9089743341ce90ce87b30d0c1a29103073a44021a7c031046200842c081f70056162c1478019010a009c1ec894d00ee243405a834e87b300c411880210b0207dc015858b051e009c2c3821b003202141ec80771336247c05a8205014e3e341648f8087b3009c2c3821b0482009c00c80b5040a245c1a7c0a71d4a0b2475442419de60b2477442318042009c2c3821b003202144be97a911c6250c48980b5040a029c753417f837e052428a879b0f4221cca48898f2f4e262c2a281390f1a05744894031868e0d249dc817f05c60f64118898d0482238c0188943069e263c3b4844b2f52260cac792351029112e1a48347277226342a181bf0646052428a85fb13124d9c438886d10b24acc7e684ed131604e4227878d094e056c39c873c869f08c40bf82e307b20d241a393b9131a0904018833302920d3c277958b04cd0d3e0bf82e304620524bd3898b0482112c1ec8349068e4ee44c68031004216040fb834300320d144c180851312113c7768f271e3601642dd8351069e373476f4031af3a261c0188259132100c647188cb02921b3c28a87670c7611444c7948d28aa21c4436887307a6214c41f87a1110600c44c4445191c618ec3b38543037e0c8c0a497a7131604e4225943b01d20dc43cd8983107e1e343be843b0d66140443e444b8292145403797a909de2772120c17f05c608c41a48347277226341ec8257128609041318990848321844c381bf02921454120898f2f4e3f8c4c5898302720dc49b5884310b217ac25242418ece19049b195bb10da21e495988131b260894978423182fe0ba411886b511be218446f825712da0d141a48ddf12e2237c0df81490a2a24fc12089750ed258e44b485fb12b1090646f81490d821df44b483450692377c4b8896d06e20d1c9dc897327a225ac1e991be846305241ec817f05d206fc225824108a210d406f81490d820d141a48ddf0a2a008400c897104b225dc11887670f32229433085d10f7e01bc04280e90efa1e844ba887329191efe0f482008f33052428a8875108e49dc9b589750efa25a2120c44b02921b041ec817f05d25964120477d8eea13bcb024241927e052419181bf06920d1c9dc83451bbe28643208971027209044b987990c8206fc19187a70fda1cf64bd823e8483056c0d087a704ba1fb40f0824088970f640bf82e908960d1c1a286b5127e25b4b2d83450692377c4b88139068e4ee450c81490e7a06a412e81e106920d1c9dc8973037e0c8c3be87ef032a1e660af89108efb25ec11d473d868e0d1422246b5829219ee360965888970524bce867a87b305fc17482e302920f64bce844b0192261c33dc45112d9112e0bf82e305d20f64225825711c517ae2278988889705fc17182e907b20524225845184ea07a48ca444b82fe0b8c17483d904ae237a1ecc34702920d141eb86c107b2596449f88df01965a8c4b643d9818205240138587068a0d1c06380c9127e254cbc482750342112c3a593a287af0d141a38943018e032c47196a3130d097636082dc82cb2444170891282930f5c1ec81650292245a0b2c3d702ca1d8412e81490a2a11444d1899d263226e443889a710b20b9c33d850488a30f5c1ecc2ed02ff04743b880890e0e009c2c38337032e085c185416582fe05241eb89ab02ca04743b882e705d60cdc4c78975032e5712192c1c9066d09960f48dfe82ff0d141a482650ede0c940bf84e921ed0c961a2834904ca377c12e83d727a20c920bfc345069209946ef825d07ae05fc29e832585ce26120bfc25d02fe0f644e9417f80420064042832504ba00ac1a1817f08a227b44798077025617ac7a581211d9505fe13280210032021419283450692377ca0983d70056548c0bf812b0bd6048435a8a25120e14a403b8eca8d6b0d0c1a285d52cca11ec819432587b20c922f5c02b003204ac2f5426587b20994192c25d124627b4015801902560484bd6426584ba27b4910825d02920d1c1a4899d277227c212ec26504ba0d0c1a383492326475c192847b23c2476c38f90ab22d208ac8ef432586860d1c1a491930902475a132c26528260524416826528921ad412e83250f321cf43df871f07a61df449847bf905a5124493825d0e7a1c7c3bec0af0f7d1cf61a1834725451ad64d383d313410c96192802707f2006441694a104ba02dc35a851506860d1c73587070ef2512439297930e7a0f4c22788f713f602a427495cb13ad1cf6013858711fe1cf405482171f5a0c7c0444325905a097428f85332f25099612e82650a3e1df4192426584ba05241eb8515068e0d2413293b913561d842a9886f0f6e23ac48b815b037621441ff944090a30d241a393b90292245c0dd88eb02b61c141eb87610a2a154c437883b0f6e0d241a393b9122e0fe40108343003251f4b0880af1f22104c112818084cb0f5c416944910a2) (ReplayFast.packedGroup 6 0x17ac0c284508bd7065c2c68029004a0c8c2ae84eb2aca471a228c91d13c620144d9426f8b02426c12c81dd03b62f340cb819b039a4494137874b061a17aca5c89d511da24744f189b3030a11422f5c0170af649022c5c1a904a5161e0e1909882ff10f412b843d289a09642bd858903b605fa2c0c0dd0ca24492252c61d0cb91146053907a887b009400b890b08a202d457984a5087914560538fa6887b07742c4962f0a2a10f44a4457984c618ca228c45103b65cdc2288fa68ad73ce47d345458e0a1c9228ac505128211440ee802503b2005c12f88d5121602d40538f8305923e82282c1dd03b20b6416b85018e820222228c1dd08a224f4b0782bc88a311444a283171215061e0b78186894b2554299852f129e4f444ae445183ba076c98e443d928a242c18993d127b625721eac64b04a50dc63a4874128860c2219dc371107e215421e87392aa509be00b801f010905860f3856d04dd055633a839d0b76168401b833b00aa074c14c82c9137a1f6c3ec87d710521e5440f87f70f92501c03c83571bca09bc31f83d5019205540a581611c7d112e2558e5087b30c2418283d78c2e545a1a8c0190ee617d499a434f8dc21b9c3ad43498ad6206a1a3c5b90b32176a1a2c7510e861bb21a1c6bd0b9d0ce680988c9133226da191d69505df0c8c17783991e490c8e78c82ef87420e9c8c54241891a11dc8d442358912121c23991ac84633e9c8b981752041061e0ee81db0e220c320a4c4fb289d047608e8f090746456a08ec39d07363c4203ac5a106b100c62279042804f1ae436840218a5e4b7200cc01900ea0084018811d029214544ee88611fc65e9c013858706860d1412b821b04c627944d78a15143a281c4b08371040a52e43748240823b00640a4825f023a0b8c03a88611fc61dd42a480310caa08c44cd898304ae589c4a694850df2061a118c01904ae195400c814904be0474171807510c25e9c3ba85490a2a589c11887350df252144c5898707ae04e4b1195528463006412f811d10c200c4118801900ea00c412f811d037e0b8c4308655046a1d9c17780cb030e14149b58849107e1fc4409889b1b264bc4112865e85df218432a8235128e0c44767862527a22542118c9a1030e254a03ac515003200c403a82310382097c08e82e300e625f203ac0750a2a00844ee83450692377c27942318032263c171885680eb05242fd802100e901ce188928c8043006401880270b0e03c4010825704c607fc10d807327a215e42c3817f8c663192039c1490af2161c1a1834718ca18cc215876b0e3e01c6a39802b89e61bca010c083003301cc0fc81ff004200c40a4858b0056006408e82e3037e0ba4038919502fe0a32038c11d0292162c015828f12fa0c4411884ef00e108c60a486cf0a2a0d0c1a287f5228642048a78d47228d05fe0ff814902cb1b0402f401980e607e40a487770032058e12e808983320cda00cc07303fe00841a18345078a0084018802b0b160a3c00c8261029213bc0b2816305c20c844c788e3131202244c8416392ea259c46f896f12ee0c64044c52f26fd00660a4802b003204ac35582c280eb0d141a183c880e700841a28343029217ec1e4405f8ed6017a038c515251a263a010c0310292009c2c38347069201c404482e30042052cbd481e904b209748ca81a1035209a410c82530e961474b9d8089037e01cc4838767062223fca36928880e702240df83232f3a01dc4eb89e500e6151c0648767032a20449d54021811206fc191979d068a0d2403a802111fa05fc28296e31bbe058a0bfc0892f3a26944fd8259143a1d9c74893aa804301d4044979d0042239c4d0825906e250ec4d74021804201d20b1c0c902fe03a2010d79d00420064042825902c60d1447b83711e49058e09c8089037e5e7428a823110aa058c3d0880f06220cd4978872f2aa6281a0b1c089037e5e7428a80e90192281c17781590f6220340b142ef81925e74bcf812113f108c604481bf2f3a1e6c40480e90192281c0b1d4e12f3d01d604481bf06465e741a283491336260c47789d71bbe151c06489db00e6058a038c031068a0d24bd082311bbe01c403a899b11de25344ed8073037a031c2a28163827236aa03ac071068a0d241188ddf058e009c0188587043614540108019010a27740a4833906860d1c03a86e903f646540b18eeb1e363c5478b8ef71db23c8c0e980590b76079c33986050b461e3a0b1c58b006200ac1468291068a058c7988ee71de20d3c4de41638b1600c4015828d052205243678345069216840b182ef0d3a15b43398eed1e4e3b7c02c81e7069f37246d642ef8b4214544ee8345069212041a884f31dda3c9c76f92d900b216ec6e6811c82c722ac45992390fa6366476989bd1db501d61a283430042006404294b880e301c446b8077129901c603880210032021403a8077004e00c42c3821b11ce08140b1423b8e961c920b1c1fb06860d14a0f911a80eb01c40f0814b02aa0d141a482311bbe00c4bd0899b11de276c063854500e606543f78205047501ce0ae891e80e3052c0aa814904620d141a48ddf058e009c018858704365e8428a8021003202144ee858b00564654146829100ea01dc0388073133625344ed854504021ba40b189d9040a09061a183450692448488a8481224d058e06388cf02921b3c19c85d10bee)))) (q (q (ReplayFast.packedGroup 6 0x39b420194011b0d1036739840c926f103474584011cd910362a5854f256a488c49b8e4f081a35da49bc4070812365a49ac5490a9624d45a38b370a4e2d4a49ac5490a9653c417b8cf89267136498c493188de1a0c3808724925f0cb42a4876f0e0e23ba1b8c539272502261b8965705b61cfc044492d8cda575a495c62b0c62237a494c4db09ca2e9a493c109057604ba450c5a50086120474f46578b42124c2038787114104fe32b813f097924960b787111cae0c24b968923a5064ee2067c7cb019d247e10280c70fde204411f87312755247611f873727bd246e1c994b892331e8c07349178e0a55ba48ac6bf0de1244e82b8f5b2061244629890fa921f04dc09c85dc921b17e4100490b80d25432483c16f0e22526c2368308920b029c9c1490382de4faa480c0db005923fe18f93da91fb1a0cacd8f4e8caf12eca2786c3051502e604a804d083202e42d7860d0af10de632b837891f71c1439148f9812202f247bd49b2a9a4ee247ad48127963f42479c1bb2e69227605880f68cbf1894af5889d0cbd23c60de807726b643c22efc04f297d1776aac89bc8acf177c2b385dc91df17148d948ed83f6094a00cc0192ead03ae00c80ea91d70064b7f48e980325a72473c0192a951c3600c870c91cb0064b05416d803205b2471c01920a117be00c85ee8bc300642f048e180324ab246fc01926bd236e00c93bc91af0064a4448d580325bda469c0191cb5234600c8d9a919f006451648cd80325a0a465c0192d35232600c8e82918f00649db48c18032525a45ec019290521fe00c928a90cf0064974486180324d0a42bc0192635214600c929090870064967482d80324992414c0192501206e00c92a6901b006491847fb803248ca016c0190059163e00c858e8fef1754a4f47f59cee046a3f8c52517f51f6628c91c68faf13d41e6402183760082120c48904811f260e0971c8f7f01acb9747998b321a523cac5a9207914562c6851488a31634228478f8ed25b2225cc5c909711e2634597128e7b1c14afc472f8b4a2e4235ac5991b4118fe3bb833684ef04f413b446782d2119a2c0c6bb2455036600c823900e603621d6c6410759145636296788a0b1a0c71844518d8a49d217bc5331d6d09be2488eba84d7034c3ee417f85da0b8c4c9402982fe07740ed931d04d624540398205005109ae28281dd03b64c740398239004a005c13582f70d6a239405a9199040a099c7c7862f04dd0bde17b93d115e609ac0ee81db263a15ec2c48515132e11442bc91988a2b076c65f80730af6162410283190af24442135c33304be14140ee81db263a01cc012801704d62392282c50501be009400b80b50a2915063b793f884d702d4102826a8a0b0c640ee81db263a141422889968a0b4b6417bc2f700e6009400b820502fe150410f82210a0a02d47d3450584c607740ed931d122a01cc0ee81db263a26b431e85048a8305fc844450584be4ed44cb417f83ba076c98e817e887b1c1496a42f783ba076c98e843d1352141417b89968a0b07740ed931d00e6009400b825f016a239465f82f904c226b221ec43d03b65a4a21ec43d00520c4469d89188053076c83581dd21fe00a400b82952d96243a21ec1dd03b64c740398025002e02d465f82f704d624cc46882f9126e10f40bfd6fd02fd10f60ed91991f1e18bc055892085f318f43b2942725a509ae0ee81db063243fc7c780a711d21414470826b2dfa236a17bc1dd03b64c74228910884df02bc47841c7840a44220c3c7750ac505fe0bf8315064224520bfc9650632243a060c7650c764d54a47407382fe10f40c3825704aa23a412c890500e618fc47240738b0223d431d8769038e15040ee81d9062201cc9ed8ecf0a3e187406088e12bc6133c47d40c184de03045aa9124859b1d2c393426f864e07740ec81db2272442416690d6830f061c0bf843d0b02096412a89c904de26ea167d10904424222137c0df004a076c00b826f0c3a51aa137c0c90c761d949d68918830f05fc21e818704de0b3c0e2858127b6147c17b80c1224a18d43a1874b1d9e187439342f7838a1da49ed9381251a131417b94a9014e2492167c311030d09be1788333059e096413780c90ed2076cb9b9382830f05fc21e81870c7e09644d642cf8b02096450241878ed207142c082cf27b64e0494684c505ee267c0c389fd0a4a249217bc80f1106204442387a30a3e18ec83d90fd21324f5c94c8e470cc21034037836f0ba20f344e842cf8b0218fc4cf81db059e50c4112822b20e10b3e0ed8223045241c20bfc17f087a160450082591452095412b89c512020b3c188863f13510b3e0e1863b03b641ec66d8ece859b0bdc17c82cd059e4b6a368c76d2d891ae683f829720011ad647488e506262342302c6b51442181449946b58d6a24bc29089288d6b14942978a0c8c0b14a4508417f887a095c0bf445186220c7c48a426f93920c444d6417f8ede10f40bf826f08a2181231fc1dd03b60c1418381a30e964492302c017004a02d42c0858d0052076429e8bcd2e82065c27492f52cee471c2f5c3bf040111460bf843d04de11441de974088a309bc2c0858d0052009400b80b50a7a471c2b1855f032e13a497a967684df09642bd8583002e09bc2e885fd03fe09549208bcd002e009405a8581213607740ed81970336449431a874b061a) (q (ReplayFast.packedGroup 6 0x186497688f707ed27b6595831f192127ae3a587950e4927a60a381b093cb45941d48f0a93c716dc4eb49e1a2e60fec8b449dda2c23c341ce915493b7237c2a449d98e3219fa4ebc5971c952756b1988c693a72e1c1768b9e93a31d6c2c749cf9bfe06124e6c54b03ed272e72686f30b5a237a4e4c1090059271e07980ed036127164e28121024628d24e2ca67023e290a2cfc59f1efa164c7bd459f8b32167c7f949c38e1a1ea24ddd6470235084613f8211005926e6bbb811a936f05b428c497f800615220bfc17f139a0b9c4bf49b3855a0ac485b49b181fa42b24d7cca905c6312a22dc25d05ba16fc2fe43df8b46350a006c4a309fe494442583df001a116a4d6cbd705c62ee24d5c7fb097926a63aa87470de1269e3ad828a8f5318541fb408d81fa05d401c808d0f52049a4d2c6730c05268e949938b1d292686115899f84523faa4cec2ad052a40720b5c16b02cf059c016499b813a0fd24cccf972be5265eb968e56932b230407b484f9cae0db23fcc4851e8d022613a80888dff1bfc0dd84e51f7e21b442f815f0a0621bc3db87fd05fa516ca61884f0ff20b9c08049938762112a4c8c76f0a7a15824c7c5a52b55036606c8252931b090cb96498b80ce018c0d84989875235c24c3c03902ea49a24c2c0f50361260e18081b092fb3f4423649778b424d2a094c047025125d61738c3e92e725cc4ba9055092640b24bac47b08fa40d24b9d6b320b925c6383872492df026c0d8496d8d821bba485c6bf09da1bd20a8c151121523be0a888ee925b0544496434f82a20d3a4b5c151276125a60a897648a230544288496782a25caa4b2c1512ef10b460a882d092c70544ad4496182a2496a422c151108925660a896d2929f0544acf494782a22d3a340c1510d01250e0a892cc928305448cb48b582a25982343c1510d0d19fe0a8867e9143054490e487f82a25212094c1510251210e0a8952a8def054437b475b82a250223a9c15110fd043e0a8810e8e8b054460a454f82a24c0a2a6c1511169152e0a892fc8a930544421447182a2498a1edc151247d0dde0a8924286ab05443ad41b182a206c20fec8df0de106b60a881d90e261c6431592fd0b1d067e3ba84eb2b5905460a88e7f260a1b3c0cf83db07863a146c78e59035a11c46a38dd8833f054472a8e7e82a3067c0a884a31cf6067c0a881ad073211c47f48eb123d23a3c7118daf0cea13541bb419f833e3a140d683a506aa37644b581ac833f0f6c2a783bb1cb105462a4854d1a5a13141ed87450ea61bd40fe81ad0732152c0cf81511d0239b46fb945112ca49f47458d870efe205c6f3454b8a9215342a78d091a1d067e2a4854d033e34b21aac1ad0696258c23a8946833f152c0d68399098a0f6c3a287531142067c35586ed03fa0d520cfc4c5035a0d2c3a2875312c611d46b78fe91b62067c37a48a188e215242a689610e9b136c6084355835a3a3c6fb85a124fa49ec1aa454b87a615342a585491a52136c68a41ad87b605447408e45009222243a688a11c89067e0cf85490a9a137426d85fb19c5067e3a2819f066e11c40d6854d0ea6301c65582bb05c60b6c62648a182a23a04a7e8ddc87b7355445083db0e8a1d4c4ac930491431d4c3a283db0de215242a6894e911f19cc45043db82ae39fc4b383f91bb2055c4a1888f12820f6c722488f806a11c402785b124820e5c73f8c471d0a223c4b4494382ae25b473f8dd908e225049828e851b5e1b3c447894292db15242a6839709e639fa4b5c4711ae125a66bd940292cf054474085490a9614fa4b2c1511d02152c2a7943292c735bc4b18e531b7611d47588e9692c735bc24684771cc6369a4b0c4710a92153460584cf180d02b626d80ac92bf133c645495d884654a23eac675059254c43ea8d5e92b717a42c749598dde1bc42a4854d0bf613ca3a6c74d0e8a1c8a4abc57f0d610bd617a89bc92a717ec696494d80460862238c47112ae256c238c753035a253416e895903f611c24a6c953129925664a68753035a078416e895312b2256e15782a71c7525664a989579bda0aac6e34953a44e386c6e182931b8d0236928884b0119254601a8d78929b253415682a71b4925366cf82a91b8d25261648100928b17041ca440d8b4a0ab4206493585c230da151c5a3054635b2206cd632b55069e2cb804106b5054649a815108e207843a981ad05ba10340d385490a9a13d43558945025a0b8457b8dae881b10344a881a70e8a15240cf854b129910360a887450ea61bd20a8c93503fe103435586e9025a05446ad814f1b6910364a481a7081a0fe42a4854d12a2254c6968e491bc20bac4aacdad0b4a4f24ad54953928224d24a8c1a70a9239820a8c15102ae34fa0a8c1511aa9253e6968e7e929b0bb419b8f589293103428f874d0e8a252439341a78a3e1d343a281a70e4d0f6e74283db08e1251e7f48e7a834f24d47f48e7b081a18ac3a681a708fe11ec4a380231b5e04241848219129238b46e5821d1c1125262128ddc928f11fc4a396ab1b5d251e23d8e44928b15242a58c0b181214945724943807e500a4a0c6e9260924fe0098023025d24f60fd82dc927721cc3d097aa927358c465082eb17a124d628f874d0e8a1c92206c40d0a9624d41d7c9390a5e0eba49ccb350a422cc249bc5850aee18ca206c40d1cda0fec7228937081a) (ReplayFast.packedGroup 6 0x1c644b486328423076c10841ad8c6206b2158c2b10fa927561578950920b0c7c48248ed86363a42468c66513a9227632888ec819b033444e47f78ebe1fda385c6cb11a10a8638582a09f230134aba413d827a4e924b8c77112e10dc63b7837092671d8449947098086521a25cc0690971119e38484669f1f141c20a857507ea008c7c6c57708dd3e06040807d1efb00a40164f778c5a18a47b4c0290b1d152e0f0854a9d930cfc7644f61836e46324efc9df2b413d7618f906885a30cbc1684f55862e4eca45ed62111793d2e20d89c30fb1280e1fc8a029e734adc8fc4da7890e369a57bcf3915ee5d3279cd1af236a125c8174e959cae3a526d3c48d1b4d3cc68bc915509324082793c95523393b663428ed89e2f0574a2d480d85b658844064dcd9b9a076416b4f13a3b63f5c1ff919e9a1311fc68491ac9e231a3cacd92929e170b5c16e81dd145d236eb1088da9e130bac65949e78d0e12fa4efc9df13cd315e62b95be926b24d45ddc2e305d22eea780c2e9176530fe61f82e3191d3bde00c86f09deb04440d842a184fa0c1a14dc29b20464234150913c9de73e548fa4cb589a632d2778c4d316993bb604d821a99c74c44671932d12e53bae7a0919f075247f2774c6bf2ec52186316876d10c2206ca084ee789f639f2772cf41029e411a37fc5250dfd37b63b681e1001207646f64cbf997e0d5276fce7d1da53b6e3b687269db31a0c08b4ed391be361c3898354813b02741f84ecd8cfe2dca765c2752c5d3b0e3828354859b1db4368862f0599387670e8a009d8345dc7d3840b22a93aee78691710742458275bc35d0791387647086bd00bd152e004854a86a3387435483509d6323bc6ab4eaf8e7e1d2c3374eab98c20c6458a4ea987463b7228bc16d0a2d3a9e10f8ef49d4b3de411190769d4708a410e8f98811b11fc0464e05a9ba38122a7c023013a153a74fc31915b92c0e188831f16053a6603d95b3043a022a74bc46d06713a46188831f15b53a3e8868fad043e423a745ca2103610d0e1dc83429c0b37146b9821f1c093a160b6899a82a338bc95892c902a13a0e1ed812a93d33ed410f91168a9f153c4f44e81992e4cc467c4d01875e340467c8529166d0ebebb683ae9cff2354b7a46818d024eec2c74e7b8d8e173a73bc58f18d31b1c6344e73a6923dca737c5af29d539b619681b09cd700a400c87229cb708ac72d8221221d20963b6866f0e962092722cee51c8a3c02718ce31044208ac88448c58e822312703ce0719f9398e110822d1f35398637794bd0de905260a484f89cb741cc83c4e5987b6583272acfdb216a08a48bb49a19eee26847d54e539ee6393e1158fa69c9702740b683f69c9347248d1839b2405391610e8f129c7f0abc6b844cd899a4c3a413c827226538ee896821d22ed38c692390709c5b02cc0164e238b3a124c7d748bf855e22fa70dcefb04423b7270bc6170429382630b8354933f460c4cf90c2844f3dec113907893070cbc0a2898324e537f62df86cc9bef49cc5df4ded83e237826f3c215042615f4b25468d8d1a0afa6f0c6290c5a206c69f4c438d7e051a3d7c7af05c60bb46214b7d96fa3a626eec3bd085527be4f789b393660abc8264dd9837a29226e6ca2f05b5372e02791349b8f46949cd902a9b8710cc29b92bc9b7713946054db585ce0bac5dd49bb93760bacba84db1aa365d147e54daf8b4e18ca6d5c8f70851369e57b905c9b4b012c47c4d9f8ea21d0c3784d9b8d96232a387c70b0e1e23aa6ccd76124e5365e2e093ba9b1f1d540d584c09aff1d246bf4d8791be1bb26b6c76d1ada0d522e5c5cb0dde1b040fb4d7f8c3628ba388c7112acd35ee0a281b09aef1ddc4854d6f8c6218ac5174a21803628820a8c151072935b647783930d8621826b4c68725e90f9e1f387dc9acb18bc05d4d63a8a6499a6afc4b109e9356e0538aec92db1ddc4b64d5782a20e4a6aad5c108d1350e6b48a6c9a7f28bc1aa4d2982a20e3a68ac76b10fd343e262968c827f4a0c09f4ab189b62ac2684c49512e5338e4b98499262124d649a8bda99b7182c385858e997f5044363858e99570b9c5dd4ca1a62e13ea558c4c9156131a61c185ce989725d4677413b864e032409d4c4980ee323a61bc0192ba1305690386d524052fee28392bc97733f0436a8fbc9723120c24c8fe4821f043c97a4b879eba3da42408f6096fb3124ab44b4f99620b8c6284b35955e13945554af7891e124424591ba947b23bc1c84a31946240cc766839d207528c651883a907363b0a518cec1074640a2517c6c90d8a163a516c16d0a3528ae258933c8c2b18541aa4a299f863ed41cd8fd8944f1b341aa4a258c1e163a511c2af1a8d2886011814692bf257c6474a1f9fa213e250ecb1d063231a250dca1b23121b5c8c04a1b8daa1b6c8c24a1985c62df250bca1722b60e7c8a94a1787320e948b24a15a2aa45d41cd91609427385c0934a11ab9244aa507c7010b1d283646f86ee941702bc0558a3c93cb029c587411d823a27948a94a098fba4f2ca5c42718daa16541384a078e4a1d242e7881a940b0f2425983ce940749649514a0193ee1d2402f49ff813a383a05ac091016927f60f080090eb60b4c4b4858e93f712ac4fcd6630a7d27864f0915493ef1aac4fac76b0e4527ce3a4873f0ddd27c62b685d893df26cc80048f78126))) (q (ReplayFast.packedGroup 6 0x46f26f1d217236e12049064d019bc63c6c23e8f22846b08d468084932319340611a8f9723690bde1d782f71a012d4e3a091be860b395c1b6830484835e5412091bb08ea483a182c307060a1a2cacd45279a02149c2998b52a39f47b49008481233d473623e919aa37f1d243a88cbea31346245f851afa35e0db28d9c42b087e471a8d7ce57252546b619496d6a35302a407251a7a4aa26f28ccc03d1ee5465e3a487510eaa32fa4cdc60d133539b6736828aa31b11f48d3484f909e53ba8c4cb6915ca3034605891114cd3cbe24990b685670acc85b82b720013c1e77a92729b83046c1768bd298372d841758b9297230a4c1538dc0804f306c013494d9e0e4cac829848120651c365a380a715550c0e30b8303129a211228ec70d0a392e1e5c38b911e5e3f028c0c1a3035e3ac258bd5d51f6a3f746db8f5e96072c0c58b8b1085cb046c5ea82e5176d459e40d87229e570d347954c3d987a32141728cd292df025c4b751659c861f9c6ea515b844240628a7d21b228f0054aa84a0b9416473a883c6bf2b2d355e00a8d6898470b9c6114171872605c46ab4f01896244020b8c01b02e1178e2f18200859b14f416645e38cd6178a4e1cf4709023cf22f1c5f70bc524368f884832095178e4e185e304b232cc88345e384c224342fc89c31e0224e45be95811fa213dc7e885e30bda17e43bc866924ba0c8c0cc819b2d863ff43ee9111a6163192780c9c3085a09646594d91885a32ceb968c649387098c05d890d1e02178c2f68779005214f4214809513861c9a629cd9118a60b8c6594f018bda17e4051877922222ec432380290a7a10a42af83e509ee238c65f4511895a1442615c0c712092ece5d98f0105c230aa8a2d1450ded24364868200a28b00a43218645186d450e1bf838709e527964f28a8a9c3b00a470e4e4d80ee071499487c89c8b5cb42154e1b9c36391206dc14301b50ff68aa916907fa45da486c5f712191a3634680a4871358c472640db81b60e22704d4df1c1238a289cd1e7191d44ce1768a9aa187029c77cd1672df13936aed8c9292bf33841768c88921b08044af890d0cd613ec703d1f9218642ba661d6a91c1d2eee4ec871311de3dda4ebc9d705d60ba466146d18c8e1b424ebc11b05da2f6a1a4c3570692275a4afc4c504c244cc70396530de6393477c86bf12be1aac5dd495f92be32d62718cb497773c042718bba9c0f131489983ce9a0b381c26d8d04a26717dc2fc965293cf365c2c788e513cd44b6411801512cd44ae3438468814b0afc05282c4a24f01ac46d4def80220e4a056c0ad1bdd44967788b28a24314fc6b49662a23f137c08d4745a6161d14976511ba23602bc0558a42a2372cc40538a9ca2174f2c8855115884e02ea78ac3ab1e29444632382632a2a49fa107c20f04a51cae328872b01ba447a887c8430b1d443651782dca2173f441c695210b920b726dece152c2e094a3edc5911b7a1f6c055954689730b6425c82d6a18708ac8b850758ca24432413d075104e08ac110910aa0eb41d4861510d81ba094a3d4c0950f51441e33592a28a0312ec28084bca2074bdc0cb92eea2030d5447786cca1ff0044ac850fb945e0b62350c97d29dd0416b0694ff020e04144e3927e8d37013c8e8405186be02cc02845698d4215a434d437781da0dda87bc5ad126e1ac2872c09321c7091cb2e5075a0ea089484650cf919209aa866c6bf1c99431631e971681a30344afb50c1ab4e423415590c4a05f072431f4f5ba15e3f541149170861323242214167860e0c24105816687373f641cd8fc29cab2d1c657831318ed001e00393fe92273d6c489848b286d244e7ad940f1225369e817904f08f6415a57bcda715ed370e8a291410736452a4d0d475238d267e4cf8e55134117766e1842c8947128c2ee501da15a120c80042b3856a0aca1bdc66f253e599a07cc37b01f13c4e2cc8d4f8b72353a204cf1308124072801c4770922400a17bc2f7168d42e68598fd9045a480a84dc49123e5426685c9005090a43125a6c4c9169939561178f709ca73954729822d045e4222840d0ab080a42d283bd0ad090242da839c5a70bca276a837c63d0c762b327dbc4771f6d41ae38c87131a7d3cee1b192568813102479d506986fe0f942c7505da4ae4cf282acf910ac5146638685189aff1d446bf4ef5ae2213d2086c10d1de94146b808a1c9a1331a440d4ce38eaa1d1c37a497399c625cc24b8d08905b1c4c2a5882ca07b1dd4b8f4fa9ac56130a771cfa91dc540ee30883eea06b54cc2c296da9cdb04440868e6d051140c630883f4a05b1dac377502997ca047c5924f999f3254da813c82d0de53b0e3b88ec28c2b58cc33f46118c221852235c50708d540767da8403232527e623689f887ff46841ff91dca02f3994a81864d04d5404e2c088671da53fce01485489fd71d4413597488e9b1aa42a4468189921d32331c6630d013eb67d6972c9fd31dac5064fe78ed61c9269fc32f1a7d3f968b98fd702e6411a7e6d5cd1a590ffe1ff8fd89f7f3f9c0b990569f7b000c4b246fd8ebe4fda180c3010dfa0a3a7dcc4f524e65ccc6ef4faf89ba138c67c4fada8ea49627d4c4c92ebd3e7e35587288ddb1d2439f86ec9f3349eca034bfb885a2fec2194f9788f6482a769c76b1da52d0e5a384cf16853e5631e97189d23232422447d58b5a) (q (ReplayFast.packedGroup 6 0x2bac5768f95158114b627a926504cd110608d96bf2456029c58b43758236275c8b986dd1b810ade93984f4846f08dc15b92f7032e095401481d71e221dc49ba837525960cac49b82bf021253fc7c087e1079e440c2d388c7251e029440d8cc322421c9215bc4411e220dd43b7925d03364dd48c48047056e0f3a220cf1126ea110405d83751e2208dc01490ff29fe223c296928f0c1a5c0c1e7804701d63a12220c1cf01760dd4788823700524e5c87f94ff0a7e223c220824d1c2a373c2d393b901d60f3a220d397251e183471a8e0f078a0df42208d2d12c5223ea7f925a86eb223c49b876f046e4a041ba87250d9b1c1c0524375926e223c27481d725021b342a28f1129fe5c0c9ba823700520dd45638965008e231c82e52819e2253fc11b925b857e09d46e791af81760932447c88f1e22011c8c4cac7046d223e788823703ae24dc014888f06561dc497b82bf032e04248c485a7118e4a3c0fd8e151036440c39280a51fa244828c4c88f046e095405d8f1126ea45a404493e70499223e05d888f0b4e35ea661d27313fa3f42447c0bb1e224dd411b8291126e0e5c1e48b872992330c447505da2d241741004cc3926e532405d853f29fe330c9dc90719b9e0932661d4ff19850ade15b82669f27183cb1793e686070c0c1aa4f3b9e7641d2780c71d0e2e3c044b24f11858a08da37ec15302ae3b1a296c40916f908de0968236856f169c0fd8dbc846f08dc96c89ef046e187408d825525ee462437e8f9303661d8415b852d1e2243145608a4f2be2029c8dc818f05490446145828902224bba7c9c11b09ca1bf2788ca6f12122dc211bc2370b5e3a7e05d8d7b9c2a09325c3c2010ad707a4133424da0e23e4c2b54237926e0e5c30e89ef049a08dc5c38bbe978323b474f8bc0970f15146bd8b868a8b1dbc29c8544970f02ec5c34d7b8ede35ec4b987250e0a0db26bdc5391af508de05d8ae514ce30345ea911b036e1d9c18f82371ae23e925c3d27308d22e1a6bdc0bb06da2e1e5c3811b12722ef6057922a85bf2b946068bf117aa30243b382fe849b2efc08d91b7039e24dc197824d093625cc13381e9177a511c16f81a9021d2ef619791af08da3c441228d7a849b046c8db911f039e02ec49b853f177a5a64197927324b613d408792f518c60934a2b4bbd81762ef47e8846d24b549ee0558a34977b18740f48bbc84a30944afb412f809635f40975275867213d4a238bbe9d473a8c747526983d22efa932cbbf24c707a47e8525b9a5a13d4860811b236e24e4b5f80ab1b1124ee88f893a9f2708a410e8f92a0e33dcc8388223211149564de918aa36307e40fd91b0a493419c4de90a49173120445c524798ae4d7432c5243a48a13d27f8c741232d3f866e68bbe9eaf5df415582af21113af675a811a9a672d6c2958d329d6b5b3436b86db2409336e2f98b578b5e0f3a291c5310a462d5a60dccdb06152ef649c8c1b2d7d2d7e5af90c5177934066808f569d5b3ab475a84811d793eee99f81f69ef307dc100488f98ae2df477c92310a623de47dd8ff1111e3f8291fca2f11a548ce3a880d8a46329d40548ef893a307ec7e849cd939a08042f488d113a1306e08d91730ebe48ac9fb82ed183548ae1768adca2e70bb45ee5169879242fea8882009a13198c6848fb3197d0d861b08f3c8b0f45cc8bc916922de11f427f8586a03f110c2228743203d403695f933d04a5400e80190bf08f240320d7c1af0eb21f72911c37f0c9a110a8b1c37f088544963ee84450c9a0e4a778d163092e11f48214b279de244942678b26a44323243ee4d439a8600e601c803f1ee5350e800803b1ebd08c66a18230a42740048568485216d48268b191ed090a411a8b1d04d23e611fc9005057a0ae484c2429208a14747d48fd847d23d5427e50b916322b13c8e00a95948e5f3c8c39790a30b2a427a90ec5972a1524064808448a2bf457c8aa848122dd258e73e8962865b0cb4143416d82da1472793cf27215d0f9e016890107cd461684481791ee53a1674281329a53492c69451518ede4e4a89ecadd05c62b6282cd02b20920ea476349a1876e268280fc19b0ac5248e49182889b77231c69f4d4382ee05e47af4bf78e261c644a0429f9a8629a214ec29f230a416414e9150975f0b9c56c493b9b76046a2a9c2e7175d0ade5fb86fc854b24ec2a9429f853e0adc152913c853f407c14f9022a2db342465f4bf797f243145b246fd82362dbc5758c1d17ee1bf4536515fa2da457a6c3c7751b0d486e0cd9040a0bb41741e445279f7a1c748cb43af8c2a1ac217bc3af0a4e0bda685c4ab08d9161e6858aa9195a161c68f5217ad22485c1d283ab1e31485e8d083a71e853bc62718ef0a37f46fc1aa490181ae2402907d4b50ad148360318448a3d348148d283a91e8d479e0e286dca3c7112406b970284771d0c11d51e1a96a0a8a74ace95252547763a185ce89371d0424d4df39be639a28ebc3871cf546068cb84be9d631e248c08eb10a16251a233c467050d45b68b68fb0a3a31c5c4b288ef0ca546fe2a58652a37b16fc4b251bba34247bc2409204a36f0bb45ea51b5a3ea47ec249919ca357206c392518d96922c545218587167944c65728bf10a5630227cbc7052efd3c8e39785a30b3246f2684c74b1a113c6e34392f8848344c478d4235846a090278dd1ab08fa) (ReplayFast.packedGroup 6 0x3804376892b13e93b3e31e8ecea59f18cc30690cea59b24bc58c52c9a1e63d143ab90b4a413109421187289de3024c5f64cf7a00240dc8248cf71d8d32ee644831f16492c661c884e907291e1658c8cba8b8b17143c24d339de248220a3d0b7240e08b47ee406980d2051a62fc3a31f8509ee011827b1b9d148e2918d32960b317c58283111625317e18c831f18bd4b0627a96ad09f5043e257810ea57f48e495bc5b903cd4ab64b2853f095a598a610c22d21e51226b968c2088e711cc24491f2a54f1c1c94bc76f0e453ede7ef8fb6a52723bc1c95291ae522dca289c513212d4a3617b9280a5175c449395281a3fa3d048e28cf7216149d603583b7040122de45b88e4a4cb0ef48f2525b8d5618c48c0524783b201ac01651dda3923d1485a8cf7240544be8978221216d475e2d896368c0b181471682f6983700a460d51d18ca63fca8cbc5a704ae179c46889da92af15cc4ab51898e0a57028c0c02910363f9a8b1cb2926622c3a65dccbb163544867f884c2a2270e7481b5107a42e5314191450f86360c84587409d8a1e0272854ce5104a641d4b4247878b421e1a18ac315178142562bf85770bfa3de2731ce5104012c060eb91aa844f2c047318226a0bb16bc70a4e639cc62c027fac63d11e5396e8598e5b24050c060d8810d06013f961f2826a8a4715442918d029f7706fc0de8a909f5317241ca413fa89e04fa5a8c4cf16a13d2e58185869a9f3dcc7ee82b91ebd1cbe3978d4e934f390c6b88dd4865b0cb44d349e993d2425a788d1472c19353e07c894d1a9e403a783c6c912b11ae64ce86b89ddb25a48df4e5f9cbe3eea76fc01911be256276bc1a11e9d3a2e2a581f684371d048ee409784363bb404b8e8a9d873ad47ab811a9d4b48ac08d4de3928a0f1a120c2411bc53a8e2779498939719ac4e547ab81fa11fc3d54e978bf61bca6f0c1fb03f20f3a3ecd4ff0fb128661978de0935f28644d74913898a244a180c09b06013a3e32691d69d0b1dd4883420f86563b0a06ac0d5041d227606e889c84a3184c12849c983ba2722512c1db144939ae3b58ede95ef2bdcbb84db18aee36c2504c397141127ee27489fa9c4706dc9d44379867a0de26f0c76d1bc127ae3a189ea93fb07744fe48e98b5a23a26dac76b1cd521162038e22906f20dc7d84375814e0392181d0e306050b9611b884506be2b1c17242f9aa220f32172c237108a0d7c21282e5066e0dd496582551a120be46314d0992e24f9a1bac237108a105c1af833704ce495c30e974108820be45868374985f3d3c6e7484585ca08dc61782c5057e04244228c2f058a099c1988105046e0cdc1728c2f0856183413382c5057e00a456394ff01020f3c2d385e903f631a411d960704fa373c891825303463d2a634c5a712b530be19b82e5046e5d041fc8c2f127604b44f74c2fa36a430479348458c5618c44224b93a7161c141f58dce906f444c10f909485f3110449d42e5846e109c19b802905ca4b2c12a82f9058a0afc31586310ee214ec97b94ff06da06643f091810d9b34b4631452d8db61b5c7fa822921950be61728255066e08dc965832b0842109c01482f9010207fc0fc862b0c621dc497b8441025a24ec0cc811b221a34246318c691d2e3e4a220c9ef106e420a17cc2e504aa0cdc11b92cb0842109c30e8029079e169c0fd862b25ee04b40cc89ef221a046c49d8c63040655ecabc89bb05f236d2172c2e5088202045634441866e08dc21082e5057e099c198842700520f3c2d385e90c561c742c7875b048e0932172c2370a7a08dc2138421072e0b940ff812d13de1102172c267066208dc210833700520f3c2d385e90a5a183c123858f0e3a1c5c3ad86871a7e04b4841927505c914b6213824c866f08dc31883370ede14f4392849b179a0664315852d11a6162e38086cc84f309e451782dd10ce162a50cc2ed185d240650c8b9287030e0448048e5a33e1f9c8584337805208dc29688e504aa0cda4e6c7e104990cde16282bf02120cac31586310ee2211420d871709ea2b1c87f83370e16011c4e64845a5ee06643b8832b12e208ec24d88d31089346e7518ea51d1d330e1888b0691cb239429691472c1a0b12472c23709ea099c9228cc30a5a00a416282bf158e498ca7f835f238e10ac3068e850b4e17a41db88e51a363ea2742c52d158e0b1402394ff0402384c1264d1b909e183cb034cc389ea099c922851f098a18749318b0d1df229d462b8659248e029c9bf831f0dba1744aea8ca898d30b9c5bb8c51189e5c6c53c4b5f9a363b5a58bd0ef2ac2471257fc2430499250e195823b12e21dc44a14587a2aa1f9c844452d8a5a4b6411b8587077a0efc21085af0a5a00a4100826703da1dbc8d545878a5a13a411b861d005214f45e6863104761dbc2a2819b033a1c94895812d0e0e206c4b990a915fe107c8b1858695ff10ac976826713af07b4129452d825a14b2476c0a715d50c5619088ed062a2bfa498d54f035251da447ce13040114b601482370a5a275c27a832b04aa27bc44791472c7a18c424d877125ee3b0c39289310332206c26185e90b9a31a2447c4c50c3a223c118c2311fc9275e4f7852d046e106c27a833702360cac262861d0052095444782e7036a14ec31586310e3a465c8e88f0716be36d219bd38906fa066c2218743066d258e6b89154911f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53741238f930d0a33fe0d68200913b07ec33581d70bf607fc2d396171c2a45347e891a11a0a22748068cff078e42bc8949401043e3f52682d1a10cd617ec2d38e151cba44bc2fd825f127217ec68281fb229a3f443358daf126e169c8d08e1504ee4bd48de95e523c30bdc8fa51bd8e3e4d9c63151a183f645342fd83bd234224e47a5c2911bfe3d2a8d0cfd125b213d28a6c66b0bf6169c70a914c944f1dbc2748a26a29b2df412f91aea25f02ec6828c629cbb4b2cae78266972b1dac76f8fe8952f097c1308cd1152e4b646678255141644bc72e8b94a25f2c8496c8ccf0a5e3322854c937251e231c1355079854e1f9a7bdcf7b20f2088c7b350558c62206c65f46538c12194a25ec4bf097a17241c846ad8d5a49027ddd12f240d3a3601a803f1d8d323e242935a92fb25f43b08763191d25f6677876919251bbe0e293c51f7506be0d790b30b2e425a0d7c5990b4a468206bc64d08861f740cd85c101ae17240d786ef2446193422183870b821724bb546ef8eea0d5437787150ac5035e92b897d1d1a19343ee80d708860e1c1c5826b244641548548a8122994596a5697aaa29b15cc1b5842ca153193492b826b0fba066c85492f704cd42a632692570886488c1c387dd01ae3a344be862f20ab49e42788fc19f9e318a7dbca61014e2b7a780d45905893a36326826b0fba495c0cd8e8d0aca4b2c1334e8d8c9a110c1c3922309ed25f6326857d2e5a25f273cc26f20ad390e02280f12af938de03082631501248e14a914c88cf4a0c49193b908cd317e7598c5f1fb1388690b8f01297136a62d38fff237a17f26a4c2292ba535160148fb699c7152c7e04b9185d22f824d4d27313fa3f42032ce5120ea019485447fb8ff644824d3d33d05b105060a082d68df75c6c605432ba82e2d542a441a58e821d243a891b6825f04bc74681a50656390c2408d511cf106966ea812f1d1a028c19581a51c420cac721804323c2547a195c12f065626a49a78da886571d1c0ce832b0df649743a3819d077e415237dc32b296204bc3a3869b077e328234dc1ab0eaa39f46969653076a1302195c00903c208040d58747033a1d549a78e7d24ba1a6c9578d2c825f0024a6f812f0b521bec9a786e91c8637542d289a705222e4406f826303fe338c1cb87570655338e0d587550bfa13dc2e08d5109852e4609786fb269e07fc50994ca934f04bc37d86e917211bee73e812f29be37540ff81570657351410e8d48825f4b7c1cb832f001207840ce832b0402020ca65812f1cfa338c2b28b910522315c71b86fb09b6269a71bc1ab0eaa354425f4b91865e0cac5df412f8012078496f82010106532c32a8397065e489ca5e8e431baa010c8b28291172204bc71b83f92e8545966d19164a5bf00240f0820117ef012cacc46fb8e8e06743aa94bd29fa398473e85611a590d6e37d826d2815049e0bb84950082049c96f835a8ccb16b43328bf6a7132aac9ed8a8e84a3110c1288444a70b090c1005383a06e12148e5537d81060f3a967d1750daa45e27c5c263259d3e0e7c5822d04563e0a7c5d0df04523e2a769d7591da54d2e306934aa67305ac977402189b64ce401053738b1e219c06a43438e960d0c9714a21944225ba853c777214d225e33988968bdf1aac2f78a00a65705949958d14a6d723ac4f95367858a0afc0259252a6c716b4507834ea3c72664a9f92169aaf478c7344b539aae208a25dcb530975283e3058a0ea6c3008c009820b01b14d7e2d8950e92ef12644bb47bf8f7e3942352c5a90d491a562d180350d294d6e0199355857235e29a9c04900c20ed4042534b8b5e105c319485d8b5e52ea253c1230fcd021e42e8195010e129a8a7c377229d4d26360902c930b03bc4c2534388324982887c5a9221d46de1aa834f27e620a2784d1b705d23c228dbd1b7023520b63b5882d1fd14cfe014876b0bce17c48b34fbb81ce5eac7dd49818e8226022f7c0290bdd443e38d87150cfe443a6f7c36506ce15cc6f753378d5613da0f5c1eb04cd0926133824904014cd6014886704cd4cbe08781b0a65b27cc390532b8e061c0447547598ea21d6411d87d516a94ca68858dde9d4f168c15794fb03bd36267538d88a63f06dc0539352a1971b6c36b90caa0170b4c0fb4d03a5ea08d2388c16f0e22402c0d845238a46340a332c76d0b521c4c314866513b2443a98dd5ed06c94c660af93608e9b078400481d90e99310e43f8c42a62f0f4c9bc4a1383f6178a07dc67501f6284a98ac19b17994c46063863d11e14a6628f92108efb1b043be521583c23f4219dc0c925320cec3cd5041a42a0664820530d8c1a5dea6f1cde3079d3ebe7d78cc8a617588416c86850b1d27d613a82188bdf17bc4fa4ef78ed624ac3158ef6a60b098cb4440cfa472033a5dac2e305d22ed2981d1a3232610048cf489f880e227a731d4c51cc54aee95d91f8a46b48d407252fd8b4e276c9b4520d9536029c596497dabee1f72259c97d109d01a625980689f83544490681f68a3712346b843a7832e146a1ccc3a707313ede747886087330e647964ea7ade63edc7e04b5f8ede14f431891aa8f031e045af82291d4d4bce0db80a902f94ba6b768b2ca04701e49798e0a9f7f07040df8bda8c2f185c10b4f63a0463d8c7df5023a0463eac0ba917ea5bb00a43b79166a5b7139c67e4e018052) (ReplayFast.packedGroup 6 0xf0403792b129960f0403785f91acd0f061e08d52833b06744a943c1825e0f041df819d0e8e1d54730869a833b1d1c097819d24ba0ef41df8d66949310546cb47e58b2e1f92097c12f0c3a29240518e051ba904be09780a3176238146f44bb1845e08b46e2412f9baa2ec40978d7304563652524ca491b0538161148e051c7139e634194c89c1712acb614a49825e2ec2523c7150e36152a4e5c5ad1396215c1a74a458956350240ec29929651a7636a8e0a827f04fc74a446b895611aa23fc35910321e0c40e88810d3a15b4975446b88d6008cb014189948628e45238a4d1492062452242a58eca0a92137ce7904de125c23f920a8f0f1e1c03a4ebb8746015c8114ea9a2263b1a71dce3b21693a36825915b200100ce746900100663b72710c15b25dd380692d8f9e9bbb057cb744dbba50a0b122edc5b7073e176a6d8d4bb0ae654126d3c58f103625a43934d979f1e208c00980152069363eba3926705152c662c28b1899ff00a499c4c7f804a4dca634c529263130be36296b68703007c1c04bbb8106405a3a9c12f0ea508563b78214942707fc50940cd8106033206ac64b01a901a61318068972704bc8a7427983ba09e21a4c59306912d5e2628fcc86630cc480945118a2235a2486c40b1219198e6c78662963316346d8438180220e024d0c53b172526163b68bba92b700a48b34105825e0412489c9131b4d059e0148166920f16b48354891a34e501a3a2c3e304d50cde00c924c850b442ca2742158e0a5b02105c0c902be0f4c97987b5107e217c21d8737112103462f9895a80db01a430781db0c620344389806d0ede3b7c96c826681a30cbc318860f03b63fa4036d74100da18c430781db01a23fc427b4117a1663aa485240d180d214f4451876f00da034413394dd048e0d52068c53d130901b6ba0806909de01b4389833680db0cbc307806d270a0852036c76f065e18c4a6e806d082e5cb41e488ef144a0344123868681a318c4a6e876f065e01b420b83c911de107c04f8bcd032e14f4b3b91b30e8901b629e88a300d2099cba0853d00d20cbc483842b07620d7c5e6819b0332228c0ed820b01a200b40f5806c81a314f4ba08b93179a06640cb876f09d213bc31894dd01a204b41428117048e44aa142c069050a1ac419b4907a72a024cb2f922524ae4b341e4432f8a7a1dbc318974129ba01a419784ef09d20ef4451809b0e0e210c51289071bba4e549849147048e35a44ec8973058a3c22483c53d077a026c274972d013e107c48389a0930b1c1c467432f865e5d02467d2b925da44bc6e7432f8a7a1dbc31894dd0c1e076c4f592fd10861c1c6e79271013503de318894110863bda068c02304f630ba034c0d100d2573a068c06901a233fc07b81ff056f1bcc76140f781a233fc03f8ac681a303dc31880d100065374034860f03b6187469d8257272a4f9cb968f9304fa3b2c135858f2dea0adc2e891971b2e17046348fcf18ae196477c87af26ba3aec0bc8fd4856f076c307806904ae3e4c06893e704fa163c00180f72e5a09ac765821700364e5469d94dd19fe187470082b70842149c7108de30f5d0ade70096f51a76004c15b8d2d21ce461a15bcb0d0393315c32c86dd135d034612b860f042e008c06882b701ee01a467f81db1f260a2c19781c918fe3422197c57f1dee2efa15bc0f703b618c473f860f03b6095c10b93e71f26006c01182b7221903de69d80f703b62614467832e930b183c12b8214865f01a467f80f703ae07fc37980831cde095c0fc972d065e26648f1950304d63f440018bbe865f0e24ae287ae81ef01a467f860f03ae36bc70a8b570b5e485c9a2832f01ee38bc0e486f30402095c70988af003607dcae28388865f095c9ca406984ae01a216ad6551631026e95c8f5280d301a4041809b065d0ade89f858f03e20a2a04dc0690c1e085c0ff809b19fe008ca6e876b269251ccb21898480d34f9c383806919fe3f9c16a82b700d2183c10b801b2e5a4e541978dbb212a075c7bc50958c1e085c04d972d26da4e540ed86312dea10ac1d884f522420db47c94dbb9bba36ba68ad09505150cbe27d82d580d2454215bc06922a233fc9ca806927ce25c430782170136571416a9349040207c4b9682b70b5e18c42048938856f183c0ed858f05020ada16ad39500d25cb43078daf1bba4f440ed85a7145e4f9c3838217003657dca6e82d50afe5ca414091d124e6449216ac5a703b6231c5128d150b86287a034c60f03b61c5c38e806927ce3e4c14082d50b4e36ea16ad3950c1e57dc67f8069042e3e4c04d82d519ce4f9c140802300265cb4197914d11120f2438e87170c1e076c477858f0c6214fc4fd95f4a29b4e5430795f719fe01a410b8f9301360b54673871d19410b5619781ff010626140a282d5205a13da4b7cff111be13e2034c60f29ba085c00980691442072c44484f309ea020c25ac5fb22d101a6a6e860f042e008c7c9972d0a3e131467f81db0c3a12d44b28fbd0c6a0a2c2bf9633126e2d7cb51806912de072449a8eef2e9d12d604d871d0c1e076c3a886c7096a41544b781cb255933fe67f80830b5a183c70a80f10e3e095c10b972d225f004c8c34e5da9ba27643428d05848e3e4a67fc5ad0c1e076c67f94dd0e261c64421858f0d0a095c7c94cff9a0a16b4a6e8e1513b233fa682c5ad1c2a)) (q (ReplayFast.packedGroup 6 0x6360c68d851c6608a46eb447f8b4211fa0c9c4eb0eea24520c6cdd7031a384410e8e32831b4e5403480a30c3a1cec2a38543031a064c3998b990dca107c92b8b8b15464b5c6884b9984b24e525c5d2b900d244549c5416185920a540b040a19c5e02825bbc0771c064f3c0ac43018faa40b2033c06703de0c025b4d0711ca52b3e517892c94a736cc2344929a8ea099a34bd4b9040e3bf22fad4f514250e8636a86970f310e660ff8998854b3c7415283a507310a9615283a1073e3c82152cf15232105f68398a53125201cc0be8b8b05d20b8c5b48b770d820a945d287670bea17442f385f12cb2134c31a8661114e3ca4409911c8beb05f45c582e316ee0ba45b4816512510a960be8b8b12520ba45b482e316ee17dc0b2417d84c22b3c8398a53037a24a45d28ba70c7e1aac0e68ba30eca029c9e38b990bf617d481684c5093649dc28f886f25c20a943db814f031e05f25d3cb69159e047c0968b81864240822fac6ab1d2d16062fd805e86a317d42c08350925324a45d382ed21cd24a6494907304cd24a65d292d9174641cc529892924ee21cc3d0886f0f6e2e9c88082e716ee02245c08acf221f06f4053815d063203940a7817aa2032e9c1758b68a1cf09845c550cb87a24e2a028c08300a141ce12b907299870c7c6615095986e276a5a2c2e9168941ce865909520e60ba41718b6902ca2dda865d07305da2e9a861c3550e0a3b2a84ad07305d22da4839807305da0b8c5d38b770bce17c4360897e9e2f0c5c78b507384be095c5c5503ba4c6314a818c4e929253dae7c18f6a9db700a4332469ba82e173c6d342cd8a7a0b3431780290d363b6a4ebc24b04cd09760fd825c859b14f43b789d7059a1c9c38187071c523ae6976842e859b0b3429e876f00da52f42af49d79d7257849e8826713ae1d2c98a825293af0b3481d80290a7a1dbc393862b1dbe157ca5e820113ae199275cc2cd20764f44014853d2bc21dbc133824b03da19fc40d81ad0e4d09be818826f1d724132835d0c314e903ee2d180faa0af00a482ac92b00bd281e1df954293af0ef42af464f8c9e099a166d0550599193e32789d6859b40ec9e880290a7a57843b7872916be0b3411d82670ac607b40cd8a0713ae4d4c0365055a7a200a429e95e10ede1ca45af823b0cd60cbc2e182672f36158a5dbcbd5168b0b8c5db42fda5120bf40ae8b44a07718c429e85b10e5140d64988266a06309bc82b904d08fa413a811c0d72a065e4280bc3bf1cdd404e7c2840b21e500260049054944f002451340f7801203da6d3c0091b4d272e00489ca834b00240d24e8380123a0a510c0091441153e004854e9da70024769432b80120caa332c0090cc935160048d449b5300246d4437780120dda72cc0091cb12d4e0048b529ff300248db4ff38012443a25dc00909753f3600493628e2300243884fbd80124bf27cfc00922593e4e00492929ddb00247764f8f80124ab21d7c009075d043e004810e86030024180430380120c0a04bc009012d34a60048d289d6300247584f1b80123c6a293c0090a4d3de600491be8a2300242884f75801245b24f3c00913cd3dc6004912a930b00244c24171801205c27a9c009220135a60048d689e930024818410d801204324bfc00912fd184600486109dcf00247f94ecd80123ef2765c0092075185600486149d2b002483947d580121f52430c00910c132fe0048cbe9adb00246b64a3d801228f24ecc00913b1276e00489da931700244c549c78012271a094c009025106b600481ac91df0024477492d801224b21a7c009069d25ae004896a92d300244b449678012259a4b2c00912c925860048960928f00244a349418012250245ac00911691a1e00486868cff002433f4e8780125672421c00924951d6e00488428a9b00243ad454980121532269c0090a9111c6004847087b700241ed435580120d520d8c009036102b605684dd09a6345a3f8c15f0fe134061d59586848309044b9945923d234041d491cd239d39f6004932e914300240fb88a101e6489273ac0c90ddd244e489814f1e9136ae1288daa9c730ec42144c71965a31c46788a9b27aa2e7a3a7c4950e9d2f0e5308beb15be2f0c9ea8b629c0b574471286091ee9380e0de93dc9bd3044498e4dd584224fea6e2c3a52eb91bf637e968e9b7307040da8b369b2f09545b24d959ace360e0969020985b1a9c357858e976b2ed46164d7393de536c35c4d67823e04845f8427f802a09fc4064505801212ac2824d53a0d248826a6c48d091e4132372c06901751b7e00486e50dbe179c4b48018981f5444933933c92370e5c48d489f913e477c1fd91fe84a351d4b96825091c71064ab9475580123b323a7c4932099143e2878bcf063e2b7a149c2a705260aa47fc47478b62490473a842e8d37238c75741ab8ce6121407e8e02833b3dc48c1412fa1965d52004c00903c206ac100819d025e1a6c607875503561d1c730853d033a1d3a5d8c6b50f9e220415686d5092e15a24a9c6d520991d3eb298ee68d3706ac0ce812f001207843a7874704020124a6891350e410f063e78881112d09ce97484e31b7106ae0d583c1256206ac6c18dd5045a09cc74343c1a96204ba0d5c12f0b56543c0cec12f078206ac1de8e7d0eaa0ecc260819c87831a6c1e0800903c2353407882008d370f04a00812e8783) (q (ReplayFast.packedGroup 6 0x2f9c5f18adf07a614ac8ed40b7809a044c05b8a070179044e07880bd817a013491e8112817b02ec07880bd0a2e454205ec2910a2e02f4a748c6b01be4a32089c517017a53a46358113025a02ec06f8d3313de44c49404113a9ce15dc529846f095e35f408989c68a2f53a40268c6b247a307cb2780bb01be098c16289ef19ee4774b2095dc817b02ec02688f9017a01349358dbf01e603b42bd926d1cfa145c4c5802d012a598a28bd4e9040102f60268af3017602f4b2a936f01da03cc0488a2d0a2e1a2c73e43a387464122635c3b1274232a463591f10762081a654c3b1095637ba635c3b1040e0d942b9836700220e4c255916f07624f4c10383650ae60d9c0088393095608bc7e94c59a9d615cca814b7599863aaa491c7130e3219fc399477b898e3be432c8ff518ad15961578922833f067c6f08c6b0ef6067c2b281cd2b9e529c88a81990cce1de401486292d761bb43168351221a2dd462c4c6bab9e1decade97410dda1bcc611419f833e3d34ade4c59a0d63624629419f99b600a43bd83cd079e067ca538667084225942e482591432397c100419f833e0b3461a419fab9e4b2c133819f0ddb1dbc38f855e833f573c9a5925700521dec17287751b0e067c37688ef0c1e40323bdd7410cd6169c3b794931c2a36bc62c877b0ac2066c13381fb07a931663b794930cd617ec6114c29a67a12dc6074c238e3e08da5bacf710d0e39da2fec4890bf9248662b865926ee26ba48ec9211239166e2d1859b218d2cee2d5920929cd11ce23991ed08ee480259cc48904cd238e02688e2811f02c4049808f0c9d1c3e3878960966f451c92f80d89667442c4664b31818e03a49ac940c88173d7c815840b20952cbe21692a304812c862e086a496231c4c38c83548d4b12243524af59366549475f4ae1849a2b2e0348e52947f0edc35249cb9fa207c44d449a7a4e60e542e489a692ff0bac654492185da308a48ecc2918d524068f591fb090a4112470cf8127091dce09c8c58894b1744252933e8deb179c8c04645805218bc6b7856b11b5134e38a871b06a905060f78140898f24041768b7487170574102891c868b0bb4679433b89120802120c38b2d020d1496c833b1666090426a9187166d0cee1c5833b2d010d161308b3886770cec590824104c22ce49889182867709041a28261167209042638b37067628fc2729186898f55ac1c5c241068b0bb4588433b84820bb412f8b10848309045888345232d090612f8241147e32e4120833b230e2ce21a2c2410aa236e41a2838b04820cec59c876504be095451f971515950e2e1a28b3b04822c4499882e9160619ec570433b84c212241208b1106764cc459d831b1c3a2b821a8c8e10c5218b42bf89cb1fd10cee59d84c509121dcc12086f50d7e0cec59943459972090219dc4c71661090659d8b3709a6098c51f8351164201dc0de877512420d1426284eb16622ccc09c833b165e191c322929f0c5218b49d089db11be2594496946f1f2e1c4c1c582408c8b17844b0434586a22c8459884dd124212244bf86470c8a0d14b3f91e292ff5a94314862d1cd50d4649084ef294e0d44314862d0cce237c4b244d396762cdc26992d91622248417482e315c22bd436091910bce17c44bf5191a5b22c441718af505d2059457044d3966e2cec59c8a3f09a62c842fd84ef25b24644588519785c62bd28c8c2e3207a2bd2269c07725b22c441718af505d22b843608b11124259640b28b030ba2179c2f890fd268e134c59786511595461eb8d918384aa2b2a8b6c46d1fa24a0a8b2c6310c564252893d2d91b661ddc6504e33a1fe5162715c12102462b7a62ec6d3007e0ae41ef94030f9e15b44408e2a942711f4a7b49e7926a568cba7495d8e861d444b48dae8cd3006c89345f9a46a57a22fbc87f1d1608022fac76122c917b63a486bf1f2512f622481a90981122671985ed0bf217d42fb80290912594c619895d0ef249742af8199033614dc5098669248210544f38011002a1f742c2846f0979257662e84dd25b512262448a130bf225742fa866b133d122650982590bda17e42fa866b06ca543c244842e9c670fe471945f58bea284a8b3c407216117d62fb85f90bea456e16684faa29f212c4d2489f807e4d52033c89f2605018e0318066a29b012c0f7814524e622d44e447958dd21e54b778ff2a27f024ca2f48fd86da23f23e1c7b70f85447635886c1223a5d8a897c8c3127144b62588f52a257080412c8e8a98ff3c1c63f511d8bf62dca889d04b2203053c7a250e7a54624e2719ce3314251bbe06386eea0e32d8c5f48a612e362faa42bc02910ad3ca6b26892890cf08e40398866831b091cb224087831a021a790c18d23593c760c694608f8706343e147a7831a1e9a0cac18d03291e360c6878c90fb063443e4f1b8d4e1abc4644f15809248f2744c4710ea938ce2fc94f29c2319ac708405d80ba5162708d6ef1b5d375e315862f0b823ef26d9c2e509f536164f98fe6974f075c2d39369141e25825d2c4c50de6594a5d1c02917461a8c31489cb8e26272a5d1c66b13e624b435d86bd1eed2e662d4867f0b1d2e2e1d893e295471cec01488c68e773b6c38984708e6716b438c862b11de163a372c3a50b2e0d620c6c18d1d12375c1158e328a17142c73e45478d0e3c6c98384ad0a120d522a1c91525f1) (ReplayFast.packedGroup 6 0x35ea0a4c0290e2e05243168629159d05260a8871f05560b946d4825b170e05240a8871f05560b9478090ff0589096e0a4815104aa02249f39115049905260c681510e3e0aac1728da9222a096c96c92f7033205240b9c2e51b523d5ca6b812d023657549678cc3197605cc82c414983f25dd40a48ec284b7054438f82ab05ca063430e893907125afc16a806f1e46096c4f7811b22e648ac2ea865d258a46a216ac1510e3e0aac1728da9170d0aae0c6871d0e2e1c7c9a4895d10fd0a86011936105190a762d385fc84fb199c50c418d853a06320e3c5fb269106360e386310c561c5c014871d031a34fc6b784210a7a18bc38f84f301ee07f4a848f93133209f412a88671ff60e2213ec1c7005206346b7841b0c5e054438e871704ce4bdc0cc819b05ba449477641c78c6218ac38b80290e3a063469f853b0c5e054438f928b1fa249cc0a28fc513ae07a40fd8281247e3ecc8938d62831b1084213841b0a7a14ec31786310c560544014871d0e2e1c7c13e92f70366065c0cd829d031a03dc0fe8ba51d6a46748b891fb23b23f54155811b202a47ac1b682be831b0954014861d1b66449c4b086e303fe13cc2e881fb11d6234406d8445298e1a4416a851f098a18d4150818d1556313c0be8d1d168e0c9c09b8374831b147c262863505420c0c53e8a5505c229b4b09818d038e2a12181c51f275e147c181807702962ca45cd8ce9014e0ca4063815f0f865ba2181c781070a53fc18142d584aa0b5419382e1026e0d140be8aad1a3e2d241bac0c702be029c78e4345868a29bc52b9613031a2a1c0e3cdf9038d0d161a28b2b15da01dcb09818d0f010d1605386b685ab310457d8c5114fe01dc0538eac853b18bc318862b02a200a438e871f05ca17ec506427d84fa0a72150c7652a92155a14ec4270a7a18bc318862b02a200a438f8fe905ca36cc8358ba51fa909f631786310c560544014871d0e2e1c7c13e80f703fa0b9213ec62b0c6200a438e87170eb6163c2e88151147614f4317871f0a3e18742628db312c217ec31a89e705aa0a74b44855510e61e8413e9051261e0d14549427d854209f46824345963a01dc1ba429d8bf61744252935d114a229c3d18813053a0d14624837516350d16a9c970485ab30fc9ae957e853b29f41718a9082a300a438e871f0a3e098c0348d3b00120544262829d0c5618c429e842712de328476681ff03f65bd4717845b25de11a214ec2d504ae259438b871d0012054414e8d3b0e3e147429383451765149e131871f0e2e1c740a88009053a0b544b282570a3a34ec60f83450711147616282bf158e43fc023820105a63a2a1a2c7170e3a00240a8829d29ae01a412680f11d310b5638b871d0012054414e82631a761c7c28f86352ba2000c1c4812d127227bc08d917324561d7c057865f1e110a7613185a72c2e1a2a0a8c71d0e3e054448a8d9f00121c5c0348d3b04c61bcc01480f710fe1bc435d829d014a524cb1a429d83fe01a438e851f1bd2044414e9493176624d465a88ff164d0a7638f812d053a2f04810814f1e1d0546ae782d504c60024b77871d12d234ec034871f02a10b560048d3b0e3e0b542d395cf068a3b34761434580d205460a886cb1f9e3b0c15f82d3040203c463142d58012098c69d80290e3a1c5c4a086330a7a0b54517815184ae054216ac421001234ec38e87171d9a0e245df8999242e5424477970d072500261318009010634ec38f8e9719b60b543a896170006109c210966d177e378416e42d58106336c131819f161a01a4014861d12ca095c0a886cb1ade1b1469696351f160d148b8905101f20b521a2cb7f22e10b566968b8d0dba0d1464a4151961a098c28f861d0cb2315cbd284c681f318ec31e907320de2e249998ba0801303e41cb82631a761c7438b80090b4e1d6c0a8889d12ba258427a89a904ae1dea0a8c00901f205442fd84f482a314ec31583b70b4e34ec01484ed0a4e4a2c5df400981f2020c13180290e3a1c5c38f81510c5618c42108fe9079213d4477800904ae3eca0a8c0f90106098c014871d0a7e075c0a894010b5e4d2c61a8e2f0a3a3e3c5a9415184c624dc03480f92c6a13140418d3b0e3e147c1e481511c5e0b5427a93490af30294234c12d126a0c549878e9b20410b5613184b113f6259412b85c482a3020c1e4806901f258d469d871d0e3e59440a8947309623b3478483151e6105466df96550e2e03e438e871f09ea57448168feb1886183471a89c681f3020c69d871d0e3e14f47f185452062072c07c85730aee169c2d7846907920544b28936713de3c2408d8385129a053c4a940f98e3a40c47f1853d010634ec03480290e3e15e42be85850c1a433c07c82d5079250049cb8e2f13de0b149fd811b12720c545de8fa685ab072c16a815081f31c7438f8d3b0a7a15e481885450b0a11a43068029219e3f8c041839704c601a406f94f5113a46c407c8e2f1ce64fec6be82911b062dd44b14d839bf2457a6becf09062a457a07cc10526ce27bc16f900f070a03e43ab85a306a6469267bce2b205133ce0418f8b06fa5aba661c237141532ee93d824099734b6465d4ca98bce3802149d02105262f0260fc6c10faa4d22551caa30d465ca25f3c41f251d2bce2be85750bf9281e3b493c691f357746c1468b92c20e9e3ad85fc82270e9c9f440bd97c2)))) (q (q (ReplayFast.packedGroup 6 0x195a44fc6d5216d0a663b588a080170a6400545178846145a1a2c719068911f623e889e8ee713243b9469d8b2a1a72361c6c31631269e00989a683eb160c0fa4ba1945630a251fc3b518b119a62e08a3e87030044334427f804609fa0d4c5b12bf9043e0d4810e803b00741c04a278c2a163a2a7c4ef144d082e295820a813302642a74b8d872e478a5c4c76b26592d7e0148b5e970f018493a410f8332043a5bfc27505ad12b633686670d0e11bc2568d6896a72d4c82d903308f6414a5a9d0d1092a5e62284cd3d0d6912b628484ad12592c9e33f95d8914b540c72885e28acb15944528f7e9603029c5314acf815e32ea548c0ab015e2932543c12d208d2a1612382190e060d5252ac0a7253528be6ca824094470c5c810408b8116087cad94a0d89de067a500d4ed077a1bf24fdcfd3215a08b48f849e78a9608024efc6670cd624b42e78a0e93bb13a40cf40a1814216bc12c882329ce004c4e643a3874640da050c5af26a22774050824129c608c24eec5af13ba028438f83651d2e308a4eed37518d6405c01485af126e4d2c18489dd029253d47e4820103ee2ed24eec9dd0b5e075cb0b8ee70d7e00a45078fcd269624dc9ba8d5513de34cc1628bf093bb16bc1b2934b0b5e02840148c6b126e0c241de9017040207dc2b58b7c9183308c9d040a181424dd405b824102a208c2050c0a126ea1bf2050c0831cdd009601280230026230404180a0936f024cb2f49a78046024c06c49959c6238ea4b1c2ad054e40824aec6d7104d0aae2cb82aa929b495487049418c7a08f2494d6312aed246e1cb910692230bb45ae44c794ea131c5be86591df2244462b48ff8bf60f3a468c2e9163d229e62d82e3184907d62b9857d03ea43ea452c2991ed922863548ede83fb1dd42f8847103f91f0e3e1804300763ed23e1d199212d1d3687f89b68e7701ac1c8470f8ed624ac1aa46e591ae5742365c42b031a10b2362c6831aa90e2e95987fd07151a46118824087230e4427683948d171b0446d4665876e382a2f6c76b1ca217b43a694728cbf017c6f597208ca71bac38786e31c1115ee355933f140111a67b38f7b043a08a47cd4445a4622df21f9c04926a6550c4ef42cf88d20b3c22283b5077e52c48b881f928023e9c1cb9175211245841f990d700760cb49ff9179070a487a2a9cfad18c90b3e28e8fa708d211148bb808326120b3a293c1f921bd14760518e5288d3408422283b5077e0e5ca588468894b16c4afe836d057911a68b883f322ea42248b082ad007e56ba1f2c3e506111116a6894b1088a27cc02492410aea15cc89a8db4888b1114a6882c513de52c4967811a888b0124a68841b958e04b21e0c3c107bd002e3f992390592379400592b687ff18f4063922f278208fa1f9c6db22e90e16027892686eb43fca63432d855e1b54ad743038dd20ef48ad94f285ab1b5423f42d38b8217f214dc7a70fda08fa0c4d52f28ea094438c871f0c6218ac014892904b6578497b81970332066c5ef92ef08921114748864d186e3c6c9a5841f2e7a04b414d961b09ea30cc4cc8f6316522b240c4971b16550a6eb43812d032e066476c826704b63e041e4425b8536096c3b8802904aa17ec2f488d105ca0b4c5cc429b84b6169c2e892f70336066496c8771005207ec2fd85e905ca1a4c16a87510c12231c78d930b0d061a1409696d509ea34b414d957b2af2046c9168caa85ab1f743068b9884b70b5497b819b0ee200a412d83030dbe1992181c5a700522c0411d8dd708910b562d381fb25ee066422d81ff0ee200a412a825b11a21cec6848b011eae25c43928dd70d1a2f0c126842513ba562410e8f50856716242bd8632803f004400f801d2caa26520fbc25f04aa07dc2e3865283ef09540fd81f90566544416a85730aea16b431885af03ee006c1f99169017652e454b8a0b1ce60ffcaea8fdd1f86288c7da42d584aa0acc0fd81d90ee20c0c97b8173032e0cb41ba87130cfe0d142a58e8b144a02ec16a43758ee225c43928f570d1a046c5d7855306324b3a1a2c67f03590cb61a28e9e86070954159951103f607e43b892f7032e0c0c38f818d1846172c008888907910c0e0ec8303065a0d16315892b16222832196c1d903ae2c047e68e5e86070b94389867f0a963a2c51288a105ab306c00d8b68856707e40fd814903e207bc15982d38c1e18ac8d742b38ca60764483896d12e20b4c40d86310b5e0b9405d93cb05650b4e0ec890712e225b43b883551a7e0b4c6b785af134e02ec1e482b3a972282caea8c7085570e9460293710dc905ce0a891150292063438e871f04b605cc9cb82ab14160accae886f30a8e32847d386b719710ace3d7826125b2095454b95d5165a2a6c5cf8cef122233c2155d39702a2445438e87170e3e38cca5c88ef0556574c90b906b25b213ea155d47321fe516448d417384b61c7438f82ab25b201c4155826102a2063412d91150e3e05cc16a8a0b2baa3e9c7ee8fb51ebe0acc6db41738b5e53ac6dd817285ab0aac12a825b02920b5485f94b885ab054488a954313990aae12d8151222a05240c6802905560d4477c8b7d0f5e29d4a6b8f2b18a50aae0a8826704b644540a4871d0e3e0aac36795d1205a535c7e48bb31a8609349c28f232ed20cb4a1c84d11b8619d475342ab8e3e0b145df425b82a244540c685a70912) (q (ReplayFast.packedGroup 6 0x33ec3b39091048118262ee8cfb20e618f42fb8c9704823c1440285d10baa33f417182e9188a05945f845f7a5b2177467d8cf90eca1f2443987a10bee182454e8e03018e2582304c25f0bef0e5c7d78f051d0117761308c9704c62a7403b82ed19fa09640be88150f46247c63985dd05c631122eec4890d8245122e3cf0d22ea0eac8b844f391ce58fa268c0f1227d110622084b3001217a42688029185a18ac05d44d1896611042f4871f09a200a4616860d0d99134625980290bd211042d48c2d0c1e18aca73824c88831104259cedb00521b7a220c5fb0e321d5424485fb0012096c0fd80290b52231c304868521f62efa19cc3391e11103e2d39617174d0eb66118da887433f441d082dd09e613dc0cc818687431b0427b42ffaa72203c441880b0fc6204441e87a3063e029c83d87670c4a0bfc32d93e126ca46a432e8637018626247f78831081d0c262ba85850c1a0c221cdc4d1049e08a450a424f849e28a21c8d2d91da10b7e162811a849f0e5ca5c80990393550ca2f41b1aa6a0e8207cc13128b1026612794b90132392407880f90d9e13440d882a7142906c611690b907363ed204cc24f29720e4407a825f088206c47428775272612cc0e487e9013221fc2a08f9c839312cca5c839104be06c474284d1088207e407880f504ae093c131806f254607245109195142a0a9c5818b2f04ea5a5c0da8bef16ca0b7c1d68bf2896752e41c8825f0362266422081f901e203d412b807f049e03bc34584b325462ed40e490e30c2e3a0c1a782c4839352e407881c889670e44220837107e11106a5c80f1049e0e442ee81c8849f52e4078824e8737351c7e1439184c60e5cb2687510e8619341c88173272603e4ae887d5005245921c8d4b901e2094463241b1a97203c40d8824f80d207262688a1113d2087c1cd41b1a97203c407c8999072e13dc0d881c90bba31920e4d70d16f906c6a5c80f11406319207cc39709f62662028c99f1c52209a012cb1305da2d0200ec0a50511006612595108013007400c80830c6218ac0048ca512563fa484a8b110b8e0802004c25f003a18ac318800922a2006404180690c3a2c34028937d079a329420b842506be59b401280f91a5a06c4886824f267906c60e48bbf000609aa07cc35f0d865332028c00922a213d42628b0d003a18ac318861d0052014411d9731072206c41d883830b1e206c0e48c2f025a03e20e4c26303910e4627a801d0032020c960839106be49cc69c82c1177d0e4600e801901064b04220836c8363007431586310032020c1e49121084a59b2028c00922a213d400e862b0c6200a4389871900a21ac43428df6803b007413181b10032020c1e7871f079216b438987d52c2e0d3c8a88d5e83630074041806904c6075c49b82b300124544a008e2f11d20bdc68d401d84c60acc00489370032020c00e8cdb079a18cc7c583cf0c1a095ca0088231c5e0054100936d08de303a00ec263056600248a889370032020c0d8876b2ba251cc4f9801d0c1a570428a876b0032020c87f84b2803b098c00c82b3036227ccae881d7010642542d783c90ed600640418391003a12ce12b85f687232e1c1c841b18362098c49b800922a213d400c8cf3010604b42598df31c32145617b8ee4896700248a88019010601a49609401049906c6004915109ea006403482c526ea093404180ed01e6369450281b08883098ca00934b1c5e1cf2028c003197e13d200cc4b3001220dc00c8051280234ec034812d062a1c1c1828fe701f325cc784405184c620dc5f38009003208ec13594011a7600a48a884b30ba20e5c30e89e1113a18ac0598e95025a1104810825701f1006613188370052002425987190e261d6c744812d26021d64463801900a202c428a8c34906f12cc0968d3b001245445868069010638bc97784b3062a1744131861d204220dc38c87131d123a6caee86352e1120de03480831c5e4bbc69d84b300120c548109151161a174430e82631d36577441b8d1b2e12125c31e907281f33efc131893b2bba3a6c07c97088b7f00a43a085bf1732126a259c5fb0012454469d88bd04ae12cc353802901a218ac0a144b38966002424d46cd872e1024215889c896707ec2f48003162222f400491510b4e020c034826311a638bc60d82c5057e02942599253126e53fc099835f238e5cc4b3486cc91a7000c5889366917b272c00491510b4e020c1318c950e825424b1088d3215224f40a296f5128a13d445e48d38c5639fc4694c958bd2272c00485a718e300a48d549cb8012454400185a70e321c4c3538b11139600a43ad95d909ea57046968d6f23c131a662493cb040131661c6838f0afe5472624c5c10539310e2df829c986f126c0a88980986b097c5df414384c61dec5be40cd828659b40668e2c98530424a384c2580522f0e001932a9783354c7484bbda6023f12580ccbb159e2c0237dcc0d0df6299a5d7c3f9017610225d2ccab02352c660c6823a92c309540be4773acfe4e8410a473598d21cd43b94451918e25821f3c0b70791093e0418e2f2cda01ac0ec80d31aa616142288dcd00464e44140824f07cd254626f817c919f4304467447388e6428a467d0af1e7e47ec851895123d522f61e38b3b079922864678eb88c2316146fe8610833b06747d54657aa1222f2137c2351b9609ba2b7c8450ade) (ReplayFast.packedGroup 6 0xedc1de809d0aa7154c951409d8bd2097c17f83b70dd216a404e964d0ea219240fd930b28ea098c3bd457b84c6189432c409d8b521ba41de83b707860bfc004825f0bd202720b6d2291e89027604e806710d64a9495a858902da3b942bd8407222515ee78c814f205505b60258d510e99027604e929d029e59f429f802921fe012c6a8816c813b028c1319259013a3ee432c8c5718a64bbc77c8765024224740ae963a84ff274427a40cf886a07ec067827f239242d47cc90f284ff167413f87e7052a08841289104819f033c8d143278c7a1d7c33042ff87860e5c17f83270a8b0cdc1f4c9630fcd0cdeb0a8edc864f1ba422085a91ba226547298da50126012cba582572a890bfe17f83c3076e0ef437485a91e32053c8158dd103f6033a17fc441077a0e5c8d1917720f242d213fcedd214a419c83f88990b760b24a2e8816819f3c6484b90e1228200d41648295019e25320e3cd03046a042c57b419580521784238416389323aa2074cb4701c602b40748c771caa058c3868c0b195e538440887bd02ba2aac0e1811f02f5058e0568caf01c603a463b8aab168e538440487fd10221ef40ae8e550ece070c3868f5d02f6147c08c86ab1fce0b0437c93cc81d302b45558caf01c603a41488b470d561c1c4fb8fe7031a0bfc17140e9815a32bc1748c0a815b258411c92d901d22d1c05687770052038c355857b0bba096c39283270cbe242c29f86bb038d03a619b80e3015a4b641d980e902c62584063863d0eca4eb4b8d93d50c3a133c63a86ab0f89058e0718337015a1afc12a817d2e3613144df40e98eca03a40c083e9164903a65a1971b12c102b696c83b3066e151405680e312c203a43f78163032a133cb8d4195989a0b8460340e9818e21d43d1927702ae03a20b1c63d0eee058a056c77701c6302c1708c4f04aa05f431e80ad02c722a40f08162815b302c5a3811f05c2313c12a817d018e0ca43608d1702721fac3f787b1032a05740af8c771a3a09fc05685fb12da35044cb93b8815b345c09c80ad28ca33722a2c33725b20ecc071854518160b8462781811fa2095466e81e102fa01dcb914545866e4b641d980e30a8a09540be812d25b2060435e811f17011af637d84e317c915162a28181164915163b283e9ab1e50144b04337a5b21ddc19b870707d21aac31f910313ee25c40cb825b031a05cc7a782552e5a242c4fc43e9948604b44e28b8114cd0cde4b08a4325b22aac19b86ab0052038c7fa857b0bba0b8c58c870e866f2a0c521812d138a288c53341c795564f5463b41658d561c1c37889f681c70fa40718165039a18fa071c0e31962348c0b28b490a8a2ab405382e9181a1aac5a78a07038e337a071c25501c50c9e35590550b01038e19380e302ca348c5a48545155a029c0db817d0d7a031c9f881810f361e8466f92b310e6138c5bb8337026e22a490a8c508d7b346409c8b490a8a2ab405381b702fa3c840ae815f18f2347c35dc9972d2d0c9e0718b490a8a2ab405380bb1ebe00a45a48545155a029c0b280e30176348c1718531064e14fc09694ff0d56160412a87e102e605f472b86bb101e31e2193cf65025a1aac2ee8fe681c705946918b490a8a2ab405380292bba1aac2ee82551fce05f428f8153029e031c07141659a4e059417692d91961059635e8d272ada05941768cb082cb348c3b08b490a8a2ab40b292f704aa31440cb817d064e04dc06389092c920b8c68f853b0e7a2f7c9f783d11a1a43a463c46bd9a4e0bac60646bbaada060477143e98a8a202c65843378ed6151455681c500521cc431a85592e72147c68f870506aa1c3c35e86bb0d7e0cdc1f49188901f0814bb995c302ba0c6439688628a8b00a412f8cb105d22d3c17688148a570df41f19428830317ec6bb41659692059441b8c7882cb203c41e8cb1063e20a411c9073155a029c0de816510221ef40c0851f10121ff43d18029117a348c2a28d1f251214ac13482e303ea380441845458ede1c142a085451e0e1abc3538c2d11d2219c4d495e502d235a245ec23920e62ab405387f12b86523c68f82e3271e343241ec255101f05f44078cb125b2022497b8d3b1692348c63c8197155a08140638319014e0e2cbc7943f0f6a343468f95c317be0b8a407c333101e099a378c1730e4905961768d270d821dac35586f102ca00a49c08d231d464cac2bd817313d520deae2808919620684bc4883185da349a414c15b02ba571463c48159a4e2f0c606480f85da3094693480b86662d3c17682e91a4e303413380291ff64cacaaa88668e971d2c21f8ddb1479201620f80ba8fd342cc90291ef08fa47f23a1c829162109ce1398f5a8dbf12ac62c46c39a9a5dc203dc07b1a9256ca345c16b0615087e8008f5f043e406232ec5b90fc9196e0cf84ef05c9193621088c08c2f01847c946098e0e0c522fbce99084a09322d5c25516c50ece0da81c11bb10b4e2d583b305a50a6638982988bbb1c0c380936a8b031dac99f89b487cf0f9c1e642e385c6325c2c0826119f516061718c970bba332412f8a9d037a160467e85fb0eee242c67a81390482446c4b093d527e23c84639879b02b64acc9f692ee8b030b8c64b825f153a0b9c1758c4517e20954044817d18e64f5412042e38bba332417482e305da2fc46228cfd0d8216022eec5f7192e182454e80770bba))) (q (ReplayFast.packedGroup 6 0x472c8e084c71af1157e01a859913de21dc3e687831a96159c36a91ca802f157c2d78823002e00543b686290cce3e7c6b48705197d157e9d080090b5e208c00a85828a8b174480b937518d616bc100854510464e8400880150012157c2c1c93725ea27742768db28abf16bc33682590cce37b47cf87051d1515162cc854513661a5436a87cf0f9a22043c18a130d3a053c81c4545829e4132283c0291e36248c0c444c7a706470225ec6f309773ad4841811a894f3a2c0168049040112961728172888b5dc436191a5092240aa1e3c48902160f1c99f43ed876e09421e3d02f04b5083630c83d483eb44f417482e115e105fe752814385d62342085c10b04be110404e858903fe394c93f86fc821716a42c18489013a17440fa82572b9e050c57985fd2c323b6c2e08f29161a05fc687810a82ff1ebc62b892109ae314a0a1c143013a07d4ae784890b0617442f4820d02fe2efc32c8c531df2315c61680031b163f944d7420d8bd207d4220809d2b9e095c2d4858303f63f446968029019e37fc2af4143888202740fa95cf04ae160c0fd81431fa234b4106853f0cd2042c06788272d2e0fb428388f6841b02740fa95cf0b0607ec12b81431fa234b4220820d257624e46ff80ce841b4d3450041f5888a110425281ff013a07d41e3836f2e82160c3598e0683eb0834252809d03fe16242d4858309122bcc2fe96190b7e170419181f5252112962c182d3041a02742229741088200a42c484a506be381c69694172bfd129604e84452e8211042c191e5075f594c4cf420d813a1114ba08441005216a42c187150a761c6c1d3820d29fa0d7c4cf858305a616a438a871b074e162404e84bb1a5a16144d59307094908362d487150b061c6c1d383970eb6111404e974107f200a40ff81fb078e0dbc2af83af052234b41068de321fe46748578f27094e4112106c5a9013a160c0fd80290e2a1c6c1d3875b088a07fc220855f0d4e30b41e3858920d22324365820d0c35111625e8445088253f472944458b5212f438a85830e360e9c3ad802903fe12240fd809d078e0dbc1d784c70d7630b4696925d0332066c35285d10c22151422246a59bfe1a9416b46bb8052157e5df911d27e61a142af44c7813a110406644bd8882160c0fd809d097a2bcc1cb84c70d764aec49c8f4b16f91aee9a68583097a280457944c7897a160c5798397013a56f424481fb0d760b4c69684a11fa23be45be84c718ae14c411c8b168d7707fc25e858315e60274ade83c706de1ace69683af805207fc2c1848903f602742e88fd1075e111225dc583013a16a40688683097634b225ec09d088200a40ff85a90b0607ec5aa85bf097a24e45be965921f61a96a3d86fc897b02ec22081ff11864d3435243af8912160c04e85a9075e0f1c57996191fe212f21d7c5c106fa17f2106d0e324fe451c9128b39057a08341d7828f13a22512352c09d0df9157e87d855e8cd3160c04e86619a5a267a2dec9950b1b545c729455f985a2efa222c9af14ea196431d80c91c8e4aac424883f18ae1e9444d86610eba157c51d853d088a039a2c4c09d03fe11042c488270126267a2c4c1571e8a3b7411682212b263aca0fac2670f5e07d44fa89308b0707fc04e86ab025a1bf22bdc4d701c5151632487dc87d704840918aea875f03743ee4303a1b6435423a90d88217209ca8b899e819f209ca6c899e819b02ec4cf409d819a122433483af013a16a4014810b0d0a0f0c1cb830308820fe4067410b87ca0342066c0cd08822652066c0cd088202741d7830302165cb421686e92a2e024c9f9829124fe0f0c1cb83f90a8a444c2c3822b212d042e0858441013a0c0c1f5842d01261ba438d857b21c61d522bdc441013a0ebc18183eb085a03340859147012614f429d80290bd249fc24486690dd21a9c616820d057a154e77a828e87d7042c04e853b2579042e0858303091219a4220809d1b5610ca1d7c3af08825ac437484890a8200a43ca86a50b862bcc33485a90aa50ebe35286e912ad045631d92a92739042e34186e916e61104014809d075e4994085975b2cea03442a084fa8217045408582bc875f093434186e9091219a42208029013a09441d78619013e0fdc97680d10a76505427d43af8882033404e83af2eb614ec38283eb0852597c21743af891219a41288441019a027400a8c47228e2fea066c09d27a20ebc13186690dd216a4358929127e613d42c686831f9644840cc80cc875f098c334809d0dd2174412f81fb04c6131400193d12c9a2c3427a8fd1124102761d7809d0dd21a942de858315e63fcc8a884fa875f027435286e912ae3b6c2de858315e63fcc2e18b210b520ebc0ff857b24b24a94632457b8af6402427d457b852259fc2a982f7238a3d048cf839d116d154ea0a876f0ac613dc0cc91210d4252bc15e43af813a1a943748edb0b7a160c5798ff30b862c8427d92d9282a1cac59c43718f221e4c91c87cd129a36b4924435384aa0c5217fc71f18c90276220809d05fe0edc1de80bb0aa5027612f809d04ae17a4004826305fe0f0c1db83bd0dd213142d486930ba207ec1a9857b22a21dbc1b88715075e37fc00183550d660ff458290f920a218ec3af902487fb0ff495a8ec08af759343a8864926150d4e00480df072e30ec2bd8c531e8a468c87990b506a61d5a04ec00905fe) (q (ReplayFast.packedGroup 6 0x3b1a00bc62f09120dfc09786670cda005c1e68246802f005c33f833b1eee1c4c2a5413393fe39a47078133004614421bfc66b025e0f245d182610f5e199c6f685e286d31f9c4f190a486a30ee41aa84b10c2d04be097862f18d60da432383510bc637b438e435186d2191c316812f005201841dc84891ada0d448be8d4509ed0da6097862f18d61db4131802906d2178c1dd806107720d44ac28a3d2216399413087170e2612ac4b98c5286d304bc3168a2b22fa24b213ec2c5056d071ea8a9540825f09f431782630176199c1c183970cd600a4316876d06a226140e38a7106fe3ddc50c881b0ce21a1c2a68369147e0afc841811b1602286c0978bb91fbe010c3c3852d1fd90da63b6866b2255071e33389850eda0e0c3178263267a0cec0308a3f072a15fc2e489652186071c1b4438384fa00a41c1866710c10da65d782e284fb18bc13e8e510cd60da4737820086d309f4728838f06d219b4333866b0bc6229481186170afe172472192e312ca26140e38c331de60b8a1c7c5730b5e229213ec2610cd6098c866827d1fa20e3c03086f70b5a3c045df46f784fa0e3c030825904c61bdc540824c8def199c014860f2626379c7f886f6871f19ac100427d84b200a42e6827d2a210da6732838f06d2178a38ec2592a211c364c79537074a3f547af84f7090612ac7e9460b892a10322a7c24b1dd90b962d782cd0ede1bec0cf83bd2c2e24dc31981d7077e4dd4305854f05ca27f410046fb859a4e82374cc4904011a761a795ee81f7372c01dc6bd05860b9401d80fb0ada12f207dc03b0d7a0b0c90f85af0c5603ec08d842180523fa207dc0fb02a24544172803b0d7a0b0c36784bd09f249cc61a40fb85ca091c01d94e50d7a0b0c90f85af00521a74210862b1fd2350c08d95d51f6e1b0c2ea90b323fa48148a59049092e05d407d46c39ab629ba34ec2e52741091e31793a08077091c35e803b05ca539412694d712e2005ca7288a0848f1af416182e5243e00ec00b82cd0c5e1a74014862b082e535ca72861d1672495c36182471f7a179c118811b15da2b8c5758add15be1b2e31d95b08d870b94a72824c8d3b0b9434e403b80761bf2172c6bd00121b0c36585fb05c91b2e361800900521af42d786cb002e18ac7f482e48d971af416184bc8d871af4161862f0cd6005c25e403b80de1af4161803b296212f235ec69f001200a42d782bd29c609343078d050e851aeea9a94028d670f345d082008d4b098caa18fcf2f06318a34fc2bd274200a4a7285af0c561d0c682824c8d3b5394034824c8d3324acbb543c183c6411c90090b123da168c1e0447981522b7a23bc47908ee4132334d0032131058e0b196bc8c9b470424091ca8c23015464f83b721d916761a592c70b3a165c08592028bd333dc81045bf83c225020b2c76b02c916a626d80e28b27225c426845e8b1b179c379450b8a1611ba2b6d67f002d150e81e86c102165262239c14b009f013c20d4385805216bc9cb8009025608ec9a8862f0c560e1474a82e4870b4e5c24d8009205a0b92095c3852732013c09594ff020e3d3c5b442f1820a394a165c25f0159078e0a58229272e078c3ff42299b96475c39441e5932a551472941e38846394a0b0c5932169052e8aa9097010e08ac8d14087829616a488b8069212e455489f8086829716a488b8035270a4e5407fd0971f6a08a48aa409b8ea2438c33390e52ba21f5404f871f0855021e1148fb4806b16a488b81db212e042c8d280350d9e0abc24480870b4e38542a1808d0136091c383870e810f425c8d1822b22a900d60ff81610216469401a857d0b82170c043403583f63c6484b810b234a1a543e59251247216a488b80350aea15dc0b091a321c201542f9808701fe08e412b81e3058e0b248a0822d1f6a451c98482c5051503fe2d491172e5a085ca8b9193003603fc7da4087a1c23c6484b86950f9648e42d491172316389c11c858c806b425c78c803502c2468c08591a50b52074472085fd03f60e5c8708055117e055c34a81bd233a052c3e583b70efe48e48c5894d0b76534ca038e270596364c06587ef010e24620b0d097021646942d185a9222e183c33585a70c6607ec157818d21c2023404d823905e207fc78c869500aa1f2c3e792390fe6220471381e502c2462c2da856d2282312434f9607076e11ca2d4d155043a425a2a1c66b234a425c0a8818d0e3a1c5c0ff83ad1e3200d434a8ea70f9e19c4339888108a2466c2b485430889162600482e48b07054488a455fa692046a29ac0a318c9131e36d90b888fb25fc6e044039f1a4902046d3951c8900ee2d794bb1e8e005c01d8421011a3b1c24b8f40811b005c01d8af51dba100c2108417098e11f47638f41011a3cf223ecf371d8a11f479a44c7802e109401d8edd080610841fc8f411d8e3a8457a85a303be1f44434817527ea3c0c1b684fd0a6911a64c9820080773b7420185af2c6e0ec41cb934f1e8e00ec2d182af03be1f3c44084691e5a1b54a01856d0d3111a601d832d1e85100e00b84251d65005e80b84690806222400b8360880711a480b8c6b016e02847a08eb308063ccc7d6878088d34dd4b0a84c7202e02dca7a85af1046004c1008e1308d115163f49048898f151400b803526ea31ac9d083970012157c32a84c7202e4dd44f78ee52b5e1b3c32644c793de) (ReplayFast.packedGroup 6 0x95c9318dff058a02d499b945f1866373c4cf40b58f5e02d412b926303d2044c0c2902102a60804a2f82c5266e318a089c1e904ee095c1009459008e48cca8440738f5e08e405a807303d22bcc0858219057e0b1413c85a718ca4a5c0258749119502d61c487af03d2095caa1820129fe042c16240ad93a60e243d781e9139e1ebc12b926303d237fc2a88fcf12fa07042a8855b2662458c43788731516316c3db87a1221d028626c817c80b3122400b82630f5e0b1c12c89d3015a560405a8a8b037a0284a518059190d028605080b51916324c26a8263151602b4ac0825913a6242489c40b5815a560412c89d30142098c89980b512fa44e47e780ab0ddd02d61319133038602b4ac087af04b2274c2448017058e528c66b80598c82031c244801704c6195405593f10f364acc41f88a9047e3fdc0f080590b76079c1019239110e08046ce859f1a96089a056c263015a02d4176920c81c313e47e7899e816b02b413189e4815b0284244801704c602d46498a8b19161354070897d227239d40568c8681c30284645813904c62a2c0de83890912005c3d7825929463abc4e98c87161e0ca40638641022654643d387ef0f4222a46ae80e082272c3c0ad815f02ba323462d853704ea0c34b968112816b122400b80b504b21de433786430b7902d61319133014225f489c8fcf0dde09644e940a18912005c05080ad8c8e5a92050c263014244cc3d7926313a63f440f09273002e0a1499484c519ae4d5c82f87ef07a221d43d1878f2a7644e4051836d015a02acac040ad8a6e10ba050c7af0712579c93189d31fa207841318a8b18b606f40508c8726ae1fbc3de895f161e0614053815d024205ea050c2631516324c3d7926313a6122400b94a32272594c05089092b01028624486d0813714bc629408f83d24432046c71f014204bc046808f0df644d48eb869f002a1a140d683a11da20a2a047c08d025e0284315844100521c4c38f8719002e0e6c0568189011e00bc04d8a270b6a099c451839109f604b467b814b0d9e1f94824409b972a13dc27d8cbf0ac6219c0cc86832241023e38c871f0c5611041cd80ad011e489400b80290e2643fc04d8c2d0d4e4cdc1c8854b266a39ea04dc71f088200a43a18cf72042143c45184fb01360932056d151064a3b440968cf70a1e4082047c62b088200a43898719002e0624042808f172a24ac7bc8200811f18ac00b80290e261c7c38c84f7197e13ec4518563033244843419334811b02843158441025e04cc1e4807d0102005c0048189072e00a43898719011a023c2c78c2d144e1a140b3921f06a6161a047c017031218ac01487130e3e1c644ab808f0856392c0568d390fb102b62bf824d057a5cb413d8f0710a1023e4ab871300521c7c20f9147020a44fc05a945f145a4bbc2bf8017011e0af44518552811b052c00483970c56110401487130e3e005c36786ab172a4594276812d011a16d477f824d04ce1f9420f80ad0d8a2d4a099c0170012062431584410e261c64a5d89e7088200a438c80170b1e289c4ec824b040104be050812f0e3e56f431580290e26042c1e28ed3079a109420b838506be01f435e824d145a3d6c3428a251a5a1b1c5ab412f8e3e56f431580290e261c6400b861d01ee3b4c0998179165604bc5948b2d164a2c8c26c863b2e3105e61cd913529a2004c44785f682671c4c01480170e3203dc38f8133073653948eb8230826700a43158713002e1c6407b8ed30e3e05e409989070f5d05e6ade8d3b2ca647d48b8817902ee3f547889044826700a400b838900065b1c616412f805218ac38980170e3203dc76981892c9a0c940018388814300a438f801705c6090409795bd02660284184863282670e5c44e95ec8143028400b861d15460e6c6638cd1199e18ec0da852f1dc104be12080a100521c4c38f8719002e02741cd961703ae0d3c7fc812f152e13dc4d48c3c825f0a44050839b001202ec0a587e7230a239205cc0a902fd005e317866d0172005c09797910c8e355c097947500520c24323862d0e0a34fc67140b9802e04bca3a93130c5e005c126812f0c8e5e4413180b9038e178a00bcba3036216b4099801704c600a4317876d0c521bb438980bb0cce32fc35281330cd606c431785ad025e57b20d8c1330cd604bc316862f2bda005c0d882630c5e36720d8c1330cd61bcc75a8247025e098c0d883c50f862a6c3178cd301560cb20d8c1b10c5e02820d8c12f026619ac2d783f9263504ce00b885d02961224123812f0caa06bc09983690f860e3c333866d03f21c7c2a382d520ee46ec0d890f51eae3c4a16ac1af02960d6441087d31eae36b416a432d9f863f647b9832d1fb90e3e099871f002e21741b487c30296122412389ef071e35c416ad0b305aa42da1c7c9ef002e07e412c885d06d21f0c0998489048e195439784ad004627321b4c13304c64452099c2631aca18b400b826103f219b4333862f10ba1f0c244814b048e01bc09782630052195409989df08121d24120838f010201f45168369023e0ba45468c9b0642057c98f43698fce0da4859438f941632147ec8f7305d20bb435d4247802e04bc123848910ba0e6a123c66b025e26642d7839706d6005e123801687073c7c8e983a9231d091e0978489072e091ca5c437f9a023c941cf8f4286770e5c97f81e30746))))) (q (q (q (ReplayFast.packedGroup 6 0x42c40dc80170b6206fc34188572d4906fe858805904c6238c85584010c0206c400b81610caa42b43138893112a212c3c189f10c0506e60d88059002e05841318655216e06fc0a588e32156180420081b90c4e42b48a78892837f42dc08c804113de15ba0dcc60108022114313814b112a1e0c6a5941d0ace429483386d3132642ba0d8c059002e17440b08eaf04c619541cb81b103723b74ad983a90756238c0f190af215640046358f9126be18041fc90b1216e189c449884b134a42b4255950f0aee35520dcc1b1072e38da0d8c3970146174400b8eaf049e045c852839f215e02dca5e8f912c59016600b90b502aa005c02c814b0ba2209202cc599002e098c32a804302aa01648fc83a52eba1b6c82585670096223440f835707f2079202cc1b102aa0d2c13180590bc601841dc8a8080b3005c02c83a903f23d1202cc0590363005c8e485b7069642d40aa80a30ba2093c021816104c6195428489e320960fe402595451329016600b81550ba201641dc81b1020a412a0d8c017220106ae24490b883170d2c9a6847280b3005c13093cb2b6a01620bdd74320cd05862cc816082f33084833416783f2419a0aac0171ca504ce3a58350820301cc1c4400b801600e41a58f730f86169417581df0fa2207c08981011fa9044e27384df0e1104060998113013a3f6401c8f730696002c17581f91d66053c4c48f5f02020f2473c8fd308f605c47eb4101813a3f6400582eb00723dcc759814f1ebe16941a587c303be1f2c3f9877f05ce1b3c27b84a129aa3f0c2258fd302023e8c0a0c2bb025904ce089809d1fb200e47b985a506961f0c00582eb03be1f4440f87cb24720b9c3678f8504024adc4de80531f860ee409981410e1217540aa826101c5050601c800b0d9e0d3427d84f71fa24b643d7413387721b3ca9b870d0baa561427b826304be3f4432c4113801657540ff800b1fba1b5c7ea95d500723dcc2d2834b0f860bac0ef87cb24720b9c3678eb3029e3d7c0b384891fba00e41a589bd1f860edcb9494c91fa61adc4ea400b9ee604cc7ea800b013a3f64089803902f2050435a817b2a5905e67b9803902f22554206817b85220a547af893f1f46011c09889c882f300e41a58179002e096465992a282f30fe401c834b01c618947ed871f261a10220aac4f71fa2314a0a0c039013a3f647b987cd0f06533c7e187d1103e1f2c3f981f91f0a0d1c1a68141008e39e47e98927025a3e8c148894882830ee404e8fd900723d7c386849509061b9c7eb8fd32a0a12ac3c488ee8017044c0ff8fd9022604cc7ea8f7300723f742d08043055e1e646a387cb0f9e3f0c44083b902f2112c2558f85001611b47d1411382663f54759814f1ebe05047ec8eb31ee600e47d382a71312351c7e181551fae124c23d81131fb905567ec80390696574c7598f731f4e0a9c01b93ff1f0a351c7e1898920f2055435b81718e3e394a0aac3f9005239e468594c908d60afc2c28577254220b408d41419ee600e42d28fd5013a3f7415786950f9e22040a081551f4605e46858fc3073a38fc24981711fad05e67ee803906963f4c35b94f682e33f540ee86eb013a1a3c1b68547118e23ea0aac09d1fba1a543e78881007216941a58d81103a1adc1ba8fc302aa059e0fd8f8482833dcc04e8fdd055e1a543e78881007205047eb84930ad1050604e8e5309122b84252413382ae3acc0a98f5f02663f7401c834b0f863dcc023810b03f23f647c283a505564ffc23a8291297e3f4a099c039069612340ab8eb30f8607e47c282ab03fe3f6201cc1411ebe04cc01c814182f23ed201ccf5f00723ed4a5e814080733dcc7ee8fb50b4605c47e98039269e0ef47af8d4f07be1f2c3e7884b110206aa01ccfb51fb200e40bd82911852353a01ccfdd02ce3ed42b2803882e33ed40b8817b0522177c6a7417b9fba3f640b38fb5007300e47af817983c60e1472941719f6a4d3c7af94b10281059e1cb81e31ebe0f7c3e5884b1f6a0ae42d187cf110206ac7e985d102ce05c42558c5f1c9e21747ed417187be1f3c44082b90b4611b47d18df52965059e1cb81e31ebe3ed424b8fd729ae393c7ed4039807217441968fdd18ba3f547da83b1007221dc3e788810f96212c2cc85d103563f4c6d884688283053c759413382a63f52089ce791fa5041e0549434816b06e40c5407f80e61ebc4e980ef0c7a02d403f818505da0b1c58781b518b608140ae810704d20bec400880310b21fb411e8d9303c222447e892871915041e10292730282322c09c80f5190e041c0638a8b0006593472883930b920b62083c329053503d619480cb2ac61fb43d3407f8f5e09d47a781a100fe0af205acc93037e0164b3880ef13a62cb405a831f2a724f64408862510ea56049e891392ca656ea077c0592d3d02d654d8b9f18562cb203fc0590f5e02d403f90c901de012c4e380f301da02446d281071b36195c01687510d9207bc4668b330e8a2dfc0b840ef849a01fc05a80730f5e2b2c06cc0ed01e63bc4599875280ff02d403f80ef01ea3a0a05ac07300b2099a039c0b5047202b489c807304ca1eba05ac7af03d208043d780d903d2044c6ff82190169044e12b954281b31ebc0f4827704ae08e4056857d0aea192c06a811304020174023913905ae2dfc06c82bb1b9e4b72089c7af03d208043d781e901aa) (q (ReplayFast.packedGroup 6 0x2449b681050a29002607980ed1cb20264004806904ae07ec00f802b029e052c0318ee52002053420383e8813301ac12b951100d207ec00f80f301da097c03181e71ca24f2c3df8187129e05148a688b510863b9432f8605269205bcbc0401f81e603b41cb8099003e1efc05880b30219043e034814b00c6053c76e840d0932120c7a38f3d0d06141408784ab034634a2078c40b09325c2a00fc099003e5442034c06901e22cec57040f1821601a6078806300d21bf2086c10d248d01a6034814d00c605ec28b8ee5030a053c7a1802b1dba0e5c5d8935f1e8d0616800822b204105ee0a68063001650b4116961480d3018c03481e5043e053c3c0414d80c6444a078c0f1020a002a027c10b009d03c60518ae081a70acc207401f872e034c0a681cb13a203c4031801f298903c6069839701e22744031824a829b0e5c06980f11c222bcc031825713a213e47e7891b0036085c41340f181e2034c1cb82630d825884a84806313a2246c20794c500061894ac640f181e2018c1cb80d30d8254240fd919513a253140858241020a0b8c23681211d52371a078c0d300c65bd412e40d381a602641cb86c12c42442c37283970132034c36080f1070217342f640f180c60802069c39700c6485c27d83970132442c069806319ce111c12b8bed1d31022e1d2814a81075344162402b81e2020c045825f03f20d2c0f1804903fe05340158bb30d5a52f4162402b810607fc7e886c11cc21dd4a68808303fe00aa0a6c0f101060862078c08b04be0d2c00180f10c3a002403481e503c63bec0058ec704ae535c7a0817515922c3c111814d1d9d045e1158edc81e33d1476e80d984563c32045c25f0116018c12b80d9176612d461a40d984ae022c031800301b218947a2800900d21ebc77d815102ca3d048a888a7187e08142988ac881b3018c14880d90295022e031808b02960a4406c8f0d000618947a2800900d234ec76a818481b31f9c76e408b80c600a4786808b1dba052c131810b1e8e0ad46b887e7091a0fe406c8f3f0012103a045c25f1dba3c34045814b04c60a9c3f383f901b2307c87b40d984563d12045c08b1eae4b3c2af408b95c203b4079820104ae0adc18a86092692022c94b89951de2260c8d884f881170c5407680f3001201a40a8850f01164bbc388823b141202cc4cd408b862a30dca848cfe8007000c031c0f115c1000e131825f0116000c262976701b2002408b85f103f6018cb7a845b2afe15ec9824063800613140458263022e042c6cf80d917ce09ac0f280092ece097c03184e305de442c982406384c6000c26280d901160024bb38062822f0364004808b00061314bb382630de61bf48eb921700c5036600184c504ae022c57089950b7a03b404994d91de2036447f85fb079a1acc02682012a2201ac108880c81b3098c4ca825715c203b47788003098a097c08b820127960dfc37e80d92afd045e045810b267d018e2d48cec8007018c4ca80090006018c131825f04ae022c57081e51d322e74648811722120814abf82e918de19ec5f5411784c600244f6400380c6265408b808b0dd61b8c2f3826303f617ec2f8810b04be095c4b481511dce38146d7800302f65bd422d974e82f7022c37185e704c607ec2fd825f01e63a1c05988db2e9d045e03190af225208748b8406384ae022c0348acb21ca0f5c031834f1c0d018e0348e0704c6095c56595170afa03b477890e501e6076c12f808b0ca6080439d811700c6233415f974e822f095c045876b0b95022e12f82270116098c4948659044208f4077817b06d6095c632972d03b6002c14880df2dea48fc7fe8af3219e442c8ee822d022d05ee13180f124c201349a190c90162235432b8d9b247e1d443648af309ee41b40bd423d84c61964494822704ae08f40418221044e08040858b3b1ca5088613186591252089c12b808b044203bc11e82571fa2091c10085fd0b82092e27b8322848f07fc078809918ca5cb45dd422184c6089c0a5859d0cb20b1c494829104ae0e5c04182470402042c125824f1dba08843f38efb2e5a4a72127c3970296037c01b824f20ce055c02a90af00f20edc1b8424f872e037c6b8882b19b2184424690f48497037c964424784c624a432c822704ae08f60f78ae1132a03cc07694d905a21d4c15e42278012022c131865901de2b84034800904c6079407890c91d3207ec7088e7f08b5022e2b98227047a002403485af011603c42d7806900123a64077408b84c6002c32c80ef0132022cb869502847b15d412b85bc844f095c2d385f315e616f210cc25f03cf01fc1c441c981e207220f2c00929c90786014804524be1a2a0eec0172d49071e00b8eae837f123c15541ab87a22cc20aad76f09021264821405980b2005c0d58059002e122412c88c502aa396a0dcc4190295016612c8059002e265202cc5d1002e231402c81558a92545a02cc15500b208b4005417b86fe5a820aac17b02a906c6268899482f705ec8008017132a098c984417b837204642e8817b0296108ca7e80b704f905ee0df81b10caa01040e383f902f5071e022801704c607920dfc1c7037e052a0e3c1b9002e098c026842303c906fe2e88017069606fc1fc8513012a1db41bd41bf8caa06c408c8033069201620bdc1f902f506e60dc814b008201648b381b100b219541a441b98ba2) (ReplayFast.packedGroup 6 0x117c9b784ff207d152e4a990488a93227c859454793de15142cc86d50a6f47cc90087ab02ea0724005426b85ce09aa156c537055a0aa4847453792c6401a22dc53d017502565aa845a81233a6c8509020805300a404a4003800602420f0c00303c114c6001864e8a5b00a434c452780062012047c029011d146600186c28a0f000c28344a78052129a066c0030199145601485188a27000c59a45118052409a287c0032b090ece00183b28a13000c32d40e9800603a2279c02909e514160019070875b000c1d6429980520a6226ac0290bb911460148450896f00a459344b5805230b2256c029177903e600180f8894b00a438744a380062a42246c003159d07f601481fc87cb00a41f24489800626da1f9c00307e5121e0018b008907000ca25448180062cda23ec02912450626001818884b7000c12d44758006308a239c0030c890176001805c88d7000c83544698006275a22dc0290d35112e0148732888f000c81a4441800636ca211c0032235105e0148bc0881f000c51d40d18052034207bc02901ed10360148da6880f00a44b741a5805206921fdc0030ad50fa6001938887b7000ca2c43d780063c021e6c0291da50eee001965e874700a43fd432b80520caa1cfc0291ff109260018248872b00a450741eb800607aa1c8c0291ded0e3e0148a2c870b00a487d4381805248fa11bc003046d0a7e001829e86ff000c558437b80063c8a1bbc00323190dd60148ff086e300a47ba436b8006282a1b4c003228d0d4e00192e68693000c912434780523a42198c02906610cb60148662864b00a465f4317805235fa186c02913b50c2600189c481d700a40754303805223aa17dc0290bc10bbe01488de85b300a446b42d78006448a16ac00315690b4600196be859f000c53a42c980522322163c0032af50aee00195428573000c93f42b580064c22159c029103502ee00180ba84cf000c13342ab8006237214dc00311b1073e00181ce850b000c533427d8006297213dc00314bd09d60018a6084d7000c52d4269800629a2131c00314d90216001808484bf000c539425d80062a2212cc0031465095e0018a50849f000c527424b80062a9a123c003154908f60018abc844f000c54c4223800629da110c00314f5087e0018aa0843b000c5214219800629e2108c003155d08160018aa883cb000c54741db80062a0a0ecc0031565072e0018aba830f000c549418580062a7a0c1c00314c905ee0018a6e82df000c53e416d80062a6a0b5c00314b105960018a6282a3000c51a414d8006292a0a2c0031471043e0018a36821b000c52640f380062afa077c00314fd03b60018a5681bf000c54a40b380062902058c003151902be0018ab68133000c535408b80062ae2031cdc105d211f2029ce290c263822023c2cf213d0006262800101320b3c0319175008e0e5c50b83a500ba0a54bba80b2808f02bc1488047059e0a54029804315de44ec04590d280a7005c2cc802922ae435489b8c05244e1a14a3d871f110e0b1c91c84a3256e454c029816b1baa1c4c3998759120d02be167915d22f6437c021808b88ea0aaa000c09903f202bc8ba82cf0116166436d80b121aa30149ff8887000248e495b82c7059202ce91391368163010c44293ff060502be8ba82cf00c642148459063074a11d42dc82ab0db600f490e8da31edd02668ba82cf0132530414880af22ba010c1d286db27fe149a057d4c10522011c8ba82cf03f2249c0458599059e02bc86a91370db6301416493ff110e000495f40af9b5a22143e684870f0638f438f90dc813350840239175059e424c84280170b2e0e940fc9063124e38f483e8887111a0b2491c881f137a4adc8438001096e0d5c1fc87d4812b1c4c72e87328123073c45a407988521ea42194071825a17a202fc059004301e403886ab00421dd4014805f0a7a1774392407180e232441748bea80bf01c401089ed19222cac03c80e319a214cc05781830f721ed442c885f2afe0ba43608beb137e1aac02f84eb01a6339410a873519d501c696c802199da038c26d8b2b00424ccc648402199da2cac03c8777012231bc0108beb0d560f1c038402182ba038c29780211e2e0c5c39687b504aa1ff49ef8b9c812301e4595816517d60c8447c407981de4b645958cf101c633b409082eb05ce2fac62080892b0631ba03ac10b040101a69a084fa80ab12c47d4404b968a30c41708bd4805b1e147ac402ba9b2265200fc6770cf221f2004d35f0295000e5708063003e3b740018291055a0ddc76340038006007c015839700c63b7407980ed00d2052c6d689550fa2137440f8e591e7e3b1c087926f0736042c7a3400380c6007c00481511e8a1894001401f829e00240828151030a0532004c0690296018c13180090402042c7ab801f072e012c0a7802d0dfa3b94800874f12aa0fe420380d30299012e034814b00c6098c76e8f411e8e124c4aa83f902da0fec9478f32805b03b40798e58803f01a40a580df005600dc00f805500f21e5c3c988210f9a36b485890b7092601d200fd06721de43d42498d70801303cc076825704be01a40a5806301be07640fd81af003e00ac0a7803700120f240f386cf0122025402583db005a014c4c592c307f2369204ac0df20923aec81b409181e601a412b81fb003e097c03180090792079c0c380b1012a))) (q (ReplayFast.packedGroup 6 0x66412a8dcd025a1ae407b95790fea0b1c4dd971b174903de1968fb30649034e2d6805d056218ac08583cd01ee034c0fc8385177d03de09586bc81a7034c08583ce81a704b402e80c10e261c6438f85ad002e034c1fc862b01ee017435c83cd023604fc7a78315052645d436d908d22b2182c8bf413f83423f82069c05d0d72030438985ad002e385425980bb090e0c1c6318315052645d47b78dc51f4903068eb869e8047005401181f111b5017602e80d3051615dc2c2857f2d4e03046cf830c81830304043805d01a65a9c143818d12e22efa060c05d01a60a2cb5392cb0d12526409f9283059a030209fc017126d04460c68970821305ccade40d38212034c1bd86fc81a7067c04380d31d2e042c38997590949034e0888065802e162202ec065033e021c069805d0c6218ac7b481f11e16066497b405d80ca067c043857f0d0a0e4409686fd03fe0172069c065033e021c069801704ce0fec2d6868500ea219c04082a108e5034e00b808f9d2e1622032c06501a6073404741118b5a519a069c0650ede0442047c0d300ca1dbc047811182921582047c065027e3f44047903d039a0524088413f8dda0192088c46d04de3c22047c543053a170c62182dd0332023a060c12d0671023e00b899103ad019604380290182023c213841f00ca183c74992b904023f4414089a31eae233c18189b8811f023c060c0290182021a032c029010e0194060c0750d0a06b2032c02900ca021c2138425214e0304100921703de044473189711ac5044668790af23f646d471f919c818301948538029010e109c624813f1a1e233a032c029010e107c21384250146005c13383fb24c641d4100807500ca268c2e88323046a00841138cd501823372047c087011e16341c8408f8052023c088821704aa09ca10bc60f002e085c00d80231a2909ce30793450052005c13393852e52073c7364111811e00a400b811104ce4e146248d0f1eb5044600b825b056d023e0148087002e023cb94818d040204445df825512e23a72088c029002e023cb948201010e06341fd82831285023e043808f031a04444a18d991f81023e043801704ce18c40c6811110ce126c498405d93de3af2014c069010e005c151826703fe07e402e907528ea018401483d7056d017600b80870c6201a415181ff0c56099c198818d05760b046e7827300ba2fdc11483db011e471c0308903073201ca139c2c1010e18c40348017054607fc315826706620634268823104e50b0615d953d04990a8e043862b05760954a9e821704990a2600b819b01ba4bdc13342378baa4d72052c351073501a60ff8069010e18c4315840705762c44a9e90e30499021e16f808703fe02941588068814b0b7c043885d002e0ee405285ad0e3e02ec9868409011902960438081014a3d5c2c18ac706d5029604381ff002e361411b408785be005c043893703ae02ec05285a7077a4a3c1ca8451075a1b32052c0170546021c18087490e82005c49b82df067a13b49a4834104ce1c9497b853f032e0a241609663132e0292160c46d25f20b02144c53f0176005c49b812d124a0a2422e836b890e002a1a0c255067a4d2416f808706021d243a08017126e13149c287250a3e58d42bc433d810e005c11b4301802e0c043ea8236810f02ec04340d3802e0fea043c00b05be15b404380d306d60d3421140d3802e0b7c069801705be15b4100824d00f6090c54b826685bf005c0eb80bb05620b7c2ba85a70a22002c75a84a30482029c0c242df802e18cc306961703ae02ec16f82b100160cf4379876b122a3a5c0ff9065071a0c8c1b5433d8176002c00b86330c1a0b7c158833d072e11d4204889d01760b7c00b86330c1a0ac4005833d08ea075c1ca8e15079e3ad41e2806101020e3c2918d1a867b005c319860d2c2e075c7088eb5067a2e3492b87dd04ce066c97b433d99a602ac0b642dfa802005c82e824c8563005c151c5ad1c2a02ec1264299a372063ca314163802e1a8c389844b031100d60b18034842719341ce89c283a718c414c842081fb2a141094041a13a500c5a9403f82aa052a002cf910d2604644f794b10696539401f800523fe01041e0859b23fa07441ef80b71b621f2c20c91c523b60cf42db860103f21f1c07e86752291010601f811913de069a002c11913de00fc85890b7092e07fc8598005008207e483382b120fe03f40d3c6f305bd03f605b86a106da10649c54041a16601140a5804108fe52dc0308084807f06e40e9811901fa00140fc803e81fb074c2e894b1034e03f20e9c1ff17ee152a01fc03f037307fc2a4403f8232011401f80fd07be1f3c44081a729623ad48fe80b7092e0e8420c837b05460b1420184672295069e08c89ef008a052c24c8d7106f607fc1cd806105763df207ec1ff240900fe08c85d11d6a1b54900803f0e9e052c42e8c15045645e201fc03f023227bc43b87d1103e0aec022837b1efa01848e58d610776052a002c0050a8a15242a38952800b34cc4f7800508be42c485b90ad2166165444b83410ce603f445588b1115a164c3d6881f0f0613f427f89872156002c6ac90b503f2419c0e985b90bae1f1c30f85ff034e06e494a445f800a1fa42cc80051a6627bc29b803f241e21da002cd3313de41348239049208640042ca8a13115622cc42587d310ee54b40028d430296) (q (ReplayFast.packedGroup 6 0x4b2c0114149941a008a09fc9dd004504ee896835482630e5c34b412f852235ca036c06d004504ae197802281ef09e41c240ed86320e2a069c4e10be9023e2f28342810f0fe424640738b0a0f9201cc19f004500b698384ab006900a6054803927a6052a011c017011e008c04380290e0e18ac318802d0e160dd413380730d19023e01680870c56008c3188375002e00a41338073011e1dac2c4808f01a600b4043862b0c62005c01482670ed6008c1ba80730e16063427d826f18a5034e043863101a6023c3b5802d0c56008c1ba80170052099c039870b057e5bec42789a1083e11ac00540d3805a021c31580230c620dd400b802904ce01cc162408f805a021c31580230c620dd400b802904ce01cc04740af829623943f38f2f18a501ce38c871312b212d2014c02d010e02fc01692f70336021c00b825b20ae1dc4318818d004631c42c4967b005207dc100402d810e008c016801704ce0084039805d0c620e1c1598651094a11f4220402d810e008c3158631004201cc1c38f69005a017405786a309f502be0438023004218c4039838705661dc4047c18d0e4901ce04380230c620634010801728ea0624133877118e20a24b3d402d804201741fc801709da0df40698588804b080412a82f88047008c0438017004a13d402e85070b12008c0438289002e009427a805d0a0e063411d8029089239443744025810e0a24318862b031a058c210918104765892011c017010e06343158631004203dc04785891f9e13e48b891f5004600943838f9704de2dd4690825b1d69009600b8087031a18ac318802101ee023c2c48fcf09f245c48fa849b00e6008c30e87250ee22c340168311063e009477c86dd2cae2c22047c087017e0082039c087002e06343158631004203dc0118073011e03b4097831f025602bc07981d90a4a1332097c087031a18ac318802101ee005c488807281db005c04780231a622d640e5815f1eba14a40714073802e008c0398d3119822d640e58d2b02be09540db80a702723c845d44073802e021c0c6862b0c62008407b8d2f004604bc03980af030e091c07981d904aa1d8409c894b01d904be043818d0c5618c401080f7002e2c745ae92f705ce06641c08afa81ef1aac6548420817f1c4c07b4073802e34bc04380a7004218c43158023017e0c6403992f703320e040978c8305ce309a097c18d12e21c1c07b4073802e00840118267143a099403940bf825e34d40af8525017d04be6c695e909963442095c0a7120a032468887f11a25023e3b187691a6d01ce65e8cc5030e329c6608cb7187204ec58e4023811e021c03987050256008401183e317be1c9470c81691a8104ae38280f7002e3f9c2c440f78c620fe4353844b011901ce07b85a70216023c37a810b0052023c00b8c4904b6099ca3a8021058a08a403984f1064503de04780f70256021c1fc87050c621dc482b872509f61a9c225812e8257021c02e852d09f103de00b82670052021c31581d30402092472883fb08d211241a28021058a046419d87ae811f14ec0434069814e002a01dd71b0b55008e00b87190ed61622010c08f1eae008405d836a80430fe4047803b031a18c424d80210e020acc383801d00460a32010c08f1eae00ec02e80170c3a3f9c392811b0ede1dc42c48069004231a407b834b2c6e539401c82310a322b8c56e86cb15d503de0a5839b1ea207ec4aa916d0425023e01d86850e26023c06083f901a5023e22580c080cb08c456f403b811e4b64032803b00ba37dc27b403ba43e023c3ba81311146158c0cc96e1176e017404787750262158c096803b03325b8445180f7032601946998bb302561b7c01a413180ca05ca01ac1ff006903de38f808f00ba03dc04e8e850dce0194451856303325b8409686bd02572ecc1cd93cb1cca080207bd21f011e019400b92d901ed03ee5f280e3050a2ff487e8bd481ef046c0f3892905a2370431d80c911e1023e032808f01f6052c90f805d013a00a401092ff279601d2047c0f700ca420c07d814b011e12e400b802900ba08046348e1f0cca04c40aa82cb176d023e032808701f600a40a5908300420fe4b5e8f5112aa124c0c6808e81ef01949e5908301f600840fd839a8043017426280170c3a008413a8be923ce2f8a047cf41238a0fe407d90b102960e743f34065811e019407b80170a1101960478065010e03dc0fd95d113e61292032c08f00ca03de06080170e2616b402e81a50e32153c1a2408f811e01d402e80c107f20ee4069c5ad011903062d6805d002e06943ea408f872e017404780c10786420c06983f9010e13bc08d80bb090e5752069c14b21061f9c83f90b720ce09c485940c18402005c2fd8588811f01741de85ea80bb005c02e8019011d017606080f718920174069808701f600a41fc80190646420c0a587e7215e055c76e40f781a600644e080871b3e1292069c0c10032005c0cf81fb2596099c06997411c21034e4e08d9f03fa183c90d83d48183006402e84bc8033034c965810b010e16b402e801701ee00a43b8862b25ee066412a8dcd0182276430a818900320802060c5ad00ba034c96580870c564bdc0cc8dcd01ee00a412a81b302160f340608713002e18747b4844b2776062415295791f9e2e5cb8b8c4a81ef034c96580170e26042c04385ad00ba1dc431592f7079a) (ReplayFast.packedGroup 6 0x398c0668bb2811f03ec35186a9012e023c1a740e7859a0d9206bcd670481025e01395bd00c9023e433826680cb008c03380270d521dac39380d7004e008c3b587270e061c1c354832b16aa1aac07d8d6b00ce1a8c04a81f112d61ae4047824310ca4ff400980651216073c04b4065a7c60e6c03240d7a2fa01d2066c11d14620e0c0bb81f4811f0924298407191861a42033c6a900e21b8404c8ee7069e019c0fc808e80cf01c404c834f0e0a1b8458894bd004e1aac3b580f9019a01e486180672aae1a42066c07101320d3c38286a90dc23b9c58894bd004e1dac06b82bb1e92072421940b588660da41a484f281331aac01386a90d460b240108b5480e3042c01386ab00ba011ea0b9762804f1a8c35480b5004e1c7c02586a90d56011c09690212bba45dc038848f029649ac8b540718d56012c013812d20420c2438a86a30d5245c41a784ef10ce0facb8d95f0808f009c38a86ab0ed602641aa834f08e201c42e39769008d0266013871f0d461aa435582c910ce04b403890212bba026429e8539145e0d941fe409980961aacaf8830907d6135cb8d40278d5604b4013804b02460a9c800406da5ee4b4c0cb8978804f01b435186a9004e215c43382c90a3e1aac04c815115da2b0457181bd019a2bac29e853904822ba4a0d83d315b62cc4830807704062b7c3be8de8819b1aacb8d8150813301b4355812d0d461aa4013885710ce0b2431a87510e3e147c0258693024206d4066817b0306093c19480cb01ce098c2aa876510e221b424f952710b2214c41f885f06960dbc24e843b089a0f44b3e81650a760264b248735026a130c13440e7830614f429c81651f3a05d404c40cd836a012c090806d0d461aa401388670592147c35580cd0a7a14e407480c701ce2ffc5f7815f01521eec97940e78d561aa435180270592219c29e804b024214e407488570356031c19481b50ea21c5428f869302b62fd40e3848701cd071e0af81b502421e7c3cd885910a620fc42f878d093a391c39a8135089a0dbc2618bf282b7082c083879b0f3a4acc3db92d325e6080c0ad815d06162f1a0d5cc0317f2082c60c40cd836a012c090806d0d461aa401388570a3e1aac0668c1d0aaa21bc43987b70f4242ea066c6a90d46009c16486ab036a012c433851f035630045b78319014e2f249f880cd0f3506ce0538298819b4acc41f885510be4b4c723820306de395c1828de9182e377c39a8c1080db1a8c354804b0d56131403680cd0d02136c26e8be90302447449a40cda5b20332074cb6d16ce082c5b240cd898a1aac066804b09920c7c29c853d00da131435486a3004e0b243558e9b17b203a45e98add041609ea074c0270ea21a8c3558b03193223f425f8d8f1dad01b6190806d009603a426d82e9163503a603684c501d105d61e9903e81d31aac066c54303e901b626280270ea20f1cbb140278e2a01b496c876b06aa1afc02586ab004e1a041908090804f009c29d8715069e1c7c06640278e2a01b497b81b30ed61aac096826125b20d5435f834f10fe147c02590bd01d21a040138175182e0facb678c1082eb05d40e3815f089e09a460981211ccd071e04c8c19035704840cac0a70eca0a620bac12d0242413a013cad915ce2ba457580270aa903a615482a706424014048c4db169901b638a876b06aa1afc04886a905de1aac43f86a31bd21864b4b90bd1ad601b41a7804b03ea26b418f8bd91d361324b6740918d560c52036c7150ed621fc355832103e9012e036876b012221fc0f386ab0095024635586a90d460b24010806d0ed65b940f386a30d52215c071809102ea0654074937f07d106560ba809103ce1a8c354886710ae038c0be82c9032a079465181b7018e06ac0738e230f3605740af883f18c232b49bc8539219506ae35186a903ce06540f282c9194605d40db886702fa1aac01080a301520b8c29e97a3059a322421880770355065604886ab032a070e0968309204106560ba80910d461aa442b80e3270e295440841758122079c35186a910ae038c164821d162a2cf41bb81c326f61d9c19a907b21fa2d1c4088b25108e5e8c9bc840505c5024604881e702ea0c6c58a4175864202460f386ab15ca2f5418f81e70d562f54142806d0ed602440118c0b2dca4dea07dc6a30d5202d642b819503b902463558ae503ce0244604853900b202d417197a31ce203ea05acbd501c64e1c40887a3050a46a403b921117c9024602c86ab15ca057c0f38bd5050a038c3b38f5d00da079c355851f242203ec16c869c80db079c35587150e0e1c4c382809115ca0a145e28c0917aa0c4c0e38c0b016a04b407190210ece01b440887bd0f4620bc0ec817524222f9403b80e483b30c4c0ae94a51aea51a417180a307a20b3421841c783ce1aac0488bd515ca1c1c5e283130e0a3024142852526f502460ec87fd10121c1c0f386ab016a103c04880e3038e4bc20ecc1d903cf098416541d98e0a1c1c37c86ab025a02440e3902103b20a5c17e4091825a02420ecc11f160d071e187831d160d02d617d81c680db2b9405a8bc4802f005c03641d7802e36f2083c1b7020d074e2d088b8839705242f741ad96be008a088c1110f89069617280228343142401140738aea01ca0cfc01708e9064e00b930c831b4b640114189802e38520c3c0610a1d058e00b81d682ab)))) (q (q (ReplayFast.packedGroup 6 0x6fc85780b7001a1b3c80081f920ce0024002810b21660114852808506f6016c01b8495203a13ec85886830aba142a01bc2e705e900260048004805f00dc76e807d03f2419c85280371dba3bfc01794ff01d62724856907f243e43aa006c00d0296046477f85d1073642942db87e5002f0fe405d400d800a500401994fd216a058485790b10916005ca6890b1215642bc1cb83b5214a176c443877f001a42b434180470942462485e4047a4fa059a006c4010019005e90c8005820a07fc85990b7015e052c00b90af0da640042488595000a0ed485285db111622040264005815e052ca00810503fe42dc00b90af2002001428f95bd008e4bec1f940af83fe42cc1a580af072e571c05bc061264502be0829001216e12640ff90b303723bfc4f7847e809b27bc2b44033802e52f402681050065013600b94bd280203dc02680d91e89013607b8105002e4d7c1cb804d171652f408580b708325004057814f204103de0828017297a0cda057c0a30456477c9018f45239205842db8057054e500c41581df0db206f43e587cd0efe1e0c70685d9087210dc96b4017a41202da001c065002e000c08593851329000e0828065002e02bc026936f077a02dc28b82cd171208049c287d706ba38940f681eb01623f2c7be8003095e34cc81d40af872e02ec1fc89ef02961f9c19b4017872e008ca0081490176107c1e483f9084e02742d388a3203e07ec00b806500420a4431580f7015d014ea0b941500a50386476826281af14f406b409f83b2315c77c937f059d026611c806480d71c7c38d871502e2107400d853b00d623bc04c406b8d4e1abc888401b821605c400893f312ae107429d80670e3e07dc02c809f09a6006c1c984b1075d006e38d871502e214ec00893f303ee016400d841d00ce1c7c030806b01b6038200dc3f7003628f204fc43f23aa544a02cc171082a01641e781f70022019c04f81dd1abe134a04fc1710a76105402c841d00ce1c7c1e7801118ca490c95e405983ee05c420e84150a76019c38f801100c20ee46c881fd22e2016412a8315010233fa02cc171083a07dc38f80110e361c5429d84151b22027c95e90e3248a19fc7a9825500b107f663292bd248a34b20fbc171083a14ec38f8099813231920b8c0bb02e1049612082e3024a2f82033c45b0a7a14e41b182fe80b3016403341a580b206920fac0590a31068602c81a081c7016407141f380b214120f7c059088d04ae02c812a83d701640f541e980b258a20f2c0592e51077602c85c483b3016432c41c780b20b5a0d5c0592ad9067e02c880683130164576417b80b22f2a0bbc059161505d602c8c8282bf01645b8415b80b22d620a6c05918a904f602c817a826b01640a6412f80b23072091c059175903ce02c80f281df0164077411d80b22ea208ac05915a9041e02c8b3e81f7016457d40e980b22dea072c0591a6d033602c8b5c8193016468340bd80b22fe205cc059183102c6159861b1ed102a60a4819e8133094495e4097a85a0eac4cf409581720b4200bc0170311023e23c827480d31d9c7b0404b8162090405d8068804b009404b8bdb0096046c94c808e8097025c0258bda811f023c13d805917ba02541b78e4710921e9442087b715ba3a6c85d40958132025488f8bd48133025c5ed8095098a2f54264904117ad025e04a84db17a90256047827b00b22f7456e8bd5012e2f6c29780c9014e025204bc0970236012e02c8bdd004a2f540478435004209ec0259741059a14f405e814b085213a423d83d10c0e2f5a025cbd504f62b74047843500b22f4402580a90a6614e474d812d01763d9204bc02509de3a6c0969044804b2f3c5ea8add011e01645ee8019023617540128d8b17b5009613d8097179e006408d808f00b22f743af85d50146009421a802101920b3429e843107a2045204bc099012e009405ec53d1d362a1a04cc09717aa2b740478435004214a42a08bd8812f2f5456e827b00b22f7404780c917b61d942979462804b2f3c5ea8add04f600945e840958eca518a047c01900b22f7413d811b011e2f3c04a8bbf037a01dc273926317ae04e404c948b012e1ecc45d81590fee12145ea4097812e09ea04cc27b00ee216c04bc7a101ca029c56e4095823601645ee827b26222d82047c05917a62efc13380678ca203740f4947724ae59cc16b820d013e04f47c080670be64e12033cf6905020e12032c05904cd012e13d8bd917ba2f445e9931710921e940838adc8083006408d402980221bca013c0bb001500961a68028803300443b5858109aa052437840118216019c03280412ea6009403286ab00820064013843d00ca0104ba9876b00964f8c0088013002a4b8c12a84a6809735ac0338041004e012c77490bd1225010603286a30d521b8404c8ee70c7e4b640cd804122860d1a020c099069e1c0c03286e1041e2c44013804107de025c03c404180ce35ac3b5804b01321aa43708ee700ca009c588972525b200cc1a7808f09da3e5c2da8703041e1a8c3678041012a22bc4ca4041872e38e41d882f7055a010204bd2bd26de0932047c099069e1c0c03292d9004e1b845889725041e35ac03386a90d561dacbb588f5025e023c03c950f0e8d023eb3f8ecb05ee3bac05e4065804e0194ade86a9011e0acc01380651ad6019c35584ef09d6039c03a81f303e2) (q (ReplayFast.packedGroup 6 0x12da009c02f0ede016c00992cb2d7656f492e851f025a065c00a8027002237c42d8801b0d621a147a780532de21ae488f8030804f004cade851f2d764b2c02d802700324a9c0294027802600bc96580271e12009c00980150ede49740cc802f025a5aec0198751005a294c1b684c105a612ea019c027002600543b7802f025a56f4b5d805b00660db452489671b7e5bc422e911e8067004c017812d0cd2009c4d9911f1201009e00a8013004e00a2016c901025a11dc84d9042804f17eca794015805e004c9658015025a111400c8f08802b00bc00995bd2596016c008801b0176439a009c02f025a00d4016805b0026052c00a890d004d0056009802d00b600cc00a81711185005604e8015003201540178dbf2eb62914a4e83e7071100ce009802f025a00d4016805b017603c40a54013802a00bc0968019005a016c019800b007e004c1b681a914a61174274808e802700cc005802f025a015401a805b002616c490989fb00961fe476340138066002c017812d00aa00d402d88230026484c1b0804b845a412c9038c8f23e1004e411801300b6006401f8033001600bc096802d27e650641fa868521022674043403f805e1dbc29c82150ac6255c2d881a9032e145200ac035005a01541cb834d0296039c1b394f318d615dc00a81310ee611ba01ac0bb0063108c005402d803200bc01681cd127100b601684ef005e4b6449c402d805e04b412081b50ede158c06b853905c6016c018809d005a00d45f08ccd19962e447aa804b0f8a31b201ad4f305c65ebc8218eb1006900b604e94f305c613ac02c81e5005a00fa018c02f025a09040da876f0ac6035c29c8055006213ac02c905918d60cea02ccbe105d6334a018c2e30482016482c8be1199a332c0188f55128e0db463681a31e9d01661038c6b14a63bf4018c2e3024a33340188cca80ab02ec02e802f025a07fc02c8f1500a9016602e80052b7a4b2c017812d00b600140ff802900aa24e402c92a280bb07fc017955700ba4b2c014800b012a24e202ec76f00b6017429c802f01f2555c005807b01ae15c203dd70f057603e4aab81ff2546102c1f883f50a1a33dc32480a480bb228c017955700b60174394406985b62efa02ec0112cfe44ba02dc06900b600bc02e876f031a00840fc80651e7641d492b94750e0a18640994069805e03040d0405b80321dbc017818d00b6158c0cd802100d20194934820080d3169c0f4405b815205ca017c009005e016a029c2e3048204840258b0305da03240c28c7d00d100be166853d08662f340cd97412bc21dbc082836900a601ec03f86a70d5e4cdc20b802e80a71dbc029407b80f65d04166853d086604141b4807d09d22f340cd81970ede4bbc04286a70d5e0af41479417081a59ec9944085abc20b3429e8433020a0da43b7807faabe4bec39082c303de4cea03ec36d2eb60b0a03dc0090a8101e6a17841080e33bfc035807927fe01c203cd001091e42ba038c1f920225d74876406ba092123c8fb4055808e01540a9900080ab00148578047800a3ad44d98005034d011679c86db2e0d00f606680a701e50016002803d07f20e5c02287e7052204b44b14045877e052a01bc7e70295001601e83f907720efc1e18397008a052c00290a50f8606bc2db87e50a9200dc0b34045878642ca01ec045031a0efc0a580bb001600f41dc83c3072e16740fc804706ae208440c87d30f06015411690b3214a419c01b889f299d015690191c9216a533c1758dac808f0efc1dc8046809b01ac60a404581760ee41df83c3072e00240fc804700960bb40224047932a0fe47d692a3012649e2022c14b00161f0c85c865d02f100be0198429005e1a0c47b8994805f0044358802f07f20274148839700120114082803306d2052c05a859d0fce0f248589001211229144d88126808b01940048433085e0ec457f821b222100be0048065008e013435786a710ce0274393835500d600bc0338045085a0efc04e8200808b00cc1a4848100aa01141e440678012016e05d8e52809b1abc3538867013a006439f82b30e0607b41b884f4808f1abc03286a710ce027400485410ede011c3a4871505661c1c2b181ed0b9e066c1d8825300f2014c07e94ff00e1011e3b786af00ca1a9c433809d00320024393835500ce14f405d800b005e011c235827718fe2382023c0bb0016002418b846a805f219c52382430161002601192d90012068401c813f0b5a1c7c38c871300ca06942b1819b002e02fc0c981d724ae46c200bc5ad004219441cf4009801204240114009834a002401192d9002e00643b7802f073602742d38e111ffe310c1d3812b03de162a017c01900464b6403f40178012008c96c802128ea0192004c017001200bc00c802325b20e22017c02f00461dbc00c85ad0d4e1c7c38984ad09ee23bc4d4813a805f005c004802325b20b140c382011ca213ac03f401780323122004c1a500464b64032876f0012495c21f85270016003400b84b7035a3d5c243401780464b64004800d00ca495c293860d096a0b140c3807a801b173449781c6801300640108c692a7e3e1c0c3816308fa0b12002c009001a0ee48528005013a00cc0d7814b072e00bc0fc9067002e00de04e90b30b6e1f941ab881724720b9c4de400d801200e40d8400997ee07e48338005021642cc00490011dfe) (ReplayFast.packedGroup 6 0x34940188fd105ce313a01ac4e9006a09540908009020a0094a6c8e8c80a70014020403f807e008402a80530392015e00484c7133d014e029803f00aa485c029803f00aa015c9af80092172002404b4057807e008475a8055807e0084004810b00aa267c36b814680ab008401f805502160ad40134055821600244ae8fba80a7095401086cf02010136026859124721f2c7f79088809b00240188f8320c500fe006950700430064010403d806201d2017c2bf2106003a010c03d004200fc006802f09f6594c8b8807701be0c4412e404b80122bcc028402f807e00f4010804b005e01dc168402f801a00c46ff802e809700c4025800f1bfe01dc167403d807a3c3400481171e8900f60e4803c80970c6c1908b1e807b0024729402184aa00fc006803d004208f40b5810d0096063c065824b25ee18f4479818503761d940cb8bdf01161f24271852510de43143db932102420842025c63d0eca4bdc0cb87c910da4acc076823f12f60972010c03f001a012c01e804d06a62d6c0db93d527e23204010879a809b00fc006804b007a5c6c26b8009038a1d94a0285590a3e5c9463d84832785012e01e8bab15ae1d9405393c6807b039409180f3018e0714004803d019a5eac3cd87a101da21cc0ba97250a3e138c2aa403f801a006401f40418062080201fcce1007e33bc0b681c500be1d949689405173e09540b681c500be1d949689405015900fe677852f165900c60068031006b008c7294031806200946e9803480770af435c800e806b00c40fc92d900460414746814f1c3500c6004806504862652017c09f1df2026c62b402d85ce2de200dc01b09e9009e4f782c5001d0096006870700464b5405d870702220d2408581e104aa4bdc0cb83d925de587ca8b84d3040215f4805401b87c60df4039952f2cd6110c2308463059203447c08eb6802f14ec0068023288a00b2007c00d0036003c09e801704aa057c00c811b004a02f4055801e804b005c00c811b001e04f412a815f018e008c0fa8189004a21b443780ed0f6e05ecb92851f0a7602e46ee80e2804b24cc071401f838a50f4aad400f8032046c01782ed004a009c00f80190236005c017955b10e6220c436883f25660bb401284e50382003c3128165065218f4878803f03063fdc6c993570196558c101890f0f1a388413e401f8032046c00b802f2ab621cc441886d107e4acc438885905da0094272800f0c4a0aac14d80310c42188c3b28269053e04e4943805704aa093c194863d064e43c400f85d310f60de44198d93019650340a896492a0100be00b8019006a1fd493b887110b25c6c08d800f0c4a0bb40128d97005e0104025928706de0954011803a809709545b5402f8032005c01a87f524ee21cc3d08023291e13d401740358062006408d800f0c4a005c01a92772e3621cc3d0807705da00946cb803f0082523c254901a808309545b3403f84aa008c0f9837d007701cc2de4035803224ea018c0191276006408d8017004600c4176955b04d6009443692b3007600fc01a8203104d00fe01880190236005caad88710f62070413481390612056201dc0190236005caad886d25660bb4012826b001e00cc786822509ea00d612a824f0b7e3f42019c00503f2287a018c0190236003c00b80230bf2028c117802f26623c34012800503fe00c485c402f8146267a007c0191276003c28f8023282e2d5400b8019023600bc01982ed004900ce12a8f95049d00be00c811b2bd25c6c43c8813005e09541078ac10a4a2db2017c019004a54e40bf400f8032003c00b802f038a1d949689405023600cc5b182550159003e00b802f25a207143b29405001e006401a8d97127100d600b802f25a207143b29405275e18ec00c803516ce09540314035802e00bc0e2876525a2501401a9325004647fc8fc803b158205f405395f1053100ee0028f4528ea495c1d8841d0296002c63287db131a43ca01ac041002e00bc36d9324805f005c00c811b005e005c00c811b00464d7477785d10c6a18ec31e8183049e03748ff804d0fb9003e0438017001e006408d802f002e003c77795b90c7618f44378183049e20ec03c403389c208da007c765038a4b449d79325015648dc438886d10de21e4a0287390e6e18ec31c863728c61ff442f87e31076063c0c880c3018a48ec2088413067e0ea42cb803b006a140c1f08ec910721e2c01987c104da0d6c007867c806b0cfc01a83e11d9249443c588170f82115c1ac403b83a20754119403588b2205c1ac845508a64b92007c59707520cfc01a87d300663fbc11981d505e6003c01d83e1106a4944440881703a625dc081403b8a06116445581d2806b20e445983e103a6140a019c7df0fa608247f782328063005c08d89b90baa00ea017c4d9050900b61f18bdf122e14ec70c81690a563502013c255049d005e00d801704c62bac0db80e1025e4fc49e1879b17920086959870700d9006e01282ed0081005e12a8b6e802b0ccc03240138d1a1c8a006c013179a066c29e95e1005e0054394823b004206b40068448802b00640098bcd032e5d0429e82cd005e1dbc9f98957002a006c383941525de005ca8b401b8ede00bc00982cd0a7a00644ab80152e8257845e68199003618c4a0b806906d2493a00dc01912ae0acc393801700c900561fc843308560084318808d087e))) (q (ReplayFast.packedGroup 6 0x2e00180050096001c00c801d001613945a5400b803a001c005401d8046004a00ac0192ca6002600180090095004e001803b004a267a004c0c7000e0084004971b0ec2393402f400996524c440ad40058006131402580190062005c100802100660b9c00280ef000e03ea002c63d00420ecc173800506e64c440b7400580420b9c4ba971b0445000e001810b0011000e0028003003a003400381428007000c01440099eae001600680230026001404c8003003e042c00480150056198200fc031000a0802009c035003d001600680370012007c00281f9002600dc04c8015004e00b47c0802f1a5a014201bc037003d004e0028038801f004c007403b8472033a01ac1cb001d00569318014805f035400a402d9bfe003a013c277001d007614882d080230a44163400180024232004c2cf000e3be2000c009000200f401740038006007a004c009006a00ea004c0090076042c02740098076042c1488011007e0e5c0019367001203fc4cf851b028d0046008802d244e010403281550f8a00742bf8577004d010601d8065078e4b6400184fa80770004020402d805a07ec085803b00ca0554021d2f713025ae201dc065078e4b6413f402d80220504000820103e2019496c80230b66009e3b8895a8023009c01e80018022003c4b18b93005a00440078963054e07fc0fc8295055e001401c819d00860004577803a8087001401c83dd1f6100ee1168fa0806f17ec0028028805b00b400880f8805b00444b1800e802300340168011031607e40ff8011052200dc0028105072e008c0a580430fce404cb83804527fd00de00890ff07b500b6016800500720bc4008402d83fe00441ed806107f20a440f1834b009900460168037009207fc023923d005a00dc1da800500720044965805500ae34b4029803b06da140202ac02d0022095400280391ca600940674011806e00b40ff8047076a00141cb8065047251d402c8011001a319c69681ab0ece1284a278055059e26bc115822d193901660168037076a019411c81f903fe00148e190ed23ee411471385991b92368201bc02d006e001401c839703fe0a440a58dad1ae21f9c3e8881f00b2044c03840599e725cfcad291d8806f00b41cb829107f200da02bc1e703020dfc0038090805b0034016404d87361f9a016c06701060aeca9e82c5009a0dec0ff829107f2008c219842d09f65c9c0a58955005a1f9a026c6cf004100b603583a5223100ae01382b51c36055c4134007800e009c011802b000e00b4b0e804d00ca000c02b8031134e0ae202bc99f02ae50b2026c0810836009a016c00700461dc43e28723004e041463282551c2d001e003810b0056008c001899509a212241e74007804600ac001899f014e042c2cf80311ed60e5c0168065039e08e402c8f6f000e015ca16811f0099015e1488c6500ca09140948962800f019411c90b900ae001a02cc011063e319a026c10b21720134adb90208097095400a402d821600c4100802b036e0954037802318ca080c001899f002200541ff81aa8057029c01181b7007e008400a86cf018e4fc43cd92b30056319410192d300be034c173819f00ee05344cf8033285900ae00f803f004a00aa00ac00d00ca006400a80590095005600a8b8f005a01b402582e716f20224031404b80b62eaa016c06900da00345d5811d00ba00c40398b9b005a17542738fd109f22b4c18c804b22e901ce02e8069001a2b4c18c801700da2eac4a8917080db1b3c0088021002e3a5a034c01900b5017600c8b85001a01a45c1405b80b605f4034812300ba2b5a034c05900c9018e175800e80b30bac007805b0aa2008c27282e7006205f402c8ac301d20176090852f0329016e02d800f04b20c840e1405b82d6154401180a100ca00c4173825700b302247e884f5019d014e29d843c809f04b40134035809e042c013401f807e0192005cb4709be2d6a001c053003e005c00283b70006002a00fc0090a39005e0068019002e13d200dc0190479005e27684e90036005c5ad80311fa20b9c57c4017898a13b4274801b0062001401a8017019a04d400f85d100b2090448482550229007e27680cd026a0df42508031000a0e5c262801f00b2090405d80ab12123f1cab08f88803f04d427680cd00120fb492281150a6a007a00bc4c509da13a400d8035076600c40028017021a095412c83cb048201644e882e7021d01661be952f00e6036c74783c906ba0d7c7b483a308ca3df200bc4c509da13a400d8035248a5c6c1be84a1072e005c02ac009006243ccab091c8802f5c6c0be927710da217c1be86250482005c1288ad12206148456294692c020f44226966a806b0ecc12a80352b7621b49598055159a5c6c059405580b25c6c02a8ad680b309646c995630406440c0a2405580625c6c1738fd1158500d608a80cd020e04d4af4886d2566364cab18203220605da00dc03509da00c400284c504aa3f4400d8055001200c402c401b89d206d427684a1098a0c640ae805b0ec24c9cbb980e302fa1bfc171971b0432081409b80f50036087a02dc05d024214bc02d405d81c605f4b8d821080b7057418c8dfb0f6a1edc3fe886f0aae1cb43b293df0245015602d812100aa2e140ba971b04b9016e071817d2e36076a02ac7610a5e0b9c0d9825e806b13a4276803500a9016603a87c480ab) (q (ReplayFast.packedGroup 3 0x1c1708009099e003c00881810441003e0018009002e001c0188fd1001e0b52006c0030012005c003823d001e05ba005c0030012005c003810f001e0432004c0130041001e0018009002e4b2c00282eb000e0b840024007800600340038009002e002a007c00f2ea50036006801385d60012006c00505c2000c0258007006200345ad8afd2e363f445a8400d8006002400b800f0051002e066800f00060334ba980fa8013000c00a92cb001a13140044005801a008c002810b03f6002a007c6cf0bf60082005c0030ee2010c3e2800e800b000c0258023000a002c00d80190026136c289401b8032006c00e84df0a25) (ReplayFast.packedGroup 1 0x130006002400b92cb0006002400b800505c20034003800b06420002003c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38717 : (runProg 6 (evenMask 217) (s38717,get4 s38717 0) p38717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h12 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h94 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4634,(R (R Z7829 u40 40) u104 104),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1932,Z5562,Z1932,Z1932⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3771,(R Z7222 u82 82),(R u84 Z183 84)⟩,⟨Z1274,Z4836,Z1274,Z1274⟩,⟨Z2144,Z5703,Z2144,Z2144⟩,⟨(R u113 Z2943 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,Z7413,(R u1 Z426 1)⟩,⟨Z1490,(R Z5128 u78 78),Z1490,Z1490⟩,⟨Z2315,Z5807,Z2315,Z2315⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6791,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z695,Z4428,(R Z7724 u94 94),Z695⟩,⟨Z1798,(R Z5447 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2532 113),(R (R Z6073 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z6917,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u65 Z27 65)⟩,⟨(R u22 Z1083 22),Z4694,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1967,Z5584,Z1967,Z1967⟩,⟨(R u22 Z2757 22),(R (R Z6422 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z244,Z3829,(R Z7255 u82 82),Z244⟩,⟨Z1296,(R Z4876 u106 106),Z1296,Z1296⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R Z2991 u62 62),Z6713,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4154 u78 78),Z7455,(R u12 Z472 12)⟩,⟨(R u22 Z1517 22),(R Z5148 u78 78),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2349,(R Z5845 u106 106),Z2349,Z2349⟩,⟨(R u126 Z3224 126),Z6845,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u79 Z747 79),Z4484,(R (R Z7751 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1827,Z5484,Z1827,Z1827⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z6960 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,Z7146,(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z4760 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,Z5614,Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R Z6541 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3875,(R Z7284 u82 82),Z300⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5088 u78 78),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2240,Z5747,Z2240,Z2240⟩,⟨(R u127 Z3051 127),Z6738,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4318,(R (R Z7590 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5170 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4532,(R (R Z7776 u40 40) u104 104),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨(R u113 Z2623 113),(R Z6182 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z7000,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7171,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4816,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2121,(R Z5656 u106 106),Z2121,Z2121⟩,⟨(R (R Z2884 u24 24) u40 40),Z6584,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3998,(R (R Z7355 u40 40) u104 104),(R Z374 u24 24)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5106 u78 78),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2259,(R Z5772 u106 106),Z2259,Z2259⟩,⟨Z3100,(R Z6759 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z630 15),Z4360,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u15 Z630 15)⟩,⟨Z1754,Z5420,Z1754,Z1754⟩,⟨Z2503,Z6026,Z2503,Z2503⟩,⟨(R u63 Z3270 63),Z6895,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z917,Z4576,(R (R Z7802 u40 40) u104 104),Z917⟩,⟨Z1897,Z5542,Z1897,Z1897⟩,⟨Z2678,(R Z6216 u82 82),Z2678,Z2678⟩,⟨Z3527,Z7023,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7050 u82 82),(R u1 Z7 1)⟩,⟨Z1049,Z4644,Z7833,Z1049⟩,⟨Z1942,(R Z5567 u106 106),Z1942,Z1942⟩,⟨(R u113 Z2727 113),Z6312,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u1 Z201 1)⟩,⟨Z1283,Z4847,Z1283,Z1283⟩,⟨Z2148,(R Z5710 u106 106),Z2148,Z2148⟩,⟨(R u113 Z2953 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),(R Z5134 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2327,(R Z5817 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z6829 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4444 u106 106),(R Z7731 u94 94),(R u15 Z727 15)⟩,⟨Z1809,Z5456,Z1809,Z1809⟩,⟨(R u113 Z2536 113),Z6078,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z6929,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7128,(R u65 Z31 65)⟩,⟨(R u22 Z1093 22),Z4710,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1971 u104 104),Z5596,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2781 126),Z6448,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z262,Z3837,(R Z7263 u82 82),Z262⟩,⟨(R u28 Z1300 28),(R Z4884 u106 106),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2214,Z5730,Z2214,Z2214⟩,⟨(R u126 Z3002 126),Z6718,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4162 u78 78) u106 106),(R (R Z7469 u40 40) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5153 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2355,Z5853,Z2355,Z2355⟩,⟨(R u126 (R Z3228 u94 94) 126),Z6851,(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4498,Z7755,(R u79 Z751 79)⟩,⟨Z1834,Z5503,Z1834,Z1834⟩,⟨(R u113 Z2569 113),Z6134,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R Z6986 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R (R Z7155 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u88 Z1161 88),(R Z4764 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),Z5623,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6552,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R Z7290 u82 82),(R u15 Z309 15)⟩,⟨(R u28 Z1343 28),(R Z5092 u78 78),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u12 Z2246 12),(R Z5754 u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u127 Z3062 127),Z6742,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4326,(R (R Z7614 u40 40) u104 104),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5175 u78 78) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6869,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4542,(R (R Z7780 u40 40) u104 104),(R u79 Z792 79)⟩,⟨(R Z1867 u104 104),Z5528,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2634 113),(R Z6194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7007,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R Z7183 u82 82),(R u65 Z129 65)⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨(R Z2130 u106 106),Z5660,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2892 88),Z6598,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4006,(R (R Z7363 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5110 u78 78),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2273,Z5779,Z2273,Z2273⟩,⟨Z3111,Z6764,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z657 79),Z4384,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z657 79)⟩,⟨Z1761,(R Z5424 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2511 49),(R Z6036 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z6900,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u84 Z948 84),Z4584,Z7815,(R u84 Z948 84)⟩,⟨Z1905,Z5547,Z1905,Z1905⟩,⟨(R u84 Z2683 84),(R Z6226 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3538,Z7028,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R (R Z7061 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1069,(R Z4658 u106 106),Z7841,Z1069⟩,⟨(R Z1948 u40 40),Z5573,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2738 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3809,(R (R Z7245 u82 82) u94 94),(R u65 Z225 65)⟩,⟨Z1288,Z4855,Z1288,Z1288⟩,⟨Z2152,Z5714,Z2152,Z2152⟩,⟨Z2961,Z6656,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R Z4136 u78 78),(R Z7442 u94 94),(R u65 Z449 65)⟩,⟨(R u22 Z1502 22),(R Z5139 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2338,Z5829,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6836 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4460,Z7738,(R u15 Z735 15)⟩,⟨Z1814,Z5461,Z1814,Z1814⟩,⟨Z2541,Z6090,Z2541,Z2541⟩,⟨Z3351,Z6936,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7133,(R u1 Z36 1)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4724,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1975,(R Z5601 u106 106),Z1975,Z1975⟩,⟨(R u126 Z2796 126),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨Z277,Z3848,(R (R (R Z7274 u40 40) u82 82) u104 104),Z277⟩,⟨(R u28 Z1304 28),Z4890,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2223,(R Z5735 u106 106),Z2223,Z2223⟩,⟨(R Z3015 u106 106),Z6723,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4172 u78 78),Z7477,(R (R Z510 u78 78) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5158 u78 78) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2363,Z5863,Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z6855,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4508,Z7760,(R u79 Z757 79)⟩,⟨Z1846,Z5510,Z1846,Z1846⟩,⟨(R u113 Z2575 113),Z6148,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z6991 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3708,Z7159,(R Z87 u82 82)⟩,⟨Z1171,Z4800,Z1171,Z1171⟩,⟨Z2087,(R Z5635 u106 106),Z2087,Z2087⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3978 u78 78),Z7302,(R u79 Z334 79)⟩,⟨Z1381,(R Z5097 u78 78),Z1381,Z1381⟩,⟨Z2250,Z5758,Z2250,Z2250⟩,⟨(R u28 Z3080 28),Z6747,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u12 Z580 12),Z4336,Z7626,(R u12 Z580 12)⟩,⟨Z1727,(R Z5181 u78 78),Z1727,Z1727⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6875,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4554,Z7789,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨Z2647,(R Z6202 u82 82),Z2647,Z2647⟩,⟨Z3495,Z7014,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3760,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u12 Z146 12)⟩,⟨Z1259,Z4824,Z1259,Z1259⟩,⟨Z2135,Z5670,Z2135,Z2135⟩,⟨Z2912,Z6612,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z391 88),Z4014,(R (R Z7380 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1447,(R Z5116 u78 78),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z5786,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3120 u92 92),Z6778,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z669 u78 78),Z4400,(R (R (R Z7713 u40 40) u94 94) u104 104),(R Z669 u78 78)⟩,⟨Z1770,Z5428,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6907 u82 82),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u84 Z952 84),Z4604,(R (R Z7821 u40 40) u104 104),(R u84 Z952 84)⟩,⟨Z1919,(R Z5552 u106 106),Z1919,Z1919⟩,⟨(R u84 Z2688 84),Z6256,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3543,Z7033,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z7075 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),Z4676,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1957,Z5578,Z1957,Z1957⟩,⟨(R u113 Z2745 113),(R Z6406 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7251 u82 82),(R u65 Z233 65)⟩,⟨(R u28 Z1292 28),(R Z4861 u106 106),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2156,Z5719,Z2156,Z2156⟩,⟨(R Z2987 u62 62),Z6678,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z459,(R Z4146 u78 78),Z7448,Z459⟩,⟨(R u22 Z1508 22),(R Z5143 u78 78),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2344,(R Z5840 u106 106),Z2344,Z2344⟩,⟨(R u126 Z3214 126),(R (R Z6841 u40 40) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4472,Z7746,(R u79 Z743 79)⟩,⟨Z1820,(R Z5466 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2545 49),Z6098,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3370,Z6942,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7139,(R u1 Z40 1)⟩,⟨Z1129,(R Z4756 u78 78),Z1129,Z1129⟩,⟨Z1990,Z5605,Z1990,Z1990⟩,⟨(R u63 Z2811 63),(R Z6526 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3861,(R Z7278 u82 82),(R Z296 u86 86)⟩,⟨Z1308,Z4896,Z1308,Z1308⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R u63 Z3037 63),Z6728,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4180 u78 78),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1659,(R Z5162 u78 78),Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z5954,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3241 63),Z6860,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4520,Z7764,(R u15 Z761 15)⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,⟨(R u49 Z2598 49),Z6162,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,Z6996,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7166,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4811,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2102,Z5650,Z2102,Z2102⟩,⟨(R Z2880 u40 40),(R (R Z6576 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3993,(R Z7347 u94 94),(R u79 Z343 79)⟩,⟨(R Z1389 u92 92),(R Z5102 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,(R Z5768 u106 106),Z2254,Z2254⟩,⟨(R u28 Z3089 28),(R Z6754 u82 82),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u12 Z587 12),Z4348,(R Z7692 u94 94),(R u12 Z587 12)⟩,⟨Z1736,(R Z5187 u78 78),Z1736,Z1736⟩,⟨(R Z2478 u40 40),Z6010,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z6881,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4564 u106 106),(R (R Z7798 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5537,Z1886,Z1886⟩,⟨(R Z2670 u20 20),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3503,(R (R Z7019 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,(R Z7199 u82 82),(R Z164 u20 20)⟩,⟨Z1265,(R Z4831 u106 106),Z1265,Z1265⟩,⟨Z2140,(R Z5690 u106 106),Z2140,Z2140⟩,⟨(R u49 Z2929 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,(R Z4024 u106 106),Z7387,Z406⟩,⟨Z1465,(R Z5123 u78 78),Z1465,Z1465⟩,⟨(R Z2293 u76 76),(R Z5798 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3124,Z6784,Z3124,Z3124⟩⟩,⟨⟨Z691,Z4413,(R (R (R Z7717 u40 40) u94 94) u104 104),Z691⟩,⟨Z1788,Z5439,Z1788,Z1788⟩,⟨(R u113 Z2528 113),Z6066,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z6913 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z4624 u106 106),(R (R Z7825 u40 40) u104 104),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1924,Z5556,Z1924,Z1924⟩,⟨(R u84 Z2692 84),Z6272,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3561,(R Z7040 u82 82),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z7047 u82 82),(R u1 Z4 1)⟩,⟨Z1023,Z4636,(R (R Z7830 u40 40) u104 104),Z1023⟩,⟨Z1933,Z5563,Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6298,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3773,(R Z7226 u82 82),(R u84 Z186 84)⟩,⟨Z1277,(R Z4842 u106 106),Z1277,Z1277⟩,⟨Z2145,Z5705,Z2145,Z2145⟩,⟨(R u113 Z2946 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,Z4036,Z7414,Z429⟩,⟨Z1491,(R Z5129 u78 78),Z1491,Z1491⟩,⟨Z2318,Z5809,Z2318,Z2318⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6811 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z696,Z4432,(R Z7725 u94 94),Z696⟩,⟨Z1799,Z5450,Z1799,Z1799⟩,⟨(R u113 Z2533 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6921 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7123 u94 94),(R u65 Z28 65)⟩,⟨(R u22 Z1084 22),Z4696,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1968,Z5587,Z1968,Z1968⟩,⟨(R u22 Z2766 22),(R (R Z6424 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z247,Z3830,(R Z7256 u82 82),Z247⟩,⟨Z1297,Z4878,Z1297,Z1297⟩,⟨Z2191,(R Z5725 u106 106),Z2191,Z2191⟩,⟨(R u126 Z2992 126),(R Z6714 u82 82),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4156 u78 78),Z7458,(R u12 Z475 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5149 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2350,(R Z5847 u106 106),Z2350,Z2350⟩,⟨(R u126 (R Z3225 u94 94) 126),Z6847,(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4488 u106 106),(R (R Z7752 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1828,(R Z5490 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2550 49),(R Z6126 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R Z6964 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R (R Z7152 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u88 Z1156 88),(R (R Z4761 u78 78) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),Z5615,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6542 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R Z7285 u82 82),(R u15 Z302 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5089 u78 78),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2241,Z5748,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6739,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4320,Z7592,(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5172 u78 78) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5968,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4536,(R (R Z7777 u40 40) u104 104),(R u15 Z766 15)⟩,⟨Z1864,Z5522,Z1864,Z1864⟩,⟨(R u113 Z2624 113),(R Z6184 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,(R (R Z7002 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R (R Z7177 u82 82) u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4817,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2122,Z5657,Z2122,Z2122⟩,⟨(R (R Z2885 u24 24) u40 40),Z6588,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z4000,Z7356,(R Z375 u40 40)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5107 u78 78),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u12 Z2260 12),Z5775,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3105,(R Z6761 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z632 15),Z4364,(R Z7700 u94 94),(R u15 Z632 15)⟩,⟨Z1757,Z5421,Z1757,Z1757⟩,⟨(R Z2504 u104 104),Z6030,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),Z6896,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z938 u20 20),Z4578,Z7804,(R Z938 u20 20)⟩,⟨Z1899,Z5543,Z1899,Z1899⟩,⟨(R u84 Z2680 84),(R Z6218 u82 82),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3528,Z7025,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7051 u82 82),(R u1 Z9 1)⟩,⟨Z1063,(R Z4652 u106 106),Z7836,Z1063⟩,⟨Z1943,(R Z5568 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2731 113),Z6314,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3797,(R (R Z7242 u82 82) u94 94),(R u1 Z213 1)⟩,⟨Z1285,Z4849,Z1285,Z1285⟩,⟨Z2149,Z5711,Z2149,Z2149⟩,⟨(R u113 Z2955 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4130 u78 78),(R Z7439 u94 94),(R u65 Z441 65)⟩,⟨(R Z1497 u94 94),(R Z5135 u78 78),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2328,(R Z5818 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z6830 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4448,(R (R Z7734 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1810,(R Z5457 u106 106),Z1810,Z1810⟩,⟨(R u113 Z2537 113),Z6080,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z6930,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7130 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u22 Z1094 22),Z4712,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1972 u104 104),Z5598,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2787 126),(R Z6494 u94 94),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u22 Z263 22),Z3842,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u22 Z263 22)⟩,⟨(R u28 Z1301 28),(R Z4885 u106 106),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2217,(R Z5732 u106 106),Z2217,Z2217⟩,⟨(R u126 Z3004 126),(R Z6720 u94 94),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4164 u78 78) u106 106),(R (R Z7471 u40 40) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5154 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2357,Z5857,Z2357,Z2357⟩,⟨(R u126 (R Z3229 u94 94) 126),Z6852,(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4500,Z7756,(R u79 Z752 79)⟩,⟨Z1838,Z5504,Z1838,Z1838⟩,⟨(R u113 Z2570 113),Z6136,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z6987 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R (R Z7156 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 Z1162 88),(R Z4765 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,Z5630,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6558,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3922,(R Z7291 u82 82),(R u15 Z320 15)⟩,⟨(R u28 Z1350 28),(R Z5093 u78 78),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2247,Z5755,Z2247,Z2247⟩,⟨(R u127 Z3063 127),Z6744,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4328,(R (R Z7615 u40 40) u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1712,(R (R Z5176 u78 78) u106 106),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5990,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4544,(R (R Z7781 u40 40) u104 104),(R u79 Z793 79)⟩,⟨Z1868,Z5529,Z1868,Z1868⟩,⟨(R u113 Z2635 113),(R Z6196 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R (R Z7009 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R (R Z7191 u82 82) u94 94),(R u65 Z130 65)⟩,⟨Z1236,Z4821,Z1236,Z1236⟩,⟨(R Z2131 u106 106),Z5661,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2898 88),Z6600,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4008,Z7365,(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5111 u78 78),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2274,Z5780,Z2274,Z2274⟩,⟨Z3114,Z6769,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z658 79),Z4388,(R Z7706 u94 94),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z5425,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2514 49),Z6040,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6901 u82 82),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u84 Z949 84),Z4592,(R (R Z7818 u40 40) u104 104),(R u84 Z949 84)⟩,⟨Z1906,Z5548,Z1906,Z1906⟩,⟨Z2684,(R Z6230 u82 82),Z2684,Z2684⟩,⟨Z3539,Z7029,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7062,(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),(R Z4660 u106 106),Z7845,(R Z1070 u86 86)⟩,⟨(R Z1950 u40 40),Z5574,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2739 113),Z6338,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R (R Z7246 u82 82) u94 94),(R u65 Z226 65)⟩,⟨(R u28 Z1289 28),Z4856,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2153,Z5715,Z2153,Z2153⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4140 u78 78),(R Z7443 u94 94),(R u65 Z450 65)⟩,⟨Z1503,(R Z5140 u78 78),Z1503,Z1503⟩,⟨Z2339,Z5832,Z2339,Z2339⟩,⟨(R u126 Z3208 126),(R Z6837 u94 94),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z739 15),Z4462,(R (R Z7741 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨(R u49 Z2542 49),Z6092,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z6939 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7134,(R u1 Z37 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4753 u78 78),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1976 u104 104),Z5602,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2802 u86 86),(R (R (R Z6507 u40 40) u94 94) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z286,Z3849,(R (R (R Z7275 u40 40) u82 82) u104 104),Z286⟩,⟨Z1305,Z4891,Z1305,Z1305⟩,⟨Z2224,(R Z5736 u106 106),Z2224,Z2224⟩,⟨Z3018,(R (R Z6724 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4174 u78 78),Z7481,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1606,(R Z5159 u78 78),Z1606,Z1606⟩,⟨Z2366,Z5864,Z2366,Z2366⟩,⟨(R u63 Z3235 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4514,Z7761,Z758⟩,⟨Z1847,Z5511,Z1847,Z1847⟩,⟨(R Z2593 u82 82),Z6150,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3436,Z6993,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7160,Z88⟩,⟨Z1181,(R Z4806 u106 106),Z1181,Z1181⟩,⟨Z2089,(R Z5636 u106 106),Z2089,Z2089⟩,⟨Z2855,Z6568,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),(R Z3980 u78 78),(R Z7321 u94 94),(R u79 Z335 79)⟩,⟨Z1382,(R Z5098 u78 78),Z1382,Z1382⟩,⟨(R u12 Z2251 12),Z5759,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3085,(R Z6748 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4340,(R Z7688 u94 94),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1729,(R Z5183 u78 78),Z1729,Z1729⟩,⟨(R Z2475 u40 40),(R (R Z6002 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),Z6876,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4556,Z7791,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,Z5534,Z1873,Z1873⟩,⟨Z2652,(R Z6204 u82 82),Z2652,Z2652⟩,⟨Z3496,(R (R Z7016 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3761,(R Z7196 u82 82),(R u12 Z152 12)⟩,⟨Z1260,Z4826,Z1260,Z1260⟩,⟨Z2137,(R Z5673 u106 106),Z2137,Z2137⟩,⟨(R u49 Z2920 49),Z6618,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4016,(R (R Z7381 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1452,(R Z5117 u78 78),Z1452,Z1452⟩,⟨(R (R Z2290 u76 76) u106 106),Z5794,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3121 u92 92),Z6780,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z688,Z4404,(R (R (R Z7714 u40 40) u94 94) u104 104),Z688⟩,⟨Z1782,Z5429,Z1782,Z1782⟩,⟨(R u113 Z2525 113),(R Z6058 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u84 Z953 84),Z4608,(R (R Z7822 u40 40) u104 104),(R u84 Z953 84)⟩,⟨Z1920,Z5553,Z1920,Z1920⟩,⟨(R u84 Z2689 84),Z6264,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3553,Z7034,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7080,(R u65 Z24 65)⟩,⟨Z1075,Z4680,Z1075,Z1075⟩,⟨Z1958,Z5579,Z1958,Z1958⟩,⟨Z2750,(R Z6408 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7252 u82 82),(R u65 Z237 65)⟩,⟨Z1293,Z4866,Z1293,Z1293⟩,⟨Z2158,Z5720,Z2158,Z2158⟩,⟨(R Z2988 u62 62),Z6688,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4148 u78 78),Z7450,(R u12 Z460 12)⟩,⟨(R u22 Z1511 22),(R Z5144 u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2345,(R Z5841 u106 106),Z2345,Z2345⟩,⟨(R u126 Z3215 126),Z6842,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z744 79),Z4476,(R (R Z7748 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1821,Z5469,Z1821,Z1821⟩,⟨(R u49 Z2546 49),Z6100,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z6943,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7142,(R u1 Z41 1)⟩,⟨(R Z1150 u24 24),(R Z4757 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2001 u40 40),Z5606,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),(R Z6532 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3862,(R Z7279 u82 82),(R (R Z297 u78 78) u86 86)⟩,⟨Z1324,Z4898,Z1324,Z1324⟩,⟨Z2236,Z5743,Z2236,Z2236⟩,⟨(R u127 Z3045 127),Z6729,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4184 u78 78),(R Z7582 u94 94),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u126 Z2382 126),Z5956,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 Z3244 63),Z6861,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4522,Z7765,(R u15 Z762 15)⟩,⟨Z1854,Z5517,Z1854,Z1854⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,Z6997,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7167,(R u65 Z115 65)⟩,⟨(R u88 Z1216 88),Z4813,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2105,Z5653,Z2105,Z2105⟩,⟨(R Z2881 u24 24),Z6578,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3994,(R Z7348 u94 94),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),(R Z5103 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u12 Z2255 12),(R Z5769 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u28 Z3091 28),(R Z6755 u82 82),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z618,Z4352,(R Z7694 u94 94),Z618⟩,⟨Z1737,(R Z5188 u78 78),Z1737,Z1737⟩,⟨(R Z2479 u40 40),Z6012,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R Z6884 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4568,(R (R Z7799 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1887,Z5538,Z1887,Z1887⟩,⟨(R Z2671 u20 20),(R Z6210 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3505,(R (R Z7020 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3765,(R Z7201 u82 82),(R u84 Z173 84)⟩,⟨Z1267,Z4832,Z1267,Z1267⟩,⟨Z2141,(R Z5691 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4026,Z7389,(R u1 Z414 1)⟩,⟨Z1468,(R Z5124 u78 78),Z1468,Z1468⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5799 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z6786 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z692,Z4415,(R Z7721 u94 94),Z692⟩,⟨Z1789,Z5440,Z1789,Z1789⟩,⟨(R u113 Z2529 113),Z6068,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R Z6914 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z4628,(R (R Z7826 u40 40) u104 104),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1929,Z5557,Z1929,Z1929⟩,⟨(R u84 Z2693 84),Z6276,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3585,(R Z7043 u82 82),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7048 u82 82),(R u1 Z5 1)⟩,⟨(R u22 Z1025 22),Z4638,(R (R Z7831 u40 40) u104 104),(R u22 Z1025 22)⟩,⟨Z1934,Z5564,Z1934,Z1934⟩,⟨(R u49 Z2719 49),(R Z6306 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3774,(R (R Z7238 u82 82) u94 94),(R Z189 u76 76)⟩,⟨Z1280,Z4845,Z1280,Z1280⟩,⟨Z2146,Z5708,Z2146,Z2146⟩,⟨(R u113 Z2947 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R (R Z7416 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R Z1494 u94 94),(R Z5130 u78 78),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2319,Z5812,Z2319,Z2319⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6815,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z697,Z4436,(R Z7726 u94 94),Z697⟩,⟨Z1800,Z5452,Z1800,Z1800⟩,⟨(R u113 Z2534 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R (R Z6925 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7126 u94 94),(R u65 Z29 65)⟩,⟨(R u22 Z1085 22),Z4700,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1969,Z5588,Z1969,Z1969⟩,⟨(R u22 Z2769 22),Z6426,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z251,Z3831,(R (R (R Z7258 u40 40) u82 82) u104 104),Z251⟩,⟨Z1298,Z4880,Z1298,Z1298⟩,⟨Z2211,Z5728,Z2211,Z2211⟩,⟨Z2995,Z6715,Z2995,Z2995⟩⟩,⟨⟨Z478,(R Z4158 u78 78),Z7459,Z478⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5150 u78 78) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2352,(R Z5848 u106 106),Z2352,Z2352⟩,⟨(R u126 (R Z3226 u94 94) 126),(R (R Z6849 u40 40) u104 104),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u79 Z749 79),Z4492,(R (R Z7753 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1832,(R Z5491 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2551 49),(R Z6128 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R Z6982 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7153 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u88 Z1158 88),(R Z4762 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),(R Z5618 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6544 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R Z7286 u82 82),(R u15 Z305 15)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5090 u78 78),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2242,Z5750,Z2242,Z2242⟩,⟨(R u127 Z3057 127),Z6740,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,(R (R Z7598 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5173 u78 78) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5970,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4538,(R (R Z7778 u40 40) u104 104),(R u15 Z767 15)⟩,⟨(R Z1865 u104 104),(R Z5525 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2632 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,Z7004,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7179 u82 82),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),Z4818,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2125,Z5658,Z2125,Z2125⟩,⟨Z2886,Z6590,Z2886,Z2886⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4002,Z7357,(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1401 28),(R (R Z5108 u78 78) u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u12 Z2261 12),Z5776,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3108,(R Z6762 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),Z4374,(R Z7702 u94 94),(R u15 Z634 15)⟩,⟨(R Z1759 u106 106),Z5422,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2505 u104 104),Z6032,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3272 63),Z6897,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z940 u20 20),Z4580,Z7808,(R Z940 u20 20)⟩,⟨Z1900,(R Z5544 u106 106),Z1900,Z1900⟩,⟨Z2681,(R Z6220 u82 82),Z2681,Z2681⟩,⟨Z3531,Z7026,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7052 u82 82),(R u1 Z12 1)⟩,⟨Z1064,(R Z4654 u106 106),Z7837,Z1064⟩,⟨Z1944,(R Z5569 u106 106),Z1944,Z1944⟩,⟨(R u113 Z2732 113),Z6318,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z218,Z3799,(R (R Z7243 u82 82) u94 94),Z218⟩,⟨Z1286,Z4850,Z1286,Z1286⟩,⟨Z2150,Z5712,Z2150,Z2150⟩,⟨(R u113 Z2956 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4132 u78 78),(R Z7440 u94 94),(R u65 Z446 65)⟩,⟨Z1499,(R Z5136 u78 78),Z1499,Z1499⟩,⟨Z2329,(R Z5820 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,Z7736,(R u15 Z730 15)⟩,⟨Z1812,Z5459,Z1812,Z1812⟩,⟨(R u113 Z2538 113),Z6084,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z6933,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,Z7131,(R u65 Z34 65)⟩,⟨(R u22 Z1095 22),Z4714,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1973 u104 104),Z5599,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2790 126),(R Z6496 u94 94),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u22 Z264 22),Z3843,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u22 Z264 22)⟩,⟨(R u28 Z1302 28),(R Z4886 u106 106),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2218,(R Z5733 u106 106),Z2218,Z2218⟩,⟨Z3006,Z6721,Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4168 u78 78),(R (R Z7472 u40 40) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5155 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2359,Z5858,Z2359,Z2359⟩,⟨(R u63 Z3232 63),Z6853,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4502,Z7758,(R u79 Z753 79)⟩,⟨(R Z1840 u40 40),Z5506,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2572 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z6988 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R (R Z7157 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1167,(R Z4766 u78 78),Z1167,Z1167⟩,⟨Z2083,(R Z5632 u106 106),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6562,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3930,Z7297,(R u79 Z328 79)⟩,⟨Z1355,(R Z5094 u78 78),Z1355,Z1355⟩,⟨Z2248,Z5756,Z2248,Z2248⟩,⟨Z3068,Z6745,Z3068,Z3068⟩⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4332,(R (R Z7617 u40 40) u104 104),(R u28 (R u12 Z577 12) 28)⟩,⟨Z1723,(R Z5179 u78 78),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5994,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4546,Z7782,(R u79 Z794 79)⟩,⟨(R Z1869 u104 104),Z5530,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2636 113),(R Z6198 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,Z7011,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R Z7192 u82 82),Z139⟩,⟨Z1254,Z4822,Z1254,Z1254⟩,⟨(R Z2133 u106 106),Z5663,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2900 88),(R (R Z6604 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4010,(R (R Z7378 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5112 u78 78),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2276,Z5783,Z2276,Z2276⟩,⟨Z3118,Z6773,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z659 79),Z4392,(R Z7711 u94 94),(R u79 Z659 79)⟩,⟨(R Z1763 u106 106),Z5426,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2515 49),Z6042,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6904 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u84 Z950 84),(R Z4596 u106 106),(R (R Z7819 u40 40) u104 104),(R u84 Z950 84)⟩,⟨Z1911,Z5549,Z1911,Z1911⟩,⟨(R u84 Z2686 84),(R Z6232 u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3540,Z7030,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7067,(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),(R Z4664 u106 106),Z7846,(R Z1071 u86 86)⟩,⟨Z1955,Z5575,Z1955,Z1955⟩,⟨(R u113 Z2743 113),Z6342,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R (R Z7247 u82 82) u94 94),(R u65 Z227 65)⟩,⟨(R u28 Z1290 28),Z4857,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2154,Z5717,Z2154,Z2154⟩,⟨Z2968,Z6666,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z452 65),(R Z4142 u78 78),Z7444,(R u65 Z452 65)⟩,⟨(R u22 Z1505 22),(R (R Z5141 u78 78) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2342,(R Z5838 u106 106),Z2342,Z2342⟩,⟨(R u126 Z3209 126),Z6839,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z741 15),Z4464,Z7743,(R u15 Z741 15)⟩,⟨Z1817,Z5464,Z1817,Z1817⟩,⟨(R u49 Z2543 49),Z6094,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z6940,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,Z7136,(R u1 Z38 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4754 u78 78),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,⟨Z2806,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3854,(R (R (R Z7276 u40 40) u82 82) u104 104),(R (R Z294 u78 78) u86 86)⟩,⟨Z1306,Z4892,Z1306,Z1306⟩,⟨Z2225,Z5739,Z2225,Z2225⟩,⟨(R u63 Z3024 63),Z6725,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4176 u78 78),Z7486,Z512⟩,⟨(R Z1630 u24 24),(R Z5160 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2373 u62 62),Z5866,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3237 63),Z6857,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4516,Z7762,(R u15 (R u12 Z759 12) 15)⟩,⟨Z1848,Z5512,Z1848,Z1848⟩,⟨Z2594,Z6152,Z2594,Z2594⟩,⟨Z3451,(R (R Z6994 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7162,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4809,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2090,Z5647,Z2090,Z2090⟩,⟨Z2859,Z6572,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R Z7343 u94 94),(R u79 Z340 79)⟩,⟨Z1383,(R Z5099 u78 78),Z1383,Z1383⟩,⟨(R u12 Z2252 12),(R Z5761 u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u28 Z3086 28),(R Z6749 u82 82),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u28 (R u12 Z582 12) 28),(R Z4342 u106 106),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u28 (R u12 Z582 12) 28)⟩,⟨Z1733,(R Z5184 u78 78),Z1733,Z1733⟩,⟨(R Z2476 u40 40),(R (R Z6004 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3259 127),Z6878,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4558,Z7794,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1874,(R Z5535 u106 106),Z1874,Z1874⟩,⟨Z2664,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2664,Z2664⟩,⟨Z3498,(R (R Z7017 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3762,(R Z7197 u82 82),(R u12 Z156 12)⟩,⟨Z1262,Z4827,Z1262,Z1262⟩,⟨Z2138,(R Z5687 u106 106),Z2138,Z2138⟩,⟨(R u49 Z2921 49),Z6622,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z396 88),Z4018,(R (R Z7382 u40 40) u104 104),(R u88 Z396 88)⟩,⟨Z1453,(R Z5118 u78 78),Z1453,Z1453⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5796 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3122 u92 92),(R Z6782 u94 94),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z689,Z4408,(R (R (R Z7715 u40 40) u94 94) u104 104),Z689⟩,⟨Z1786,Z5432,Z1786,Z1786⟩,⟨(R u113 Z2526 113),Z6062,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z6911 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z961,Z4612,(R (R Z7823 u40 40) u104 104),Z961⟩,⟨Z1922,Z5554,Z1922,Z1922⟩,⟨Z2690,(R (R Z6266 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3555,Z7035,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7100 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u22 Z1081 22),Z4684,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1959,Z5581,Z1959,Z1959⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3827,(R Z7253 u82 82),(R u65 Z238 65)⟩,⟨Z1294,(R Z4869 u106 106),Z1294,Z1294⟩,⟨Z2159,Z5721,Z2159,Z2159⟩,⟨Z2989,Z6702,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z463 12),(R Z4150 u78 78),Z7451,(R u12 Z463 12)⟩,⟨Z1512,(R Z5145 u78 78),Z1512,Z1512⟩,⟨Z2347,(R Z5843 u106 106),Z2347,Z2347⟩,⟨(R u126 Z3217 126),Z6843,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z745 79),Z4480,(R (R Z7749 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨(R u49 Z2547 49),(R Z6102 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z6944,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7143,(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),(R Z4758 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2002 u40 40),Z5608,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z6534,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3866,(R Z7281 u82 82),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z4899,(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2237,Z5744,Z2237,Z2237⟩,⟨(R u127 Z3049 127),Z6730,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4314,(R Z7583 u94 94),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5165 u78 78) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 Z2388 126),Z5958,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u63 Z3247 63),(R (R Z6863 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4524,Z7767,(R u15 (R u12 Z763 12) 15)⟩,⟨Z1858,Z5518,Z1858,Z1858⟩,⟨(R u113 Z2621 113),(R Z6172 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7169,(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),Z4814,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,Z5654,Z2107,Z2107⟩,⟨(R (R Z2882 u24 24) u40 40),Z6580,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3995,(R Z7349 u94 94),(R u79 Z346 79)⟩,⟨(R Z1392 u92 92),(R Z5104 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u12 Z2257 12),(R Z5770 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3092,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z621 15),Z4354,(R Z7695 u94 94),(R u15 Z621 15)⟩,⟨Z1750,(R Z5190 u78 78),Z1750,Z1750⟩,⟨Z2493,Z6018,Z2493,Z2493⟩,⟨Z3264,Z6891,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4572,(R (R Z7800 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z5539,Z1894,Z1894⟩,⟨(R Z2672 u20 20),(R Z6212 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3506,(R (R Z7021 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3767,(R (R Z7216 u82 82) u94 94),(R u84 Z177 84)⟩,⟨Z1268,Z4834,Z1268,Z1268⟩,⟨Z2142,Z5700,Z2142,Z2142⟩,⟨Z2935,(R (R Z6634 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z415 1),Z4028,Z7390,(R u1 Z415 1)⟩,⟨Z1470,(R Z5125 u78 78),Z1470,Z1470⟩,⟨Z2295,(R Z5800 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3139 63),Z6788,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z693,Z4424,(R Z7722 u94 94),Z693⟩,⟨Z1796,Z5441,Z1796,Z1796⟩,⟨(R u113 Z2530 113),Z6070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z6915 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1006 84),Z4630,(R (R Z7827 u40 40) u104 104),(R u84 Z1006 84)⟩,⟨Z1930,(R Z5559 u106 106),Z1930,Z1930⟩,⟨Z2694,Z6280,Z2694,Z2694⟩,⟨Z3589,(R Z7044 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7049 u82 82),(R u1 Z6 1)⟩,⟨Z1043,Z4640,(R (R Z7832 u40 40) u104 104),Z1043⟩,⟨Z1941,(R Z5566 u106 106),Z1941,Z1941⟩,⟨Z2724,Z6310,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z199 1),Z3793,(R (R Z7239 u82 82) u94 94),(R u1 Z199 1)⟩,⟨Z1282,Z4846,Z1282,Z1282⟩,⟨Z2147,Z5709,Z2147,Z2147⟩,⟨(R u113 Z2952 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,(R Z7434 u94 94),(R u65 Z437 65)⟩,⟨(R Z1495 u94 94),(R (R Z5131 u78 78) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2326,Z5814,Z2326,Z2326⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6816,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R Z7730 u94 94),(R u15 Z726 15)⟩,⟨Z1808,Z5454,Z1808,Z1808⟩,⟨(R u113 Z2535 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z6927,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7127 u94 94),(R u65 Z30 65)⟩,⟨(R u22 Z1086 22),Z4704,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1970,Z5595,Z1970,Z1970⟩,⟨(R Z2774 u62 62),Z6442,(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u22 Z261 22),Z3832,(R Z7260 u82 82),(R u22 Z261 22)⟩,⟨(R u28 Z1299 28),Z4881,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2212,Z5729,Z2212,Z2212⟩,⟨(R u126 Z2998 126),Z6716,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z484,(R Z4160 u78 78),Z7460,Z484⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5151 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2353,(R Z5850 u106 106),Z2353,Z2353⟩,⟨(R u126 (R Z3227 u94 94) 126),Z6850,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4496,Z7754,(R u79 Z750 79)⟩,⟨Z1833,(R Z5492 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2568 113),Z6132,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3410,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R (R Z7154 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R Z4763 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),Z5619,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7288 u82 82),(R u15 Z308 15)⟩,⟨Z1341,(R Z5091 u78 78),Z1341,Z1341⟩,⟨Z2243,Z5753,Z2243,Z2243⟩,⟨(R u127 Z3061 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4324,Z7600,(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5174 u78 78) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5978,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4540,(R (R Z7779 u40 40) u104 104),(R u15 Z768 15)⟩,⟨(R Z1866 u104 104),Z5527,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2633 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4819 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2128,Z5659,Z2128,Z2128⟩,⟨(R u88 Z2889 88),Z6596,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4004,Z7361,(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5109 u78 78),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u12 Z2262 12),Z5777,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3109,(R Z6763 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),Z4376,(R Z7703 u94 94),(R u79 Z656 79)⟩,⟨(R Z1760 u106 106),Z5423,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),(R Z6034 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z6899,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z941 u20 20),Z4582,Z7813,(R Z941 u20 20)⟩,⟨Z1901,Z5546,Z1901,Z1901⟩,⟨(R u84 Z2682 84),(R Z6222 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3536,Z7027,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z7058,(R u1 Z18 1)⟩,⟨Z1065,(R Z4656 u106 106),Z7839,Z1065⟩,⟨(R Z1947 u40 40),(R Z5570 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2733 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R (R Z7244 u82 82) u94 94),(R u65 Z221 65)⟩,⟨Z1287,(R Z4852 u106 106),Z1287,Z1287⟩,⟨Z2151,Z5713,Z2151,Z2151⟩,⟨(R u113 Z2958 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4134 u78 78),(R Z7441 u94 94),(R u65 Z447 65)⟩,⟨Z1501,(R Z5138 u78 78),Z1501,Z1501⟩,⟨Z2330,Z5824,Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z6834 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4456,Z7737,(R u15 Z732 15)⟩,⟨Z1813,Z5460,Z1813,Z1813⟩,⟨(R u113 Z2540 113),Z6088,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z6935 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z7132,Z35⟩,⟨(R u22 Z1096 22),Z4716,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1974 u104 104),Z5600,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2793 126),(R Z6498 u94 94),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R u22 Z267 22),Z3847,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u22 Z267 22)⟩,⟨(R u28 Z1303 28),(R Z4887 u106 106),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2219,(R Z5734 u106 106),Z2219,Z2219⟩,⟨(R u126 Z3009 126),Z6722,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4170 u78 78),(R (R Z7473 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5157 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2361,Z5860,Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z6854,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4504,Z7759,(R u79 Z754 79)⟩,⟨(R Z1843 u40 40),Z5509,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2573 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R Z6989 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7158,(R u65 Z70 65)⟩,⟨Z1168,Z4799,Z1168,Z1168⟩,⟨Z2084,(R Z5634 u106 106),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6564,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3934,Z7298,(R u79 Z331 79)⟩,⟨Z1356,(R (R Z5095 u78 78) u106 106),Z1356,Z1356⟩,⟨(R u12 Z2249 12),Z5757,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3071,Z6746,Z3071,Z3071⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4334,Z7624,(R u28 (R u12 Z579 12) 28)⟩,⟨Z1726,(R Z5180 u78 78),Z1726,Z1726⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5996,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6874,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4548,Z7788,(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1870 u104 104),Z5532,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2645,(R Z6200 u82 82),Z2645,Z2645⟩,⟨Z3493,Z7012,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7193 u82 82),Z141⟩,⟨Z1257,Z4823,Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z5669,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2906 u104 104),Z6608,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u88 Z385 88),Z4012,(R (R Z7379 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5113 u78 78),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2285,Z5784,Z2285,Z2285⟩,⟨(R Z3119 u92 92),Z6777,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4396 u106 106),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z660 79)⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6050,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u84 Z951 84),Z4600,(R (R Z7820 u40 40) u104 104),(R u84 Z951 84)⟩,⟨Z1918,Z5551,Z1918,Z1918⟩,⟨Z2687,Z6244,Z2687,Z2687⟩,⟨Z3542,Z7032,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7073,(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),(R Z4668 u106 106),Z7850,(R Z1072 u86 86)⟩,⟨Z1956,Z5577,Z1956,Z1956⟩,⟨(R u113 Z2744 113),Z6346,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z232 65)⟩,⟨(R u28 Z1291 28),Z4859,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2155,(R Z5718 u106 106),Z2155,Z2155⟩,⟨Z2981,Z6672,Z2981,Z2981⟩⟩,⟨⟨Z455,(R Z4144 u78 78),(R (R Z7446 u40 40) u104 104),Z455⟩,⟨Z1506,(R Z5142 u78 78),Z1506,Z1506⟩,⟨Z2343,(R Z5839 u106 106),Z2343,Z2343⟩,⟨(R u126 Z3211 126),Z6840,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z742 79),Z4470,Z7744,(R u79 Z742 79)⟩,⟨Z1818,Z5465,Z1818,Z1818⟩,⟨(R u49 Z2544 49),Z6096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z6941,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R (R Z7138 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4755 u78 78),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1989,Z5604,Z1989,Z1989⟩,⟨(R u63 Z2808 63),(R Z6522 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z295 u78 78),Z3860,(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z295 u78 78)⟩,⟨Z1307,Z4895,Z1307,Z1307⟩,⟨Z2229,Z5740,Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6726,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4178 u78 78),(R Z7578 u94 94),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5161 u78 78),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2376,Z5869,Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z6859,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4518,Z7763,(R u15 Z760 15)⟩,⟨Z1852,(R Z5514 u106 106),Z1852,Z1852⟩,⟨(R u49 Z2597 49),Z6158,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z6995,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7163,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4810,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2093,Z5648,Z2093,Z2093⟩,⟨Z2860,(R (R Z6574 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u79 Z341 79)⟩,⟨(R Z1388 u92 92),(R Z5100 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,⟨(R u28 Z3087 28),(R (R Z6753 u82 82) u94 94),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4344 u106 106),(R Z7691 u94 94),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1735,(R Z5185 u78 78),Z1735,Z1735⟩,⟨Z2477,Z6006,Z2477,Z2477⟩,⟨(R u127 Z3260 127),Z6880,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4560,(R (R Z7797 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z5536,Z1885,Z1885⟩,⟨(R Z2669 u20 20),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3500,(R (R Z7018 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,(R Z7198 u82 82),(R u12 Z159 12)⟩,⟨Z1264,Z4828,Z1264,Z1264⟩,⟨Z2139,(R Z5689 u106 106),Z2139,Z2139⟩,⟨(R u49 Z2926 49),Z6626,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4020,Z7383,(R Z401 u104 104)⟩,⟨Z1464,(R (R Z5120 u78 78) u106 106),Z1464,Z1464⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5797 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3123 u92 92),Z6783,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z690,Z4412,(R (R (R Z7716 u40 40) u94 94) u104 104),Z690⟩,⟨Z1787,(R Z5436 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2527 113),Z6064,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z6912 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z969,Z4616,(R (R Z7824 u40 40) u104 104),Z969⟩,⟨Z1923,Z5555,Z1923,Z1923⟩,⟨(R u84 Z2691 84),(R (R Z6268 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3559,Z7036,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7102,(R u65 Z26 65)⟩,⟨(R u22 Z1082 22),Z4688,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1960,Z5582,Z1960,Z1960⟩,⟨Z2756,Z6414,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R Z7254 u82 82),(R u65 Z239 65)⟩,⟨Z1295,Z4874,Z1295,Z1295⟩,⟨Z2162,Z5722,Z2162,Z2162⟩,⟨(R Z2990 u62 62),Z6710,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4152 u78 78),(R (R Z7454 u40 40) u104 104),(R u12 Z471 12)⟩,⟨(R u22 Z1514 22),(R Z5146 u78 78),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2348,(R Z5844 u106 106),Z2348,Z2348⟩,⟨(R u126 Z3220 126),Z6844,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z746 79),Z4482,(R (R Z7750 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1826,Z5471,Z1826,Z1826⟩,⟨(R u49 Z2548 49),(R Z6104 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,Z6945,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R (R Z7145 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R Z4759 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,Z5613,Z2015,Z2015⟩,⟨(R u63 Z2820 63),Z6536,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3868,(R Z7282 u82 82),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z4901,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2238,Z5745,Z2238,Z2238⟩,⟨(R u127 Z3050 127),(R Z6731 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4316,(R Z7587 u94 94),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5169 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5960,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z6864 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4528 u106 106),(R (R Z7769 u40 40) u104 104),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨(R u113 Z2622 113),(R Z6174 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,Z6999,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7170,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4815,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2108,Z5655,Z2108,Z2108⟩,⟨(R (R Z2883 u24 24) u40 40),Z6582,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3996,(R Z7351 u94 94),Z353⟩,⟨Z1393,(R Z5105 u78 78),Z1393,Z1393⟩,⟨(R u12 Z2258 12),(R Z5771 u106 106),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3099,(R Z6758 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R Z7696 u94 94),(R u15 Z622 15)⟩,⟨Z1751,Z5418,Z1751,Z1751⟩,⟨(R Z2501 u104 104),Z6022,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3269 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z888 u20 20),Z4574,(R (R Z7801 u40 40) u104 104),(R Z888 u20 20)⟩,⟨Z1896,Z5540,Z1896,Z1896⟩,⟨(R Z2673 u20 20),(R Z6214 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3525,Z7022,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3769,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u84 Z179 84)⟩,⟨Z1273,Z4835,Z1273,Z1273⟩,⟨Z2143,Z5702,Z2143,Z2143⟩,⟨(R u113 Z2940 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4032,(R Z7412 u94 94),(R u1 Z424 1)⟩,⟨Z1471,(R Z5127 u78 78),Z1471,Z1471⟩,⟨Z2300,Z5805,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6790,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,Z4426,(R Z7723 u94 94),Z694⟩,⟨Z1797,Z5443,Z1797,Z1797⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z6916 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z4632,(R (R Z7828 u40 40) u104 104),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1931,Z5561,Z1931,Z1931⟩,⟨Z2700,Z6288,Z2700,Z2700⟩,⟨Z3591,(R Z7045 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38717 ok38717)
