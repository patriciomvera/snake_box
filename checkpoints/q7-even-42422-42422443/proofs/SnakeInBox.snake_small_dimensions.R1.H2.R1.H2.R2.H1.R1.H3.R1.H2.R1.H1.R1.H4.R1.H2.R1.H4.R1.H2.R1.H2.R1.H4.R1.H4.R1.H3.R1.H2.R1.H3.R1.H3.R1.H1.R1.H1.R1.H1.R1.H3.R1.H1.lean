import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 918839882737614912) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 1458226) (lf 59928551710789) (lf 59928551710789)) (lf 16846250155)) (node (node (lf 13490069641) (lf 14362894422) (lf 13490069641) (lf 13490069641)) (node (lf 131403384971407) (lf 1008923972329013334) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 129754989428796) (lf 46734814781461) (lf 46734814781461)) (lf 66528305913909)) (node (node (lf 9731940489) (lf 12080021528) (lf 9731940489) (lf 9731940489)) (node (lf 67624059232299) (lf 97865930522636) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626072694859) (lf 9003056058540317540434) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 10537361555) (lf 8265123215508996046876) (lf 10537361555) (lf 10537361555)) (node (lf 1026930679425286276) (lf 9002893894868871446548) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1990891) (lf 3195205))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 1324114368627269638) (lf 8265060189303468556360) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 130305886871693) (lf 129754989428796) (lf 130305886871693) (lf 130305886871693)) (lf 1957999)) (node (node (lf 13624369291) (lf 9663873040) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 7748299118475156291592) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104419557713788998) (lf 120959433146436) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 113038991888536552793096246)) (node (node (lf 12013756563) (lf 13690830872) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 7969876222341210996748) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1126020317460381850) (lf 3277077)) (node (node (lf 51131384569869) (lf 11677630510) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 8560262109091584475156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 827461) (lf 3359055))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 1080973869785677896) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 1769560) (lf 131405532717255) (lf 131405532717255)) (lf 1974385)) (node (node (lf 702640716170477700) (lf 8855247882485865283600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852171315) (lf 7969876220142187741192) (lf 7852171315) (lf 7852171315)) (node (lf 1108003719927611542) (lf 9003074065242245660740) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846315707)) (node (node (lf 85771907383428) (lf 7600842270470639566876) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801365684) (lf 9002983962463372509196) (lf 105565801365684) (lf 105565801365684)) (lf 123709890863261) (lf 3227941)) (node (node (lf 121508719763613) (lf 8265042163909842763828) (lf 121508719763613) (lf 121508719763613)) (node (lf 128107668906183) (lf 108862791794726) (lf 128107668906183) (lf 128107668906183)) (lf 16040911047) (lf 3440987))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 7315365901) (lf 113257751412814) (lf 7315365901) (lf 7315365901)) (node (lf 133605361377491) (lf 7305793462074738245692) (lf 133605361377491) (lf 133605361377491)) (lf 7852679251)) (node (node (lf 11745222795) (lf 9664659472) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 7748299120674179547148) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 134154512400466) (lf 48933972287513) (lf 48933972287513)) (lf 140754267586798)) (node (node (lf 963870385950048390) (lf 864776898415689756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 115458653700116) (lf 614467) (lf 614467)) (lf 123709823844512) (lf 3326259)) (node (node (lf 1288047087359016974) (lf 123157382692916) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 99740291233317385788735498) (lf 103365502009386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175145189) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 981890277923520576) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710733) (lf 103366038880306) (lf 59928551710733) (lf 59928551710733)) (lf 7584194667)) (node (node (lf 2885787659) (lf 123158389522528) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 131956428636256) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 8560262131081817030716) (lf 51133264076821) (lf 51133264076821)) (lf 112434528969722038816768052)) (node (node (lf 1204243) (lf 105561169854488) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 120955675049996) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 9003074076237361938520) (lf 138003542139091) (lf 138003542139091)) (lf 3211529)) (node (node (lf 12550627475) (lf 123155772080156) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 111060607123476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1990819) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 13087408144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 113263120072776) (lf 15503581351) (lf 15503581351)) (node (lf 130306960629901) (lf 115461874925636) (lf 130306960629901) (lf 130306960629901)) (lf 7584210991)) (node (node (lf 1140957195) (lf 7379400270195359711248) (lf 1140957195) (lf 1140957195)) (node (lf 133603213615283) (lf 93467615510536) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748167) (lf 7969939303522319876164) (lf 119311441748167) (lf 119311441748167)) (lf 16577781943)) (node (node (lf 1220629) (lf 131948912214040) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 108861046964236) (lf 35738222026781) (lf 35738222026781)) (lf 53332555816989) (lf 3490073)) (node (node (lf 85837127663781805736280076) (lf 819754093865517108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 8707908119275567382548) (lf 57729259987013) (lf 57729259987013)) (lf 16443613413) (lf 3539279))) (node (node (node (lf 882786900221427845) (lf 100066497560630) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944579064422562) (lf 981896874993287244) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130855776895174) (lf 1998964) (lf 130855776895174) (lf 130855776895174)) (lf 1657395039200723052)) (node (node (lf 918820095354028164) (lf 900799095949033488) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325524299797) (lf 118756383326216) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 129755660517446) (lf 66526426882133) (lf 66526426882133)) (lf 1130536563082215610)) (node (node (lf 98966516703364) (lf 95667980976156) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581121) (lf 91269397528596) (lf 1581121) (lf 1581121)) (lf 1008927827197264028) (lf 3162407)) (node (node (lf 121508719730829) (lf 112162266251316) (lf 121508719730829) (lf 121508719730829)) (node (lf 119310502109321) (lf 129753513033766) (lf 119310502109321) (lf 119310502109321)) (lf 15503777959) (lf 3293533))) (node (node (node (lf 1122313) (lf 13691543628) (lf 1122313) (lf 1122313)) (node (lf 1360112928808026126) (lf 1008923970718318676) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 981902380672499858) (lf 8117450201319434911804) (lf 981902380672499858) (lf 981902380672499858)) (lf 7718199347)) (node (node (lf 13892968591) (lf 927827290380009496) (lf 13892968591) (lf 13892968591)) (node (lf 1396180759362289686) (lf 91268860657676) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526963769369) (lf 134154915053656) (lf 66526963769369) (lf 66526963769369)) (lf 8658034753)) (node (node (lf 10330320810210796666888) (lf 8265042150715703230492) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663171) (lf 7231970434992514236436) (lf 1663171) (lf 1663171)) (lf 942183) (lf 3359035)) (node (node (lf 1269911) (lf 963870381587464246) (lf 1269911) (lf 1269911)) (node (lf 129207314784459) (lf 8707746001783609655338) (lf 129207314784459) (lf 129207314784459)) (lf 1925227) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1008911877701107776) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468941) (lf 129754318340146) (lf 59929625468941) (lf 59929625468941)) (lf 132507057873101)) (node (node (lf 5033517067) (lf 16107724912) (lf 5033517067) (lf 5033517067)) (node (lf 1974465) (lf 6272523563778688778248) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 8707854098070271393852) (lf 64327672045637) (lf 64327672045637)) (lf 134706416615604)) (node (node (lf 5570256915) (lf 963880277192015896) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393259) (lf 7231970430594467725324) (lf 138001394393259) (lf 138001394393259)) (lf 138003542139035) (lf 3244301)) (node (node (lf 14698373275) (lf 7379508373079091216430) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 127553281785876) (lf 127008023060679) (lf 127008023060679)) (lf 7852597349) (lf 3293511))) (node (node (node (lf 4630585349) (lf 117660831105048) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 109959216529480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 134153572876356) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194319)) (node (node (lf 81000833945388945089052676) (lf 8264843985735028801552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 129751499767816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 9002956971651933814852) (lf 119311441649815) (lf 119311441649815)) (lf 66528440295513)) (node (node (lf 46731190542357) (lf 117655797940248) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575925) (lf 118756651761676) (lf 4362575925) (lf 4362575925)) (lf 53332555767885) (lf 3490077)) (node (node (lf 103914386186381) (lf 102266661453876) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 103365233573926) (lf 57729259986953) (lf 57729259986953)) (lf 7986815079) (lf 3359063))) (node (node (node (lf 4764852231) (lf 927843788759089210) (lf 4764852231) (lf 4764852231)) (node (lf 499755) (lf 8265105227498765598796) (lf 499755) (lf 499755)) (node (lf 1071970524325265550) (lf 134154512400466) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16175194349)) (node (node (lf 1140973575) (lf 918813494458548240) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 134149546344456) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348761) (lf 118760812511306) (lf 53332287348761) (lf 53332287348761)) (lf 974959)) (node (node (lf 3691192343) (lf 8855247889082935050268) (lf 3691192343) (lf 3691192343)) (node (lf 1441222253865304096) (lf 93468420816916) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1585337444088905816) (lf 3375405)) (node (node (lf 8117414157133615939724) (lf 1008905279020630068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 972888033719779464) (lf 97867943788586) (lf 972888033719779464) (lf 972888033719779464)) (lf 66528037642341) (lf 3440993))) (node (node (node (lf 9740205138888510980100) (lf 13825761358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 119854821228628) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076883) (lf 108864268189756) (lf 51133264076883) (lf 51133264076883)) (lf 16443662515)) (node (node (lf 18143082815497) (lf 10469212184) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418967) (lf 7231889365801174908940) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 129757942218856) (lf 123159866687688) (lf 123159866687688)) (lf 17248952545)) (node (node (lf 10330573015638421438472) (lf 8043699236229295472668) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 97926681079912863791333380) (lf 9002857866071852417044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925349) (lf 3350935)) (node (node (lf 1318945) (lf 900822188109135930) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 120957688315946) (lf 129206509461643) (lf 129206509461643)) (lf 7181262891) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7600977402648716738632) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 1540156) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218402152652)) (node (node (lf 13624254603) (lf 927820693310210064) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 8707493781512778776584) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 108864805060676) (lf 1761367) (lf 1761367)) (lf 16443539636)) (node (node (lf 12013707411) (lf 112155823800344) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 8560136003903971360780) (lf 846779546229620890) (lf 846779546229620890)) (lf 1126020867820241098) (lf 3457297)) (node (node (lf 51129505521677) (lf 7600923345159537033262) (lf 51129505521677) (lf 51129505521677)) (node (lf 127007486173319) (lf 8117513229723985657876) (lf 127007486173319) (lf 127007486173319)) (lf 7315693637) (lf 3244363))) (node (node (node (lf 4630683653) (lf 1597464) (lf 4630683653) (lf 4630683653)) (node (lf 15570616456) (lf 117661166649416) (lf 15570616456) (lf 15570616456)) (node (lf 61028197556295) (lf 1654858) (lf 61028197556295) (lf 61028197556295)) (lf 16040911055)) (node (node (lf 86321394720901) (lf 7379508356586416799760) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 8707709954294892953608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270019068102) (lf 8707854102468317904964) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 13872528070710259417176)) (node (node (lf 83418980840616371454885892) (lf 131949449314328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187765) (lf 134149814779916) (lf 106115557187765) (lf 106115557187765)) (lf 12839352759550854397980) (lf 3490079)) (node (node (lf 103914654638229) (lf 8855301945472603127860) (lf 103914654638229) (lf 103914654638229)) (node (lf 57730333745161) (lf 8117414160427787976742) (lf 57730333745161) (lf 57730333745161)) (lf 16040927463) (lf 3539287))) (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 123158993305676) (lf 7315218445) (lf 7315218445)) (node (lf 63227623530515) (lf 129757136912476) (lf 63227623530515) (lf 63227623530515)) (lf 17248952553)) (node (node (lf 9731956875) (lf 9664364560) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574676) (lf 81373255860236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287332425) (lf 118761349382226) (lf 53332287332425) (lf 53332287332425)) (lf 2105583)) (node (node (lf 14429642899) (lf 837755300651417628) (lf 14429642899) (lf 14429642899)) (node (lf 17248559265) (lf 7969795161945964691476) (lf 17248559265) (lf 17248559265)) (lf 141302345474265) (lf 3440943)) (node (node (lf 270351) (lf 117659824472116) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 118758665027626) (lf 1663051) (lf 1663051)) (lf 13282196222757368004680) (lf 3539297))) (node (node (node (lf 9731907719) (lf 13087211604) (lf 9731907719) (lf 9731907719)) (node (lf 16040452263) (lf 15033172052) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 115461338054716) (lf 51132995625029) (lf 51132995625029)) (lf 16846315699)) (node (node (lf 1224996691971768328) (lf 98961684070424) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135252212596886) (lf 8560054939110678544396) (lf 135252212596886) (lf 135252212596886)) (node (lf 1794139) (lf 8707836095766389784658) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 3959644179) (lf 1008892084881096732) (lf 3959644179) (lf 3959644179)) (node (lf 112713432342661) (lf 7969876226739257507860) (lf 112713432342661) (lf 112713432342661)) (lf 1925351) (lf 3506497)) (node (node (lf 6509830173) (lf 1080966173204283450) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 8707836073776157229098) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906726059) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 8043699256020504772672) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 120958225186866) (lf 42336231399437) (lf 42336231399437)) (lf 15772246187)) (node (node (lf 900799099506311300) (lf 14631067738) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 123159932829786) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 7969939299124273365052) (lf 64327135158293) (lf 64327135158293)) (lf 13724918087124272316500)) (node (node (lf 10805715085) (lf 12482723864) (lf 10805715085) (lf 10805715085)) (node (lf 67623924949019) (lf 107761535320076) (lf 67623924949019) (lf 67623924949019)) (node (lf 12765696388745191374874) (lf 9003074072938827055186) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3318163)) (node (node (lf 10537361547) (lf 119857237147676) (lf 10537361547) (lf 10537361547)) (node (lf 1026932878448541828) (lf 108861583835156) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1925315) (lf 3260741))) (node (node (node (lf 1597579) (lf 1335363) (lf 1597579) (lf 1597579)) (node (lf 1324114369164140550) (lf 8855355999663247949896) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130306960629957) (lf 134153036005436) (lf 130306960629957) (lf 130306960629957)) (lf 7584211051)) (node (node (lf 13624500363) (lf 6420169578360718196752) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 7969660047360073564168) (lf 100617462112403) (lf 100617462112403)) (node (lf 12617969311018801217558) (lf 127556503011396) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 16577880279)) (node (node (lf 14161240211) (lf 113255335444504) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 8117450174931155845132) (lf 1548349) (lf 1548349)) (lf 1810525) (lf 3293461)) (node (node (lf 85835946946058649289785356) (lf 123156980039726) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 8707836061681529323540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906709733) (lf 3408207))) (node (node (node (lf 10000375941) (lf 13087653934) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 131954818023496) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 1802332) (lf 113813078204559) (lf 113813078204559)) (lf 13577380161132323242088)) (node (node (lf 7526974222789667537028) (lf 98965710602256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 9002893888271801679880) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 118760544075846) (lf 1777753) (lf 1777753)) (lf 16846250203)) (node (node (lf 98966516703378) (lf 8264925057125391384604) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565801365660) (lf 8707908114877520871436) (lf 105565801365660) (lf 105565801365660)) (lf 123160135155916) (lf 3260709)) (node (node (lf 103914386137229) (lf 109963242962996) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125705) (lf 111061815083046) (lf 119310502125705) (lf 119310502125705)) (lf 16040911015) (lf 3490139))) (node (node (node (lf 13355901063) (lf 918844286085726280) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865924620) (lf 13825114190) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 120410953375891) (lf 107764756545596) (lf 120410953375891) (lf 120410953375891)) (lf 7852679219)) (node (node (lf 13892706443) (lf 783712100156669976) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 7969660049559096819724) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 120960775323736) (lf 66526426865689) (lf 66526426865689)) (lf 2105473)) (node (node (lf 13745439023113) (lf 105563585773596) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 120956211920916) (lf 680003) (lf 680003)) (lf 140752589652128) (lf 3359031)) (node (node (lf 1319067) (lf 131953475846196) (lf 1319067) (lf 1319067)) (node (lf 120410416455883) (lf 7969840210036866383914) (lf 120410416455883) (lf 120410416455883)) (lf 15638241481) (lf 3342691)))) (node (node (node (node (lf 9518817189505810874372) (lf 3449251) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 15100813469) (lf 1008911876090396736) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468997) (lf 9002857882564526833714) (lf 59929625468997) (lf 59929625468997)) (lf 7584194661)) (node (node (lf 5033271307) (lf 15033720928) (lf 5033271307) (lf 5033271307)) (node (lf 12953444497) (lf 15033368672) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610181) (lf 8707836083671761879100) (lf 64327403610181) (lf 64327403610181)) (lf 13724904574675183108148)) (node (node (lf 3422724115) (lf 12885426200) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 127552744914956) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 9003074078436385194076) (lf 121510733439131) (lf 121510733439131)) (lf 3227913)) (node (node (lf 14698111123) (lf 1080949680529866780) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 115458653700116) (lf 118211393167559) (lf 118211393167559)) (lf 8929278100447367282850) (lf 3211591))) (node (node (node (lf 1089541) (lf 95662008287256) (lf 1089541) (lf 1089541)) (node (lf 12282290311) (lf 963880277192114248) (lf 12282290311) (lf 12282290311)) (node (lf 1062970472097464516) (lf 118760409858116) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7449731119)) (node (node (lf 1946296333) (lf 7600761199080276983824) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 93467615510536) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 8117513256112264724548) (lf 135804250415315) (lf 135804250415315)) (lf 16577650871)) (node (node (lf 29138736029715) (lf 8053751832) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094124085) (lf 8560181039900245147660) (lf 4094124085) (lf 4094124085)) (lf 51133398294605) (lf 3522841)) (node (node (lf 86322065875085) (lf 7084387492795500675124) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 9003056024455457079316) (lf 40136939708425) (lf 40136939708425)) (lf 15906676933) (lf 3162451))) (node (node (node (lf 1105927) (lf 963870386754863158) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 1008918473160163404) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813011087502) (lf 118761349382226) (lf 113813011087502) (lf 113813011087502)) (lf 1657395039200723048)) (node (node (lf 918820095555379332) (lf 8265042144118633463824) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852171285) (lf 120955406614536) (lf 7852171285) (lf 7852171285)) (node (lf 48934106603545) (lf 134153707094086) (lf 48934106603545) (lf 48934106603545)) (lf 1056879)) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 175926223011872) (lf 7748380189865518874644) (lf 175926223011872) (lf 175926223011872)) (lf 121510666272924) (lf 3211559)) (node (node (lf 6936696433977169445004) (lf 113261777895476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 134151559610406) (lf 128106595131529) (lf 128106595131529)) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 13691805772) (lf 13745036271623) (lf 13745036271623)) (node (lf 1360147563759878182) (lf 117655797940308) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1089988771729391762) (lf 8560172059089269456956) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577896691)) (node (node (lf 7600842263877932630150) (lf 1008892084880637976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396180759362191382) (lf 91268860657676) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66526426767385) (lf 127558113624156) (lf 66526426767385) (lf 66526426767385)) (lf 8657969249)) (node (node (lf 10330573015638421454868) (lf 900805695434719260) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1728707) (lf 103364025614356) (lf 1728707) (lf 1728707)) (lf 942187) (lf 3391803)) (node (node (lf 1269903) (lf 864793388674187322) (lf 1269903) (lf 1269903)) (node (lf 120410282221707) (lf 108863060230186) (lf 120410282221707) (lf 120410282221707)) (lf 8255283307) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 1008911880453062800) (lf 123158187999296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12249124504285601153036) (lf 134152364916786) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 132507057823949)) (node (node (lf 9597722763) (lf 1335416) (lf 9597722763) (lf 9597722763)) (node (lf 1974417) (lf 6936606350433440595976) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 9003002003250161090620) (lf 51132995510293) (lf 51132995510293)) (lf 16443654324)) (node (node (lf 5570453523) (lf 1008916274136809496) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393243) (lf 103363488743436) (lf 138001394393243) (lf 138001394393243)) (lf 138003407855819) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 810743596075876398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 129752305074196) (lf 118210990497927) (lf 118210990497927)) (lf 7047258181) (lf 3342663))) (node (node (node (lf 1409392645) (lf 123158389325848) (lf 1409392645) (lf 1409392645)) (node (lf 1368201) (lf 13422461000) (lf 1368201) (lf 1368201)) (node (lf 8707854107422429315212) (lf 1622086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194287)) (node (node (lf 86321394720907) (lf 8855139796094808195088) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 134149546344456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 8117540277710028996676) (lf 135804116164807) (lf 135804116164807)) (lf 70926621122665)) (node (node (lf 46732801155093) (lf 1080987063388209176) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 120955675049996) (lf 35738221977629) (lf 35738221977629)) (lf 53332555767837) (lf 3522845)) (node (node (lf 121506572230797) (lf 7379562419573154644020) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 1359910) (lf 57730333745221) (lf 57730333745221)) (lf 7047274567) (lf 3408215))) (node (node (node (lf 4765048839) (lf 1008908582051905594) (lf 4765048839) (lf 4765048839)) (node (lf 352269) (lf 963882478497087564) (lf 352269) (lf 352269)) (node (lf 50033618231379) (lf 120960775323736) (lf 50033618231379) (lf 50033618231379)) (lf 16175194345)) (node (node (lf 3154255887) (lf 981863889644453904) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 9002956938666584981512) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426882121) (lf 120959835799626) (lf 66526426882121) (lf 66526426882121)) (lf 1720445434587955310)) (node (node (lf 5838675991) (lf 98966515908636) (lf 5838675991) (lf 5838675991)) (node (lf 175930450911264) (lf 8707628896098669903892) (lf 175930450911264) (lf 175930450911264)) (lf 12987084341976316444704) (lf 3457325)) (node (node (lf 8117414155484147122316) (lf 1080962874132299828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044945627757707400) (lf 103365502009386) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 66528037642313) (lf 3473761))) (node (node (node (lf 9740205143286557491204) (lf 13826023502) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 14630469716) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 7969885255928744820796) (lf 48933972369477) (lf 48933972369477)) (lf 16577880275)) (node (node (lf 10035172900632860393480) (lf 864790088797028376) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 93467883945996) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034163414) (lf 134155988795496) (lf 15034163414) (lf 15034163414)) (lf 17248821441)) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 7305793440084505690132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990885) (lf 3375425)) (node (node (lf 2214830105) (lf 109963645616186) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478226456770) (lf 127554758180906) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16040960235) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 160535408967684) (lf 918844280784126024) (lf 160535408967684) (lf 160535408967684)) (node (lf 112713566560397) (lf 115461338054716) (lf 112713566560397) (lf 112713566560397)) (lf 131957302051020)) (node (node (lf 11476787339) (lf 79170474541072) (lf 11476787339) (lf 11476787339)) (node (lf 63225610018867) (lf 81372987424776) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106587207) (lf 111063828348996) (lf 48934106587207) (lf 48934106587207)) (lf 2023543)) (node (node (lf 14161191059) (lf 963882476215304216) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450858) (lf 9002857861673805905932) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 990912328639266970) (lf 3490065)) (node (node (lf 33537050976269) (lf 900815591039369262) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 8560235087493820203028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 893029) (lf 3293515))) (node (node (node (lf 565253) (lf 1008892084880957468) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 120959835799626) (lf 43435743043599) (lf 43435743043599)) (lf 16040911023)) (node (node (lf 112709673787525) (lf 7527082309176361648144) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 7305793433487435923464) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 9003002007648207601732) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056315)) (node (node (lf 99516339626131) (lf 16107044888) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115557187741) (lf 7969939272735994298380) (lf 106115557187741) (lf 106115557187741)) (lf 123709890977997) (lf 3522847)) (node (node (lf 121506840682645) (lf 105565196386356) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 107763280150566) (lf 119310502125765) (lf 119310502125765)) (lf 16577798375) (lf 3178841))) (node (node (node (lf 13355786375) (lf 1008911880586788928) (lf 13355786375) (lf 13355786375)) (node (lf 499725) (lf 13691191372) (lf 499725) (lf 499725)) (node (lf 63228026183699) (lf 134155183489116) (lf 63228026183699) (lf 63228026183699)) (lf 1153054011731837160)) (node (node (lf 9731956871) (lf 119856431841296) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751380) (lf 6936642381429482881036) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 120960372670546) (lf 66526963769429) (lf 66526963769429)) (lf 2056439)) (node (node (lf 12282159239) (lf 102265050841116) (lf 12282159239) (lf 12282159239)) (node (lf 140750441906336) (lf 9002812830075578630164) (lf 140750441906336) (lf 140750441906336)) (lf 123709890961569) (lf 3506479)) (node (node (lf 221207) (lf 8265123228703135580212) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 127554758180906) (lf 50033081294923) (lf 50033081294923)) (lf 132506789404873) (lf 3162467))) (node (node (node (lf 13490004103) (lf 1335380) (lf 13490004103) (lf 13490004103)) (node (lf 16040452239) (lf 131949449314388) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045651) (lf 118759872987196) (lf 64327672045651) (lf 64327672045651)) (lf 16309182643)) (node (node (lf 9731956877) (lf 963869282075574296) (lf 9731956877) (lf 9731956877)) (node (lf 135252212498582) (lf 9002776796880513089548) (lf 135252212498582) (lf 135252212498582)) (node (lf 51133398278219) (lf 9002984000946279481426) (lf 51133398278219) (lf 51133398278219)) (lf 3195139)) (node (node (lf 6107127827) (lf 1080949679992766492) (lf 6107127827) (lf 6107127827)) (node (lf 1026932878649893058) (lf 8117450179329202356244) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1990887) (lf 3522881)) (node (node (lf 2214797329) (lf 12483231802) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 8707854088174666743850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943819) (lf 3178869))))) (node (node (node (node (node (lf 548869) (lf 3277175) (lf 548869) (lf 548869)) (node (lf 6510092321) (lf 112163071557696) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 129754318340146) (lf 59929625469003) (lf 59929625469003)) (lf 9224444023324234301610)) (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 1581231) (lf 131956025983066) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 9002956967253887303740) (lf 51133264076869) (lf 51133264076869)) (lf 13724918087124272316468)) (node (node (lf 10805715081) (lf 105558753935384) (lf 10805715081) (lf 10805715081)) (node (lf 11585104750433446281242) (lf 1146892) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12765696388745191309338) (lf 9003002018643323879512) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326211)) (node (node (lf 12550643867) (lf 8855446047466539712540) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 7969885233938512265236) (lf 1630279) (lf 1630279)) (lf 1925283) (lf 3293509))) (node (node (node (lf 1335443) (lf 1008895936393117712) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 918844283200045128) (lf 12282355879) (lf 12282355879)) (node (lf 121509793800333) (lf 111063828348996) (lf 121509793800333) (lf 121509793800333)) (lf 7584211047)) (node (node (lf 7453250302387237781643) (lf 6641530507245635469328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 9002677715489687502856) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788950) (lf 129755526299716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16577880247)) (node (node (lf 14161436819) (lf 117653516222488) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 8707745985290935238668) (lf 35738222026805) (lf 35738222026805)) (lf 53332555817045) (lf 3326229)) (node (node (lf 85837127537679366701088780) (lf 1080959576134516782) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 9002983966861419020308) (lf 1646665) (lf 1646665)) (lf 16443580645) (lf 3457359))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715851) (lf 13422755912) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 1900648) (lf 131405532717199) (lf 131405532717199)) (lf 13577380161132323242088)) (node (node (lf 918813498284261508) (lf 7527136352371890192400) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094074901) (lf 108860778528776) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348821) (lf 120959567364166) (lf 53332287348821) (lf 53332287348821)) (lf 16846250171)) (node (node (lf 98966046916740) (lf 8855220867485170778140) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916332548252) (lf 9003074034455920082956) (lf 103916332548252) (lf 103916332548252)) (lf 1008927827197264028) (lf 3309861)) (node (node (lf 121506572181645) (lf 918833285667848244) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147913) (lf 115459861659686) (lf 128106595147913) (lf 128106595147913)) (lf 16577781959) (lf 3178845))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1080977168320561230) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 7748515319844572790844) (lf 133605092909203) (lf 133605092909203)) (lf 7986896947)) (node (node (lf 11745222791) (lf 864776894657298456) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 8707529812508821061644) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526963769417) (lf 127557845188696) (lf 66526963769417) (lf 66526963769417)) (lf 8658034801)) (node (node (lf 48929945346057) (lf 7527172387765978988572) (lf 48929945346057) (lf 48929945346057)) (node (lf 1614019) (lf 129752305074196) (lf 1614019) (lf 1614019)) (lf 140752589619360) (lf 3424567)) (node (node (lf 1319063) (lf 12080578612) (lf 1319063) (lf 1319063)) (node (lf 129206509478091) (lf 8117414162626811232298) (lf 129206509478091) (lf 129206509478091)) (lf 16175145161) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 105561170018368) (lf 12953329809) (lf 12953329809)) (node (lf 51132458639373) (lf 108863597101106) (lf 51132458639373) (lf 51132458639373)) (lf 7584194637)) (node (node (lf 5033287691) (lf 15033983072) (lf 5033287691) (lf 5033287691)) (node (lf 16174669969) (lf 16107110512) (lf 16174669969) (lf 16174669969)) (node (lf 48933972254741) (lf 9002983988851651575868) (lf 48933972254741) (lf 48933972254741)) (lf 13724918087123332661300)) (node (node (lf 5570207763) (lf 918844280247222296) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393267) (lf 129751768203276) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139083) (lf 9003074085033454960744) (lf 138003542139083) (lf 138003542139083)) (lf 3293449)) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 118757188632596) (lf 127007486189767) (lf 127007486189767)) (lf 1876069) (lf 3227975))) (node (node (node (lf 872488965) (lf 13086916632) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 981894675970031688) (lf 15503646887) (lf 15503646887)) (node (lf 990904631520952460) (lf 120959433146436) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175194347)) (node (node (lf 5167521805) (lf 702640712344371216) (lf 5167521805) (lf 5167521805)) (node (lf 133603213631667) (lf 8707628889501600137224) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748119) (lf 8560235113882099269700) (lf 119311441748119) (lf 119311441748119)) (lf 1112522164304265398)) (node (node (lf 46731190509587) (lf 688152) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064504349) (lf 111060070252556) (lf 33539064504349) (lf 33539064504349)) (lf 51133398294557) (lf 3391773)) (node (node (lf 103914386186389) (lf 837768492375031860) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745223) (lf 9003074038853966594068) (lf 57730333745223) (lf 57730333745223)) (lf 16443547845) (lf 3227987))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 112158239785036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855776895118) (lf 120960372670546) (lf 130855776895118) (lf 130855776895118)) (lf 1657395039200706664)) (node (node (lf 1171471) (lf 900799098364952592) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 127552476479496) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348809) (lf 8707836089169320017990) (lf 53332287348809) (lf 53332287348809)) (lf 1007735)) (node (node (lf 1677910035) (lf 7379508363183486566428) (lf 1677910035) (lf 1677910035)) (node (lf 175930450911292) (lf 9002758786880050085908) (lf 175930450911292) (lf 175930450911292)) (lf 123160135041180) (lf 3309863)) (node (node (lf 8117288054694580748428) (lf 963869282075836468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107668906121) (lf 9002956955159259398182) (lf 128107668906121) (lf 128107668906121)) (lf 1908841) (lf 3375457))) (node (node (node (lf 13745036271621) (lf 1008919577168183374) (lf 13745036271621) (lf 13745036271621)) (node (lf 1360147563759878158) (lf 1008926169741606996) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1089990970752647314) (lf 8707746011679214305340) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846332147)) (node (node (lf 1187857) (lf 1080949679992307736) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8560036924712169029644) (lf 100617327796375) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 129757136912476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8657969217)) (node (node (lf 10330573011789929414664) (lf 109961632350236) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 7969840197942238478356) (lf 1613893) (lf 1613893)) (lf 13060808272824844976194) (lf 3506491)) (node (node (lf 1237135) (lf 864793391090106426) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 111062083518506) (lf 129206375243915) (lf 129206375243915)) (lf 7315742795) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 131954281152576) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601103884) (lf 9002983983354093436978) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1080994218402152652)) (node (node (lf 10403029131) (lf 1597560) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 7231754255613330292744) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 8707908141265799938108) (lf 64327672045589) (lf 64327672045589)) (lf 134706416615604)) (node (node (lf 10134659219) (lf 109959216431128) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 7969840193544191967244) (lf 102816351084699) (lf 102816351084699)) (lf 138003407855771) (lf 3375377)) (node (node (lf 1286173) (lf 8264952088618760306734) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 134150351650836) (lf 127008023109831) (lf 127008023109831)) (lf 860261) (lf 3162443))) (node (node (node (lf 106501) (lf 13087211544) (lf 106501) (lf 106501)) (node (lf 1908903) (lf 8265105225299742343240) (lf 1908903) (lf 1908903)) (node (lf 1062970472097415308) (lf 129755660517446) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040943823)) (node (node (lf 112709673787531) (lf 702640714760290320) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 7231970428395444469768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 8707836088069808390212) (lf 118211661586583) (lf 118211661586583)) (lf 66528306077785)) (node (node (lf 46732801187861) (lf 123153356161048) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575901) (lf 127552744914956) (lf 4362575901) (lf 4362575901)) (lf 53332555702301) (lf 3440927)) (node (node (lf 121508719730843) (lf 864790090139303988) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933166948361) (lf 129753513033766) (lf 48933166948361) (lf 48933166948361)) (lf 7047274535) (lf 3424599))) (node (node (node (lf 9597689991) (lf 1080966176089964602) (lf 9597689991) (lf 9597689991)) (node (lf 892971) (lf 119860458373196) (lf 892971) (lf 892971)) (node (lf 63228026200147) (lf 129756868477016) (lf 63228026200147) (lf 63228026200147)) (lf 16175177961)) (node (node (lf 5301739535) (lf 1008885487811330064) (lf 5301739535) (lf 5301739535)) (node (lf 103366241173652) (lf 9002983960264349253640) (lf 103366241173652) (lf 103366241173652)) (node (lf 48934106505241) (lf 129755928952906) (lf 48934106505241) (lf 48934106505241)) (lf 2105595)) (node (node (lf 5838921751) (lf 8264961085922410414108) (lf 5838921751) (lf 5838921751)) (node (lf 12953559201) (lf 6936777493816350752788) (lf 12953559201) (lf 12953559201)) (lf 1585337444088905760) (lf 3359023)) (node (node (lf 8117414157133615890572) (lf 12080283700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044953874296258696) (lf 107763548586026) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 13282196226605860044900) (lf 3490145))) (node (node (node (lf 9740205143287027277830) (lf 117660831105108) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 1080987063388209236) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 8560181066288524214332) (lf 64327403610195) (lf 64327403610195)) (lf 16577880243)) (node (node (lf 1224996691971784716) (lf 900818886352863256) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 100617260679318) (lf 7748398199865981878284) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564376776) (lf 134156257230956) (lf 14564376776) (lf 14564376776)) (lf 141303352131776)) (node (node (lf 3959660571) (lf 927827290783072284) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 107762072190996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1876163) (lf 3440961)) (node (node (lf 2214830097) (lf 12482936890) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 129753781469226) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846266603) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 7896125307828606435400) (lf 1368103) (lf 1368103)) (node (lf 130306960629963) (lf 118759872987196) (lf 130306960629963) (lf 130306960629963)) (lf 130307833233612)) (node (node (lf 13624270987) (lf 1008885487810838544) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 7231790284410349322248) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426915254343) (lf 115461874925636) (lf 65426915254343) (lf 65426915254343)) (lf 8121147479)) (node (node (lf 12013723795) (lf 1008918473160097816) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450842) (lf 107761535320076) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1126020867820241050) (lf 3522833)) (node (node (lf 51129237020685) (lf 109962840309806) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 9002956945263654748180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7852564549) (lf 3342667))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 1008916275747618888) (lf 3959808043) (lf 3959808043)) (node (lf 1504262753983479822) (lf 129755928952906) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16040714415)) (node (node (lf 112710479126669) (lf 810727103401459728) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074931) (lf 107761266884616) (lf 4094074931) (lf 4094074931)) (node (lf 1108004270019068054) (lf 8707908145663846449220) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8255135803)) (node (node (lf 99516339626117) (lf 983064) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399665309) (lf 9002956940865608237068) (lf 103916399665309) (lf 103916399665309)) (lf 123709890977949) (lf 3178789)) (node (node (lf 103914654638221) (lf 7600959377255090946100) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595147973) (lf 7748515307749944885286) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863) (lf 3359067))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 11208351879) (lf 11208351879)) (node (lf 892989) (lf 981897974504915022) (lf 892989) (lf 892989)) (node (lf 102158438002440724053245970) (lf 129757942218856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1990771)) (node (node (lf 11745239183) (lf 123154966773776) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675319574676) (lf 7231790286609372577804) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287332377) (lf 127557442535506) (lf 53332287332377) (lf 53332287332377)) (lf 2056431)) (node (node (lf 14429642887) (lf 864776895999770652) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 107762072190996) (lf 565315) (lf 565315)) (lf 141302345441441) (lf 3522863)) (node (node (lf 221199) (lf 119858847760436) (lf 221199) (lf 221199)) (node (lf 99740291233317385855918146) (lf 129753781469226) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16175145191) (lf 3228003))) (node (node (node (lf 9731907717) (lf 1597524) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 16107044948) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 120958896275516) (lf 51132995624981) (lf 51132995624981)) (lf 9224480056519836713138)) (node (node (lf 9731956873) (lf 1008905279020367896) (lf 9731956873) (lf 9731956873)) (node (lf 1107986125593821334) (lf 97865930522636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 67626206978123) (lf 8707854110164899299410) (lf 67626206978123) (lf 67626206978123)) (lf 3219847)) (node (node (lf 3959644171) (lf 85769960718364) (lf 3959644171) (lf 3959644171)) (node (lf 918844288368394372) (lf 8560172037099036901396) (lf 918844288368394372) (lf 918844288368394372)) (lf 1892547) (lf 3547567)) (node (node (lf 4362346521) (lf 7527172407557188288576) (lf 4362346521) (lf 4362346521)) (node (lf 1679437) (lf 8707908131370195288106) (lf 1679437) (lf 1679437)) (lf 16040943787) (lf 3195253))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 113262583201856) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688525) (lf 134152364916786) (lf 51132458688525) (lf 51132458688525)) (lf 1941613)) (node (node (lf 1812045835) (lf 1080987066810892384) (lf 1812045835) (lf 1812045835)) (node (lf 1433745) (lf 1080987063925211232) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 8117540273311982485564) (lf 64327672078421) (lf 64327672078421)) (lf 13724918087124272185396)) (node (node (lf 720655664502898824) (lf 1008911876090232856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104750433446215706) (lf 118756651761676) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733439179) (lf 8707908156658962727000) (lf 121510733439179) (lf 121510733439179)) (lf 3350935)) (node (node (lf 14698127515) (lf 1008892086491807772) (lf 14698127515) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 8560181044298291658772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1990851) (lf 3342661))) (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 112163608428616) (lf 11745419399) (lf 11745419399)) (node (lf 130305886822541) (lf 1605700) (lf 130305886822541) (lf 130305886822541)) (lf 7584211023)) (node (node (lf 1155085) (lf 6715317483540607893520) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 91268592222216) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104419557713690646) (lf 134153572876356) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 123151745450008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 9002893890470824935436) (lf 4362575931) (lf 4362575931)) (lf 53332555817037) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 11677925422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964805) (lf 9003001981259928535060) (lf 48933166964805) (lf 48933166964805)) (lf 15638241477) (lf 3490127))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (node (lf 837765199679471754) (lf 963882476215369804) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532684431) (lf 1933420) (lf 131405532684431) (lf 131405532684431)) (lf 1657386792662171752)) (node (node (lf 918820095555379338) (lf 7527172381168909221904) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7852236853) (lf 115457848393736) (lf 7852236853) (lf 7852236853)) (node (lf 48934106603593) (lf 127556637229126) (lf 48934106603593) (lf 48934106603593)) (lf 16846119099)) (node (node (lf 810733704834072708) (lf 783712105122873372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565801316508) (lf 7231871355800711905300) (lf 105565801316508) (lf 105565801316508)) (lf 123160135155868) (lf 3326245)) (node (node (lf 121508719730837) (lf 8265060178308352278580) (lf 121508719730837) (lf 121508719730837)) (node (lf 128107668906181) (lf 120957419880486) (lf 128107668906181) (lf 128107668906181)) (lf 16577781927) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 13825409102) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 7969876248729490063420) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8255332403)) (node (node (lf 13892706439) (lf 900805692213133336) (lf 13892706439) (lf 13892706439)) (node (lf 65424633159703) (lf 9002677717688710758412) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 129756868477016) (lf 53332287234073) (lf 53332287234073)) (lf 8658034785)) (node (node (lf 48929945329673) (lf 900805693018800156) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 134150351650836) (lf 1630403) (lf 1630403)) (lf 942181) (lf 3506487)) (node (node (lf 1319055) (lf 109963377180726) (lf 1319055) (lf 1319055)) (node (lf 113813212455051) (lf 107763548586026) (lf 113813212455051) (lf 113813212455051)) (lf 1080992019110461640) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 12885590080) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 115460666966066) (lf 59928551661581) (lf 59928551661581)) (lf 13429734148749317144652)) (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (node (lf 1581201) (lf 5460866824533992112136) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 8560280145480326545468) (lf 64327403610133) (lf 64327403610133)) (lf 16443654372)) (node (node (lf 3422773267) (lf 109956800512024) (lf 3422773267) (lf 3422773267)) (node (lf 103916399583387) (lf 134149814779916) (lf 103916399583387) (lf 103916399583387)) (lf 121510733373595) (lf 3326217)) (node (node (lf 14698111115) (lf 10469965852) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 120956211920916) (lf 113812943986823) (lf 113812943986823)) (lf 7315726437) (lf 3260743))) (node (node (node (lf 73733) (lf 117658683621400) (lf 73733) (lf 73733)) (node (lf 15503515783) (lf 1008916274136907848) (lf 15503515783) (lf 15503515783)) (node (lf 1062962225558880396) (lf 129755526299716) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194343)) (node (node (lf 5167620109) (lf 8043483056850111528976) (lf 5167620109) (lf 5167620109)) (node (lf 133603213598867) (lf 1114120) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 8707809066472044118084) (lf 135804250415303) (lf 135804250415303)) (lf 66528440393833)) (node (node (lf 29139004497941) (lf 1008923970718318616) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 115458116829196) (lf 4094124061) (lf 4094124061)) (lf 51133398229021) (lf 3473693)) (node (node (lf 121506572230805) (lf 8264979113515059462196) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964745) (lf 93469628776486) (lf 48933166964745) (lf 48933166964745)) (lf 1099008067021611204) (lf 3277139))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 13690896460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776862350) (lf 129756465823826) (lf 130855776862350) (lf 130855776862350)) (lf 132507192107241)) (node (node (lf 1140973579) (lf 109960827043856) (lf 1140973579) (lf 1140973579)) (node (lf 134702859460787) (lf 129751499767816) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769431) (lf 115462277578826) (lf 66526963769431) (lf 66526963769431)) (lf 1007727)) (node (node (lf 1677910023) (lf 810733700471226396) (lf 1677910023) (lf 1677910023)) (node (lf 1441222253865304096) (lf 93468420816916) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1843297) (lf 3326247)) (node (node (lf 8117414157133615939732) (lf 981883680853753908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1044953874296258756) (lf 97867943788586) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 66528037642343) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 1080977171206242382) (lf 40133852274697) (lf 40133852274697)) (node (lf 1360147563759845390) (lf 1080983764853276756) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8929206034056095482002) (lf 9002893916859104002108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16443662547)) (node (node (lf 9346855575561) (lf 85769960259608) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 6936741460621285212172) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 134155183489116) (lf 123709622509769) (lf 123709622509769)) (lf 8657838145)) (node (node (lf 10330573015638421454856) (lf 918820091528314908) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 46734412161093) (lf 8117414150532183326740) (lf 46734412161093) (lf 46734412161093)) (lf 1892581) (lf 3522875)) (node (node (lf 87971266216078) (lf 105565599039546) (lf 87971266216078) (lf 87971266216078)) (node (lf 120410416439435) (lf 118758665027626) (lf 120410416439435) (lf 120410416439435)) (lf 7315742763) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 12885884992) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 107764756545596) (lf 121509793849541) (lf 121509793849541)) (lf 131957302051044)) (node (node (lf 11476770955) (lf 702640708586242064) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 76974940848136) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9003074060844199149628) (lf 64327135043605) (lf 64327135043605)) (lf 134706416615604)) (node (node (lf 10403094675) (lf 13422362648) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 8117414146134136815628) (lf 138001260109995) (lf 138001260109995)) (lf 138003407790235) (lf 3408145)) (node (node (lf 51129237069837) (lf 98967723868206) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393151111) (lf 7969939277134040809492) (lf 118211393151111) (lf 118211393151111)) (lf 7852630117) (lf 3195211))) (node (node (node (lf 172037) (lf 1335320) (lf 172037) (lf 172037)) (node (lf 1908873) (lf 963880279473832008) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 134153707094086) (lf 1695823) (lf 1695823)) (lf 16040943791)) (node (node (lf 112710479093899) (lf 85771570872336) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 103363220307976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 9002983993249698086980) (lf 135804116066455) (lf 135804116066455)) (lf 13872528070710259515480)) (node (node (lf 83418980840614172431630340) (lf 15033171992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074909) (lf 129751768203276) (lf 4094074909) (lf 4094074909)) (lf 51132995575837) (lf 3473695)) (node (node (lf 88521223348365) (lf 8265006135112823734324) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 7231970444888118886438) (lf 57729259970569) (lf 57729259970569)) (lf 6912794663) (lf 3490135))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (node (lf 4093992973) (lf 1008918474770874444) (lf 4093992973) (lf 4093992973)) (node (lf 50033483997203) (lf 134154915053656) (lf 50033483997203) (lf 50033483997203)) (lf 17248952557)) (node (node (lf 5301985295) (lf 79172890951696) (lf 5301985295) (lf 5301985295)) (node (lf 134153036538034) (lf 6272559594774731063308) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526426882073) (lf 134153975529546) (lf 66526426882073) (lf 66526426882073)) (lf 2105591)) (node (node (lf 12282159251) (lf 7084387479601361141788) (lf 12282159251) (lf 12282159251)) (node (lf 17248559293) (lf 97866467393556) (lf 17248559293) (lf 17248559293)) (lf 1585337444088872992) (lf 3408175)) (node (node (lf 270359) (lf 8265105214304626065460) (lf 270359) (lf 270359)) (node (lf 1044953874296242312) (lf 1392682) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13282160193960349040712) (lf 3514795))) (node (node (node (lf 9740205143287027277828) (lf 123158389325908) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745419407) (lf 123153356161108) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 111063291478076) (lf 48933972369429) (lf 48933972369429)) (lf 16846315731)) (node (node (lf 1224996691971784712) (lf 918833285130780696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252212596902) (lf 7969759128750899150860) (lf 135252212596902) (lf 135252212596902)) (node (lf 15034163400) (lf 8117540285406610391122) (lf 15034163400) (lf 15034163400)) (lf 3162371)) (node (node (lf 6107144219) (lf 981870486714220572) (lf 6107144219) (lf 6107144219)) (node (lf 125907840344261) (lf 7748515297854340235284) (lf 125907840344261) (lf 125907840344261)) (lf 1876131) (lf 3473729)) (node (node (lf 4362346525) (lf 123157785346106) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 134151828045866) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726091) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8043699260418551283784) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 127555966140476) (lf 121509793849485) (lf 121509793849485)) (lf 131957302001868)) (node (node (lf 11476885643) (lf 79172890460176) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 81372987424776) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106488855) (lf 118760409858116) (lf 48934106488855) (lf 48934106488855)) (lf 8121147447)) (node (node (lf 14161207443) (lf 112158239719448) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486385306) (lf 7748515293456293724172) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1126020867820175514) (lf 3178773)) (node (node (lf 51131384569877) (lf 8265069182209072152622) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 8117540251321749930004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958565) (lf 3391821))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 123158724870216) (lf 7181033515) (lf 7181033515)) (node (lf 1504262753983447054) (lf 1720402) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 8855513644349823500462)) (node (node (lf 112710479093893) (lf 8264952072126085890064) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187605) (lf 7748515291257270468616) (lf 3557187605) (lf 3557187605)) (node (lf 1108004270018969750) (lf 9003056050843736145988) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16846315739)) (node (node (lf 810733704834072708) (lf 6715398554930970476572) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115557138589) (lf 8707836057283482812428) (lf 106115557138589) (lf 106115557138589)) (lf 121510733389981) (lf 3195173)) (node (node (lf 121506840682637) (lf 900818887158333492) (lf 121506840682637) (lf 121506840682637)) (node (lf 110514274869385) (lf 9002893904764476096550) (lf 110514274869385) (lf 110514274869385)) (lf 15638257831) (lf 3391835))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 892941) (lf 1008919572671791182) (lf 892941) (lf 892941)) (node (lf 102158438020455122562727954) (lf 134156257230956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8255348851)) (node (node (lf 13892722831) (lf 1080943083460100112) (lf 13892722831) (lf 13892722831)) (node (lf 134153036538004) (lf 81373255860236) (lf 134153036538004) (lf 134153036538004)) (node (lf 66526426865737) (lf 129756465823826) (lf 66526426865737) (lf 66526426865737)) (lf 2023663)) (node (node (lf 14429905047) (lf 8265006121918684200988) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1212436) (lf 581699) (lf 581699)) (lf 140752589652184) (lf 3162419)) (node (node (lf 188431) (lf 8855446060660679245876) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 134151828045866) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 15638257865) (lf 3260771))) (node (node (node (lf 13490004101) (lf 117660831383638) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971431) (lf 983124) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 127555966140476) (lf 64327135158341) (lf 64327135158341)) (lf 2007157)) (node (node (lf 88520417976457) (lf 1080962874132037656) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 6936777489418304241676) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 9003002015344788996178) (lf 51133398212635) (lf 51133398212635)) (lf 3285391)) (node (node (lf 6107389979) (lf 10469670940) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 8707745989688981749780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892515) (lf 3178821)) (node (node (lf 6509830169) (lf 109964048269376) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688581) (lf 103366038880306) (lf 51132458688581) (lf 51132458688581)) (lf 16846250187) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p27327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78239ac73b03c11c1639a81e080171c1400547018e02002a37dc6fb00151bde37b800a9bff011c3c443df86c20f7a1eec36107b9117e1b1845e9bf3085c6fc4d3b86ca34ea5dec20517790e061b2838087070d941c14de586d637926dec2031b7936163778d849b4b0da46d24da786d2369a6d9c67b1b6536561b48d949ac30d746b04d9986d236626bbc35f1aed357e0228d5e901b0d944064d538b4e354a123c217048d092e10b824a8493085c1244d0f86d2343a1bfc36506fd0dee1b2837a87f70da41fd43f586d20fd21f9c36907e5119e1b5846684630854118424d842e0932695c09b1a550ac610c82b0856b086415a446f86d611ba234c36b08d10e861b383a08573086415c42b384320aca15bc219056d093e10b824e87470d9c1d1439f86ce0e7a1cdc36707350e761b3839c87ef0da41fb43f986d20fe2236c36b08d9347e1b48d1e9bef0d9c6fb4dd9842e37620eac21903a937f60e381429bf705ac3e8872790161c9a3dbc7d70f6d1d964058764969b01740f74b47968e2d326fcc2730136092a69dc5ab1a7537de03285c9074537b607280e100510dce1ae8372977b1bbc2a941a78dde137429981311bda367c0d34b4b969611d4247848b16ed2d2e5a5848308fe2de25a5cb97092e32a2235c36b08d52d1e5a38b4b092e2ef25a3c48308fe2d1a6fac3350a6637a20d3c1f7065205d40d34df3890632aa656c497090632b23d9c6e71be2114c3de87bf103220543e687b31b8e075c25247338dce136c2998ded03f21f640d3877d0e6537a61028de89be305fc35e84530a050e0602083809bdf138c26d84c9125d18b6317862d0b15202640588089bdb07e42998552979b09c4124475f8ebe1dfa4f6cb81196e11dc6584961974e32ec2408cfe88d719ec235495993da25841938958977f1a9c1c884be969b2d345e68481177d37ae5b88c85090231ba235c12508d537a637785531b0e0d426f3c0431ab10e0e02283829bcb046c2364de3857200a4120818d063d37862e385c30dc127b6197833513d9377e1b5811b08d5351e1b5846a8fd31fa4386c7cb0e191d566a387549bbb034c1374ddb830a07426ecc603014609326ebc63b0c6e162a6eac6f10ac9259646380ab12c928d62758a3491df135c26884d51479227e47780ab113d374e583816715b12f665548b4f02ce2f623c2c7cb0f091c8e3e587229af7196432986e08d2316a4348472586ba10340ce8d611af61e1c3b887249ba315042b14dcf8af215ec3644dcd8ae215cc3644dcb8dba0e2c2244dc9826a069a6e3c4db0aa5371606f844c9b871bcc108835a9b831bcc2b14dbf8c52034c1364dbd8dd615526dcc6f31b711d7e408875e9b77183452c4db9842215926dbc0df020d36d66da8ca50b3a33d26dac5970b32329a6d9c12508dd36c638487809b5f00c40168b1c9b5b00c41b84dab86ce017c07483a29b53327c2078b309b4f02641fa4da5830e060c1fa4da38ee6368640c8754834b15540d28d9f8f9e1cb640a872c9b3b192c6cdcd470f41032e2fd863e818f031c00780ca9b3302641fb4d979b3232946cb8c9a9b3336642018401166d366666a840f1659365e2048401163935260748d489b2b02641fc4d93957a2b3c2078a969b233644652840d166d364620584111639363e5998ced081e32826c6c5f70c31362e1028d851b1315546c3c7790fab1f5c3ea4d85840a0d4a6c1c0431a9600a26c0c6bd02fe0c126bfc6c50c5a1b826bec6c70dc1075633d81250569074e0e981e303a935ee1618497021604e26bcc595043535de2db8053071135d603888138e7e1c2640987089ae7010c0e1813e9ae31be43bf4d6f892a1a2a6b6c03d020203126b5c195027135a60608d67835606dc0f74d65861e07ba3f5c8030fd503fe0de80ff0181358e355815f05f135862ce8039092e0dd26afc5870ae60e0e21283829abb1aac0af84bc9ab71d0c390c7ed0e412036022837e900f1ca43eb880c8ec7054434f82eb0d7205263b18819100d050e0a480110285356604b80c09aab0da46aa4d579a9604fa6aac60301460fda6a9c365078e0e026a8c6c50635353e04b82710495353609f801f1a96040c0604d4b822e04540f74d41896e1ab23a4c5b51a8a17646a087489a9318f42264d258c7a11421bec36506f91d3e10c82d11a491c1e383874e8f231f2c3c84d4790321fba3cac8110f291e261b283828df31be43c44d458002350e2da82209a8320443f24d3786ca34da69fc01f028d1ebe3c587968dff1bfc3d74d3d8b660e1a69dc42307051f9e2ec86fd8dfa1f9a341c5d90ad21a0a3c5c6fd0f1534e61b283808e97204c3a54d378b5a0e0a3cdc119028d1c0e381879a9a6b20443a44d3381f234c63e987198fea1c6230fc15902ba00a230dc61f0ae2186a697c15b02ae00a2696c0d301ed1a661f1844c80f301e403e80288d271a642b986929a57085413e82469a53137426d84c5126127ae19589ea9a4f349c23884851851349e61584791895349608c86710569348e0f281e903a130ee6918c2d080630ea691c407081a3092690c91f14ae13445294d1f8306061c1fc4d1d8db20d9c1b484509a37079c0f581d09a33124423c8c509a2f1b5468ac1850639344e68982c7057a301a689cbff0582308a688c05d00c207ba687c0451a1d2a3e0178037006a2a3a687c41b0705) (q (ReplayFast.packedGroup 6 0xe02789c66f1bc93c4631486489def135c77b4f0f8dda38c61008e309e1b119426046758cf219d2785cb5f05963122784c6f11c313c1e36b84be9e0b083c6ea4f0383ce1132738c0d71ce11e9610180d50f4a155a780c0bd040e0742409c0731026086a77fc1910d8e147277ec0d901b600a2708ce1106a537061088dc09df7083c2b24e8584063a1277cc2030aad3bde0a9869d09490b7614b867f05b93bd62d083729de334bc01482a305f13b9631386489b07025c10b8d829b7714b453c42eb82a21a7c1754a699b762a2251acc5d0d6a317a497c4d709c629a2477c8ef126a244c269892e91df23bc51a8a8089b33b9449584d91229133677884e709993bce0af84c09de33bc451b84e912213bc626784d11229133627284cd12613bbe34e86b69ddb13a4690411f8246047c0f74eeb8a6a149c4c14ee983a2376c0c1824c9dcf139c26e8a309dcb139426d890e9dc700fc0a04ee18a6a14c44bf4edf830a07ba76ec53d0ac53a5607386311d2901e60c2831e803b006400d801d002e081c05e807901b6041a1f4c18707d2147a76dc06f1cf53b6611282829daf18f4074844e9dab02dc1f3842c9da706e46a54ed1808e0512707c0970ea717e41254751840a383a131c23d064e098c3a887531b421ddc13686cb06a13b3e33886949b9305dc2968dc8860f1af4183475d8fbe1d72766cd3101e93a0637582031d011cde39b80f49d9700f4060472f8e5e068a761cec303160ac2764c06f02dd3b0e0ea8ec305653b1e300824c9d8b1b6c35286ab1bbe1472761c6790a393b0601f80829d7f055c17a47a5887a1e943e94ebd83ba0c1275dc15f097d3ad61b583690a350c1e11e8dbf1d6a0c1a73cc6270e2a1c6c3d087f71cf13ae61f186d50db23ade28f81eb08993ad63b587568e0b1c9c3824eb380860302758c1eb0a3d1e0637e87809d5f082c72d4e419c820d4a756c0451a753aae01f8d4f00513aa66468b6d092e319a753c04106f93a9619a8e869d471c9c3ba83529d4317141d04e9f807e0512135cda104d53a760c3853d03a13a6e2b885810d293a66149861a9d2f1ed43e84e95871e113a749c4210c353a460f1835a9d1f10a42b14e8d9a623972745c7bf0f9d3a2610585411cb53a1e1a881a90e621de2742c0d501e93a0e72683729d03189c06a89ec8f631ec43e685569cff1d543244e7d8302060c0144e7b82a205ba73cc43f075a192a734c18703a11ea63378dde8e6f1c6439b47a38f7e1e8a3aec7ef0c911c7631480d30f521e8438e875d0fde39a273bc62901a61f343e98da10e321fb4734cdbf1cd203d273ac6a30dc139ce1ed8e718c5610f2737c6c1063a19d633a86e09cdb18ac1364e6b8412376a734c2590c91399e2ec8e658dfa1cfa731c7d50aad3986362831e9cbf034c31489ec9cbb034c07a4e5b8de2158a72cc5f904910dbe1b78c9a9caf16b469c4e55847a0c1a70dc1871c3536261028d889c0b38143244e5387b210f2728c0ab1c91393e022837c9c9b1d1c3c340f980de139c07c8e4b9a62155a724c0d3047a03d46df8e479b421c52722c6bd07b61412721c34f1c831ca40b74e3f9a5e0bea71ec0d7087d38ee36385209c7304c40b54d9f83f202ac6de8d9f0fa6077438c80f49c6f153428f4e0d8c4e383271ac0d5087e0ec43254e3381a638c61a88e1101e938be70386489c5b097c5794e2b82fe1af41834e2995ee097c5fc4e2785560bd2712c5ab06f537461058dd09c47061c28f4e218c4e10f270fc5c9074138760f581069c370f8c28f4e19841e158a6cfc1f91b3d385e1f18d489c2b0f8c326c1910d8e147a323c64d0d96191a709c6ed06a1384638d87789c1f1bbc1a84d9f9b7a367c0d44d898dde36241a84e0d81aa10f2705c7ed0c95382604c80c89c0f1dec3fc4e059c02155a394c7290ef1380e2aa8e018faa1fda6f1c7a10e29371e315826e8e5f03e438c872e8f071bfc3c14dad9b7a364669880f69b1f02f40e64d6f87460f4a6b4c09b01461132699c203015a34cc2aa4d4f80aa015c0f74d4d8e021ce269ecd331b792f360f087e293db03d432488218e3a1fe240fc38b097d207606a80f69037049433d82b69033003400c8146902f08646f1481580863532408c0431ad11a0e2c886828f671a743d941a583f20692405cb4b13d9200e3738dc68feb165c6b747f39b22363a3ebc21517990d761ae8dac8e4b00e439247cb86be34f207fc03d01fd1f0e10b8d4e87c30d841f0477d840234b21c4c35f07110dc61ae837086eb0d741ba445d86c611721c3c35f070d1cd63be87348ef71df43bd476f8efa1dba3aec77d0eb91cae3be872a8e3b1df438e41e18fae0782398c7d70e611e9e3eb87a68ee31f5c3e1471b8fae1c6a394c7d70e51002e3b8800a8e8f1dc43a3470f8ee21c3a3b0c7710ec11c063e587008f931f2c3e447ed8fea1fca3d2c7f50f491d4e3fa87528f6b202c3da47bf902a1efa3cfc8150f3d1dae40a876a8fbf20643ef47bd90321ef23d8c8190f611e8640c87a08ed320643b446a18fda1a823ffc7ed0ffd1f1e40187c68f33200c3cc471190061c423edc8110fb51bde40886f68f5720443d546d390421b4a402c81b0da51f8e40f86d28fc3207436947df902e1b4a350c8050d4115b63ef856c8fbb1f742b647db8fb615b239dc7e30ad91ce63f0856c83c31ce40f047378e6e) (ReplayFast.packedGroup 6 0xfa629f83e89d3b082c74e4e1b8a7e386a833c03b06e12f062d985b51781419642f8857065220f2831c341068e06141904e09808a106c70450618b3a0ed41b9505f8a0e0fe282ec5890b0e187c0148393097d416e1f380e308953e862c98fa09d771aac75d50598b7216ec3704f3b8b4e3cea406c5a71019415e34f82e8a0ab14f47575053830e1472828c20b0ac1413635f904ca09f018c1ce504d830e118429f851ca09717ec1fd50498be6168c2c550478b820e7a822c6df02ba12fc821c05f03dd40f611582fa9b470d2c6d18ddca077081c06d81ee95772aec81d903d0762328a81dd03b15792aee821903b1575410e81e8c989f6b3ed454b50418216356a81fd03f057e0b2c609503f9f622e5281ec3b70756331a81dcacd07522b1281cc675056d40a606f81ee906307f40b5482f905e20c42c547c7899e40a23d6c5390f8e1eb2694cd29207226d40978904a07304d409888f29a5323944a5813312b92a0669489351a52132c5404e358c4e03543bc87770e361e9c3f68e3501ed40de31a858aa06b14ec1f18eb90ac6078c0f3851f0dba1132819c0d31d9a36f2752c1f90dde3a926c5c6ef1b1510fe06a8627087d40c6338868ea05f028428783f8a05b025c126502b84120d6a7f3c6271fcd40a63738eee9cc711a42b98e62853b198c14e47b18dce07fc3d88ef69f2304347c84d5b806e356a813c1c31bcd40962d49002a04716a434885810c2d408604b8271048d3f4618483449f0313ec7e88f8094a3294410d501f83863aca7efc0371fbd40761d28d38a037120c34450198386050a3f5c0190569183e3f5860e9d0700ec1d98e82a02f046480ac0430289404e01d8e829f8f025c12549d788f20ffc7e34813805e013440948fb91f6275c47e48fb899e13a447d4f358b56011479a5011808a34e269ec2031a79403e0b58729069d2a16542898ca01b007c0078140a017121c53f50098cc21a22542ca850a522a22803c5a91d9d25f64be80ab11ad392e2fc824c977b081437783531b0e2ef2385c3a906e5116e37b845b0fb5066606a82031c9603da078c19901e21c2c05847e78fce1ff2538c4fb14e1401608c82b6a00717e430b50019c0219223f0c8090fc11c2e38580709fff014c2db83869e8b01142d58f44925f13a4497405180a21bda7bac56f1ee93ff62118ffb8b5637fa7fcc57b05693fde051860307f53fd633882b69fe7005c0604ff186120d027f7c11902893fb617c82fb054a3fae116858a9cdb035c7364711821a19846a6470b8e221c2a7f4c6ed0c4e0804705ce0b06a53f9e3758dbd1c02192a7f2c6ed0699382e70587769fc7046c23749d789ae275a7f0c11b08d136ce1b58db29fbf0b2c10d4fdd8bee0fca7edc05b07393f663638191063d387e0328e1e8f031e042eb4fd7823e351a70ec1e31c393d262c88f489fab014c1104f818116101c7c04fd384a62ab27e8c56b08bd1c862de839e8e2704e439087129f9f0adc7e6c58104993f2e1848dd89f931b7c32d4fc789f629227e2c5f90c393f0e13887529f8317dc1fb4fb7923213a45254fab8c060fe2015c045008e16b42d5802b1f6e3eac2418b389f573edc2418faa8223156c2a6408786c6044404386f69f7f150c0c3854c9f7b150c2a68fbb830e14827dcc271049500ae0158fb795be097c5c94fb185822d5a015c02b1f623eba7dac25f159d3ec62c68fb09f6716cc1d8804f070d3ec633082cb04361d0c3ff868a9f5f3eac59c4fad8b660ec42ec4fab84be33d23a5c74b0df53ea605080a3063d3bce3558ef29f4f0e6c1d1805b07ad2a5601a802f15293e961688ece9f4716847d0c03b04353a1e0fb8e869ab7356c09c4669822619a422f4f9f8b5210847cec5f70c391d863bd880e853f0a7c3b0873a9f371ba41a94f9980863e5e08d81409f2b15c47c9c5810d1d3e4627d845e9f1f1c1c3c34f8d8dee1c7a7c5c011003e03127c4c01701893e1e008801f01853e16008801f01913d3e7a788009ecb15cc7b24f83809a01ca7a8c4211ea13e0627d83de9eff0ec47b04f7d8b66175a7bdc66f1a8d3de610d8e4d06e13dde0e180c89eeb15e430e4f5384923d4c1234f738e1a3d827b8c1130ded3dae2b78f6a9edf046415c4807900e05aa7b6cf110eaa37727b5c5790c293da62fb8d989ecf16a43478f658b0218727b1c5a90d1d3d8602780729ebf003400c81449d073a0c10d4eed85660ac42bd80190461399604b824e9a43180c051824e8feb3c643fa4a519cca175a48dcd2114a23bb448d4e6380221e22690c4991a42133c26b891c8ecf398c3b34389871215a422e478f8dfe1e3a733c5951cce35e27aec59f0582086a7adc23507a93d6606b81e09eaf1e2c37d4f558b9201941184f538af2005c1184f518bee36527a7c74704353d3625485f180b60e82048c0910be20f7a7a5c32913e93d2635a848f0d113d1e2d683829e8b109c3c44f438cde1a3a7a0c3c71e7f169c1bd4f3d824a19ec15c4f3b87960dfe020837e9e73169c1e3880c9e6f01143c44d53808e354a79ac42706fd3cce19489b09e63025c1234f2f8b56108c1bd4f2d876216cc795c04f07113ca62d68380826f00dc09b8d5b9ab6086a793c4a91bbd3c962de83a09e4719a4089845c9e4300fc78fc11b02893c762d68f1b87920e0278cc7ff0e853c561e58f149e2f198c3444f158b4e))) (q (q (ReplayFast.packedGroup 6 0x11a2702c0130042032253ac60d1c0928de2e9864a945f083c08349119222245451884cb146d249e5cc847f16f5244e2d08a7489b313645178913124e137c49a51778dda0d4a482c905120d45d68638e019c02191a8b9c119028145c610a8238920b136c482516f8dd638128b6c2051b0f1bbc6c38556a2d710a408346458dda1912535ca6b09a224aa8b4c5b51ccd459e37686451c0e384a6f7c92f1bde133e2678926a10f02d405d8d2e9fdb20147f64feb900a057c85890871fd545960f281ed020d458e274890ca2c31bb4324515f91ca07f40fb88eaa2bb1b740c490b90641456e0c58e36a2b3100c61c51579f76150a8aac05304453bbe5df858a865b0cb44b147618ec23bba8a9cc450d6a31228a8c2050aad330e85c8028969b330c5a68230a29f0494236512b854244ac18e50a9a15215928a6c03d0105019e1cb8066834707cc09781a2947b082c2b24a2f89b228f427584e3145d452e0f282fa859331245af82c9183145261d48f7ca173047485c514789ee31028a2c4a907a5450e2e083a2a2830e2c279513b8ce20ad284ec0df0895339606d80669987018489d4a2b9592330c1d88ce491cb08140fc81ff11c924c60ad8ef0922b138c26b8a2a9223243c48884c91229135649884d509d613845354931a13a24ac2638930a27f2b2464f83ab198528b62948533145944f65648c9f076e33922dcc5a70b7143e62e0839a9ce7006c00b800d045634bc03348ef9ce62472266c4cd11dd334687f90f8864b0c94199895a92bf241c0f9895e93af334464f8cd913ae338a89dc6dd0db2249289cc095012607ba89bc045018144d689090f31ac944ce006800f01d544c602f839ea25f17f41254de1813e07ba492cde10461133e2678924a25b1624236512b83d20be2773c00d002e032251ecee714ee138451e51298086449e064801f0281282e27484e3141544960a582fca247079417c51218bfa0922383c7071001447e3db87788d03138c340511d8c1a272288dc1f31c7144661e4842aa22f0cf41548d148e6704c439942c382a21a7c16151159f4e0f3a889c7a70ef1444600d839ea21f15ec2c0863ea21b391435e87bea0d70c6c835831ca2170bf40f48320a21317cc30b5107830a0cf4150831c900b085410c82f68f7f1efc40245b98b72179a81bc639206d441600a80230191201e2a08e188d0304cc3408806a207010c0a05101897a12e40ae839ea1ff0dac1b384b8a1fb08641b5867b0b1543ee0d980c8a10f0a9417c47b189ba054c3d88eef0906421a87cc61f097d43de07581eea1eb0c2481f4ba1897e2e8425c50f38136092a878ca4514661a044e150ef94b61a044e450ed99ca327c1d48cc29ce728842758a568f4739143d18e72a1d7311461983a9184d43a60868d5aa1cf061c29f851e900f201c35b50e586120922871c6e70aad438600f801901d5437e2778dd4a1bb0a846b14be797e60edc5f350db82be0bf286cc4c31d7505560aa84a4a1af436486b8950a1b304bc09889d2a1af04cc4bd50d586720ae416d50d38e9a3f52868c45309492e860ac846c970b2de45c283a91741433e5f583a917cd415e0f482fc8e13054482b407180e21bee38486faa19b147c28c818b1a8d1d9e3738766a1971a74253476783fe1d9a864c6eb0aad431e3758550a18b37dc1e9476785d613a43b350c38b66399a860c03b06e91fa602787e91ef942ae8558acea17f0b6c1538342a17b352c0b050bb8d3e1ae2382c70502d542e609081eea053037c04a80992052425422550b78322062423650b588da12f2859c7e51a6a3f52858c15f05f542be00c8082999b32d41d48ccca15b2b3c67883b1199142ae65283ab19913f562db8fd4a153079425f50a783ca1592852cc27155e0eac61950a3875e331a849c121212505a6097816883af425c28f417186120b6a0b6c17103ae05b2850c5210a8d427e1848342a13b134c26f8924a137317455883b7185d390e0fe8e42a13310941be508f812a423a53dc1c9085528460208082941b18345134933926624e453d84dd150d24264848a1109ba283283ec191064141b6836823094eb013483e493394ea24cc26d892894eb13a42718a74a12f06440c38344a12b018c25883a0a1270c2c15b44d99dce1362161c7270eca202482b816b05861ada5e6c69f02a22f32848c6e703fe13a42ab4ff3801a3fca847c1b101811e46200835c8e9b1d343c88d76887b102421e508d812a06c40645077801e41da845c4d71aed4226187824ca10f37ec2ab41a382d6076c0d1508582320ad2841c1c9018d361e6c387508fd31fa40385081803e030283fc22505f541f6018907c878b0f1402d8720a0fb01c483dcdb106b91fc620f8d988fc31f8435c46438c861ae440487f084ff09fc31f5079812e03127c6cf8d027141de00b8082a0eb0c7c03c818d019141ce01e80c4a0e3081c0e5506f80b60e7a3c0c78106e10a76085829ca0db005c125506b813e092a07cc1fb01f14176351905c9b4708046d14e838b263a0a7b6c6291ed93b6e0fd8eda9c67080471947b3899e1eca830c48b20c141262dc9048950337bc5405033840640ca834c1011d951ec626787b0a0cf16a430b4f9188fa3e426ddc5291b753b9e2748ee69ce7035c7394e4582fe391281ec5a120cd056e0ad903c952b00ec54a4f0d8d463c3276ec20b1db9) (ReplayFast.packedGroup 6 0x131e04084c6943f11cc2458b3c943b18345464a1b99d211fc66c4a0d81fa07ba263c101098d18562c185750c29131e92490510a82131c7d58f050c36244471444d38af215c42f344c79e0a41442a0861b1d4e082c2b286d9249237146cb82371fb63a9c263846901fa047a263c61b098e28745128a1b1446287c2648a0d08a633e2263c4d321da131c26f8a5289a7291c52684d321d9470e10b91c285470a8c17a4be99cfa072a592caf117d2094c592474b8e960882929c101229949466a58e9e9e9f167c7a79180a49f168c32a861688bf198422f524d8b56363231dc63b0dc1492e2de839aa49314f4828418b831e062a8fec03d23f9491e11983d2a45713dc279838b245549166b19243a29e3572920c20f0ac148ae915844ea46b0e2c91a523f8f12365a91ec1910d8e0c7291dc5770b121a3a91cc5a50d1d48de0d78140a4330da42d49218903f1b6436b881e8317062c0145235897612e40f692338dbe113a918c38d0c72113a917c08122c948b6224844b0dbe48ae0f684c09d63112422586dd1d6138ee0c88e3a829342ec0a48708a4531afc361858aa44f18c4226522581be113a911c0471a71488600980250281487e2dd86a30b154876254850720be1604233521b8bea17dc28c52198bee162a90bc6510dc13d361e18f4ca42b02646b6521380320502908c4432261483e1e18ec0a31f010c8c7520d80860312905c42124130264062520785763de2902c0431f0e0502901c4ef1b71480601f8f96a3ff071475951fd813200a28fdc097005147e60498099089947de21380c6a03b011c80e51f5823600a2777c36506ee3bba8f9c6f10abd47c602385ab08321e228c7c1c3231d3a5e2f683de894f432474b84a69ad318c46b487529f57028c7d551e980ca47a28f7c6f10c62158c0f3844ea3db004c01080c4a3d7344411851e98b920e7a8f3c6a7097d3b1e1888ec68ce719dc33986e0a3cb1a8c37086770981478e1658d5aa3c319b433586e08ec31ba43b08352a3bf04ec09e8deca3bb080419383509b8f035c6e351db8b46179a764c35303be1dd43938ec89db708047518eda9c2317e48164c4b84023842615cc4b18ae11fc615481f8716207c0f6844e9c23384407b51d982a61a7437483530eea1c9c3da880910623bdc24186b6a197054c26b90ca873b0a54074863d0739475e19f902a9d9307ec76447298e5245da8eac6eb1df101de1c58ed680eb1b44325400180ee000403a51d3867a01e28e8c045239f169c69c51cd827a02fc0e951018ade15cc8808ba108da00641cf51cb8bee0fea8e4c5c50dc1471e218842d238b16ac69c51c3842a0a0a1cecd491bb20a0a02fc05f073928de3148a36a38315047448dc1052946fe10083509c6b08043768e3506a11d5631486490eaa09ba51bc6e5146d46f670880f49f2716a47c98616a3770da41b285830aea185c21551b98af6179a4f5c9eb06620c9c4d649eb93d626d25d5cbab197d44462a090508aff15fc88851b793860cc44ff518b8c4e462a8dac0d51e1d46ce2b785790c2d46c61cd91af8742017c22651ad808e0df28d5c5ff07e546a62fa86169c5f39b473887a70eb50d363768e2f0699469e61383b318891ece29287b284ff17f413f4f99838a3e6271ec62b1c7941860189060a34b00bc6bc51178d82445a858c6ab21613c360ac8f0c87d31b0c1f4445b86c6116a078c02d01e1468e6238b05081e309a894c6e70aa52a06582825317ad29ae2068b04925f071489444cf9502133c5358a76899f24bc2674e2d9c5a2c32578c25f04aa2bc2577c25d15dd2ff65fe8b4295df097c12a8aee998f331c64c83ad1945331e1d983a7198d468664f840d1661411e02d9046a33f2cc41298beea33b0e2c75d519b90162d2c2468473173946666ec842c9a77010469d51978b560e028cac72906952cb61ff8b2c94db14bc29a8a6c95eb465412d825115ea11fc57d4be184a62f827bcc5a100763de2680c483163d2eae680848117554656128825b15e1463e04c8421019138a6714918ea18f083c6db50018dd640048634e038dd6380c3245161a2c245da13fc5c304fd464e12a8bda9c5b095471651918b2a0ec40278d74961b2c341298bdc9523097c548518f97f2094c59f518d82820b6a8c5d1611c250dd62488374a2c3381c8b0518988ee122467f4b99891e121c23a8b98a30f2c541298be2a30b014c6a64b6196ba2d9c23f8b60a2e70b7c8b982d695a716542cd85a119792a965528497157f12046284aa59862120c6144aa1957e2a74550847f15492afe55f849709022b4a55fcac309062afa8c1c6630d154606330868aa2ff114c0988b8aa2fb18d46ca909ca2c7309c55783b718892f9e8b18a2495572f9c5554dd3956e31fc1db8c62952f374c54b4a9184aa2a425fec25317f93f4e7e98a98a2bf01346ba4e2984aa38a26bac02f1aea086a065c4410195340e1288c8a995f340c65a8cc108ea32ba681d15f08e6122c681515f9a1211fc67c4cc38432330a8a7c67b229d2aa601b8a9c94eb166c10d4a5784aa2aa2525c25517a9243650d890d09c62892488c4d5122123968af88e4949314a45244a0b84be317248ec91d14ad257e3758a74921307f48bb49059212282c48248e591ca257a48ec91d09c6292a58cc25f1631095e12b917b84be2c4a12bcb371902095c5fa5179823e)) (q (ReplayFast.packedGroup 6 0x1f643bd85830d760da41b586bd110a14840f581e31b421c14191830106b6347473688728e0b225443e80d7111a05d43998838834f035c446887d034e20e22c1c1f90dce20b43ef828d10864aac1948350851b18ac314887316b6224206bc8950b0621f40ba857d0e560a3437286e911224aac5ad884310e6035c41c883303e604c4382472b86d20dac35d86bd110a14ec28c428d912a160c43e8eb5105a0d9c1b4836b051a21cc94d8b5b206a210c448922d110a18a43df8880851b22542c1887d1d6a20b40ba872b11222eb429d88850ee2210c955828d06523a1c414477182ea0d9c1b5862b01ae1b4c3f187711be22204779884f107207cc85e472b912a21f4416857d0c4e1b4c39588391066446a75ac36906d6148c2968533110a223475a851903c61b542b14d0b90d614dc43e458390d606542c146fb8df601ca3dfc7bf1be1222658e8889165d33f6313910c99f3080c87180ad1d1905562298154997306149464c9d86ca0dac64e849719c12eb678492a096eb05040988bad16ea11fc5ca4bad86d62e2a444c47f167121fe67e8cb908fe342a416c36706d61a74416487984063c4a43acf092375160e1fe85750b060d941b4861d220920ce1b3836b02a6054495a47c78dce15f41b3836b0d6e1f1c416c69f256915f6419882d0af920be1e7823707a115f62c1857d0aea161c417887f09c621d243bcbad091611cc628483586d233e2416c8350992135c4164835906a132c43c48339066130c1b3836b097643fc41a81e50dae21dc2b2888890ef13749474833906613a426d882c9067429c41984e310ed429e26190ff0dae0d9c1b590a709754a9e5ef8253161d3a1e0558e86964349d45904c89830a0c62639d2a723a9023663983a9191101460468050a573002c3ce83e09d170a8417b82f50db63a2a95bc1c301810d368da862704be0d323c8c5990f2141ee83d8072a2ab16dc8aa4ba5974a120467d52b5909e3bcc440495f8c52257a959c36706d242728cdc4c323354ac610180f49d9b080c7668554a55f15049485105a20a365a5adc36706d24a525aacb5516b5380e1018e02a55b224442c8873110a225441c884f0c4e1b940bf80d50d7a07ec5e64cd38802334a955c28510c14aa6313916ea54f1f4c38c8e84a54b0a8416b52a384c23a12950ce8900460d9400a8369018210b294fc53d25314a7629f9298a53718f41b3836901d21142648cc2d189a11fc62d4bfb99ee32cc23f8d0497cb2fec648825517c92fee128825d17f54a660c38eb4a52f14ac44252958c621122949ce471cd94a4674491baa51f13a443c4d2581d23492946c31f0daa475a945c28904954a260c0813b039d3cce104833f039d05c60b882de864b0cb41928f32a50f004400781b503254a16370851324b94a0e94184eb09ca23f2941c9c109d223d2940c41d089949fe64f8ce9092e2e3255fcabf172949f628486c8a08f18c4823527b8be617d437050f7a27243da5accba505822d6247fd0d711da04d447f440d98fa318c2068b12a4f304946ae5277880230e2754c66f08d90fc607183f09a133aa46848b6909162dc2684c48d091e31ba5d6cc2908ea30c25bdcb81090e2dea5d1cd091746122c5d64d09891a125c6845275943e2cec23f8b40a3f7085c02d8367007a47ea939d15b0a913da62108f68a4e340c416a526f80720dc2936c3670722056425e84650b1549ae2c985b50f010fc61f8844ca027168480952699036358a8a1c631228500ae1be802b06f5438e10190e2a1b71aac86d52678a0e453a932c6c50641498e2e48d63046149862ff850d07f1497e051860304954976339846ca4b715ec2b985e6a4b314348d54f739ee61d12605c50708d92d5616082c705962d525adcb5b057e0b146054b5b96e20af45ad52579926125c634495783ee45dc3bc871b0402035405580f4865b254c192832d12ad49564d88327137547d6084846c9ca71de43d3862701aa394c06a87790eee1c6c3f680f51dca029c3038430a2b319d415c512d9a960512877c30b05713ca601f91f48d730efc79440758dca1dd43bb88090fda01d435c50bd82a21cd2745c1e9063914162aa8e8b0a0938067008dbc9bc3091c04d8de09f53139c2ab4f138dd639dc8ea4e5183ea39425b0c50908cd2a965528b609e0b43bc5274ea7a29e3bca751c3c91d4d05b60b68e4383fa3a8a67cc3fd06ca18546cb4ba18bee0fe2586d0bd03dd291e2c285770c39289636d84c094472c14506d159184d1b8e21691cb0869131e10590510aca492436b807d098e28340d78a2502be49248288a0d04163c146dc85410aca1b8c03e86d7098e288c0e381c5035e28940a581ed24a233e46f281591a9e186c87f86d500d22c3434782d704320ae40148fa91b2e291c527825d195d2c3610585651e0a41442a0807d0dae131c87f9249144628340e381c5035e353c512815903da494467c8ba10c361b6436a85710aee2c34014831d1f520b446e283c50b5d33e62c09117161b186c143824915df2bbc5864a53a29e3c4c16b4a0da49241442a0820b0aca1b5c03e84c714461b8c6dc8f05141a04040f4814b0c3601a40e58323148e365c7d58e2c948f293c5028a5b1242138c7214a0da1fe12f425f805b141a048c8968e7c944b12f451285891bc9289687f84bd03de046c77e4a239d4e1e241df85731741) (ReplayFast.packedGroup 6 0xa64422816b1b860d344454365841239a21a6c83709d2224a12bc84104ae0a1c413425784ae2104142885e84af095c420834d06ca214410186ef106a2092428c32706990d9617f834910a20a2442e80d50dde15dc2c282171c62029c1b2434d84ae21041a6885306462184144885490a7210412b834d10a203543778e31014e0a242bb8585042e0d92428c835051221ba1a6c6ef040620d41a688259b121d446c384c310e21ddc3f687790f4e1c6c2918627236a38d48c58e53103a10fc325841100d20e142e683d510c50d3641a832310c2214412d825d1d01095e12b8841106a21b41448887050a0a1c42d8825069a0c8c193886110a5213e676825517e119163228e071fc9095e420828704ad1866100917684af219c10c884f042e085442086d9050607ac0f38619004a004c91d82570a82073c16b814490bb2174193885484af095c01080130181095e4338219109e1b5410b821510821b6414181eb06421bcc30c828910d641942bb8585042e185c12b486b8a82346a433c219109e1b5410b821510821b6414181eb06421bcc30c82890aee161400988670a82414430b886b086a34e41e3885890d70d0491d821903860b6a433c219109e1b5410b821510821b6414181eb06421bcc1a1484f908218641448dd1050a213c43083471ba2488410c923b05b5218610c821706320c6c0f586dd2385213e2bb85850c2e004c01080c1109d21661e48238909f419410b834304ad210e29d83fa9073161401083f70aee20e241fc201231520e6009923e8c332104143884123da0a242bb8585042e1864716483581d218f48e14833948e38b2416c2930c3120a65f08b129017095464046978b1215dc34b480384323ec22c1c1910b051f1e31b82828f831ba462547bf83fe13742ab46b78db61b5c19c8e9106390b7600a8e1d017239f20b5c69f02a21c9c3b2880902d61c2435b812905b91ece2548e1e8f630c7418c87a38c023f1a0d3c185034e0c7a2a8c6270aa11dc65a5880b23362e92399c9c11b1626ca395d13f0e661cac1d38ac48edf16dc8c24733957a1cae1d783b519311ca6245847519551c16243848508e232c230ac52d0a662a0a2c3cb1318fa06745b545838432085c36383208afb153428d457593aa0ccc4bf45518dda382a280ce1d03950f6e0fe872910610dae2ce837286d31bb476d436794ae2ac21b2c6171c590d3e5488fd286030cf410380bd1bb5035e19d902a804f08341ad4023806241ea00ac023107e21f42c385750d1e009c1b2801516ea20e2011c0d7111a008c957886a81af0c0443e80d7112a15f41b4836b10b238ec442852507b61f4440487c686032254373854f0aa221f406b857d06ca0d9c1b4836b10b220b471d88850a4a0f6c3ea834f060211fc2808c9908721f8a180c36b06d2035c42c8e3b004621ac43e85870aea1a3c44a8cdb193a0c042a34553a45a13ca2a8c5510afa21cc446929b25662d6c421882910f222422a8c55110fa008c06b8027002a0da41b5885910d6220441c8e3b255e22140a0917f107d15461b3836906d648b443943018afa15044468839060207fc4198dfa87b71b9c2a84023804621f42c3857506d20d3c3478cd6869f0d941b4836b193611fc667402381ae0da41b5834f00462d6c44283db10e50d3e71d8858851b1a7c35b40239122161c2ba868f051a21f41fe80d7004600541b3836906d6216471d854b110a20d40e2834f10e64274062434f86d20dac1ed8cd71712120c667428d90fa0ff42c385750d1e1854146860d069d0a361fe8d0b051a20fa1b7cc3b16110d3e1b2836b10fd069e36a902a82ab070c21640d781ae22541b3836b10fa20fc0aa8ef31102069c43592af111a1ecc94e8884834f0d9c1b581551de6220406b883f112a21f414681a7110a37c422987c10f6a3bdc41c41a790fa035c41f828d06ce0dac0aa8ef31102069c44a882d0afa4a7c2a9888d10e61b9c2a887d10f9a20243ef862b10864aac41c82050dce1ec2146c52325324a5a0aac0d7107e21f41a7888d253e160c435929701ae20fc1a7888d253e221444a887d034e213c14688730b0621ac1ed820b105a15f41b283691c8a1f043da815511021c1444890df06de219a382c6e519f9160e44a887d01ae20fc0d3884f069e223494f8885051a0bfc2a08e8910ea4ab4414428d905a15f41b3836906d64a6c5ad884311220a3437287e30f6e05549168880869f0d3c06b883f034e2254416887d06ce0da43738705110a149418087cd0fbe18842c1844910e51c1644a86e7069e035c41f81a7105a15f494c85530a4621cc2a887cd0fbe160e3158843064e4aaa1a7c0d7107e069c44a882d0afa0d3c94f9299111a148c373855310e615443e687d90fbe1dec31585831085154e06b883f06d20dac7dd86dd06ce11221a7c0d7107e21f444a88850aa622341a785230a564a44435434f910a0d3c37286e911224aac7448b5b108621ac3d18872869f0d3c421828d02fe069c41686d30ede39521a7c82d25364aac43987050ee60d3c0fe88388e0b069c3de87df1c8a189c4358e891121154e44280d7107e069c44a882d10fa1b9c29283010f9a1f643ef85530ef6160e3a892aa8aa70a344214301900607fc41c41a786d20dac35d86bd1f76221206bc1a72556210c430889501ae22340fc857d0dce21f475a85530f9a)))) (q (q (q (ReplayFast.packedGroup 6 0x42c42354715897a05640a247018e021c545ce849116ed1c5623c847b17011c064938ba683ef138c71c416983ee05a21fac3f707ea17fc28e46d38b521a4474d866b0cda05f430b46cba3721a3a34dcd8f073d1a262c887e70d11099e77582668d2f17e4124925f0c9916de0e490688b0716dc3ed44ff884a203227ec5df0b1513b60178ef51b6200bc7c144d1850a091a262c01f0499127e3ca87ab1f01126e2de83a288bb126c22e878f1e4504fe01f813e88bb126c6bb44079d2e002422f43898b3e0b048c1434b9f46168472690c085fb003c00f814485c707f417142e785220d02168ca590533293c2928a5484d32964133c2670a662922133c9710a4a25ba131c00d1f1103ce02780f283531adc89582f90daa0a620bec657242d05e630886130b15052e0de8d5881ef0464168814481e7126c0b3810d09da1eec37c87ab07110246086848108b9013666181590975009620f90828027209c07b884502d6004c10081f510be0cfc41e401382d6004c42b8583067a0ce4441883d02ee02ac42f816b064601343bc8731004901360b58323112646fa012c1a90a5a21ea009c0f704ae034c048816b047a052c0b9817502fa05fc0bc883d11060cfc42f834b00261c5438c8da10eee09b436591dc802705ac19f885f04ae08f441180d30646415444587510ee63684134801304c603cc017804d04cd004e2c480250026029c056886907c6386c29f82e7238d052e12b80d3080e086410a81e102960bf417a884c880f095c11e816b06461d6c3b6826d0d9e395217ec151106d0b9e28d8dcb1a8d099e380874514e9065e58782c115f903de07b8219032e301c17382bf04ce2d9a173c217254d0b8e0a9900e84cf05ac0108013256d065e07b819702d60864010801304a60b041658afd256e200a0cbc219042e2f3c1608bde82f7034c66740f785761a5a048c25702f60b8c413809104061bac38e409182f6209c4388e0d087e02441718827040605ec375825710f239dc2aa84fd09fe03dc12f84c3070a095c3148219042a3db4324875d0fee1a6c24e8f5902960b9c17e84bf109503de101825701a61bac3148e850e6e1c5473c849f1b421f7c13782e70e990246413817b05c6024412b875b1b7e1bac3fb82551e21024612b88710406034c38d80f501ee1bac3ea855523aa383421f808b080e0ebc268849f098a07840cb85390f8a1e5474b809104cd1346069862909a21fbc6d08dbf04de02443d78d7689a318a4788864b1d2e1ebc79642e385c6222c0bd84d10c8215dc2c2883d0c2e37748f6883910d10b8e12b817b0c820b8a268c82709a205ec0fa80ab1bd913460bd882703ea095c069858302d60c8c0558e5d1e1e1c5c396885f11060ce44228dc910f505ee0bd8291111d05ee419882710be222c438825702d60c8c3778e330ea21de438d877d005a1dcc6d087a71b1245b43158e711c7a39b46e38407011605ec27e84d082f70ebc027836102d60c8c3a8877b0dde080c12b80d30da612746bb87930f1a002c3cc809102f614943ac884110911c3e2f2823889a339c471e8e6d1b8e0ebc048879d0f2e1c3c3c58f6109a235da419c88f104e20cc148885f107a095c069816b0646361c449c6e9112520ce10b8df123da20ca6f8c25704ca47026f6c2571c92215a6eec6f31ba134be29f81871a5d375e2d186169b5b14fc05b83eb0859363e03190429b1706443638eff08d60c726c3c0ab1c61360e5e681cc9a5f081c6c74d1d8fb21dec6c24d0b81ce00a20b7c1df02dd33f605c9070999f080c6d64cc389723aec35182b4905b0264022841b018a16ac2fb882c8fe33bfc3f88e3a995702d40834c9d808e3c7a3a6c74d22a9326e2e091c8993308d41414015802a3ca2644c01523f92ffe00a922897d3005490f418b802a062a5f0c01517d12f3600a8e7c976300548ef4bad802a38fa5d2c01519852dd600a908696c300547f64b5b802a3faa5a6c0151ce524c600a89309697005481b4b09802a4122548c0151df929b600a8ef094af00546c14a47802a375a48ac0151d5518b600a862c902f005440b48fb802a34ba30fc0150c3d00a600a80288b1700542c5489591f62792448c5291d49223628e86e2910f13cc1ea4729890e1ca2192c3490649221606f9280910307fc7d4487f80ca498a42ec27510b921f61698dfc90eb1bbc8a848738cee2d82437c12121dd0a8e0ab82a290db1064926486b8852420a433c0971d8d0fc631a83f090c7005413282571bd921868be922490bb17f489a485b8cde3f5a42ac53714d9214e247918890a3170c5a6484389d62452183c17f060d20d6056860d13d91d6610c82150dde1d443bc877303c220d43ef434b84ae0b8e132829484cf18a43758e7f1b7d05ae0b58219042e217c1338327066a215c644883c84cf095c0b5885f0432085c171823d10ae0c643ac818502e6213441e81f704ce1de41a542e3842e2f4a133c2570432085410b8bff17622f4c171826703c121063b98da10ef2034c1008ddd05ce078241ac69b2249209642183f68eb3086410a821706360c6436d905682d70a3c4138759109a0a440b5888e8eb3086410a82f705ea0d3636b829983ca0d6a0b5c83703f6224c12b80d3053205ac42b42998dca095c3148219042e0c6c18c86bb02e62f320b5c837112607ec3728257047a36fc3ac87650e12) (ReplayFast.packedGroup 6 0x187c25e4df3813e093a4b0c9611c0e37cc3804ee19dc245528bbc11f24b94556527853312e545462988a0ea27f2b2c65083b719d537b66f686e09eef010c7bb5135861a0aca05cc0b3017200a2892c5a30c3939f60c38e7c8f1b0d1c3c6834083ef07cc0fb511b827604f40144e4182a6390273ec6e1030a39f2886c207017a041a780cf01017a3872632c497090631926b0c6db1ac144161bb83d2a1ff453c1904fb1979a3ec287dceff08d639fa877c1b1094543b620c8f9ca1bf1b5436e865aa1af062c28d50cf862e3962860ce8909e5429e0f480a511f5427e7d48952a13b007c050889285bb05ac16e81ce92970cbc4a5508985420c62843cdd304a22aaa83ec46b0ee1062618f81890e3e0c6a57bd18704b6094457b4ee39a963b8a83dc5a9208539c60c587e69c7302f470e8e389b6f38746db8e70a0cb352c0a0505d86260d0c0c38dcc9127353c4494bf184a62fc2697cd2f06852dd65ba9164a0af35a43a99049802e0e8a821d1e10d1d1a9e35385caa06f162c63ac6a718e929ae5358c42a01f02945e6818d06852f565ea825316053f962d5837e97a7070c7f28346945b28fc516896c930714944c1480b90162f4a7e4c6d71f913ede7db8a4c9ff30d0c1a382a106413fb601d926a95f3095412f8af88fd316543f44feb9a96440a3f4c02f0fd13f961668e4c962b2cdc12d8c80906f20dc58a4fb1901a0d0a681c56f0af61a3a5fccd0317f1322e30f88fb0b750a6e14d915497bb2f741288c20938f42c427a49638c020922193cfb1064e258a3b7c35f0edd20ce4198c8a91ef09748bd44e993ca23dc27489c69fbf2c147e9c25f188d31c64e08de91365256e1238c711bc10cb67d8832c8b7716ec3564327864e256a7d8c335065e27ba7d4c331066e258a7c4c5f50c393e0e7ba82309f030f1c2164f6183f622c27acd139203d3ca6806901e9e4717dc2264f138d4a0be2788c1c708593c3e02391c49e1b17d43644f09813e422221ac4350a763fda783c309056616048164efd89d22742778c01f048d3bae82e926d1e193b6e2d18c608dcf1b9c54446c586421b043624eb58ee224b25d3cd89174d3aae4018b589d4b46cc8ed4ea185420d0a748c6ab12613a1e93c8d629be316f48f34d7f8dc235966bf8df09ac318145f44ca599ce2b3c1da8ca49a0f35946f04511862614449434ccd999a341a3c1c5f7014900ce5af8c3f160a30e40198c4281232d7c61f8c49184e35843c180909d0316a46304e698c0239a273fc6c720f939f693d86c89cf344e40644e75a3c21a422c2c5850aee185a739cd59012e0cf41234c71802e31c2738cd8f074539a618882489cab19cc6a34e4d86420d0a494c3e7089923fe86b88ff125139169348d5c92a302ac4a84d2f9a5e1b2271fc01f01d538f67fc839e8fd71fac1cf4e39840e0732719d0cd08cd386e36d830d05f130166028b64809b07540264e0b89261c02703c701092e25826fdc5f51be31b042c54ded9cea1a9c2c54dcb892e2d0263ac3910b952cf646d852511b11b16362858a9617326c6d54ae7849a15e463a4ae18902125c59e4add95ba2b9c23f8ae0960f2c1c35a8b0a9b9307042ad82129b8f07246ac4dbf9dae3fda6d8cdb1092612546184db1985a125c62d4b6389222d8a46ac8d709d223526c4c48d091e122465d4d87955e31141d88c328d4b1aa4352858a9a3b2ffc667c18b0a3d331e2578df69987160415c4cb58bfe1b82602c2bf180931fe5d18cb498eb16043564c71803e0582635c6e1064219d435647ef80c61fba630d27b0c2d026e04d80ea983f307c63583ad18c1307e1d383b318e90ea66318c7f075231c260ac61f209d301e8678bf297bf2adc5ef8c7e915302bc05688a897bf0ec46384bcf889a47a455d4aff9846307c35a8c1c95b749ec30e47b187a612c41eb475f9aaa365a1b5c0970f62091a14ecadb16222c6c57f829d092e1d7c1b54b9d98aa2d942448c58970319d4177927b0b152dde04a90fa8a8b12b42be854490f721ec6314b5983de23ec8f54b3f83d6079c0e74afd93fe0cd44b64a55837e06cc0f74a4988c6151a4b8cd7d0a85249e507833512fd1fc604b89271d650fee04b86031bb21fc41fd4927812e20440db806114ad224e0b081ee911f16a430e488b821a478a441c4970596404a3c0c5b30f0121ee63e83ff18ed21c6022842701891e062c9878090d344e406246cd823200a2251c10301f607ba250c7d10f9a1ed43de84a109461b340ed85028dff2ffc37f485fa52634b242bc347213e0b6a426d28313c9212e0c5851c90930294014484597fe1462420c59f1fbd1f763ee8dd8907b187c25d48398bf243923eeceff1fed1e66598825f19cd1c7e33a82b48dff17fc1fd45158a2a1b8224fc25d19cd04e65ff851e806704340ce8033093e1c7c09c4597903619346d944078b2e17b41b084fb0cc21f742b687990dfe101a41bc25d1067096c59f43eb83160fac052482796b20b2c15f8c1490472d7c15f8c00901b0634401c18900511fbe25b8ea08fcf02841fc47df8ac2157c0f28f068f8b331c87647bba4be3f623d7ca91020d1e5e68e90908f1f3f648a7478d840e3b7a0d4c2a1067206a23c5ca470efb218c141475b84e2497a3acc1eb1b4a347c31a844e8e17164424b870a8e9b0edc80940918cc20242396c05510211c7608281ee8e2f)) (q (ReplayFast.packedGroup 6 0x3282502c53114094aee0c3851a8f170a9c3c552b7a56e453a95cc1d31bb6401295bcfd910354ad636d86df1bd91f9e2fb87e6995311ec654478f8f1e3cf287bcfc106dd340661d8d628bff17fc6cc4cad836e21a25d5c1bf036643da5cdcbab195a2e6c23f8b7c898b180418b84c522b12b865ff852095bb2b745708d01164d4ace613847f187d493641b801700324932957c5470e0129667708a58a4ef0fa4826858aa2ef3cf4363914ea1030d0c1668e7e96a309545a847419cde49da307c60f0e8141260089080962743cc6834965823240e2454cb13061722a44b242f586160bd2387ceff22ed0fc61f890488b7708e432a85ba89c3337c2408b9289bf138426f891e8b7716ec14982892346240c8c2802524be202a2ddcfdf0b760a4c7c580c70e1e1bc43298edd1d5e0714925925d154a293a2ddc5bb085e0a24956d25f1c5916ee3878e8905224ab414486530e1e17742f082910b7610ac92f92249e5309545eb45bb9d121bc420f92850526004c79483431afe492c2dd52ad868e4a1662391df84ba30628c9c25d18bd372e25592849b23351c5524c7780de080c6c8888095ab01e47b7406782ba019a200cc6318ee10046404aa39546125c56a4db19b962b8a033c0e700cd2d9e8ef89c296c736c45ae8b6316cd3fb604e83f898bb464c62e4fb7988a3fb45d9470f8e1e3edc8a351aba1820d1a853c1ed214d455e04e81ee99a70e446fd8dec98b301e47ec91aa987b12ac8ab4c259ff20582205cc3d184a102c6694c3d985e31641ff8c3c913b07d444e4897840607e444b52ab9ef2309a950ca4b185d4a7e7bc8c2c90172f7412e880aa2ff3de460b4fb7a2fe08e248ecfb7123a137426d891ea53b0cc4502517f8bca1362612cc2d080a3092615c87718552fa66f8858b17d245fa54dcab305962a6a94dc67308cd492e8f092389edf0b5c7b782dea35f00341d04ba7a35e492a208c4111609242e4f284db09c623f2481cba7184d23c60758d4a865323c4485832912054a662048c38a52f2abc4b7c16716bd16ee75082db02e20aa46b085ba91a3234405780ad115923464b780ab11a14a4e0e280c6873747a41cd44d5a1621352948c429018d487e90f8c008fdf0b4c34944518fde1142947c5ad1e854a361ab8e690dc109161228282961737dc58587c6a27744ec0f75283a4d22d742478c30a09f1a9417d439ba1620e6c82785c505f549e63a98af6a3eb13e48fa4bf98c7a49e25f7cce704aa2fba5f1cbf904ba09545f1527981d20a0a93bce610b152f9e5f38a20962b010c759813b016e00a2121c24316290d3625c834d097549b63708c9b0d59484e006921285ef1a9417b5269891612345b347178e2e3cf27a9c1c720193ace881900d022e04542518eb29a570d5c1aa8e691ea6448469586e105e6341a931d0b9057149360c98d8ea47f025c0645229808e473a346c37901760122343c1712059159e34685670d0d366e7728d9b087d2c1e5838b0e858f0b1c60c481581f62052897c275225d48965eb8255188d487e1608c488f1b0bb43c640dd81ba43ca62bc121063d307660e82c718ad485e85c82b68f771eec2cb51fd9662096c63d4a6b94d6309a8f6cb4b0891200e18d831d0482200a4c1c615130515d62ba8a0ea3bf477c4ff4c9581162fb25bdcb7b16f12d0e12d8b4296332c6464a51b98b0246e27a5cf4b141d477e199896c906f477c1d048339066097c41b4435886a10ba604cc09057e2daa7a5cf4b12fd479e2ca8a518b6a294259ac4f3079d2c5643187c693d305444f4485590aa25e2505ca0b166923de47b8b149a1b167c68651438c52189c4a0465ba286196a58fc475163d478e3758a78a3bf373c64d51dd871a0f942c551d99a9237da0dac1c1036a07ba8e4c51f08d932c60de81b103dd30ee75384f2965b187c25e83c30981258625a84ad079d18be0bc862f0b951c064b08701092a32c21b7cc3b06de2cb48e451778bf60fca82fd05f0b02302a89dc51522ed443e85c913aa07b17ec1fc490f921e26fc09789669ae335c481e4cb5a21e47822fdc5fb19692ef64e88bbd136911a628384688807335c2018b38866b0cd44dd51c1a382497a8e4cc3b1605470e29a896c90932f34424419b98fa2ccc0cd8b8ea3833b5c6aa4ea185be3a8416d51bb8a6625b27ffc64d068519f636f86dd0cfa2d2a6b8cd711ffd11e623c8cfaa37315cc30b51a1a43210b28bdcb4b089d44d636e844e9a834034725405186be01425f0c16b17c113260fe84c8982b14d48bd47e98b8a3502385c3b10fd100e601c870a8aff15fc60a428d8dd20a3264cc63d193132ae06c8caa96b71aac5ad48258c06209233cc6792269426602290988dcf1b943734e2782ae389a77ac03b1de905e60bc82930025466e28384170ae20fe400f8da98ae611b2536c07f00f602040098028911b0d8495c44c9899247620d3c33b034d20164028a6c8dff107437f888c8c5b18b42e5475f87fa1d7a6c4cda919cd2e9e93b8c4696f712145d34b7996f236245bd4b79996632dc24a8b78974f122c5d34825814620928c5cc2716be125c62451898696327a437c2db10de0b7a789c2f9100a23ea705cf13042a0bd2658c47d1c1632c28c3cddf0a412eb64028baca30b311c613840b188545fe33984bca2fb05ac548517b8a6e29e28aad1a119c5211633988449c0f) (ReplayFast.packedGroup 6 0x15d46a08c6f085a028c6ec8d8b0dc63b5c1e1823898df13bc20e8c6e9a833a847458d40a253004c30d81a7181213bc6e1829517e2252c75982de98df0b7c8b9803f18dd2fc68dc820b0a8237448e692890daa1b646a3886317e217e480192ef249e0ddc21680b71c2229b40148edf00c60f4a5f8d1d325e63dba1c7c38f17e13c0e36c8f02a14f225c8944efd9ef22c72748c37922e5324e0f481ed1925340635290a69813340460481a72092440c16f478b85521e2a680c61b1a0230240d3917306f210b42fb8dd71812069c8b982df007e403411c8fc31295340630d81a71973108c6ed4c09981213cc0d3861b002646e416f8285027a340405b8e0f19723a447b74d019812069c8dc91b309e6186c0098efd0b56108c1dd92771cd634047b74efd8c36069c6edc2bb18ad32fe12d8b1c95ab475c36a91b90b4608d480190b115a930260d3861b181213cc65f8013239a02dc30f829505be004c5d88810997f069c60481d30276346c30d91cd00260a5465f8f8125be08e41e4842c997f1bd430d84f3052a069c60481d302764734009894b25de09d46e54c098c3646e4214841d09e6069c00982df05ae0a544f5c1bb02764b845d882b9197e090460441a7834e370c30d89eb06f20f1c1e48427084616ac0d384ef00264b9411c8295044e09c411491b90c2e46a4356927b033e15746898d6f259a20a26b7cbcd03a127ae0d384ef030115d67f98421236617e404b8e0f1bae3b2c6a48d6e8303186c1fe83a5237206040a182fd1bbe082c2a08dd10aea010c0a281191a26345c8bf8efd13d515d695c8ddb1a26392c8bf8af513d5060630d91b903020e948dc83fd05924bdc8bf8575064a1c046c58466a5ef14ec4ea8467154906061fe83a5041615040e78181030a1c0416489eb22fd069e30d846f034d41fe83f81ed1db14bd6977842ca5e708943be4d3f801e34fa4f7d12f0dc10cae198832b13dd4bbe6ec80a324be3bfc8e58029071e3b5a96fc271044e21220d3c1a70c36315e1fe83a52555069e62b81a7028530ee2fb8dd6834f186c62b8d132372421461d90050232069c37a84f31d3e1aac76d92de834f0a140d38e0f1cd530ee08c814309e605140d781bb0a7e4b840af81ef187644ca62bc61b25de11be21385ab25d9067e15a8c570565066e0cf819a8303073c0c0818708dd4bbe16492ef09860a14978c99713c6230c43c89e0a5df4bbc16489e516c62742977c52309860b248c58bbca5db400c4a552eb822a1302618cd191861429e85382f8a5d3358c5c090b098df2cec6378238a5cf392c4a544b7896e07ba262c4c50dc1225e0ff8896a5cb0f1c96fc2391357089414a494ba5be20a2192c325129626aa971c0ad11492c0e8098b0285030a04879515784f60a525d0c7e722ae2e82970c22521612066485881911f131e62418c78a5bf096c1288af2a18b08cc11a90c4a30311fc8c052b3a566312296ec10d0216303a61dc4f3071630ea96dc9e522a7454c62042c7858e312296cc5e325af16ac1eb52d59bf60c7a969c23104714b463528b60a59f08d48584b4195fe279259dc3d31eaa08e2571cae31682120c59d4e6183d63982966c9e5216e15d26f8c44908961b646f84dab9b5637dc14152cb871a18e4224418383060292422c57b108933de67b849508f62e2a964ccef0d6a33aa7f0cd0b190b2d2c2264adf88ee123c6424587806e00d456f419f833e161a682ccf719b6120c5c74cf7972a338423e8cee973f2e7c682848319ed2dc67f0818716e14b1e8f48d4904d1319e08d883c983f338c674847b19b1023660f808d18cd4b160dc81ad1a9d297624a8a5ca15f004485752c38ab21bd289dc4ad095644ea5f8cd0b089d247e5f88b3291df23bc27284e7123d476e8068f971c0d24a60148d0b1251318e1a58c62a3b349440e5513d83ce159277ed0b713c937c60f38562834337c48ed419f833e068456f4c09827a187c86542bd98120b1415e8b569c7f08245f04d5783f2155a40ccefd13c9051e40c8d571c7e051a127cedf049d37ce0e88ddb1be52d566848b55137d31be8ec83d28d0b1ad43424537a196484a134ce1f1aba3d52133c2670a6e09a25b8cddf1fc215ec09c4b69895211aa537c4a91bed29762488b6889272dc42498c6e941307ac0f381ca91a729744698a09107e29ba7e0c09d1f812af689e92c307660ee455e52c399460ed456652c18dce1bac5464d0b81c6342a78ccf190acd329e02e844e95a333cc65383b715a14afe10192a8a56b0b248028d12a4fb113c0718ba0a4af42e48ac511f872a1a9a865c1bb035e07ba85bc9bb13b213244804e9d8cee49f267fcfdd1f823a7480646438dca190a65fc1af027a07bc649c0a50c3d2dbe6518cdd08fe33ca4e8c8f9136a1e5c4e84b3d99c633a42488c9e938b324c5b743298652138c4ac497b967a22fa4aec97b12ba22b441f8974929f12a494d452f929e271429789ce997701d44844cb78b42167c2ca8cbe995319cc6ef4729a23e432a23cc4790e511c1680683f888f31c1423c8491195111e63828479196d215629289dc84d3099c42a82689927324c242848718dd324e646849118cd321e36b92b497f73574267431b9fb2453c18d472997f61ca465d847319fd2dbe6438c93091631a218dc31b063219dc85b4981a4ae2dba29bc2690a5614dc4c052bd88fe))) (q (q (ReplayFast.packedGroup 6 0x4b2c1bb8bfe9d8f45fc12d8efc8937126c1eb4cb7996e1b82693d2791065327e2da8404923b24746204ae5867e0b7a4f7cec713dd2b5e56b825515c92b5615d8ad498a73c644204a1b993e286c8c446cb8b4a1b2a616cd27185a31342398c52a2fb112422781ed1741374e166879a84fb09f43f84ca7838e4142593c8cd015625aa58fd0f3089923ce25888f2943f3d546538230824f07ac09349b7943e2c7c59341ff83fe23f40fe89b69a2b02f475946018496091c3008d14996f18041254a4d840e074409d813d22f9246652684eb12312ad665b8dd31ef22ad22a4c54904ce31f286dd2c919c5140605e850099cb46cc801900e976f0e4c6724ab5976e457c55a4501840e1402682c39f09de0e8a42ed1b30b56161480186c48b8339a442e86e0819717040654cf799ee34127d4c5811b2923ce0318160840b0ffc1a541ff83fe08144794a5ba1b6057c7d481ee943b287452d5237a36604e2672c61f19c94516279914509ed3f5e2568fd680e30d7c0278070844716d4111517d838e45f486551cd88e2121c670507da0fa0b6a58fd275163d472664d83a0a30f099c66245178142145c370515181163a5a240cb5f184e120461f4ea79d4e358a662cceb15964644662512980ca0f0411c44d38526134c1438fc6a1ab435416f511f878e4742881cc1b184611fc60b50f9842a0194014509f99922b3c8c88cf097ef09545fb504d8b5a488a807c16b25a93f862c0900495f328fc8b689fe8a2f145c1fc434f869e2c941db8af89f9b0b3c3624fa9813e0c547e69216937326e46f489de9e97321c26043359f520cd2792cabd1e4a1caa29ac53513913bae14783469d3b09242bc90949d03387c1418bf921f13436143925e99871b6c36a8e8097fb0c2466190e48a6b254c29a89e08d873bfc6ec824d0d86146257ccaf917f9227610d8a751a19049e0f681271a1507ce0f9889c9cd7497c5774afb84aa2bea3ddcdb30f76206a730cf8b14111d7e3af8e2c809b3aec0264e3f818e06fc4344ddb9b72186c8888346940b19346f24335866a427a500ca1322a228045028a128d5332dc3544dad883a38ea656c0c7008632b26c5c3f50a3535be04980ea973702ac4c74a51a092440a354cb9b14a22d1a31dc6a90c7535066a08a5a95c3340c7a18ae09ac33cf411690fc9a83263c29a8a8a9933454c16389e4991b051478f92ea990727844e4853113a9026e13e809a8937126c1e84b6d991a320c2418b6c98b349c416f4c0998de19d46894bcf821a11f46ad4b818e1a001c0394a83846a08cc1eb48f1a01a23c40a0484983a6346c09d884890ab275442a89e08a57011c8b945278a4e29ca203c5310a562a0a202c405080d03ce23b80f296f7355462c4b79822e48da5acc639223d2cf62fa8e9c962b153c960424581c209122fec0e919310a062fe82808d9b08643664a61802e403a52fcb7b24fd27ae5ff918693a315cc7754983874a2f3a2a2c1e90a89200e36f8d6085bb081c16e4715842a2d62203c47b080d1bfe10c8b808aeb25fc4c1898888df0b1c8bf4325967a46220d3cf5507a9060630d846f0e2a069c30d801303020b7c16b8119064a46e42ba84211d66010c58a81ab00f627aa2bac42d0aea17dc8b9924f00fe0f5a192c1a703020b7c30d8013064a3acc58a81b7035601ec6c783d0864b186c0d3871503020c9421685f7052a0b7c16b801322e6403403f83d70b46177c11a8803221243f41548e4b073a0a0c0f586fe864b1c5430d842d0bee0b7c16b8119034e004c8e689d114a619ec6d688030649274638a861b05be0b5c08c801325ea252a401c5a309f906060d387150c360ff41d281811b720a1440189d102860b2440c8b79231127466dc80bf1812307497848038c36069c38a8181050a36e421685f724be200c0a182c91247206457b48038412346c0e98d4b05fa493c192ca6d07ad06060d387150c360c9421088030abe44442b081810dae1b5482491b903c607948e484bc9007200c40c8c0900860b22401cc1d13ca2cf44e84325852a069c38a861b07fa0e94009842d0bee248c2af91110ac2060436b86d50286493c0f287df25c212f416483d722fe0e4c0ea807f10060c92491c3fd124620642678c090592344c03b92e1001e050c371904d2109248e59e8c1d231115d68eb82091cd61b5c2ba8f6e8f2f248c52f879714c12de67bc8b7896e32dc42b98dde9813206456ac2c91fde344a38ac61b0846376c38a49eb84120f5c1e885a315aa363c7f0849a8e2b27ac6a0807b00fe08dc30d81a70e2a4b6c585c2c90f36344a38ad1b91b7210a481582090a7e302471f86d724a215c46f287151bf2133c57b49eb834e186c211841d052a35246b782df05ae04644f591110282484c8dc803f07ae0f442d18235249e126c80192e11b1527ae6b78295161601fc11b82d705be186c20e8d490852108c0d38013236646e488a89eb22e52c2e0d3861b084635bc20e82951a92004c1eb83d10bbe08d42d191b90dea493c8d4910920062c2c9748d8b8f8e39847b74d6f852a350411b861b083a352421181a707fa0e948d991b9222a4b8463792aa9a83186c21181a707ae168c6044c6f859242146894c0988524bb2194c3291e952fc66fd80788aeb4734498815b016e35ba0d3c1a71812370c277861b00260a545f891290bf2400c138924f06ee) (ReplayFast.packedGroup 6 0xfaa127c58913a108ee2778544842f00341c741a18caa06820f8c5910d09041e2de8ba6820b0a4c03e8d510c2d03761cd8eba81b7178c27e40d98dca2912048ce111bb218fc725407d8bf2024403e820f01b2037430d916b24810366040823700fa024430d8db901b2400c8d98efb2482131c69d86d70db214ec442910125d6244457e8c7a81b317e406e807d041e02448128db9098e3b8c42b407da006024481280d9046e17e406d80dd00fa04141438e5921ca454c90f89e502e20cf483240db8122036481280db046e326206dc0910b5615cc06c80810bf2186c1fe90250576036c10380bd1dd214fc16f84d91bca286a06dc0d9204a01f48b940d98bf2037430d83fd0122409407680d90576041c801856f0b56168c1eb8abd221a036c57e8ab51f8609c43eb8017254a08c2083c5f9051e0364812828704963964007801f067a050442b40d98c3617e406e80d9221a3baa07ec4cf1881036614385f901b2092c00b8dd723664b4a06cc61b012240942fc8dd720064b5c2d58abd1bf2443406d8afd01b2148c143824b1a7e0b244268c7081b70a2c1068e0f020d036604f85f91bf2443410b8b75157a0364686842c81b3128c40a831516a902461438090813f38448cc40918c36497c70790030b5610b42fc824b001e400c2d590f31cb246cc30d8dd71c1e024426190250476148c806809f145e036c0f8820d047205c442b821d066a2b544dc89bb1bd2384c4ca87730c5209aa04fc5f90496403404f83fd1cb2020414780fd212a05c40a18347066a0b241d4917e81230a1c10385f91c1e024406c8df30c36036e2fc8df922d503660488e0f040e17e410b861b0ea63964879800f002e0cf48b5912d1b0502461278081238a024406c861b0ea6150476a925481b314f434b40918102093c10385f909e2036c048875301b209240518edf1c7646e47eb424f801e1d4a06dc207002e036c0ae824e812302042788e0f040e409404884ad229e22245f082d71e3d22262fc8b12812302048e284f10932081c81285f91112186c1fe8e5921e60cf489680909113020410b8bcd238a13c411b8e0f040e40942fc8df30a860ff46fc81ef15aa12c458f8ec71112096c1d44b1f98c60d2c65f4a9f842e3bfc69090d68c7f003c8e345f38be618fa217ce6b085d21ce19f9250866712f425d85c5073d05a60fe8333232a05a241bc5ab21d9209e5fb8cf48c7300bc01b8a9e8b43371414a43998b2a168465143959a922c7c31c844d01c611241cc8dc5259615e42b7930f072a45342b78381085d0e562bc856f0c2e15bc96583810c7211249658dc5073217140be8657229a18e42248d49259637141cc8395089a07ac0f380e326122c7c148856f0af215ec2e2930f085a482c48885230d1e21cc693853f106e4c440e3830d067a1dc44138bbca6233b040e54d278a8e35f41a18d26a61f35b430e8e2ca61b22e4055894ca6173b0416f465b8de2196a984c6391b8a11346a481e724163754983cdb90529482e31c8449072a4b2c27a4b1f8c7215e492f8b1e9fab214c5cf4f8f807a040490543ab85b605c479e435d87563f547c7835ca60b00f49044f57809e3d5c796530399b612a467151c3a38628fa95ec5a31ed6179a92acff7012e10b2825c1eb03ce0732822cb05033a2d7a76dcd630dfe42c2740c66f1fad017e70f8bf900be3a0268cc61f1e9518b6309862d02f1313636e905320952b1e1db8ac6986300a46c7861f208a147a614cc291862316a614cc29257a3132614cd1908f630a2327c6d90dbe193c76d432b8656495297ec18523a64bf2980c4490502112a97fc27104714bf6887832094f729ec2174d07934229e453e887911b132860f48d06896f12dc3704acb99d62b2c3a68ca0a5f702041eb52c1a172498c96082ed2271062e0c5846c9cdf05ac4068e6e9fa30aec7e882c8a5f33c2c95552f78592279297ad17306694a6662392991609442e972824105421b7c36e910aa5e7162c5238244a5e31dc4518501b8cc2406a977c1c51d65302e60586f1147a3d9414992910caa3d8c522829306162c1a605c2930de215940f386551eca3dd47978f630f8a2af4975904700b642bc2268083181600fc3b8915314fd4bb651e854aa5d71f148378abc9757098c5d580c6a4fb49f47ee52e9990e12e2972c01f001e09043be52df8b5a404296dc87f1c3d4b562d285e6a59b07146e047b78b563c6a252c5a7077a488a011c5a1004604cc7bc40878f6e078404384a490d721ac964c4291d311c76211861a81fb03f438e52459bda472281ed03d003e4972874c4c3248a133a5aecb5d21d230a2960c02904560ae28a3c4d9228d4ae62798c40a35f0dec1be856f235d49e61138294939f0a544d6c2770471264e45e8993139e274c18389aca4eb3f5c0f74b2187363bca07ac62701e911460f68450936f26dc5904cb3869632ca28fc4bf09761b5c36d851f24b949c61198bf88e5f07d4055872ea4a30ce40c9518985b60d125edc25317b545866a38478a27b28b494f483f827a01223cbc83f0f2d3c6619a8afe9d87075477f8ec2903f3c6440f46338c664422854c1c51fd53b2611a85ba8ec307f426b8760903f13bc1c5881f227a113a21ec1fb00de13ac3748ec9189503d606a81fb121245843bc871b0f4e10f407a4f1987161b6436f84ef21513bf61f1842d1d6e)) (q (ReplayFast.packedGroup 6 0x44e4366459d93d63f8a1bac59d06e914362869039003e22f485c4a01812e3b2a3b4cda10ed23af413746958ce20b3c34a40f3989e30d455880f316c926068228c428c7718ec3a048bd84e6091a3f2c4c317f51f2e261919d09b11ec624984508e0b34c48ea425784ca095c523450d84ea4482249c5e51e7d0fce1e491ac85cf015c76042c1830213da088cc5b0582300a04ec347066a027452e8492813b0d1c19a898080a742fc1a3401582220a4c41b801500a647cc9828a6b12390056029829302224c143288013078649f404e818707e63a541f7844f03ce073400a911b1dfe0b9a1f9c5f7052619441fb8111260a0f0c93e809d00a63f04148800f07e620dc44780130cae14340f284f3003e005c00784c7144a212a286c18709860e9419181cd09e644ec535912d057630a43d8929e87e7470437891ef07e5027614981110786470402985f70ca2004c148809d03ce084c22786f107e71f941f9409d80f617dc03f8e7106860f0c8e08f650f9639fc77f8125013a49d2029c1110bee0a4c009902f0a1a1c141e191c100a60a4403f834706863fe46e48321054e29b404e909d09de1532029c65102221c141e181c10f96141c82a81c70986148c41b85f7111e0e9414888bd05762804149930500a62c0a500c293260a014c56e48bd954a3c2c5de47058a1a17dc0888837224a3dd47b286510e0a0f3c03f81c11baa071c14993050bee223c009865702fa0a24119925f1402310445e8818940307040e385f7067a0b6c50082f1054602740da4a018d5a495c1c58fc08e0b17dc149888f106e044498283a50a9615342838db9068e0aec144925f07521dc44688b028a1b04442fb86510daa143492c8fed089e0f0c9768542822320dc2fb861d224a3dd47b2888f07a60f5c382902f08d204440be850d1b9a0c342a581c7067a1c3e81f8aa513a904462dd84af198e1ab42218bbb03de06d40884705906e17dc89283d30ca23d94148865707ae223c382870f1d5e13bc1a3834305b63a84186926c8e1f17dc41b912507ae451441b85f7224a0f4c382865705220f5c261888f06461c04279838b095e1c3c1a082bb15961ec6500916d14f11c1641b85f7224a0f4c7b2829107ae3c9c5e087051d5e06e427987b107163f040f747058bee0d0c77f8704978317dc68f87e71e120ea25d7c8370bee44941e983d71ed232548a047e59b8241542af84ef21f60d0a3e5d17d1fb9085e53685f080a747041499305046e19041ec8bd504a62fac5f98c0704662f045d787e5042e014c37c8e2f0f952f0611983990c822f0487585d69af728fc8dd8a329acb16948f0858a9aa30eec72b4d278caa186a690cf9525d1343602b80551acd33f60e18eb2995319cc6548de5095614243704c9585263d442109055018d2eee17985ba94e729cc5dd4089811232525b6d11d13c50cb67b7832c95bf2dac56f8b6c99f74b9c47b4cb79cc6119a655c1850676073a651cf4108a12e863f98ba106dd2df630c9113087d2b9e10091bc86630cc44da49ef95ce27ba5b9cb73075a2df2650c12f16bd325e6c787208d1b02043464b99850e2682198c33113a92e5e103911b19fa0b645a7d0b900512b6613c829493a73764218447d972e11f45cc8b949353097c56b489d9af222724bbc3c920ed22f695382cb169e094c56c4369936a22f44e988f906d226a2182cd81060a05d44bb4b9fa0fe0a525cbc47d173e2e5423d8b96990b46940178f7297932c14540825f0612392c6234aeb872a17c494a4a7395d6103c5e4489182ee22424b3c3b92145232646480ab12cd27c60d5911b036e363a4cdd297188125ae4b580971f2a4bfc125496b92d648e47ca8693012e40b41259117050e44da4b5d2390cda19ac4b58d7b0d950836107820d0de925ae1d292390d260aec7ca8097205a092c88b8287018e18561fe92aa8aeb15d46dd861514e523364b589f114822334728899a98e307f473d40eb9ebe03ac8964c658db635925f3c01105563c4a477c8ef17cd216e254885a987b47746424be19eaa35746fb4ba79f9a0d0a5c0ced724be4c025a2c41b24112c6e2d38788842f42cc10b4a5594aa096c12f8c9694ab2d1412e8b1a820f18c4083929487bf29541ef42f583d20bd25bace8721f10a061408cb696ab0d0c5774b518e861ffc80d48319c8620c209bc2cb026d1e2e20b878a963f016c7604b13a15e050255acd0b08951f8634f87e094c316041fc4469895211a400f921c94ab13e423649e982a627a2429cc651bd5203e85e880f217511f67ea8853092a11f467d4a2f96ee128c71f4a1b9bb2497c91e8dbe8b070d7c2c1452d91b222dc29688da93a32d445c942998a4e0a624b1d121251907e692f8de112c644840fc86e084df18a413745d98b660eb42ec49b99e3615bc7a64885884a420a3c5d19b0f12003c008905e813b027468583f6826f00dc420813717021d120dfc1bf1fae2952135c02104d5093e2c0824e8e830084979436386c63dc2298c1eb1941085e2c991488037006c10b45278a62149a079c3af01e5114611b8ec883f31b7c22841f383f207ca04dc05d01351a5e040910c8d0b020465546378bf237e2122c637048901f6149807c8c7f1b6c61e4545801e298227ec2190f15138691091da898f372c72a43eb85764ad21d4d081068d0e3e20784e0851705ac3a0426b802e) (ReplayFast.packedGroup 6 0x7240e282c901da0a4c84f82df16d9032602280c9070615dc0b0853d036608ec05984a30c3e13ca11dc0c9008a08ec1f5c1ed145d08ee5a280c902c207240e280451a6e357c83c8fd905be06fc7568f391f760fac86f8b6d17b90586063804501922ddc06480451a6e0e0c33b8f85020603ec14985771abe3ab472784a324ea27bc6888029013215f471d823b02c20bb416d83451616370c19a8b6d190127be79c82388cef05045bc9205022a128a064c0450192449c0648dff0aee15cc01581b70cee01144348b4504c607b47eb90d68193393c0648187008a00ac79b8d370ae615dc33b8b45018a098c7c5864d21ae024c6a3927509de06f410483eb05be0cac6418c7c8cef061c07d8103016649d482991351b1503260228e05018e03247738e0901f6040c04a8ccf21ae19dc93a4557a1de0e860de886880570eec71285570742337c1dd802a8aaf0eec25491ae87430eec727802b06f615bc1be800d074212a424dc25f165d0dfe05186c31f550b661bf856f0be104e658a855681cb0b3484240a5827227bc6ea821100fe082c32886f109360394052861320862d02052c13913de375410882d900fe039410581e703c647cc24d80a5168345cc5a040a59eca3dd494880130b5248647e2900f014a33ea5a0c33516162d025f4c2c905be3c644f24bd38c3646cc8dc91a093df0b6424d8f930301126e24d81391a76039424d8db913de186c6ea820b068600540f392270ca21bc47ba83cf222a152c56dce3b096635f24f7c49b1b72444465c83468c67108c62b449b85b236e409c83a523e60a541198ddb0abe158415d86d903ce186c14183fd200616ac955413981ca0f5496c83d7027247cc2118dd503ce1bc456d8289106e489c2f387b0827336e416c82950c660b644368db9052a35240098f9309361c742af856120a23d1436b86d503c6079c30d900323660d0c09c80a506f236ac190914f1c0d126e0c082d981ca02041eb924108463a62072c6551a4e36e488880e501023bec920820f0dae108c214853b07a245942ef8db723723e4c25e8de508da453c02982d91a260cd468489d481cb349c8888db90caa168c8018617235217dc4f784230a760a544018d4901ca08dc0f581e703da126c7c9856503021b5c1a190ff097927be32a85a30c2e400c6dc856103ce200e14a82350f8d179e6fb84b317c113f663a8c871afd12e694d8673206d0f2e08385e6843312e48e883c70b4e0e0c79b80b50796011468a810301f6490411a82db043242e40148bb701f912e625c84fd0b4e316227ec5a723a20f1c25c81070302004c02284fd093e31ea23ad1cd19b611d467744fda2e60e0c79b8d0f008a23d40db813b035602dc61844b9802647441e380450b4e22148478b4517d227bc6ac91f709fa36e42ef81390aea338c8c683c7077a169c8a784cf100612e227ecd59211e2f0411a877d0dba2f4c1a184fd05b527be0838be9008a0cfc5e08863196222148e883c720a20cf40e18b45211e004c1de85a71e8a177c09c86f505b6004c0228f37229e02dc41e88fb13de48925f4d1d1078e0ef400f8f8b2092407c88882db023a049425d80fc9783041c14a4b45808a2d125ddd0491ab21df2598c10725a92c867c98aa98ca2195c83d48bd841232aa396c309205a025c7838581117a0adc84992170022055c251814a826b1cb409a88e695330f0496a4a9382f200524a6cf8902f924667a08ea305be37fc7fd856f0ae215cc86f8289047224647b7823100f2005c945491985be3fec6a98dff0ae224641e492a505ae0a4c144823904920bb46568aee923313dc74491ac921b42c41168eda91eb37fc88884ce91d3054c86840b9a1de055c05c47b1820e08e2289c513207904d6098813511e91cb609881331299179635a80370596210473387430ad21ffc7a445e188f6402229bc0ab11d113fe02a80570a6d124e05f80b70925137e6d283f480bb01746b7449397ce00a2228ca9904ba2a4a199d07705ce1cb47604107892617842f281070526004c27f84d91222137c37885650abe07940f3853b08a2194c69c841717d20034008844d0b0211b419944df921a137c48c44ff8f6211442f284ff020e19543cc4a2584be2cc23d8c451051217842f281070caa0dec808843124be38a2307c59b0c1e21022eec293002624a2249c3fd0f61041e0838450850300bc55441078bc217942ee82930026194c32c8ca31a72004414084932496041a249cdd109ed0a0692e8e5509562892083c5e5020e2c845dd85e10bca124c69c8011001e328c20b90990512196432982911aa619542ee829300260a046bf880310ae05c45dec33518310a068ac824705012c8659084f49777179427a4b559c5a215c47b449389261794144865523a24ab421841078bc2179480881071aa60a44329865905122d542494b6585b60cf48ac4b558bc219542ee8293002610c41f2925f0b16359433a82db15de2ac6149801306823194831428185b60d1c57741078512196432982910bc2179432a85dd0526004c84c8ca31a72105c0078107244e4a5425784f71afe0a046e88b5491bb00dc55848db91b622da28ac4c71caa497409c84ab0a29236e46d852911b92ac61658f4e94d70bbc3704a5d866a01e419540ffa0ee00f48a6908f01fe353a523c2f303dd28965ff86e08457010c115815f1ac6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264c5d2c3550529264e6c18ba522ba4622225cbdd089218d40c08dd70c360f3c1e9844b132618dc6fe49939e16315a225c32308921b7436f844b03da079c0f58ed717023ac46f8842d1eb213cc260914f06420b6c81f8b631325307e1fe80c706dd2f762d5886d2212112252ccee117ba296260ec6ad18c10fc62bc83f097bf42b412e8bde95933074564447588ea307a564cac919d2307c66c802f1e9d319e1e8821907a92d6e00f8c6693a70a4c00992d116b6079472d84f2812302444e94c9596e24aea51ac3ef0a8523a651a8c4086530ca460c480582b6201231fc4791e1e11f231bc081074a0aec01f8cfd0c7e18dc46e861b002a4a5414488f10ab60dbc95548dd85761852422c47b11b91a8e26588e88bbb18c42ee45fb84e234aa28bc5fb0a2d16262c4884484d7003c135424f8d46093a2f3ccc70bcd0b661df82d8953316f454c428180760a025f3c01f17cd0836149820c8a63078c298484b83da212a00dc019003523c690988f0909305ac42445459ed233fa010c0210a890d7e1af8f56976f00345db4c91a12e146a570d23b15c132061d292ea949b29348384c7f80b644a25f8c16b17e131be15d8c6e908b15cc4224b2da4d236c2589c1ed1d01212e0f28fd68c6f00fc3db863f24022c4c1e182cd0282045c806801309e62cb436d86df0c6e0e9490982bb05220a141aa88f10c3611241f183fd083a15d494f46378426419431b8e4c8c7f4b1476082bb0f6e315c9628ec1078606e40e3833f05a633f43db861b002a194472d9295150218fc32b86f48c7f17e431f8e4b049241dc14481811ea6027c30d463f89ee00fc03d863f03020c44370818109e612ac42581c70c3636b42a3484b8302409c184831100260e944258ff706de2a7e90f92aa8c7f0f3403d83a50bf200fc945828904662fcc00f80a31d3e050427982bb222e0cf463a90b105ae05e4262863f09562a7c1b782d1253d31ee87a82c898f30d1c63c83428a13195c328867308da142472a4c79861a0b6a632c71f05de048a62acf931ec61bc432891e08a131424255817c8c5b15ec32a822f0c5930c68f09218984b17c470f85ba83a307440e791f9241922ee05588ba815f02bc2be4c23815a02bc45a4c218672370a60dc0ab1c1a2aae6f18e8484a7094c5554959a2a62562389c25f160902263898088982b13bc05247898b563e240be86570ca20a4414485c70b563e247e28ffb0f12003411882ef20f60b6c8314c078c36195c32885ab05220a247fd87891e6e003400780410ea61ec430e8f651eea17d411886ff0d1e0b6c601d06312952ae604b913688a3114412f825b15712fee2cf859b19e91236620848d16bd2fde5af82c518412fce01e8a01204e34341b54beb8bf241ac1244acb874a3c921a8cc91159505861a88e1302c12f7660a8988975f1fcc6c6836e9747499473f83f8972f084c0f74b7f8db6386c17c82cd12c92de637982111bfa158a0a3d133028d2dde9418c4096eb31fc5d18b7f091e3302329c6531ac92c7601d803516392c8e01d803516452d4e8e08e2c96a3151c21648ef91de31025a1cf8f10d610847cf918f105a3a4c5d78b4316a2297c5194b5188423a4c64a8f8f175e13da5a1c4211f3a168c2b783a5157a2aec908909519623a640634b41891a0d2a598c097204e34547bb40b1a1622dd4668408981da02240584b19817e0122585c20b0a82073a56bcc2311ba306a55ac449156a046433e4471a3822bba1b5c16b1bce025c0d581b70d9a00a41b582731a951176238845c945f0b7c5174a6998b21a4a520cbe31066109483c4a2f95fe4bda1f2c3e523d927be8b9814293532d44420499f963209745a149998c3623da136c62901a634b4723826c8823104462346838e861cfc3ff86fd0d0525de1e389399a062cc248cc5bd0795170e2e185f2921f07940f68d2320c91fd62d183ca8dd30bbc49246778c4e18a45cc9143133237d44cf413582862d7c09a890e8afb4b8c4b945579222310229ed1a7188114be11b90a4895b40fc16d89e487d7429495541ad835a06e40f74383815a397a16ec5790ae20f2a14ccdcf20b106fe0798c5482c31ba454640c993522b5c1298b52818724e4520806f11bd02ce3fa884080c3446c0e6402b8186011469b802b1d4606fa015c02b1e72011416f82d71ff637fc1f981c5036e15cc064891900c241e45f28299188e0314049816b14d208e496085630daa01e2030c2df035605ac07d80b309462e5c0308238818700ac79c8045038606f42ab81ed1e6e3a8c69b8573037e0cf416d90b905720b6c1768238805701140b080c312ee00aa0b0c1010055048e370830d207100ae01580451a6e048a015c045247e031c08081030056393c0b084ef1b82158c36a8d3722e642347738f85184a39e2015c2bb02c2032479c802b01da461a0dfc045024606fc0db9015225a045407d8cac837f048c0648f370ae6058402281bf070611b400f801905ba03121c1c161037e0b2411dccf713a906fe0918f370ae6058402281b1037a155c0f6927519ee3c2c4ea412382c2032479c802b0246050c06380ed19ee3c2c2978cc4836704c448041239e6e15cc65b846d095a3e1c09184a282c303242a5804507d601140158f391a6e3ab46af8161037e41e40e481c5059206cc5ee89d117ee275412e8c78836707140e482de82c3) (ReplayFast.packedGroup 6 0xf1c01884710fe61e9404c876909de143c1e080c71f162f043ac8f7b1dae0fd23d2c4a3078e00c420584718f4a128c01883c1078e169423892ef14d111c62388d968f4b1564251850f24961e9413a90831c591e963b4850f17811da62878031078e37047b38dc32106468a287c28f0ed200741498031079a0f041e385a50bbe0a1c8d19185120615643d28edd0a1e1a4c347923b12d632d41078ba718b11e964308da68ed3007401883c1078e1da45a98d968ed300741e08769170248923b4c5a50f4a0f1c018801d0ed2102a3d2c1050ed33e546cc4729a59e13ca2c2cf950b0900c6018843707820f1c1d282350b07309c6198d7117650a6e372864a8063128c1e683c1078e0e942d28c47155e309c61980310b320dc4394877f0f0e30e43a385ed04ba306434a8c01046a34d45d9858305363e8a394cd551e511b368b084790236297a107c0df041e42a4832803f218d1a5e38b87008d1b40343a946858842031a33bccf319ba211467545e79e6a16ac79785e68cb33fcc8a646538646368a322d26924fd18de406831e8be7016c8e443199fb21f9c18c45e7a446074a2dec85d0685161632c865283e707cc44b8f608afb169c1de89188a030c341a044ff9ac21c5a271c2cf0d25136e3a38fa28947041c7c9446f9602097c608432d83fa1ca47cd4301a15e41dc00980831262342c02d9232854f138c519424f89b628ca106c9ff050a21e44ce420789fe3b020c5c5710b0217dc8f641619fb2009c196413f87fa43da08fc6270dd61e92082cfbf15c2150a065c833205a2f8a05eccf504be2bea05dd0af1d824b1409f40b583de047c0c5409d80aa015c00b8101102102067b782b280c309e47aa4027864e422419a401d851e009c0408e99052600747a283d325f602d405d85852366018411c8c7f050e03ec0818eaa80c3009c0408e9905263e4c00e8f4507a6058405e8343064e02d405d823922e603ec0818d1521f202745b5811f15ad00760b08293237246cc74c8027010201f4917828f050e041400e92fb07a610b425185f7019613cc37a84af0dc22cec0308f01064e20a2030cb7f1a5d00760828e9902c20a4c7c9858500fa16ac8d48379051e020400e846f0b79007614780811c3a48bc1278343040e00743428060820b020474c8287051e38740b082930b0a46cc03e85010b5610641bc810510ba46a430b910919ca11bc180820d054247ac10782a68a03020474c8287051e48bc0b082931f2646cc01392fb07a610b425180cb09e6451437a838b095e3bfc37086e31676003c00f90dd1c362b540a2870113a9058614991b31d32009c040807d0c0e148c20e842308524bec1e9922f09460a3c261828709e61bd41c584af0be6318411c8b3b0dc2087443f829702c214fc6e68e1b1295058635d829316a2239436383270a02284c0b087731512268c3b489f68a0337a450392a91429128e0408c15041e36da237c34720c63fbc71c42a78aea247a127ca4d22e507fe1bc824f1ddd041614985ab1e8a21b42118e1d246d02261288bd6804f009c14980890c360a3c1a380bd00f301f45404027852602042d191a9050e02246eb82a72372186c03e802719ca041403c81e303d638740cf916b051e08d440a8f4521621eec19a8b6b013a2b5a013c2930102168c8d480891bae0a9c61d91b90c361734303802718c20a3c19586f5014a30541e392c31e02179c21640278dae009c044832b08de193c1498081050e375c1538c3b1b8a186c8dc85cd0c0e4ad4251850116d607fc149881911fe34a433b91668947022414991b91bae0a9c95a861b00fa050c05e857d124511be14980891bae0a9c30d80a5100e386421488ba854f1604348408985263e4c149861b0112109c05e846f10d60c8c2e68607054e0a3c31b86d71c3213cc25584a28c6f0a4c61d846f011221ac30d80bd0b46109c8d482a7051e0c8c8dc85cd0c0e318437a84ef0bcf38cc251c2930bce128c53e45e79d661c02251cc29173218a43228a0e854f0a3c040808918ce029432782930b460a1c30d80b5017602f42378c3b1b8a46e42c283430dea31842f38c8b0946078c0f582f51fd621ba044c46f0c6e020470e91650c9e0a4c61d861b07fa168c8d485851bae46cc15d83a500fa03b41478235041a065419e820720761a5c34280612236108c58c8a8f05b62a4438b810901122d1c550891317a90226581808916bd08360408e1d06863fe493282cd054e1a3454887af004208340148bb718d511be1498f930b4601f414991b301021b3470e900f22ca293430d83fd074a22ec1478327187a0ef42374c3d81023a441e848bb8b4601f414991b301023874807861b07fa0e941e3828f064e11ba366c2930c3602f405d91730c6f0a4c7c9457d810238742d1807d052615f41478dfd19ca16f619588288afb186c61d8f80889716f43fa444582323b42093cc3d22f502be2be80af1175012602481268223112c2fb8ed717ba375c30d83d320b60f8c20e807b00fe111436683d3079e0a546e0861b07fa0e940c086370222487c42a411182224a7a4c9cca313c111165ee844b0bee375c1e9861b00fe01ec20e83e308420ff476b8013088a113c0f38d8313260a52651c879132d264e6e083a50aea3c2c94f444597ba112c2fb8dd707a6186c82d8a6d00fe01ec20e84211dae2e040098181088a)) (q (ReplayFast.packedGroup 6 0x309c002811b046a06b467e82bb07760f240238e2d04e214c45c0925f1cd207c42b88dff0862071c7cb85210a8e156c47880ed0e26427a0f8cfb90fae0cf480641ad8fde0eec08ac047088a327401a812902863b4417e8f5f1bfa06e408a8ed3035a13cc6e08eaf0ac61b5c7898c49188630fc23d8a7d125a283c4f483da835b3bcc26086d70db609dc492414190aa247a08dc005184e00d4620405980b201941ea4117822e454a01ac7ef006a130c11a9152806b00d41d284c3042a011c1be84d912220504653811b16b6138496386d7082e157a0a0c4c30282329c26c41178b4e16fc1e540f78b4e0f2a01ac0350466130c3f780f712223d6c02384c3099e329c0a08117201a3e5c9098db912220ef46fb865b035a15c41bb8fb903e235241d483f883e337dc26184cf194e374c7aa85a5041e4c1a0d6c0471ba6085433e81ad04e2497c2d041ad8b920854362834281ef08542618047035a488c6ff8f5b077a0e2c07b8dd302823e5c8068115022e2f840ff92ff24ca176a07bd223098608543f78f5b077a17246ff8047222249dc8748f5501ee09dc76940f78386071c21884c3222243e41f680f6835b085426180470b4e06b41ea8b5b06fa13648888140835b169c2b887ef0986011c07b8ca71ba621fc0a2d2ff244903de26180f7038606b40a2833d0fae38b20d6c119027611ba07bcdd30282358c43f8115022e11dc4d68285172d00d62618047006a08d43498fef08dd00d611a82d31892311415d8ffd04662abc62191a5090e1a0a002cc27075e2ecc07b80f306fe129426582391892130c8a982cd0576165402380050cba19843318c11181e046c6a38035074a0eb41c08c0d0ade15dc83784b50966342c0d684e0806b0aec8b4825504be1d245e88b0104ca040473940058986454c0f885b50ff620043fe8d350e8e1bf444e85d5000a00d46a287db04ca08fc2f4860917ea3f1c59b44cb894a40647ef44a586fe03dc26180f31ffa454c41b84a5193a11d46488c3f188629c461c44a59ffa310c1668c01057616ac62485b5090e198c80e868886ff03cc62240f785a6327482683a5008e03dc26180f310fa0dfc1df8238875f309c1d784a519fa41347878fae812302447a9824c894b3104079885888bb1eb433443af984e011c1d781c31f2e03cc620802b1e8a109420d8c43188a2ecc61f8c47193e30e21d7cc2701e6310442c8f0f1fbd03ce6a980f305760b4c1668c411e2a31242528aaf08ba00bc5d9859f04361d0c3ff873d0df2167c60083af18663c5c40984cb1aed11765d98aaf18020ebc619802f1eba167c39e88130df2422a1bfcbb3188230fc6218c0108ba30ca072c0e5243d03ce35990190d9638b4365831d1bfa32746a980470afa03cc90f879b009a414426740f38afa2e0407987dd086103ce1bf80f3253213a2365c31d020e354c6ed8445243e2062359cd53188119be2fc8aa920cd0c4618b831105ad180e83790ea8bdf0b4c36945db850a0d0a208c01d03010dee9649290826f029c71640f38b4e0dec2d38f3b063a15f41d280f3188631242088f0481e731042a78dff16be03cc49081671566123c52740f398824a643c580f308e2166c5af8aaf1892059c09b45a58abe158436b912289a313441a14599909a3102078ce9d1bc1021e6d48d38805b00b42cf821b0e7e1bf439e86f90116108c1fe85ab09862d7c6a99223074a0eec6198c451e5a3eb434e86b3005a086c3a2873f0dfa1c3439e86f90c0e30cc621804f23223ecc7968f7f1efa03c40778ee502a6021c3fb458585ba493a2b2c5ab1e362aba1eec4f907b9154e33b8b9087630ec4642450f85be0b6c19c8f3c88ef08e41438f5488e331045af8477091e3142237d153243e2792217c7a908d60b5a12dc90b08fa2b7c12d8ae31e8a0114520440f9e8215921f7c3c117010f3630187c6869b07240e282d486533d0c347866b09790c7618e85a51e861a4c11b82d307dd0c76194831d02d6103c08380310b4a1b2c3498a69046e0f444f88eb286530c740228b1b0b4a29a468a840f1e8600c42be816b107a294447a8c40863b041c4cc8031063a36e42518285085e128c01885a50afa3d0c1a6846e863b1694818831d0d260aec0838c570d950c762d2868f0cda05ac34982d5020e1b2c018857d06f20f3462088f50282045c18e832888df133c419440f89460fee623922504be025c58243f7808a03121fac55f0ac21b5c8a543af875e30ca1f7c03116be31045578167125a11dc61f43cd9e863482018c693057624e41e68977020e2a6401883fd07d50a6e313829a822703543138d9d1c4104165c083fa80e33d0c2798f951a3100c649c847107ea15341e080311dae143c5e0803100e20fd4238854307de1a4c2878013079a169419f823514d21d643494071878200c4238850f002616948f6866f0aa500c61fa84710b4a04142d28f43078e35547b38031079a0f041d285a50d1e40c47ca865d1b320fdc6c9846f010a36bc2078b3719be332408980ad00e1103e5788daf081e16645798b2f165217bc089876f046a29ca1fac0310a1e16947a185850c360f1c5d785db07e91d66279806722350fd61e083c71782031c76b83f48bb70f1c01885a50b0a2ebc287861b0782102c06380990eb2031434980431e650fd620580990eb20fd22c2c5db0a1e004c2c244718946) (ReplayFast.packedGroup 6 0x162c33a91e105b60b5c0ab85bb00f601fc7d881ad068637ec3468320835b446c88b80b71cb22a020abc02d0312195c32886110c260a4c009858b23c219d416b865505220a241198a8307a6123c59d8c7f090e0e8c3528b611afe055c1a1883f0bb9062630886130526004c32a86570ca239d40168291035a16ec03f81890cea05e463a820f04b61a948278bad0c5e07a40f281ed078609ac69f8be884d702dc8ec425b805a194432b8e75031219d41d283fd210a4be2107c34706823a241868c9b1669062601681ad0b7601fc03d86110c260a4c00986550cae194473a829107fa0bdc12d83cf0312162c1078347068213f4860420f8ce639bc1959103041d062612d86110c260a4c0098655052206b417b86570ca239d4016828907fa1a9c2e586db04d630245f5818913ca42dc107426b8ca2096c32a81ad0d4e00b41e782912355096e30886130526004c32a81ad05ee00b42dd865107860294620825b18ea133a12dc3c300fe01ec30886130526004c32b86511cea00b4148828907fa162c3398c2b041e39bc66990571561083e1a0832b1812318a0d6c6110c260a4c00986550cae194473a802d05220a241d283fd04660f4c59d84870b921a9482b86ff1afe2ac41958d1322fd00b60d6802d04b60f2413583790846083c60c425b805a109c21188370c22184c1498013014a12943268c1904b60a441938e231a46325435f8eee84b720dc3268c59059206044ea881b04b500b61ea802d079209ac14884231d5e0d1c15d88370686193460a86f106da00142138651253600ce67b8032805b0de4211883706da1844309829300260294252864d005a00140c0807b09fe435a252c6550c22184c14986510cae09ac1e483bf002608cc25c92e901f90fb61b6800519ed09ae1f6802d884620dc3268291005a01661a18327183100b621188370c9a0a2472c80590776194432b858902f219541bc842706da184c14980131c464aec44386db121a118c31682b900520604135802d1a350fb625281ad0512195c328805907760de42138423106e041c30886130526004c4438ded096a39a46498f4b23ca453c3648de5067a40fc1f644b583a6348c7a591e51bc912962ba842318850166083883706f2184c1498013084e184402c8238891f184c2dd85c900ca1084214847b09e6121e1448f550ca2195c486447b9a0a396c0f3922687ab16ac34a85ef0301016632b865100b20f542e482890b1608c433a8d6320ae340223bd1e9089608e220bc87f1bed0fe6787818086ff2544460418183ae0dfc1e48b2105b606040a0437f8282075c32a8b2105b60dfc2d5865707da0f5411c85c905220a2443f9057156228bc5f48bf106550fb614988370caa301c1dd8423084e4a54144829111862c1411c821d0156254c4e589971376074c315865283af050459082db03ae1bc41488e251ba20f2e19a83471831075e0a084f716420b6c0c0c65508dd050659082db0b5646a430d9003084e05044a5828f20c505060a0861b084e108c2d59003235221b459082db06fe300c6e0894b0646075c0c088bd123e270c4bd861b08463704142861b084e16ac80183cb13be276c4d7830713290f2e48084e700de15948cf41818c36108c43685ab23522c8416d8427200605041bf8c031296075c6e0891f050a28b44f08901150a236c27389928283186c21384230b56400c8d4886d16420b6c1bf81811296075c0a04181803a37048318180875f195411c43a9852641dc266928b233d0dfe1d4903f05760dfc81143a986fe0aec8118d1306da00b4787437f8576194432b8e75243d0df62cf89a886c7214c5b5423f89563952117c22f15862a742478ac0845f49a455141ffa16211ac75f8d4683e30b6c0b88ef117f905ae657825f136d011e590801d03e23d1460c8b211ffa011c107816b0792454c53f8a8b23fa137449e416b808e30647fe8b210b56083c41b816b03fe0f548a98239193201642e48a7f1a3a294c23a420f803a06046e08eaf25e907fe1dd8f450b5637fc41b8b21003a3ff40b58047030218443288657121e13cc6438c8d23ca05e416b823913a6171c11784c5109245ca0d6c5ab035a1a3a0f8c655030106b6336866b02fa46e208bc65d0d1d03ae6138005008e471447b8035008e471491185711aa6202c08a87c3047100d601a8ffd01d646b201acf0f183241348c9849f008e00d48e7904d22a6402c6754035806a173411c880b11ee04560808bf28123202c83c88f6806b08cc82681172452326416b8119008e0df469c85710ade00d45298091209a0b5c08c816b008e01941cf90f912520f8c36e90e72019024664c82d7085e3aec3c7827120d900d61be8d390ade471401a809108ea03ae21288f681232f7c518403580ca4b1c1cf83e721f100166138005005a00d40488047238a34e46738571144a1f0c5f7409199fa488c2b8856f008e46b482680eb038e06e48e38091225a484408a4091808e471419e80911c5903ae9118571008e47148068fb91c5900b66138005023606b48f8801d0b561fbc1dd8215008e00b464e81431da20bf455a81b91da609dc075402da3e23d1411a87ef07922abc7fe83bb074a085402382bb059a07c48f88f450252301c582802d187107c66658cf318262ce466b804f0b6600bc8d2808b0e7a0d8c37c8ce11e563e5c24c8b70835b))) (q (q (ReplayFast.packedGroup 6 0x35f402c40b1805a012401f86db0bea0eec2dd82891eaa3d941c580b1244e07b417c817905421b2476e84f282f30a4c01f8631005a0eec1c585bb05220a246b48f5500921b6c7c485a91eca39f4058922703ce07b40bc82f9032a16340d6820f12ca398481c420f807e0eec2dd8f5505f20a440168f65052635f45f38db31832083c6568af50661083e6c883a520262d720bcc2bb02f206b670d834082f3074416492931052288c94e40b18c6200b47b280490db639f47c485a9007e0eec2dd82891eaa35a41c58015088602c42fa86db052230641958d7d1b2a252a058c2d705da06b40f74049807e0eec2dd82891eaa18c46b48291005a3d9474a86e105de01242d480b1002a0c641078178835b082c27940b18526004c91381eb01c60c840d6832b016106b616b82db22360d0a058d0631831012601f83bb0b760a247aa86310dc20bbc6b4802d0c3a17dc91381eb06420e2c1f88e9505c20a447b2838d074a0a4c0099043016213cc02480c71ff20c9c2a58a95041e344c4f580af053901261c28edd129e012443581c505920d344f2832b06c627344da832d11f10126024911b038e05e61958c18816300fc016861d0bee0e2c1c68e9508f613ca01fc26702f202c4149802d0ca209a414581bb1eea19540098657007e28249138c3103130b7c64c403f8516099c0588293005a194413481bb1eca3dd40c480a5007e16a40d641bba3f241ca0d6c2d904d606ec36684cf035906ee22181bb1a9628d410b403f84ce02c41348e950526004c145803f179a00b47b28f75031202940bc861d1f1217dc1f892270b3a35b47de8d1a851702c41348267031200b40bc865505264b641eb861d106e0fc4913887114123ff468d4269816200b47ba818904d1099e0c480b1005a3dd413382699bee0e8c02d87b084cf02c40168f750ca202940bc86550cae099c96c83d705223f147c48837244e07ac1458e37064e1522133c0b1005a3d9414980c7031202940bc865505b2099c7c485a9063609a2133c0b1005a062416c8f65014a05e413385a9061a0c6e2a686cd0522249a186c02d0526031c052865504d32bfc6a0854d0619099e058802d03120b6432b8f750526031c32880a5074a05e432a86411f8a18742fb83f1244e07ac0f381ed04660a2c1ad832714da456c939826717422ee45918c6924d6323a0c4c0b107161954052802d02f20a4c7b28f630312031c2a68a5904d20a445f442699eca0a4c7fd8291061a249c193826908f2355418d430d938a234458b4269924e0c9c5028478831302c40168f650caa3d8c0bc818905be0e2c05286510cae3fec16b813b05760f5c613823321620ae45bd8adb0a8637944eb84751d0631120c4c179016200b47b286551ec63262058c1790caa0a4c32886570162387c0c482690b76016c821930b193109a60588651106e46c413483951fb509a60588e1f075d06b68aa8a4e831315bc2d58c24816305e414980b121620ebc02d81890ae6184c2d481ad18de4c2c2cc418981620ebc02d82931d8206220d6cc0b23e50626328865702f219548218c59193102c632a82890cae19440bc82910466121c8f48f5504d24b6c30985ab0b5235a4355817d0162038c289922681632af40c486ab0526004c058920d256e437441f89591151062616f91b7145d05e60d6817900fe0efc01686550526004c00a8f6503120e4485883a10fd205644b0830d19260a24734817c861b3d9432a8293018e21ac0e192bb0ca2195c0be8f0d1ec62d94186846e874306b40bc807f005a0a4c1d483a1018d0ea60bc802d002a06b41df80a5144624721c8c179005a3dd400a81ad00fe0efc052805b05260e8c91381e703da21a4135ca23123631020c4c233035905e60d68233035a465c32b8179147a451a0bcc39105220a4c063834704d605e40d6904700b60a4c76081888723195c0d690470522016c14980130c261844922904302ad09ae32b81ad00b647247ed85f10bea2bac7ba8f8f083a157c1d441ad851209ac32a82391c3e06b4134426b8caa0f5c3d8802d0f1105e632a823902f215bc1c084b302f20a447ba856f02fa3d0c0ab425b8a7a44f20bcd0b10966195414980130472016c823906f0cae0a24148817d1ad219cc93d81790b163f94447905d215e41dc8a68ec118f228f45b283410cf223bc5d18a22835b12cc0d6865723d218c414882890dc2140496d41ad835a0b346b182891ea906b614884b30512121c0be92db0b5231e41868b3d20a2451a0c4ce25031216ec1448268831335747128293215e062432b907b16ca1dc4468418988960aec0c48f651ec62dda0c4c53d1605055e36e86d50db6184c1fe82930026055c6e88347068631e415d8d7f0d82041c0c482330b920faa0c4c02d052616ec58f862e82af451c016c02d02ae06242e483910b760f0c05280fc8313055c01686510caa0f4c1e7823318ea4304016818902ae15ec32a83d3046606b410786130c220a4c009862f0d4a01fc62c874f13dd083e7b182d6835b0a440d68343005a19541e9807b00fe0a4c0098fb10c22055c2bd82330c5e1b6c0c4820f059a40349458320841f00b432a82910312055c2bd83d30466194463a81ad166a31541d280531b220aec8098c26835b055c32a802d07a608cc3288c7521820f3a0abc189005a0a4414486570ca2184430982930026) (ReplayFast.packedGroup 6 0x1fc402485950c8218e4057801114e904be03284931ea903be0068293184e10ac7bc91ff015f0aec05740e79f8e15c42bc8f31012e0fdc83c80c704c6309c02182311ef2441c057cf0b1d9e208a050c03b001a025c92f804905260ff41fb840b21060974200408982ae28aa024c00d188d00ee0068fde805b003430d4027814e03bc0e6817303c1005619e8e8a801b195400a8027001a4a540168837248d00b632b8015004e0034318844f03da3b5c149801303164a5401683fd0c2610648758c270076287c2bd8f7905761a4401f403b9c1608b437f402d805a009c00692950c6249f432b80151dae0a4c009818b0c3a20dc7ba85a9184e287c01f8f79138600ec5a18b0506163b748a3403b8c62113c071929500760b5c9308a6a807718c422781e703d60a4c8f781d12386031c1858b32802b009c0068ed71ad200340139295086e00541fe841921d6160a00ac02700760034318844f01ce0a4c94a802d002a20dc2dd80491d8100ee0068631252a0a4c41681bb0b7500b600683a51c4a43aa00ac027001a4a54318927d089e079c0f5803b005a02242d49153160a3c2c32b80a103963b7400a84f681430a4c18580af002a0b7a044c00d004e0a4c009818b0c3900ee0138631180e195c6138f79057639d4785402d8b0e009c00692950c6249f422781e703d60a4c009818b0c8200b42838837111e2c147858c230d52072c00a8a30805b009c0068631089e079c0f591ef039a0a4c6a08c231665009e55480270caa454c0bc800d005a0f3c522402d804e19548a98179180e00b45224027804e1edc0838179052600ec0448b1d0142081c3288657005a3d9c6548b0525660e64613837311a21e1c0e38747058e3e8a050c0270f6e022458e803b184e041c0bc82930c82195c3288291046641ec7858f7907fa028458280af11a20b7c35480530a11028632b865120f6009c3db8c2702f23c2c8098f0b004e08cc328865705121edc0448b1d0076041c0bc82930c821aa433985091096007c8708753036a252a044c03b004e0a4c214907310d6025c02cc089183100ee01381070f6e309c0bc800d0c8201647b48c451866310c61c803b07fe1e0202cc059004e0a4c0bc8eaf05220284097807f002601ec5e687b7184e041c00686410ca208cc7db836f24fa3e7400a8f650b52074c691840d16f60cac7b78ec505f504be3db84c300d241dc09f8a211432231c4fe86ef03310286757802d09ed0166013829300b2031c01e80c1005a41da02cc17d004e1edc6138179001a0a4c3288291025e15bc2b985a900b23de409f8c1f0146028493e907715260584206412f804e0a44119817d0f6e2c740838399184e05e4034829300263e744a6836f0db60dc44b9877f1a6a24840d6807f00f6333c7bc812f029e2314501833702ee1cba0a7c16902a2053c6228223176506b61858b0482fb009c1498611005a41dc9458a8082f3009c0068179020e1edc87541798caa00343e285ab074a0e04013c027001a041c6c3415792ce2b141d68acc804f009c0ab802d052205e419185e715f905e60bc84c3004e055c01682910cae0db4075842708462be46e8898112d905e60138157005a0db4075899b122d055e60380278caa309c2dd86570ca2009c1fe8f7905761b4c01fc2bb1e16487c163811918c9009e00683d305120a442dd8293004e3da40638263007e32b494981c31eea289c118887b05e60bb48db894d0b520b5a01fc027052616ec13182891f0600341e98c270076009c14980c70732194432b81570f0e0dcc83d803f16ee3b7475384f482af1d1c7d188230576401c785403f984e28cc27b907b0c89009e6138a95188a2c140068641155e30cc38580ad0f01004639f86fd1efa30ca006c03f001a0aec00883a50776309c0138f788163309c9599012804f009c00883a5007e0eec1e185bb14de00b47ba80651a0a3d947b180b1001a331c328865724f625c43eb817d1bee12c415d8293051249646138f551756100c4a59013092e11fc5bf8b8a816300440168f65007e009c1e08f7507860eec2dd80651ec634145378df7198e003415d894d02fa0a247aa887f21ba433c6e6835114b24aec2ff8049802a252a008c02723d20ebc013906f0ade00fc78d8f750b8a016c149920f001a0a440be801102ae0b7a008c0271a0641ba006c03f002216ac1dd8f1b001900463698027007e00442dd805b0786194432b8291073e01247ba84f71ba2055c5de40118da6009c01f85c900ca331c8f48df714de341401684b11eca0a243288657052205f47aa887f035a00441648c1906560cc44b8870080230a4c656900505fa25c409f8c29149d003601391e9073616ec8e28f0f001a004471e81d6804f009c119803f004e0f0c3db84f50cae42c4058803f095218c4013804905220a4c02d920f078641ec0bc871f0e1d05e69858b6518f102c601f802705260f0c857404987861b8425785f2804f041c11c803f004e387c25785c9212a1ecc08386310512195c148848702fa35a47aa927b0ae6184c2d585a9009202c463c8e1b0d923b7491540b180920b7c60c9087236d01262e490950c620a4c5bf8cad1295009e32b803f077616ec14882891eaa0124058802680b30aec1a381430591009e01686310db635a402c80150a2e009c60c4059805a18c401f838b244e079c2798e5b0a96)) (q (ReplayFast.packedGroup 6 0x1364192440399322c148a98403074e016c875445f8ba645d21bec02d07fa43ac97c4331805a10748504221a426101a0d2c00d0819044641c82851fe1004e088801320cd06760d281dd1d9904a6006861722123c8a043c28703dd012e1c98331149200a201cd0990cfe04a4785803913ca03fc16f4039833a04a40258507046600e2025c19d0b9a3c54043804a833b0ccc5af40398072012c0438f151889021e0948f0b007a309c24b9013071a08dc875805b052a00a2025c23719e500e60948f0b0b9a454c62480371af21d143c2873d1a6a0a5401e8bb30b6a0e34014804b00b6088461982650072309c3db802b1e36311c043841b0ae209543268e6517ad000e00186770b2a000c785819d06fa30fa001ccf71e162e545c78b91171616442f087fb10021eac3a38d791f42000c2c38c2708be12d427d8b888a0f2d7c78585530b2a067461f8845188506766708cef179e06540ce812f16090c06069873484cf32c41a640df8602099a000c00101bd030600080c0810b0004042411580020452280c0010d090dfe000837e815f0004057409180020242180c00111a9062e00083008027004c0c544ff8002483a103c001040d07ce00081f289fb00045084071802601c2270c01317a502ee00080ba816b004c05a44d380022322265c001183d13160008ba48223000408841478002051a1f2c01307c913060008ab88973000487044b580022d12258c00112f912960008bba89470004401449380022f02061c00101850cce000833281ff000407f448f8026145202ec00100b90b9e00082e686d300041b4448780022b62240c001173d0b0600082c088f7000446641278026049a234c013223510de00989f081b7004c06d441980022212206c0011355101e0008ec088070004985440180024c321ffc0011a0d0fde000913687e3004c68c43d58002273a1e7c0131e950ebe00992e8875b000493c43a980263bf21d3c001164d09f6000827c8743004c649439d8002455a1ccc013199d0bde00982f6872b004c968409b8002026a1c8c001214d0e3600090ae86eb00044ae436f8026342a1b5c00111a50d8e000904886b7004c93b4351800214b2131c00104c50d360008ff2866f004c41e43318026381a195c001203d0c860008dc68637000483c4025800200920a5c00102950c660098c88861f004c5ff430d80264862185c01317990bee0008f8a85f3004c5d842f380020e72170c01316950b66000908e853b00048414295800241da149c01316110a460098914851f00046f3428b8002227a144c0011ab10a1e00988fa84d7004c30f40c580020312063c001018d09a600082948427000410942678002226a128c0011185092e00088b88447000445f40838002020a014c01300510856009858a841f000445141f1800222620f0c0011141075e00088ce83a3000446541cb800222b20ddc00111b106b600088d683330004457417d800222920bcc00111c105ce00088b282e300044534169800222d20b0c0011161055e00088de829f0004455413f800222da009c0010025040e02189ee82030cec68b80d681f7101c2938a7881db2e145b983a707662e1a06fc295117a3cc205cc4f7248501f60088a42804f04a40b1802680f30c7411c40498a560b7a00ec6f524d900060808aaf003a00041d282870092311411c917122c6361c1dc92db0b9201948f48c4101be01e4081804520522d3a024c07902022abc00e800100fa0ed4620836d214a0e9418e8c49005e0a4c07d81030092086c3a187ff01da0ff405c92bd120611a48c08c3e81db00740808aaf005e086c3a2878506da31241a58375231642a462140b985260ff495e918480fb007400083a5184e474403c401d8b2a166c2cf8c45188e128c62440018002306412e8251188e01f45eb4001829e2ecc1478079020603ec67e8001003a3c2c411878d221d00760008101155e01e40a78bb3046a3114143828f042a03b46ba9191009630cc7aa80b9068d00060808aaf00f2053c5d98235188a33f408180fb005e03b415d821b23221d14619870d0002266c0ab8c27003a0eec09f415796be0db4441874d1892216c240414f82022abc076821d22be08e403c82bb00770c7401d4079960a01e47e9410182022c1412f810100f2311a09fcc47050e3f4c1fd9225027e2c1412384d30af2097408180fb008a08e438a830f183104fe1fd824b244904be0808658803b007479a40c180860daa042c009010a35ac0604115802600f46ac8636820f0c2428640ef83e20b7a073cabf08fe125c5c540118022041c622401185120042057c013199e388c7f94049857600ee16390191e150046008800d244900462e6800d1f920a4c01d8011009208cc8b18f31012e17340098ab907ee04bc6c3404980763f1c7ca85cd00763cc47e3800d012e0284057857124be012411c81711ada27948a9825d183216dc78d842a8023173401d80971e623f1c2b885e924be01241498011014202bc0738a011ada0ff4077825d18320c2419e8e9b08de0f244e140e78092165414986410c7229d48f3873d0e8a1cfc5e18b49154e1eac3c286fd0f22175c613856907ee10941fe8bc70c1e3e445e58f43178902be15d8e9b18f5028608a82388023173401d800d012e3cc47e48fc70ae2497c86f8293002608cc05080e701de2ae40978b8100ba) (ReplayFast.packedGroup 6 0x4e40c88ddf08d62c8416d8012827305f40c78139031329b4001417d89e600d40dc802d001a46e46a3841d0a42330c0be413989e600d40dc802d0a7e00348dc81390852108c0c78e4b02fa0c741eb8188837313cc016853f001a46e409c900d1c9610a40d7c4cf233d05f6016853f0852108c0be84f320fa12c45824191805a107471d801f1c9610a426784f3233d05f66f792b882731b1c0c88d470662147200ec285044a0072009c0350252003406e9141002504a6349812881b3003452180d92366181c4ce81110c52087432487551eda1fdc0ec81d10faa04e2094c00d006a3a948d9802d035e05f409490eb03722b4427b805b1e9a150420385068373003401a8ea5035e05f4094802d03720752094c02d01ba16ac21384232446412c09441d587fa130c61390eb0696124423f84f709ea150498141b99e16487c16384450176458a0bec1af02fa3c2c90f844508dd05f60d7802d001a00d475291b301ba27941e5817d1b8637041088423085210748758b051a9242541bf88890ba62f6a0bec00d1d4a000c00689e3001a1b9c01a84c30c0e174c32387f70faa06e477c8d5702f906e6566822300de23f20d7d0f11891051e6c78d0482470d540dc821281bb051c2d58c27024603740cfc02d07fa3de206ec5ab0b4615cc2b780dd074a43ac1cd87ea8247051c06e90071e1615cc84281190b463a7c06e819f200e3c2c08c800d04721034177822506ae170c091414781ba067c803800d0c2e442401691b90bee424c0ea835706aa06bc0a38f0a835f00340cf80dd237207541ab83552126185c2fb802d221208ec0a3c965210a06bc19281ef050a051a11dc00d033e037480381d506ae31840169109006a08ec2118c27047e039c1fe834a847f049411f423b801a067c06e81d506ae318430b85f7006a08ec255859684770374803823a83ab03740cf9007001a400c30b85f7005a44241348347035e3c2c12584270846412c76c81d50065092e06e819f200e003401686170bee0d1c0d78f0b2352439c613914f01ce27520d7c44503863c420cfc1af001a10440cf85ab184e168c00691b9236606bc16380dd0496075484282b501ce00641cf90eb137d092e0cf85ab0b4606bc163839b21d60abc6e191b71831067e00681af200608140cf8f35129508160068410833f00348dc80dd2352400c0cf81af058e0e6c75290eb049626f41578a43129603546e180d9014e297471889b2835f401c06ec03501ba0fe41d38335001a08142ad8369040e37f40a181c50a8206bc58285451ed61a6c50683ea86d303741fc8205074e1b4c23d856f0b460da419a80350ab203741fc83a71b8621ac0168b051ba21004301916288f70cd401a80dd07f208142ac83a7001a11ec6e1886b005a3a946308b051ba213d420084af21d511ee06e83f90da60e9c1b44205874e1b4c06e8c271892310c2488205202611be02a844b0a5d0156875805522c508166138c491802310c5af8725160a3da41028c3886d300d4261800d09ea358c8c58369137d0e9e349921e866b1b4c06e8335000611da19ac00d01ba0fe490f82af1d4a43aa157c035098600343038a430496270495f89bc81bb00b41fe86d3074a0034208921f1ef2309c0028180806b00d436980dd005a0ff415783a5046a0cd454f80f303010cd600682af0da61042159c6d3006a487a157c0dd089600d4157802d07f2000c1fe86d30e562a7a157c0dd024302942c240dd8da611bc01ac00d01ba00d48dc82b48223000c3fa8238806b00348dc80dd05660abc088827721720a1411a81210232003401a820b068e0cd467285a9145d00d606e8111005a00d48a342af81ba044400c800d055d00d600c800d006a0abe8d98230806b08cc114828504ee00d408c80a525b2007c7e1812103aa0abc80781270646401c06fc00d0c0e31042388a7d120a1e5c06f417b87fa00b2088c111071a08e4225804d0aad044680380a5023203740ea800d0c0e1044191811104d2310423884cf120a037c49980770f2d044606e800d082207541aa90b9014a0a1425c923501f9037606e817b074e04421d5c3bd13363ad21d3c00d05de08cc96c900718c20df61ab8410822303740528110864b003480191b303d20bc4807835718c106b600691b882f7037400680a5081a044685880fc81bb00b48a3811102f6155c06e8e871c8a357475c82ad08d905ee2af81118a76453c6ae8556806b00348dc82b28007000c00691b90d2200d407f8233071a13dc001800d237205ec08882b521620626266919e82f708dc27b846f0007003411b84f700063e4c8a9400396420aec00691b3046e00d427b802d07fa000c075836d02f606240c5cc812555062602a8ed682f703ac1b6800d04d20ce419f847b21d6015602d84068007003411b84f7006a01a401680550312062c0018523084610745bb8d4914fa29dc0d6817b1341062e006850f075649c41344189801a46cc11b84ad054208cc07f818b21620bcc58280410be20cfc87583a680ab00348d9823709ee12b401a802d20de0c9402a80dd0542133414a80ff1c96467a02ac2370312015427e837c864b000c21190eb25e1062600682370a1e0eac0c486170b560df2173c2131125062613482330f8d00d65908035046e13dc0c44035801a13dc01683fd05ce0ccc1108035080e015486584e1058e)))) (q (q (q (ReplayFast.packedGroup 6 0xb40238427003600540198a831d6600348dc815f02b207b4009900322120a0c1348f9321a9011e00691b3002a00cc0af815d02b207b40f281e9005a011c1358379009644248d48a6d00a609a4118807908220d5c25b83d080a700b400a8033008e09ac1bc800d03da056402590030c2e2a0c3e3404b94da4b62023c00d23720054019815f02b2006c009900d008e16ac2d485a30822258486a8323246a037a023c1ed03d2003480187830c2d00ce0168033008e00347c984110096004c16683a507fa2a7a025c36d0235011e0198015008e0e2c00691b90036004c0258d5d097a3e4c36d8053077e0f14437877106621474093405380a600cc00a804b1aba011c1c98bbf050a08c411c8033001a012c7c983ab008d014e00a804b006600347c984110646011c1c580de8097011c0068033002a12cc02592d918c21bd40068b2106f9012e00a8013009600341198f932162143a025c04700660efc00a84b307260e2c00691b9003600b41348213046601fc05a839d01c2218c252804b08c61b8a023c00d0066005400d801309763aec25f8f930dbe011c11984112402143c029826906864b9453640478066003400a801b002600b496c86170bee0f442118379097e1b7c0068f931d7612ec8dc84111f2e21bc28780530a3d00ce00a8033034212fc36b86df20f6000c0884033802a00cc2d483288067112c001801b00260aec01683fd008e47a401985ab157a01947aa8061135a385c940825a80cb005497084d901b100ce2e491e900ca004c00a800d20064424019826904621f2c486835906ae0b7c1158af68067003430b91090006112c00a802d135a0a1494086f518c212cc31f8032808f112c00182388067006c90d8126803b0c346a4401b8026003400d833d030a33942d48411228d006e009800d003609a419f902b0daa1b5c10491b9002a00b47b1801d084210a405f80b7015e4a24135846d058212f200ec00d2372004c00d82691ec60cfc81586d704120054160801d2512348c1b290b4803b004c006801b04d20cfc8dc802d0a7e3d8c0068411002600547b780b905ad006e009801500364b8400691b91ec63dba00dc015001a4b8400e91b9002607040e3801b04e6409493182da803700b400e8423083a071c2148015003607b40ac83a10306062458c401b805a007421181b504ee063c00d40218c2a00b200ec285005a0054009809f006600340d7910923660d6c30b85f7003a008462c8013005a0e9415d83fd008e453c0c092aa808f0054009802d00ee0e9415d83fd25560c8c009800d02820b3c06f4021801a46e409d82f9027a37943be8d5d0466089c11a83d7024611a42138021008d00760068015002606bc30b85f7236600b41ad807716420b04191833f0dea3184255821707da055400e4217801a181c1b58c43187213ec61f41af8b56063e01683a511ba004a019c02d003609dc13c800300260aec1fe8033031e168c0d3d163255506468758f78831f000c00982bb005a0ff40068617046a17dc4c192aa8067003415d836d084e21b41fc80eb03a60cfc16781a51e7a00ca04fc00d200616ac04f4015802a004a0c6c33906ae0d549264111a2a6022452240e38e0a4ac200ac00d237213cc00a401d96420b7c1f68700802b063c00685a3200600b400a8427035d0056088800d002a038c2338f6305760634071802d07fa133c00e418f9ec604440718467005a063c211915308ea29fa0c7c01501c6063c2a38479024d063e006818d867e1042093c57521b629fa091c239050a069a088c0e308ce3d8c2788003005a0444787842319ee266c4964111899a000c00a85850576038c01683fd003a0cfc16f8abd1ef203aa00ec5470aea007200ac00d002a09a200ec4791965005600686f5003a00548dc91b3063a16a4661825720063184356822505463b6431d8a6d1359007600686f5057600b41fe80030036387c8dc91b3081a1ab40c78c60803700348d98110802b006c00691b323721bd400a90c5081a16ac60e4015803600348d991b90dea038c01680151e1a007472581270546048a093c00d236646e453682390b46493c3278c6109461df435681eb08220de47fc80bf107d007600d800d236646e400e8740802b006c00691b9002a007c0c692e501c2090488586dd052608e48e982e6802b038c8e5800d236646e437a801502471ab4630801d8b5613cc0c8401581c600b400680151d160bd41508ea10b7a0cac5a8401b801a46cc8dc86f5005a03a431e8ed7024e11342d183e700360bcc5fc82390622085c151926c803700b4074863d001a46e4093857100363b5c071840d003a10443648313067a31e40918b0c83b300341dd8bdc837328c42698b068323168c88a4139801a46e48d481b90c2d038e0c880e3040a04e400691b32372330c18690cc81c700b409c819109e6076441781d9150600d400691b304461b748d486c70b464b647d382f30d320ea419f80e320d1088e0ec800d2366088c2d192d91f4e01fc03d83e30731088e00691b32212185c2fb83e9085a3adc1a683a283b300348dc886d0b5646a486641d5a2a6266c1454191827206442d1800d23660c3c8dc8c3b2199064609c800d237206442fa81b98bee43320c8c129001a000c30b85ab0472387c01683fd184e43ac903418f8b560faa0bec5f707d23ffa09cc00d2372) (ReplayFast.packedGroup 6 0x245c00582a71489002e0eb81fb00fa002c01389f300d627fc376861902da39043ba8a390e4e31c451989e7026643744e1406b80162abc01389f3014628fc3798dc301ae0ce405d896d1942270a013c2ff0016075c03e8aaf004e27fc376808a804f0a540518a3f1b860a1407f899d048e01ac0948e2c8017028c51f81d700fa002c01389ff00da28ec03a89f31b860c8c18340758016009c4ff806b014628fc379807480db002c01389ff00d6028c51f86f300da27cc03ac0d7026901b6005802713fe01ac17f80a3147e1bcc6e18edd068901ae0518a3f03ae034c03e8dc306720cfc0ba402780160d24132817c801729140eb807d034227fc30c87790eea1bb44ce806b00da07ec0518a3f10ca32ec2e7814d12da082c054810d138646dc16189e7044a009c573818b03be1e4c418812b0015009e11280a3147e082c03e86ed03ae07ec0568a270a82009c03a82e301d205bc5fc418b80fa1bb40eb8ae7236a0334514838717f20cb40b7ca5b147104360eb807d034227fc30c87750eca1ed4376899d00d601b443282bb033e20c40868f8d0e961324175818a821b042c08687091dee062a054c0a9019e2b9a0a6c07d0ba217340eb81a113fe18643ba88090eca1c9c4ce806b00d2053415d819f03ee255c514863d01d205bc4f3869f051a0ba417591830e0e350a0b7d2ff1db105360ca81d700fa06844ff86190ef21cc43ba872713862d9c05581a28147291412781d700fa291487187d90ef63614106408b83fa0d4c3ba872702de312a03ac1fd06a6022c03a81d6811707f41a987770fda1dcc6d087790f4e1c6c3ba87650f6a10f44328a2901aa20745be85511c1a3b94573806d00d60e142e885cf0bda0964013808b1cda028c8698a3906be0bac0a689e721b20f6a051c4d702a61d8477b871107b5004600880a28003004400042f3802229f2173c01109890b460088a1c8187004406142cf8022121a160c01116d90ace0088480855f004420642ad80220ffa151c01107a90a8600883ac8527004492d427f80220dd213cc011162909de008827e84d300442dc425b802227e212bc01114c9092e008898482e700440b94241802223b211fc0111349055e0088156847700444f1422b80222512113c011150d088e008898c842f00444c54213802224ea103c011151907c62b08f030abd07665cd817883ab123401c41d182ba099a07dca591c4603ea0e3c6b51255070601c83b9188106e622883b91065026e04d8d11148e24920daceb3016e11a203ac5d309d601d20d0c285133905d60fd896d13e602ac7248175133a1cdc0cfc15302a2062e51c92e113cd011e09480470059060e08d8123035a000c105904b039a3b644374121805a000c0c5836d014a060c0759111024207520c5c003024200b40d68003033e44440c590350a7a06820c5c02d02520aec1fe80df031506be8f49131050506860dc8b771bca30aa0cfc02d01be000c21084290ac2157c82881e70db20d34226839f19021f7c48b8a45108631020c1cf451609027618e82050b0900360068003017209a409092fe8073309c557809d0306067c0528039032a097c1fd9069160900e662081af04be2c145af8f15188a068462485e5074a00e20d0c25f160a2d7c01b8f15188a163c05281a10436097491282bb10461cb460c41af84be2c145af8f15188a163c62091530b5a3d1c621825d0912306434a8c01104641020d0c73f0dfa3c5462285d90d7230ca0cfc00523bd062633f8b5f1e16314a0c1c1831d46106c38941839e3a31240208b5f1e2a166c0cf89b91d46311461c8c3310820d842f685b30e7a1f6c3ca86631802453c11984f90e2e06240c1864c833f0f240cf90990e25067e02083c91e3a3c54283418f85962d7a04ecaaf014a311a020c3c90082081c20383f3013a471a0c4c40922a1060e2128b04814718f407482251db2352491882f3079a028c7138a6d0306178c97f4183842a0ab417b417d802209a20afcaab087d05661da8d888037006c5924155863641d207dc0fb05a1019624180648283076400940338ae200ca093c00d0e39048e006900282370034884411180b613fa070c1e51625037e00691b281b30aec15940b99b72000a052c5ab00061edc0528380816b305400140b396ca0b7a04fcfd1207d01962cf888a80c30b2c059404b8a6e07c2019c58107c9006e06484970179004e0528003801a000c75280030066004c01683fd074a0f1c00ad207184d000e00a8c2700060e9400982bb033d00560018033002a2c840068411003600b4211804b0aea310a025c00d0b56185c8d49109084621b48d9851902fa118c1ab848e8007004c0168b210006011e21385ab244634e41fc82df001e2f22001c0331642000c261801b002a00b40068607008e2aec1c284a900a629f48f1804b12f2072c43c8d9b134225d470b85470aea44fa025c00300662c840238015157612a4029804b0375014e6138ad116de11fc563404b984e00cc00a8003008e2aec2548b21001a46cc00d8607015607d45828501069a3acc1cf80e71a9229f48f18e5f1341011e00d8d7b001a290c01984c3005a181c023841d08522c1402590010c52189c4ce8d491451012e4b480ab03a1011e00d8d7b00260aec01683fd253d00ce8a380150066004c15d802d074a011c213804b0b52168c4b080b08097)) (q (ReplayFast.packedGroup 6 0x27844dd87510ef21f5440c887513c1014605188811201013e3df8900808f0a144dd4041920227740fd895313b205dc34e81530d461ee41808037850a265a015cadd071e309a00ed14f1d520b6a00ac0090026311c0348039074a005400e8b5f04ba097c809825505760afc5828c0118321cb45eb4021a07e0aec63d8fce803b005400e806900720e9412f901304ba0aec0a18b050386306200ec0090026311a00ac06900720db40048c41002607542458485002a317c43b8c5b1f32006612f8b0e802b01a401c8009188212140ea8013074a005416982bb00d200e447b8f7907fa24bc621401580d200240ea8039188211cc1b680131e42313c6168f210286071424d40098012003658280071fa5002603d807f00120ff41e183c9074a00342108099063241a418580150032309c7bc92251f96208a00cc09920d2107c21081cf167e082400c81251436202a00cc09920d20414119817d1dae31341414015801a0264834807f00f600241fe83c9074a06d40e18fef0d26344c955400d8012005475981c3038a003488c401580fe00241fe83c9074a00542148c271ef2489419091df17ed005600483fd07860f241d29119000637c400a80dc80233744834843515dd00260168fdf005a00f418d9224800f001c004800d96420812004c00900060034888802c801b00341bd8007003216a40084019801201b2006c019001200d400180071b861584828855f03c6079436b86d5003a003418f802b034a0fd2006c007001200d400190510abe1b5c36a86d9003a0b5c16f8021003217e4006924f080500ae16f82d71ede3cf41498475097a454c9098221159628c2010c1190006370c147834d008605f40d682b3102d007600480030abe1b542b081e320a2006406c80071b860c742d48123063e252c7cf84cb03e2037c1938c8122fd006600480350006001c1b68f45106e0294075899b05be0c74797905103e2066c23b808911cd002600380091e8a16ac008c1231295002600381290576002404e802d21d61852004c12901be002400380031b8616a4091817d035a046c00e81ae8013001c22582bb00120b5c16f8b6901d60db405840098006001c6e180090b5620dc091817d01be046c6a481ae8013037c094800920de11da004c2bb005a0ff406f81ad0006001c6e1817d184e352422184410d320c3416b82df229e0444029834a800f000c00380b906ae0d546e0886b024e06b401680df160a309c1fe841d1bba14ec004858502520aec19c8f0d003242540c68011095e35241cb86e10b82111c7bc81ef250e020c1294019a1d6002a008cd05028e005c00c88728013001c0d68003005a370429d80b508ce2c846ee8127184e002415d814301ce24b4650897e8013000c0038dc10c6600b2003c17d000e0e945908009002205040d6802d00d61852004c0dd000e02d40be83230c0e00241b68f450b56049c0028b05035a060c09c846719ee310c13f80ab06a1002606e82bb000e0e9401040078b0a2c84003817d005a037c09483fd0576002411980a517f2309c8378190801304a415d802d07fa011c0d3400782fa161497f80a50cde0a547258309243e1614613817b25560d2c02a918a80033d140008f1d000e0db431c80050b5a202c7d28eb3012e180413e8036800f001c7a29284800f00ac20d8c39008200042d68695008a208c6a88f1d063a3d141b08007159e2b34562859b0bda29d42d98747022e1cea003c0010b5a1a5402092df074a01146a8831d00560ff421280a71046013c0048007021231142ca8d791aea1cf43a2873f0df21e5438686fd00e607ec02890c31f663cb47be843b087212643728f7b13da4b745c58e9709f62e3a028cb8302163032027cc3306c2029c0278c451af246441d8873d03f61be437b80511e5a023c0a987368083000496f80451aa23c742d6836d005610947a280051016008c04b8dc100e100066248f4506da00040028eb3036e06ac01b8d110182202a01bcd530056106c0208238800300ac20d8425008a3d1401b884f19da2e3c1448097000209cc12e819518fa0194433814b1962336c057826b22f100de015841b07fa10940228f45006e27445c48b930512025c000827104e609740ca8b4916d6219c0a58cb1015e09ac143917919ee2e2c27d840508ba16d45ab855304323c1a01bc02b08360ff40228f45092a2fec16588410e7a1d0c3ca87ff0152447c01b8cd5012233c201bc49505e600dc16588410e8a1c8c04287c90e7a1e5412a80610c121974072819505120d8c1ef8bec81cb356c8fa85388153211461f409185e6159c34583890dca1abc2b5865f18221d748a7862707b901f603e823a804702a4011831d028a05f2011c0a9074a008c04883fd1d66070c0be82c710164bfc6a992aa8123008c75981c3008602a40484023804600ac05480e5230a240c14e91c1101503961d292f8804705f476b826501520e941fe80e507a636d42e68235155e04340138b5f07fa2d8c20f825d0046305c9508a7b10ad008e24b8023009e30da086cbb5185e0d7461a40e582fa02a41e381448153000c7a280b5005a10841e98429006237c410280dd19fa0b6c2358701000637042e6802681170bcc5318a7918e606ea03ec25113c231cc4e54075a4de136c3c3406d80260482035cc6f01ca3c2a013c1bb05e6283c7f48a628017) (ReplayFast.packedGroup 6 0x25404ec33f00fd025603e808f050a0d5c1aa808b03d6024417786e10d7608b402e82350126033414b80550646009410e80c706c60fdc6328095013a000c2d7830f0a8e026204ed03505e6268413787570ed60c144fa4095812a40d400e8aa4812b000c2d7830f003a4aba048c0551dda214419f836322b1022e03e808f06aa0d5c02a8285011607bc176885124ad022e03e808f06aa42e41ab8055050a08d405381e9012a06c413383f70326031c04e809110d614ec28589250b5e1f941a282ef072a1b8431a8aa5011502760d880c7012a0fdc01280998856370400140918a220b62047c2db207e00da012c0250eb6023c3ad9224811f108454040258eb600940638090804b009404786d9059e475c349408f811e08cc012831d0132028c15140998142023c11980250eb6027404c82fb096a070c65881bd014a0abc05885ff015202ce4cd805081630c7401692fd06820aec058805117b209545ce92a12136404a058c0e109be02a6479844e814b023c01280a3867e1a4a050c08f005a1d6c0e48e2c811f00b43ad880a804b027411a8099018a010c06382fb242a1d6c0358025037a028416782af0546021404786d5006e474c16d8f3d24c6414c7d440a1813a0264062804300d6031c19f8072811f0264062804305f60094047409d8eb602460168e2c811f0aec81f82b51d862982042c0b3006e319481f405180a2248203fc07d00e501c6038807d808200dc80c807d02321a4c689407da02a0106759804300aa082419f902b259a06ac09d86d70daa000c142807d03da024c1b78291100a10dc02e80791ede01042c085730cf60f3c26784f3019501f6798813b0356071402181ef00fa0a44014826b1a22133c279842f00f22b2203ec003038a02dc04c80fb17c901ee004812e80ab008419c805506760d8c6b9405580aa008419c80739e1600da029c05309e5015601083390d25008602a8285030a035c36a831f1f8e1b5c0808073012e06a40ad82ab006e3a6c060802080e701540c280d70daa0c7c1428fc70b0215c42bc925f1b86000c080820923d601cc02a8285030a035c36a831f1f8e3e540354073838a010c0508fa5210a0c6c10c842a80ab3acc03582851b86000c02a87a3101501c6349806b85920b7c01b40659292262443c822280ab370c142834d063a04540308fc700aa08e474d86d70dd21ada030c003101501561a68fc7047215e474d912b0461014e1f1838b0066416c916844908c2118c17080db14da4412028c21307fa00b43068c468083070c16b4037800e0104029803700a226ec6ee8f0513ca094411d89010dca07ec14282c10706265a029c03700a226ec6ee8693058233d2020c9d5000e00dc02889bb1b8227941288901028608ec4a980530262002c5c99203058214ec020405384a207d402889bb13ca0a144cb80ab146e208472e405193aa014448089e500aa1dd4393805303ee254a028c053028624044f2825103be1f040b2816302a6014401b8b8d09de276202ac23b0c320942029c03700a2014c4f2881f1202276426489d480a7272c01b8251040208ec48086ed00a627242a08e531211014e11d80f504a101464f28251001610f44804037806e08ea027c2031d1a4242023c00311ed00de03089e1006e270c12882030dd6240402880f909ce39dc130916d008e265a01bc9e104a2080c375804f1b7a39dc4cb87d90ef61f4c38c89d500c2240426e803713ba014c4e580771dae27641c284530941014e12892a30ea2011a01bc25100c2447401b805313c2000c02a404f93aa0944030911d006e278410186eb00a6000c42a8901009e137473b899700ab385c4e5807d023e029c1ec805480c32784128820300c2206443c92a9132e272c6418e1710a9018603089e104a2080c3758dbd1cee27940328991050a1cca030c9e104a236f470186270c421b3c36882030dd639dc030806b0dd6265c4e589c91c2e01dc76b80e913ba27641c2844d094e0f640ed850480d727841288e030c4e080c3758dbd1cee265c4e58077112901864f0806104a10196272845e80c31bac6de8e031c0202b469987cd0f9e1b3c31386250c463b343de879f03ba033c068802f082610541db859300ca140c1f080610f3901961b0806507c222343ca87030efe1ce422c837280cb116c3bf837308ae11546a640618e8e469202ac53f030e01940e9403792a62784055805513ba224429489bb206600da02ac06113c202ac37583e300aa26c43268523033a06cc4ea405593c20cbc02a8d9e80c3278405586eb1396035476680558a662752029c9e10646014c0ca823b04a20d146cf85230a6a14a44ee8e150c9a272c1ec8c1a80a708ec12889e10dd6018402a805306aa0c8c0018953067626c414289970c52034c1838e491cee20d44ee80a70aaa27240c3852307c601940e6406193c2080c128405584a201544a989cb13c208ec37582030c4e035441a8061014e01ac16084e922dd01ae4f0818700a60d54001853f039a01941ec8819023d019628d8c9d0865018611d80530676278410189b11c9200da02ac0530646015411d89cb00ca01844ee406593c21bac10187d510aa1552030c0d50c4e278437582030eda1fdc772864b108e26c4305860902fe1af47158d810fc6096433285b100fa057c39b856d0d62127417286a080ab0cec4a940538646))) (q (q (ReplayFast.packedGroup 6 0xab200dc017003a42c42778011078e0c740128047000e0a141ab83550036050c80683390131006e003808f012a006a012c285026200440038eb300aa3cc44e8401f91c609040f0887911d50046008801f00c1004600e833b004a009c0088249048e0b7414a8238804f0cfc19d802506ae08242868037003a00241428079048e0bf481f40259502007e1428027006e01f400e802500e2007c07f402780aa3cc4003833f1015009603e801d00f22b9403f401f801201e47854017801200b2005c0111882005c013800b000e007411c806900720ecc5054017804e001c7168027002e48a411b80110016001c3898ca4802f009416e831d052608dc008800b003a023c184824d001e005c00f82b92162473c5654027804a009c16e831d00762cc48168309011d00ee013831d004a007401d8045043209a4252803703863c2a01dc0270bfa08dc008800b003a00ec14181eb03ce325c395403b804e17f411b80250022002c13d872b0e42074402f4027804a03fc008800b157a004400584b5004e35240488089008a00941398097098215fc658402781fe0096008803b00b2018401e812f0106016c02b8263004a4a3c60c84bb2222133c0454025804a0044013805900c200f4041826307fa016c199800b000e03b4046825d058a018c66685d3013632f2031c059004e0044005803d004a001c109808309d6016c12e8ccc80b3002c0088027157a002c008802700764b7c003899f000e06e201dc027002200940038aff04ba23a2013c00711ee002c008823700b209cc18e806b00de0a4c0608063169a421410c872a8023001c006803b004e004418e82df1d660be40db84f51ace057452b880a804f00ec006801d19fa009c03d8079010a0b74343800724490216006802700f600b2013c01d050a00ec00680ff00f2072419e8cfd000208e404785cd05ba1a5c81685fd004d00ee006803b0022007407f8238807700dc01d800c80bb001c582825f2155004602c802d010a0274050838d010a017418b8061007a47ec0aa82730142021402e831500d619c41c6829504ea00440518ed71fee1b0c26384f70aba49d2051c4f71dae2092008cf1d052a001c69280a309ee156400840a3800e10aa050c085052a00741268581013a01741c689c705710276003833311ed026e5a08ba881331344716409581de041a031c27300c60a3a049c01d00f101be16b8d13006d0096005806f0049022e003849e80c706dc6b3806314ad009603a8025156e001c12e8ace804b022c01283230016299c1038a171c6a05e2045c02502fa022c76b4091800e31741b38e2d076e0ee4613800117dd01be49e806f02f1022e03a801d047215f4006801d00ea01e467e8c492316062203ac075010b03fc006407580160074030833300d6017403a812f24a6098c26a838d0ce20ae40c28b0b09b101d6620806124a6016c11b800b000243aa036c0071622097c6364061800e23da012c2850016009403089a7001605e4069806d15161bac63b406d926a136443c4061844e055c11f80d304f231dc109402580c2081c0ec802500aa2c12030c6f30016035c030893d134e05e44fd823d00de07ec13640618de6035c0ab8213047e030c12d81fb047a018442f825680c31bcc06b825b047e08f40618211000e37440fc82d1155a370c379833f01ae00dc05d838d007e3fd4602403f831e317a016c01d047100964d3898f13f639440bc401d800e007433f806d007e022c047401d804a00b400e92a716420094036802d805a0074138803f02fa370c03a80370d26065a012c025003a022c0308084811700b4138817d1b8601d45bc4085803a02f43f78aee80c32c84953402580c20094042803f805a09c401f8dc302f9021600e8b2109c62bba030c02500d600fc00e92a6807f01d418485fb1fe10096411805d006e01d401f808f04660c74590801d004a365c030407584e205f419c85fa80c32b4c00e80c9069e01d4592403f80ba00dc0c0803f02fa0ce42fd8136807f0604030402d81160214138817d0bf60cec19c8309006e00b48978d3f104500b6016808b010a09c40be85fb0612105c19c803706ae00942268df91d3600fa045c01d008d00b6001801d11ee00b4042c00300db0074716402d84e22e04734853102fa0b9c13b835701364a3200ec01d00da01541ab8355005a17ec912402d80063a3c016406d800e05f4030c2712449007600e8055204200746e1806080bb0b5415e8036803b0074590817d04e2202a00ec01d00d601f40be8271046608d415182a11d6601ac0db8d4b011600b4405401d846608d4012805d02fa0b3c15082af054608a4138801d03860724658808f023a021436a806d0002022c016808f0c0a16bc87e87010816293a045c0bf016e00a2036c06d0122297c045409180da0db40228029016e01445ec825518be2d7c62e8c410382179200eccfd011e01740be827104520b3c11a8025068e0d0c63c82a9003a21ac20c8090803b023c02e834706860aa463c802502fa09c41578233046a024c7a280010039024e0be8271045208d41678025000e024630285af042900761b1808f0116297c23e8045003a45dc057408b86ce2d7c4138c5d1882059c0e3405d846a0094142807d00aa0d5c1aa808f011607ac0f6805d0126024404a8635013a031c1fb809910d616bc1ca8344812b) (ReplayFast.packedGroup 5 0x364c1a54023804a16140138c271ef2404c01187f2804f00dc00a801b001638b419c835501e20172012c0150059008e6cb92670055005e596825f16e9005600a8074802701ac147880a800b036c11c400380460db418e8017006e000c00280488007000c18e836d002e00dc10c8b05078e3c5411a8023004e004c1de85cd133601ac02881e104260a2c19186e5004a124c76b804b02260a6c1ec87f908621dec29191bf1fce241a012c08f00d60ce4496871708e1008e00183c7004e0ef418e8023004a01ac047833f009a03f2012c02300060f1c11a801300fa0092011c02900060f1c11a831d0026008c012402980060ef424983c71e2a08d418e80270026169c1b6806b011e02cc1bc8017004600dc19e87170f32133c19b8245075d009e00183c700260ef42d38f150a9e0c7401391112492014479b8dff152e023c12f914f037d009e00183c71b7208d418e801300462d54012c0f311ed000e0128003063a008c7ef4025804a36e400d402589ee00c4914807301ee00c4914806b001605f417386f318423704207853b0531008e1b68219006e005e00b82c6803f000400d80110285006e005817c802f0014785400982fa002c000c00102fa002400b83c1078e0c7476b802300361c4c0038db502fa099400e810d1f69006e003875e8003009c00f82850022007400483a51b860d1415d80790036000475980c71e620ff40038f791496009200dc01d003e370c0048027002201e4108828500362a0412389631bc2256c80682f1011d009e00f801100aa370c19c80370d26050c003809f1c59009601f92aa803f13cc00dc011098613bc00d801f004a25e44c3802700520a144a1402984961b9441d816103e6007431480d3216225540a8869f101e05243b1821f0fc2190c340810f060617ac333860b053d009e2e68016804b130c00884ef0036007c00e8009074a0094013821702e600bc2e6802912e633e4142822a805f085c0b9838b0932007400483a5098600bc0148973018e02b467c8b2b21a62bb2017c173042e001c1f78077045604dc027402789860e9400884ef0036007c01281f3003a00243758027039605a4142820f12be25cc02981990a4a0e443e888090052173496790bb02e100a61c5905b0066019c5ac83d306ee0de410a83f108ca00a2013c4c3074a0044277801b003e009403b8064804b07cc142802521921f343d08027128221e40a74027827e21e44a38499003a21e421f90d30ece42c449f402580ca05ca00fc285003d006e27784c3003624b449b81e10156084c43c86eb0a66038c0ce8d3d01a2033c017812d074a0a1441586fa803713bc261801b050a)) (q (ReplayFast.packedGroup 4 0x405c0354001804a0c74007800b0bbe178c004800f00160b7c08c801d0576005400b8013027a0004154824300090006007800b00020e94003800901023cf42c08011205a202a009c007002623da00bc009001e002c1d2800105be007415d82a503fe1d040088103008606dc0d582f9010d0046003801902d6404a007c00f023200240088017003e0ac401a817d004223da00bc00f00221d3c00480150576005c0be804101722a546da821b0e8a1e1400a883314aa11448308019997e01b200bc00902fa370c00084f68023003c0048011003e00d40be807d11ed0046012800f001200440be8041017223da008c17d1b861ca2007c00900d60054049400980120b3480c8fef001e004416683091fc20932008c009059a007c01b80d91c59002600a80930032002400b8007002200dc3968b5f0596209a008c0071b6a005414082bb04361d143c28c2706e23bd41fe829d14bd002600b8019184e0094004805500020044063836305260ff490382b68033009411a8c27002e006402a801b00fe0aec19f834b07fa031a00dc717154900661d2801a802f001c6138019074a0054000801700562a6c01f8c41003a097c4b784ed15d1006601182bb02522d7c01f82cb0031008e0038023184e009c01481590057005c809402996ee0d2a013c015045e) (ReplayFast.packedGroup 1 0x1501260034000806f19fa023a000c00100060092000c001000e009418e800911ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27327 : (runProg 6 (evenMask 217) (s27327,get4 s27327 0) p27327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h124 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u18 := (R (R (R (R (R Z7231 u28 28) u40 40) u82 82) u92 92) u104 104)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z5718 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),Z1930,Z1930⟩,(R u113 Z2744 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z4692 u62 62) u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1171,(R Z5858 u124 124),Z1171,Z1171⟩,⟨Z2145,(R (R Z7716 u40 40) u104 104),Z2145,Z2145⟩,Z2981⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4978 u62 62) u76 76) u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1456,(R (R Z6964 u40 40) u104 104),Z1456,Z1456⟩,⟨Z2312,Z7841,Z2312,Z2312⟩,Z3325⟩,⟨⟨(R u79 Z645 79),Z5183,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1762 u106 106),Z7136,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2534 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z5757,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1960,(R (R Z7641 u28 28) u92 92),Z1960,Z1960⟩,Z2806⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4750 u62 62) u76 76) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,Z6742,Z1262,Z1262⟩,⟨(R Z2210 u47 47),(R (R Z7750 u40 40) u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3042⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5028 u62 62) u76 76) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1499 u95 95),Z6996,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2347 u111 111),Z3417⟩,⟨⟨Z691,(R (R (R Z5493 u62 62) u106 106) u126 126),Z691,Z691⟩,⟨Z1815,Z7164,Z1815,Z1815⟩,(R u49 (R u18 Z2551 18) 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4366 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,(R Z5786 u124 124),Z1063,Z1063⟩,⟨Z2015,(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),Z2015,Z2015⟩,Z2859⟩,⟨⟨(R Z294 u86 86),Z4823,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1297 18),Z6843,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2241 u111 111),Z7768,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5094,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1548 u86 86) u126 126),Z7030,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,Z2389,Z3491⟩,⟨⟨Z713,Z5547,Z713,Z713⟩,⟨Z1852,(R (R Z7363 u40 40) u104 104),Z1852,Z1852⟩,(R u113 Z2632 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4552 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1096 22),(R (R Z5821 u106 106) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2121,Z7688,Z2121,Z2121⟩,(R u49 Z2920 49)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4903 u62 62) u124 124) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,Z6895,Z1341,Z1341⟩,⟨Z2257,(R (R Z7822 u40 40) u104 104),Z2257,Z2257⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z562 u76 76),(R Z5146 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7112 u28 28) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2502 u104 104) u111 111),Z3561⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5583 u62 62) u126 126),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1897,(R (R Z7437 u40 40) u104 104),Z1897,Z1897⟩,(R u84 Z2686 84),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z5733 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1934,(R (R Z7581 u40 40) u104 104),Z1934,Z1934⟩,(R u22 Z2757 22)⟩,⟨⟨(R u1 Z200 1),(R Z4716 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5870 u62 62) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2149,Z7724,Z2149,Z2149⟩,Z2989⟩,⟨⟨Z406,(R (R Z5010 u76 76) u124 124),Z406,Z406⟩,⟨Z1478,(R (R Z6978 u28 28) u92 92),Z1478,Z1478⟩,⟨Z2327,Z7848,Z2327,Z2327⟩,Z3352⟩,⟨⟨(R u79 Z656 79),(R (R Z5189 u62 62) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1789,(R (R Z7145 u40 40) u104 104),Z1789,Z1789⟩,(R u113 Z2538 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4048 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R (R Z5767 u62 62) u126 126),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1970,(R (R Z7646 u28 28) u92 92),Z1970,Z1970⟩,(R u63 Z2815 63)⟩,⟨⟨(R u22 Z250 22),Z4758,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1268,(R (R Z6781 u28 28) u92 92),Z1268,Z1268⟩,⟨Z2217,Z7754,Z2217,Z2217⟩,(R u127 Z3062 127)⟩,⟨⟨Z459,(R (R Z5039 u76 76) u106 106),Z459,Z459⟩,⟨Z1503,(R (R Z7002 u40 40) u104 104),Z1503,Z1503⟩,Z2352,Z3437⟩,⟨⟨Z695,(R Z5514 u106 106),Z695,Z695⟩,⟨Z1821,Z7170,Z1821,Z1821⟩,(R u113 Z2572 113),Z3688⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4442 u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1071 u86 86),(R Z5797 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R Z298 u86 86),(R Z4861 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1307,(R (R Z6864 u40 40) u104 104),Z1307,Z1307⟩,⟨Z2245,(R (R Z7780 u40 40) u104 104),Z2245,Z2245⟩,(R Z3175 u126 126)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5101 u62 62) u126 126),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1606,(R (R Z7061 u40 40) u104 104),Z1606,Z1606⟩,(R Z2398 u126 126),Z3498⟩,⟨⟨Z717,(R (R Z5558 u62 62) u126 126),Z717,Z717⟩,⟨Z1859,(R (R Z7381 u40 40) u104 104),Z1859,Z1859⟩,(R u113 Z2636 113),Z3747⟩⟩,⟨⟨⟨Z141,(R (R Z4618 u62 62) u126 126),Z141,Z141⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5839 u106 106),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2131 u106 106),Z7693,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u79 Z346 79),(R Z4913 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z6920 u28 28) u92 92),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2261,(R (R Z7826 u40 40) u104 104),Z2261,Z2261⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z586 u28 28),Z5153,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2515 49),Z3589⟩,⟨⟨(R u79 Z747 79),(R Z5632 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1905,Z7451,Z1905,Z1905⟩,Z2700,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z5748 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1944,(R (R Z7616 u40 40) u104 104),Z1944,Z1944⟩,Z2782⟩,⟨⟨(R u1 Z213 1),(R (R Z4728 u62 62) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6716,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2153,Z7728,Z2153,Z2153⟩,(R (R Z3013 u124 124) u126 126)⟩,⟨⟨(R u1 Z424 1),(R Z5015 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1482,Z6982,Z1482,Z1482⟩,Z2331,Z3375⟩,⟨⟨(R u79 Z660 79),Z5421,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,(R (R Z7155 u40 40) u104 104),Z1799,Z1799⟩,(R u49 Z2543 49),Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4100 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5772 u106 106) u124 124),Z969,Z969⟩,⟨(R Z1974 u104 104),(R (R Z7651 u28 28) u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z2840 127)⟩,⟨⟨Z269,Z4764,Z269,Z269⟩,⟨Z1282,(R (R Z6827 u28 28) u92 92),Z1282,Z1282⟩,⟨Z2224,Z7758,Z2224,Z2224⟩,Z3079⟩,⟨⟨Z472,(R (R Z5045 u76 76) u124 124),Z472,Z472⟩,⟨(R u22 Z1511 22),(R (R Z7017 u40 40) u104 104),(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2359,Z3456⟩,⟨⟨Z705,(R (R Z5531 u62 62) u126 126),Z705,Z705⟩,⟨Z1828,(R (R Z7332 u28 28) u92 92),Z1828,Z1828⟩,(R u49 Z2596 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4482,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z5803,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z2029 u111 111),(R (R Z7677 u28 28) u92 92),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u88 Z2889 88)⟩,⟨⟨(R u15 Z305 15),(R Z4869 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1324,(R (R Z6868 u40 40) u104 104),Z1324,Z1324⟩,⟨Z2249,(R (R Z7798 u40 40) u104 104),Z2249,Z2249⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z518 15),Z5112,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7075 u40 40) u104 104),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R (R Z2475 u40 40) u47 47),Z3527⟩,⟨⟨Z721,(R Z5568 u106 106),Z721,Z721⟩,⟨(R Z1866 u104 104),(R (R Z7416 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2658,Z3760⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4646 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1156 88),(R (R Z5845 u106 106) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2137,(R (R Z7698 u40 40) u104 104),Z2137,Z2137⟩,(R u113 Z2947 113)⟩,⟨⟨Z364,(R (R (R Z4920 u62 62) u76 76) u126 126),Z364,Z364⟩,⟨Z1383,Z6936,Z1383,Z1383⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7830 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z591 u28 28),Z5160,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1735,Z7127,Z1735,Z1735⟩,(R u113 Z2526 113),Z3613⟩,⟨⟨Z758,(R Z5670 u124 124),Z758,Z758⟩,⟨Z1913,(R (R Z7470 u40 40) u104 104),Z1913,Z1913⟩,(R u49 Z2719 49),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5753,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),Z1956,Z1956⟩,(R Z2802 u86 86)⟩,⟨⟨(R u65 Z227 65),(R Z4743 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,Z6729,Z1236,Z1236⟩,⟨Z2189,(R (R Z7734 u40 40) u104 104),Z2189,Z2189⟩,(R (R (R Z3017 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5022 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u95 95),Z6989,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R Z2342 u111 111),Z3395⟩,⟨⟨Z686,Z5456,Z686,Z686⟩,⟨Z1810,Z7159,Z1810,Z1810⟩,(R u49 Z2547 49),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4120 u62 62) u76 76) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z5778 u62 62) u126 126),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1989,(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),Z1989,Z1989⟩,(R u127 Z2849 127)⟩,⟨⟨Z284,Z4816,Z284,Z284⟩,⟨Z1287,Z6837,Z1287,Z1287⟩,⟨(R Z2236 u111 111),Z7764,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3096 u28 28)⟩,⟨⟨Z484,(R (R Z5054 u76 76) u124 124),Z484,Z484⟩,⟨Z1527,(R (R Z7021 u40 40) u104 104),Z1527,Z1527⟩,(R Z2373 u62 62),Z3465⟩,⟨⟨Z709,Z5539,Z709,Z709⟩,⟨Z1838,Z7349,Z1838,Z1838⟩,(R u113 Z2621 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4512 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),(R (R Z5813 u62 62) u126 126),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2093,(R (R Z7683 u28 28) u92 92),Z2093,Z2093⟩,(R u88 Z2903 88)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4888 u62 62) u106 106) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1337 u92 92),(R (R Z6889 u28 28) u92 92),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2253,(R (R Z7818 u40 40) u104 104),Z2253,Z2253⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z551 79),(R Z5136 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1652 88),Z7102,(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2492,Z3539⟩,⟨⟨(R u15 Z728 15),(R (R Z5576 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R (R Z7429 u28 28) u92 92),Z1871,Z1871⟩,(R Z2671 u20 20),Z3764⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4668 u106 106) u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 Z1162 88),(R (R (R Z5849 u62 62) u106 106) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,(R (R Z7712 u40 40) u104 104),Z2141,Z2141⟩,(R u113 Z2956 113)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4972 u76 76) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6943,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2295,Z7835,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R u15 Z630 15),(R Z5174 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1751,Z7132,Z1751,Z1751⟩,(R u113 Z2530 113),Z3618⟩,⟨⟨(R u15 Z762 15),(R Z5705 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,Z7481,Z1922,Z1922⟩,(R u113 Z2733 113),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z5720,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,(R (R Z7574 u28 28) u92 92),Z1931,Z1931⟩,(R u113 Z2745 113)⟩,⟨⟨(R Z189 u76 76),(R (R Z4706 u62 62) u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1181 u95 95),(R (R Z5865 u62 62) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2146,Z7718,Z2146,Z2146⟩,(R Z2986 u62 62)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5001 u62 62) u76 76) u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1466,(R (R Z6972 u28 28) u92 92),Z1466,Z1466⟩,⟨(R Z2318 u47 47),Z7842,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3326⟩,⟨⟨(R u79 Z646 79),(R (R Z5186 u62 62) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1763 u106 106),(R (R Z7138 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2535 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3971 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5758,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1967,(R (R Z7642 u28 28) u92 92),Z1967,Z1967⟩,(R u63 Z2808 63)⟩,⟨⟨(R u65 Z239 65),Z4753,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,Z6743,Z1264,Z1264⟩,⟨(R Z2211 u47 47),(R (R Z7751 u40 40) u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5029 u76 76) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,Z6997,Z1500,Z1500⟩,Z2348,Z3418⟩,⟨⟨Z692,(R (R Z5505 u62 62) u126 126),Z692,Z692⟩,⟨Z1817,Z7165,Z1817,Z1817⟩,(R u113 Z2568 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4368 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R (R Z5787 u62 62) u126 126),Z1064,Z1064⟩,⟨Z2016,(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),Z2016,Z2016⟩,(R Z2880 u40 40)⟩,⟨⟨Z295,(R (R Z4825 u62 62) u126 126),Z295,Z295⟩,⟨Z1298,Z6847,Z1298,Z1298⟩,⟨Z2242,(R (R Z7777 u40 40) u104 104),Z2242,Z2242⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5098,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1550 u86 86) u126 126),Z7034,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,(R (R Z2395 u106 106) u126 126),Z3493⟩,⟨⟨Z714,(R (R Z5550 u62 62) u126 126),Z714,Z714⟩,⟨Z1853,(R (R Z7370 u40 40) u104 104),Z1853,Z1853⟩,(R u113 Z2633 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4554,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R (R Z5822 u62 62) u106 106) u126 126),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2122,(R (R Z7690 u40 40) u104 104),Z2122,Z2122⟩,(R u49 Z2921 49)⟩,⟨⟨(R u79 Z341 79),(R Z4906 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,Z6896,Z1355,Z1355⟩,⟨Z2258,(R (R Z7823 u40 40) u104 104),Z2258,Z2258⟩,Z3264⟩,⟨⟨Z567,(R (R Z5147 u62 62) u126 126),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7114 u28 28) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2504 u104 104) u111 111),Z3572⟩,⟨⟨(R u79 Z742 79),(R (R Z5585 u62 62) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1899,Z7439,Z1899,Z1899⟩,(R u84 Z2689 84),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3861,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z788 79),(R Z5734 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1941,Z7587,Z1941,Z1941⟩,(R u22 Z2766 22)⟩,⟨⟨(R u1 Z201 1),(R (R Z4718 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5871 u62 62) u124 124) u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2150,Z7725,Z2150,Z2150⟩,(R Z2990 u62 62)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5011 u62 62) u76 76) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,(R (R Z6979 u28 28) u92 92),Z1479,Z1479⟩,⟨Z2328,Z7851,Z2328,Z2328⟩,Z3353⟩,⟨⟨(R u79 Z657 79),(R Z5190 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R (R Z7152 u40 40) u104 104),Z1796,Z1796⟩,(R u113 Z2540 113),Z3644⟩⟩,⟨⟨⟨Z35,(R Z4063 u76 76),Z35,Z35⟩,⟨(R u84 Z951 84),(R Z5768 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1971 u104 104),(R (R Z7647 u28 28) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 Z2826 63)⟩,⟨⟨(R u22 Z261 22),Z4760,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1273,(R (R Z6786 u40 40) u104 104),Z1273,Z1273⟩,⟨Z2218,Z7755,Z2218,Z2218⟩,(R u127 Z3063 127)⟩,⟨⟨Z462,(R (R (R Z5040 u76 76) u106 106) u124 124),Z462,Z462⟩,⟨(R u22 Z1505 22),Z7006,(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2353,Z3439⟩,⟨⟨Z702,Z5521,Z702,Z702⟩,⟨Z1822,Z7171,Z1822,Z1822⟩,(R u113 Z2573 113),Z3697⟩⟩,⟨⟨⟨Z88,Z4446,Z88,Z88⟩,⟨(R Z1072 u86 86),(R Z5798 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7673 u28 28) u92 92),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R Z299 u86 86),Z4864,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u18 Z1308 18),(R (R Z6865 u40 40) u104 104),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2246,(R (R Z7781 u40 40) u104 104),Z2246,Z2246⟩,(R u63 Z3234 63)⟩,⟨⟨Z512,Z5104,Z512,Z512⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z7062,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,(R (R Z2399 u106 106) u126 126),Z3500⟩,⟨⟨Z718,(R (R Z5565 u62 62) u126 126),Z718,Z718⟩,⟨Z1860,(R (R Z7382 u40 40) u104 104),Z1860,Z1860⟩,Z2645,Z3756⟩⟩,⟨⟨⟨Z146,(R (R Z4620 u62 62) u126 126),Z146,Z146⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5841 u106 106) u124 124),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2133 u106 106),Z7694,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u113 Z2940 113)⟩,⟨⟨Z349,(R Z4917 u76 76),Z349,Z349⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z6925 u40 40) u104 104),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2262,(R (R Z7827 u40 40) u104 104),Z2262,Z2262⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z588 u28 28),(R Z5155 u124 124),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7121 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2518 49),Z3591⟩,⟨⟨(R u79 Z748 79),(R Z5656 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1906,(R (R Z7454 u40 40) u104 104),Z1906,Z1906⟩,(R u49 Z2705 49),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),(R (R Z5749 u62 62) u126 126),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1948 u40 40),(R (R Z7617 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2791⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4730 u62 62) u124 124) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6720,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2154,Z7729,Z2154,Z2154⟩,(R (R (R Z3014 u106 106) u124 124) u126 126)⟩,⟨⟨(R u1 Z426 1),(R Z5017 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1483,(R (R Z6985 u40 40) u104 104),Z1483,Z1483⟩,Z2338,Z3376⟩,⟨⟨Z669,(R Z5424 u106 106),Z669,Z669⟩,⟨Z1800,(R (R Z7156 u40 40) u104 104),Z1800,Z1800⟩,(R u49 Z2544 49),Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5773 u62 62) u106 106) u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1975,(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),Z1975,Z1975⟩,(R u127 Z2841 127)⟩,⟨⟨Z275,Z4765,Z275,Z275⟩,⟨Z1283,(R (R Z6828 u28 28) u92 92),Z1283,Z1283⟩,⟨Z2229,Z7759,Z2229,Z2229⟩,Z3082⟩,⟨⟨Z475,(R Z5051 u76 76),Z475,Z475⟩,⟨Z1512,(R (R Z7018 u40 40) u104 104),Z1512,Z1512⟩,Z2361,Z3458⟩,⟨⟨Z706,Z5532,Z706,Z706⟩,⟨Z1832,(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),Z1832,Z1832⟩,(R u49 Z2597 49),Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4498,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5805 u124 124),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2084,(R (R Z7678 u28 28) u92 92),Z2084,Z2084⟩,(R u88 Z2892 88)⟩,⟨⟨(R u15 Z308 15),(R Z4884 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1333,Z6873,Z1333,Z1333⟩,⟨Z2250,(R (R Z7799 u40 40) u104 104),Z2250,Z2250⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z5114 u62 62) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z7080,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,(R Z2477 u47 47),Z3531⟩,⟨⟨Z722,(R Z5569 u106 106),Z722,Z722⟩,⟨(R Z1867 u104 104),(R (R Z7423 u28 28) u92 92),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2664,Z3761⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4648 u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),(R (R (R Z5846 u62 62) u106 106) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,Z7700,Z2138,Z2138⟩,(R u113 Z2952 113)⟩,⟨⟨(R Z374 u24 24),(R Z4968 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1387,(R (R Z6939 u40 40) u104 104),Z1387,Z1387⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7831 u40 40) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u127 Z3300 127)⟩,⟨⟨Z618,(R (R Z5164 u62 62) u126 126),Z618,Z618⟩,⟨Z1736,Z7128,Z1736,Z1736⟩,(R u113 Z2527 113),Z3614⟩,⟨⟨(R u15 Z759 15),(R (R Z5671 u62 62) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1918,(R (R Z7471 u40 40) u104 104),Z1918,Z1918⟩,(R u113 Z2727 113),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5754 u106 106),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1957,(R (R Z7637 u28 28) u92 92),Z1957,Z1957⟩,(R (R Z2803 u86 86) u126 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z4744 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,(R (R Z6736 u28 28) u92 92),Z1239,Z1239⟩,⟨Z2191,(R (R Z7741 u40 40) u104 104),Z2191,Z2191⟩,Z3018⟩,⟨⟨(R u65 Z441 65),(R Z5023 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u95 95),Z6991,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R Z2343 u111 111),Z3397⟩,⟨⟨Z688,(R Z5471 u124 124),Z688,Z688⟩,⟨Z1812,Z7160,Z1812,Z1812⟩,(R u49 (R u18 Z2548 18) 49),Z3668⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4175,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R (R Z5782 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1990,(R (R Z7663 u28 28) u92 92),Z1990,Z1990⟩,(R u127 Z2850 127)⟩,⟨⟨Z286,Z4817,Z286,Z286⟩,⟨Z1288,Z6839,Z1288,Z1288⟩,⟨(R Z2237 u111 111),Z7765,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3124⟩,⟨⟨Z491,(R (R (R Z5055 u62 62) u76 76) u126 126),Z491,Z491⟩,⟨Z1529,Z7022,Z1529,Z1529⟩,Z2376,Z3467⟩,⟨⟨Z710,(R (R Z5541 u62 62) u126 126),Z710,Z710⟩,⟨Z1846,(R (R Z7355 u40 40) u104 104),Z1846,Z1846⟩,(R u113 Z2622 113),Z3725⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4538,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R (R (R Z5816 u62 62) u124 124) u126 126),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2102,(R (R Z7684 u28 28) u92 92),Z2102,Z2102⟩,(R Z2906 u104 104)⟩,⟨⟨(R u79 Z331 79),(R (R Z4897 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1338 u82 82) u92 92),Z6890,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2254,(R (R Z7819 u40 40) u104 104),Z2254,Z2254⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5137 u62 62) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1655 u92 92) u95 95),Z7106,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,Z2493,Z3542⟩,⟨⟨(R u15 Z731 15),Z5577,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,(R (R Z7431 u28 28) u92 92),Z1873,Z1873⟩,Z2679,Z3765⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z4670 u62 62) u106 106) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1165 88),(R (R Z5850 u106 106) u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2142,(R (R Z7713 u40 40) u104 104),Z2142,Z2142⟩,(R u113 Z2958 113)⟩,⟨⟨(R u88 Z382 88),(R Z4973 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6945,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2300,Z7836,Z2300,Z2300⟩,Z3319⟩,⟨⟨(R u15 Z631 15),(R Z5175 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1759 u106 106),Z7133,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2531 113),Z3619⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5707 u62 62) u124 124) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,Z7484,Z1923,Z1923⟩,(R u113 Z2738 113),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3855,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R (R Z5724 u62 62) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,(R (R Z7576 u28 28) u92 92),Z1932,Z1932⟩,Z2750⟩,⟨⟨Z194,(R (R Z4708 u62 62) u126 126),Z194,Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5867 u62 62) u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2147,Z7722,Z2147,Z2147⟩,(R Z2987 u62 62)⟩,⟨⟨(R u88 Z396 88),(R (R Z5005 u76 76) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1470 u31 31),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2319 u47 47),Z7845,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3327⟩,⟨⟨(R u79 Z647 79),Z5187,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z7140,Z1765,Z1765⟩,(R u113 Z2536 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z5759 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1968,(R (R Z7644 u28 28) u92 92),Z1968,Z1968⟩,(R u63 Z2811 63)⟩,⟨⟨Z244,Z4754,Z244,Z244⟩,⟨Z1265,Z6747,Z1265,Z1265⟩,⟨(R Z2212 u47 47),(R (R Z7752 u40 40) u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5036 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,Z6999,Z1501,Z1501⟩,Z2349,Z3420⟩,⟨⟨Z693,(R Z5506 u124 124),Z693,Z693⟩,⟨Z1818,Z7166,Z1818,Z1818⟩,(R u113 Z2569 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4418 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R (R (R Z5788 u62 62) u124 124) u126 126),Z1065,Z1065⟩,⟨Z2019,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),Z2019,Z2019⟩,(R Z2881 u24 24)⟩,⟨⟨(R Z296 u86 86),Z4850,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u18 Z1305 18),(R (R Z6849 u40 40) u104 104),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2243,(R (R Z7778 u40 40) u104 104),Z2243,Z2243⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5099,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1551 u86 86) u126 126),Z7036,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,(R Z2396 u106 106),Z3495⟩,⟨⟨Z715,(R Z5552 u106 106),Z715,Z715⟩,⟨Z1854,(R (R Z7377 u40 40) u104 104),Z1854,Z1854⟩,(R u113 Z2634 113),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4587 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,(R Z5835 u124 124),Z1129,Z1129⟩,⟨Z2125,Z7691,Z2125,Z2125⟩,(R u49 Z2927 49)⟩,⟨⟨(R u79 Z343 79),(R Z4910 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,Z6899,Z1357,Z1357⟩,⟨Z2259,(R (R Z7824 u40 40) u104 104),Z2259,Z2259⟩,(R u63 Z3269 63)⟩,⟨⟨Z574,Z5148,Z574,Z574⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7116 u28 28) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2505 u104 104) u111 111),Z3575⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5586 u62 62) u124 124) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1900,Z7440,Z1900,Z1900⟩,(R u84 Z2692 84),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R (R Z5736 u106 106) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1942,(R (R Z7598 u40 40) u104 104),Z1942,Z1942⟩,(R u22 Z2769 22)⟩,⟨⟨(R u1 Z207 1),(R (R Z4720 u62 62) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2151,Z7726,Z2151,Z2151⟩,(R Z2991 u62 62)⟩,⟨⟨(R u1 Z415 1),(R Z5012 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1480,(R (R Z6980 u28 28) u92 92),Z1480,Z1480⟩,⟨Z2329,Z7852,Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u79 Z658 79),(R (R Z5191 u62 62) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,(R (R Z7153 u40 40) u104 104),Z1797,Z1797⟩,Z2541,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4096 u76 76) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z5769 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1972 u104 104),(R (R Z7648 u28 28) u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u127 Z2834 127)⟩,⟨⟨(R u22 Z263 22),(R Z4761 u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1274,Z6791,Z1274,Z1274⟩,⟨Z2219,Z7756,Z2219,Z2219⟩,(R Z3068 u124 124)⟩,⟨⟨Z466,(R (R (R (R Z5041 u62 62) u76 76) u106 106) u126 126),Z466,Z466⟩,⟨Z1506,(R (R Z7009 u40 40) u104 104),Z1506,Z1506⟩,Z2355,Z3452⟩,⟨⟨Z703,(R Z5525 u106 106),Z703,Z703⟩,⟨Z1826,Z7172,Z1826,Z1826⟩,(R u113 Z2575 113),Z3701⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4466 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R (R Z5800 u106 106) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7674 u28 28) u92 92),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨Z300,(R Z4866 u124 124),Z300,Z300⟩,⟨Z1320,(R (R Z6866 u40 40) u104 104),Z1320,Z1320⟩,⟨Z2247,Z7789,Z2247,Z2247⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z513 15),Z5105,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z7067,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,(R (R Z2400 u106 106) u126 126),Z3505⟩,⟨⟨Z719,(R Z5566 u106 106),Z719,Z719⟩,⟨Z1864,Z7387,Z1864,Z1864⟩,Z2647,Z3758⟩⟩,⟨⟨⟨Z152,Z4634,Z152,Z152⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5843 u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2134 u106 106),Z7695,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u113 Z2943 113)⟩,⟨⟨Z353,(R Z4918 u76 76),Z353,Z353⟩,⟨Z1381,Z6929,Z1381,Z1381⟩,⟨Z2264,(R (R Z7828 u40 40) u104 104),Z2264,Z2264⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z589 u28 28),(R (R Z5156 u62 62) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1712,Z7123,Z1712,Z1712⟩,(R u49 (R Z2524 u17 17) 49),Z3595⟩,⟨⟨(R u79 Z751 79),(R Z5661 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,(R (R Z7461 u40 40) u104 104),Z1907,Z1907⟩,(R u49 Z2706 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5751 u62 62) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1950 u40 40),Z7626,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2800 u126 126)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4732 u62 62) u124 124) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6721,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2155,Z7730,Z2155,Z2155⟩,(R (R Z3015 u106 106) u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5019 u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,Z6987,Z1490,Z1490⟩,Z2340,Z3392⟩,⟨⟨Z671,Z5427,Z671,Z671⟩,⟨Z1808,(R (R Z7157 u40 40) u104 104),Z1808,Z1808⟩,(R u49 (R u18 Z2545 18) 49),Z3661⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4116 u76 76) u124 124),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5775,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1976 u104 104),(R (R Z7658 u28 28) u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u127 Z2846 127)⟩,⟨⟨Z277,(R Z4766 u124 124),Z277,Z277⟩,⟨Z1285,Z6829,Z1285,Z1285⟩,⟨Z2230,Z7761,Z2230,Z2230⟩,Z3085⟩,⟨⟨Z478,(R (R Z5052 u76 76) u124 124),Z478,Z478⟩,⟨(R u22 Z1514 22),(R (R Z7019 u40 40) u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2363,Z3463⟩,⟨⟨Z707,(R Z5535 u106 106),Z707,Z707⟩,⟨Z1833,(R (R Z7341 u28 28) u92 92),Z1833,Z1833⟩,(R u49 Z2598 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4502,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5810 u62 62) u126 126),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2089,(R (R Z7680 u28 28) u92 92),Z2089,Z2089⟩,(R u88 Z2898 88)⟩,⟨⟨(R u15 Z309 15),(R Z4885 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z6877,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2251,(R (R Z7801 u40 40) u104 104),Z2251,Z2251⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z531 15),Z5123,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1646 88),Z7096,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R (R Z2478 u40 40) u47 47),Z3536⟩,⟨⟨Z723,(R (R (R Z5571 u62 62) u106 106) u126 126),Z723,Z723⟩,⟨(R Z1869 u104 104),(R (R Z7424 u28 28) u92 92),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2669 u20 20),Z3762⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4652 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1159 88),(R Z5847 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,Z7702,Z2139,Z2139⟩,(R u113 Z2953 113)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4969 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6940,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7832 u40 40) u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u15 Z621 15),(R Z5165 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R (R Z7130 u40 40) u104 104),Z1737,Z1737⟩,(R u113 Z2528 113),Z3616⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5692 u62 62) u106 106) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,(R (R Z7472 u40 40) u104 104),Z1919,Z1919⟩,(R u113 Z2731 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5755,Z917,Z917⟩,⟨Z1958,(R (R Z7638 u28 28) u92 92),Z1958,Z1958⟩,(R (R Z2804 u86 86) u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z4747 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),Z6738,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2197,(R (R Z7748 u40 40) u104 104),Z2197,Z2197⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z446 65),(R Z5025 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u95 95),(R (R Z6994 u40 40) u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R Z2344 u111 111),Z3399⟩,⟨⟨Z689,(R (R Z5472 u62 62) u126 126),Z689,Z689⟩,⟨Z1813,Z7162,Z1813,Z1813⟩,(R u49 Z2549 49),Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4186 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R Z5784 u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7665 u28 28) u92 92),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u127 Z2852 127)⟩,⟨⟨Z288,(R Z4819 u106 106),Z288,Z288⟩,⟨(R u18 Z1293 18),(R (R Z6841 u40 40) u104 104),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2238 u111 111),Z7766,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨Z502,(R (R (R (R Z5056 u62 62) u76 76) u124 124) u126 126),Z502,Z502⟩,⟨Z1532,Z7026,Z1532,Z1532⟩,Z2378,Z3488⟩,⟨⟨Z711,Z5543,Z711,Z711⟩,⟨Z1847,Z7356,Z1847,Z1847⟩,(R u113 Z2623 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5818 u106 106),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2107,(R (R Z7685 u28 28) u92 92),Z2107,Z2107⟩,Z2912⟩,⟨⟨(R u79 Z334 79),(R (R Z4900 u62 62) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1339 u82 82),Z6891,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2255,(R (R Z7820 u40 40) u104 104),Z2255,Z2255⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z556 79),(R Z5141 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7108 u28 28) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2499,Z3543⟩,⟨⟨(R u15 Z732 15),(R (R Z5580 u62 62) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1892,(R (R Z7432 u28 28) u92 92),Z1892,Z1892⟩,(R u84 Z2680 84),Z3769⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4672 u62 62) u106 106) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1167,(R (R (R Z5851 u62 62) u106 106) u126 126),Z1167,Z1167⟩,⟨Z2143,(R (R Z7714 u40 40) u104 104),Z2143,Z2143⟩,Z2961⟩,⟨⟨(R u88 Z385 88),(R Z4975 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1393 u95 95),(R (R Z6959 u28 28) u92 92),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2303,Z7838,Z2303,Z2303⟩,Z3320⟩,⟨⟨(R u15 Z632 15),(R (R Z5176 u106 106) u124 124),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1760 u106 106),Z7134,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2532 113),Z3620⟩,⟨⟨(R u15 Z764 15),Z5708,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1924,Z7486,Z1924,Z1924⟩,(R u113 Z2739 113),Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5731 u62 62) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1933,(R (R Z7577 u28 28) u92 92),Z1933,Z1933⟩,Z2753⟩,⟨⟨(R u1 Z199 1),Z4710,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5869 u124 124),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2148,Z7723,Z2148,Z2148⟩,(R Z2988 u62 62)⟩,⟨⟨(R Z401 u104 104),(R Z5008 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1471 u31 31),(R (R Z6977 u28 28) u92 92),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2326,Z7846,Z2326,Z2326⟩,Z3328⟩,⟨⟨(R u79 Z648 79),(R Z5188 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1788,Z7142,Z1788,Z1788⟩,(R u113 Z2537 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4046 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z949 84),(R (R Z5760 u62 62) u126 126),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1969,(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),Z1969,Z1969⟩,(R u63 Z2814 63)⟩,⟨⟨Z247,Z4755,Z247,Z247⟩,⟨Z1267,(R (R Z6772 u40 40) u104 104),Z1267,Z1267⟩,⟨(R Z2214 u47 47),(R (R Z7753 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3061 127)⟩,⟨⟨Z455,(R (R Z5038 u76 76) u106 106),Z455,Z455⟩,⟨(R u22 Z1502 22),Z7000,(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2350,Z3434⟩,⟨⟨Z694,(R (R (R Z5508 u62 62) u124 124) u126 126),Z694,Z694⟩,⟨Z1820,Z7169,Z1820,Z1820⟩,(R u113 Z2570 113),Z3686⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4419 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),(R Z5796 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2022,(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),Z2022,Z2022⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨(R Z297 u86 86),Z4859,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u18 Z1306 18),(R (R Z6863 u40 40) u104 104),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2244,(R (R Z7779 u40 40) u104 104),Z2244,Z2244⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z510 u106 106),(R Z5100 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1552 u86 86) u126 126),Z7058,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,(R (R Z2397 u106 106) u126 126),Z3496⟩,⟨⟨Z716,Z5555,Z716,Z716⟩,⟨Z1858,(R (R Z7379 u40 40) u104 104),Z1858,Z1858⟩,(R u113 Z2635 113),Z3745⟩⟩,⟨⟨⟨Z139,(R (R Z4588 u62 62) u126 126),Z139,Z139⟩,⟨Z1141,(R (R (R Z5837 u62 62) u124 124) u126 126),Z1141,Z1141⟩,⟨(R Z2130 u106 106),Z7692,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u49 Z2930 49)⟩,⟨⟨(R u79 Z344 79),(R Z4911 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,Z6900,Z1361,Z1361⟩,⟨Z2260,(R (R Z7825 u40 40) u104 104),Z2260,Z2260⟩,(R u63 Z3270 63)⟩,⟨⟨Z580,(R Z5150 u106 106),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7117 u28 28) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2511 49),Z3578⟩,⟨⟨(R u79 Z744 79),(R (R Z5616 u62 62) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1901,(R (R Z7446 u40 40) u104 104),Z1901,Z1901⟩,(R Z2694 u124 124),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5737 u62 62) u106 106) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,(R (R Z7612 u40 40) u104 104),Z1943,Z1943⟩,(R Z2774 u62 62)⟩,⟨⟨(R u1 Z212 1),(R (R Z4726 u62 62) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6713,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2152,Z7727,Z2152,Z2152⟩,(R (R (R Z3012 u106 106) u124 124) u126 126)⟩,⟨⟨(R u1 Z423 1),(R (R Z5014 u76 76) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1481,(R (R Z6981 u28 28) u92 92),Z1481,Z1481⟩,Z2330,Z3359⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5192 u62 62) u124 124) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R (R Z7154 u40 40) u104 104),Z1798,Z1798⟩,(R u49 Z2542 49),Z3647⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4098 u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u84 Z953 84),(R Z5770 u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1973 u104 104),(R (R Z7650 u28 28) u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u127 Z2837 127)⟩,⟨⟨(R u22 Z267 22),Z4763,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1280,(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),Z1280,Z1280⟩,⟨Z2223,Z7757,Z2223,Z2223⟩,Z3073⟩,⟨⟨Z471,(R Z5043 u76 76),Z471,Z471⟩,⟨(R u22 Z1508 22),(R (R Z7016 u40 40) u104 104),(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2357,Z3455⟩,⟨⟨Z704,Z5528,Z704,Z704⟩,⟨Z1827,(R (R Z7300 u40 40) u104 104),Z1827,Z1827⟩,(R Z2593 u82 82),Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4468 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R (R (R Z5801 u62 62) u106 106) u126 126),Z1075,Z1075⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7676 u28 28) u92 92),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z2886⟩,⟨⟨(R u15 Z302 15),(R (R Z4867 u62 62) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1321,(R (R Z6867 u40 40) u104 104),Z1321,Z1321⟩,⟨Z2248,(R (R Z7797 u40 40) u104 104),Z2248,Z2248⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z517 15),(R Z5108 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1629 u28 28) u31 31),(R (R Z7070 u28 28) u92 92),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,Z2454,Z3506⟩,⟨⟨Z720,(R Z5567 u106 106),Z720,Z720⟩,⟨(R Z1865 u104 104),(R (R Z7411 u28 28) u92 92),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2652,Z3759⟩⟩,⟨⟨⟨Z159,Z4638,Z159,Z159⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5844 u106 106),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2135,Z7696,Z2135,Z2135⟩,(R u113 Z2946 113)⟩,⟨⟨Z354,(R (R Z4919 u76 76) u124 124),Z354,Z354⟩,⟨Z1382,Z6935,Z1382,Z1382⟩,⟨Z2273,(R (R Z7829 u40 40) u104 104),Z2273,Z2273⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z590 u28 28),(R Z5158 u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1723,Z7124,Z1723,Z1723⟩,(R u113 Z2525 113),Z3596⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5662 u62 62) u126 126),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1912,(R (R Z7469 u40 40) u104 104),Z1912,Z1912⟩,(R u49 Z2707 49),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5752 u62 62) u124 124) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,(R (R Z7633 u28 28) u92 92),Z1955,Z1955⟩,(R (R Z2801 u86 86) u126 126)⟩,⟨⟨(R u65 Z226 65),(R Z4733 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R (R Z6724 u40 40) u104 104),Z1235,Z1235⟩,⟨Z2156,Z7732,Z2156,Z2156⟩,(R (R Z3016 u106 106) u126 126)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5020 u62 62) u76 76) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,Z6988,Z1491,Z1491⟩,Z2341,Z3393⟩,⟨⟨Z680,(R (R Z5430 u62 62) u126 126),Z680,Z680⟩,⟨Z1809,Z7158,Z1809,Z1809⟩,(R u49 Z2546 49),Z3663⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z4118 u62 62) u76 76) u126 126),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5777 u124 124),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1977,(R (R Z7659 u28 28) u92 92),Z1977,Z1977⟩,(R u127 Z2847 127)⟩,⟨⟨Z282,(R (R Z4767 u62 62) u126 126),Z282,Z282⟩,⟨Z1286,(R (R Z6832 u40 40) u104 104),Z1286,Z1286⟩,⟨Z2235,Z7762,Z2235,Z2235⟩,(R Z3094 u28 28)⟩,⟨⟨Z483,(R (R (R Z5053 u62 62) u76 76) u126 126),Z483,Z483⟩,⟨(R u22 Z1517 22),(R (R Z7020 u40 40) u104 104),(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2366,Z3464⟩,⟨⟨Z708,Z5538,Z708,Z708⟩,⟨Z1834,Z7343,Z1834,Z1834⟩,(R u49 Z2610 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4510 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1084 22),(R Z5812 u124 124),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2090,(R (R Z7681 u28 28) u92 92),Z2090,Z2090⟩,(R u88 Z2900 88)⟩,⟨⟨(R u15 Z320 15),(R (R Z4887 u106 106) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1336 u82 82) u92 92),Z6886,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2252,(R (R Z7802 u40 40) u104 104),Z2252,Z2252⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z550 79),Z5127,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1647 88),(R (R Z7100 u40 40) u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R (R Z2479 u40 40) u47 47),Z3538⟩,⟨⟨(R u15 Z727 15),Z5573,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1870 u104 104),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2670 u20 20),Z3763⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4660 u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5848 u106 106) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,(R (R Z7705 u40 40) u104 104),Z2140,Z2140⟩,(R u113 Z2955 113)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4970 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6941,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7833,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3317⟩,⟨⟨(R u15 Z622 15),(R Z5173 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1750,Z7131,Z1750,Z1750⟩,(R u113 Z2529 113),Z3617⟩,⟨⟨(R u15 Z761 15),(R (R Z5704 u62 62) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,(R (R Z7473 u40 40) u104 104),Z1920,Z1920⟩,(R u113 Z2732 113),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5756,Z935,Z935⟩,⟨Z1959,(R (R Z7640 u28 28) u92 92),Z1959,Z1959⟩,(R (R Z2805 u86 86) u126 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z4749 u76 76) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),(R (R Z6741 u40 40) u104 104),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2198,(R (R Z7749 u40 40) u104 104),Z2198,Z2198⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5027 u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u95 95),Z6995,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R Z2345 u111 111),Z3412⟩,⟨⟨Z690,Z5484,Z690,Z690⟩,⟨Z1814,Z7163,Z1814,Z1814⟩,(R u49 (R u18 Z2550 18) 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4188 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1027 22),(R (R Z5785 u62 62) u126 126),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z2855⟩,⟨⟨Z291,Z4822,Z291,Z291⟩,⟨(R u18 Z1296 18),Z6842,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2240 u111 111),Z7767,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z506 u76 76),Z5089,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1538,Z7029,Z1538,Z1538⟩,Z2383,Z3489⟩,⟨⟨Z712,(R Z5544 u106 106),Z712,Z712⟩,⟨Z1848,Z7361,Z1848,Z1848⟩,(R u113 Z2624 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4550 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5819 u106 106),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2108,(R (R Z7687 u28 28) u92 92),Z2108,Z2108⟩,(R u49 Z2917 49)⟩,⟨⟨(R u79 Z335 79),(R Z4901 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z6894 u40 40) u104 104),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2256,(R (R Z7821 u40 40) u104 104),Z2256,Z2256⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z557 79),Z5144,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2501 u104 104) u111 111),Z3553⟩,⟨⟨(R u15 Z735 15),Z5581,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R (R Z7433 u28 28) u92 92),Z1896,Z1896⟩,(R u84 Z2683 84),Z3771⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4688 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1168,(R (R (R (R Z5852 u62 62) u106 106) u124 124) u126 126),Z1168,Z1168⟩,⟨Z2144,(R (R Z7715 u40 40) u104 104),Z2144,Z2144⟩,Z2965⟩,⟨⟨Z390,(R Z4976 u76 76),Z390,Z390⟩,⟨Z1447,Z6960,Z1447,Z1447⟩,⟨Z2304,Z7839,Z2304,Z2304⟩,Z3324⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5177 u62 62) u106 106) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1761,Z7135,Z1761,Z1761⟩,(R u113 Z2533 113),Z3632⟩,⟨⟨(R u15 Z765 15),(R (R Z5716 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1929,(R (R Z7567 u28 28) u92 92),Z1929,Z1929⟩,(R u113 Z2743 113),Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27327 ok27327)
