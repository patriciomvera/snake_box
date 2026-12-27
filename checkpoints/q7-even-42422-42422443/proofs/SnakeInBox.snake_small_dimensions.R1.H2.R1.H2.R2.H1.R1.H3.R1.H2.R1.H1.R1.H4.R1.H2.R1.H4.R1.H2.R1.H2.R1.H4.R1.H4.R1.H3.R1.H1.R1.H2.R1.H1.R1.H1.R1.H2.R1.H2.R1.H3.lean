import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 8781541985277836836906) (lf 57349)) (node (lf 55528357437477) (lf 1135032463510175844) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044231) (lf 9298194933431208296488) (lf 127008023044231) (lf 127008023044231)) (node (lf 61029808365639) (lf 129751499767816) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 900812294652502150) (lf 3391829) (lf 8191327260602071187536) (lf 900812294652502150)) (node (lf 129204361732267) (lf 117659287601196) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007206549) (lf 9371981922920320254016) (lf 134705007206549) (lf 134705007206549)) (node (lf 1957999) (lf 8191120057635816423436) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 14228676692) (lf 14429642887) (lf 14429642887)) (node (lf 167130062749736) (lf 138553766936676) (lf 167130062749736) (lf 167130062749736)) (node (lf 9150593986187843240088) (lf 12013649934) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16980549813) (lf 140747018862606) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682645) (lf 1144021519279570988) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559533) (lf 7822284264148849655836) (lf 4362559533) (lf 4362559533)) (node (lf 70925010313305) (lf 1112511168247480408) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138711704186634616894) (lf 130852622024736) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597603) (lf 3293473) (lf 9445795908718429044778) (lf 1597603)) (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 8265096202707324796972) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498665) (lf 8560262102494514708488) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10604372102) (lf 3539297) (lf 8560289170271767347292) (lf 10604372102)) (node (lf 59926403964965) (lf 136351119769646) (lf 59926403964965) (lf 59926403964965)) (node (lf 122609976533143) (lf 9150548947436481200212) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040960233) (lf 8560181039900245147660) (lf 16040960233) (lf 16040960233))) (node (node (lf 119307817394327) (lf 900827138058944536) (lf 119307817394327) (lf 119307817394327)) (node (lf 1098977826827436180) (lf 7379454317788934766616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057693) (lf 1044933530578911264) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 9445453623052120358932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326807) (lf 1026927929504596020) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389042221) (lf 9372062967922403770396) (lf 8389042221) (lf 8389042221)) (node (lf 123710025179345) (lf 6272523563778688778248) (lf 123710025179345) (lf 123710025179345)) (node (lf 70927023808577) (lf 8707854082677108604960) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 140751448047696) (lf 1006706695)) (node (lf 11745419427) (lf 123155772080156) (lf 11745419427) (lf 11745419427)) (node (lf 1044953874766045320) (lf 8412616113201252728878) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638241481) (lf 6272532573176966791180) (lf 15638241481) (lf 15638241481))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95119165653132) (lf 116561118134336) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426882073) (lf 806222407751811080) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007699) (lf 9445777877827245113356) (lf 1007699) (lf 1007699))) (node (node (lf 7969822190145161576584) (lf 878300893987373086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564823) (lf 8265105198911463276568) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 1044933531249999914) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 130851816718356) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293661) (lf 1026927930309902400) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 8486285992607378423848) (lf 12953575583) (lf 12953575583)) (node (lf 8302034753247350751392) (lf 81372987424776) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17249050873) (lf 120957285662756) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3195197) (lf 129757942218856) (lf 1122313)) (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 9371810779537410097204) (lf 5839167571) (lf 5839167571)) (node (lf 15772442795) (lf 7674566187574735667212) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403384938639) (lf 123159530176596) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509721) (lf 9395658764) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 7969732108252646506510) (lf 2007157) (lf 2007157))) (node (node (lf 2214830101) (lf 1035935127954047016) (lf 2214830101) (lf 2214830101)) (node (lf 12416622761) (lf 9297915703657241051164) (lf 12416622761) (lf 12416622761)) (node (lf 1008928926708973726) (lf 15570722920) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768221) (lf 8781650059574266019860) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454617) (lf 1035944475614822484) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115624272032) (lf 9298023796645367906344) (lf 106115624272032) (lf 106115624272032)) (node (lf 13134604257418583777316) (lf 8191093033839028895752) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3211529) (lf 8707863092075386617892) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3293461) (lf 8117540263416377835562) (lf 286727)) (node (lf 88255274414894044227608610) (lf 1144040762276560998) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 9372080988917983051816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 7969885227341442498568) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1206988891270258692) (lf 3227993) (lf 8191345275000580702288) (lf 1206988891270258692)) (node (lf 837765199746654370) (lf 136350985551916) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1098999269653364884) (lf 8265096218100487585864) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 201219084509230) (lf 114358605185036) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 48930482233365) (lf 15436636262) (lf 48930482233365) (lf 48930482233365)) (node (lf 1532083) (lf 138555109113976) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1062947927880466446) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 8191345238716696985614) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 9150485866255372320796) (lf 3959857181) (lf 3959857181)) (node (lf 70925010313249) (lf 1112516666208354398) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358756543) (lf 8117459193125526880288) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 120959567364166) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 138548666662936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906183) (lf 9150593961442522431532) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738633) (lf 8560280116893024223240) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3539301) (lf 9445777922907221852254) (lf 1204243)) (node (lf 3020201997) (lf 105565196386356) (lf 3020201997) (lf 3020201997)) (node (lf 9076798002144061472918) (lf 9150612004428334268512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16040927441) (lf 9445669791436188024844) (lf 16040927441) (lf 16040927441))) (node (node (lf 119307817394325) (lf 1026927927625547800) (lf 119307817394325) (lf 119307817394325)) (node (lf 516135) (lf 8264916047727113371672) (lf 516135) (lf 516135)) (node (lf 12839492374438441811996) (lf 12013830180) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956283609) (lf 8117306064141126238228) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10671546511) (lf 878307492936286266) (lf 10671546511) (lf 10671546511)) (node (lf 11658900736126092673052) (lf 9371702681051725103134) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 141302345490593) (lf 8117197971152999383048) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 9445732852826087604256) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3260721) (lf 129756868477016) (lf 4764852231)) (node (lf 15503515783) (lf 138548935098396) (lf 15503515783) (lf 15503515783)) (node (lf 15705260226) (lf 9371900848231422787630) (lf 15705260226) (lf 15705260226)) (node (lf 16712016073) (lf 8190993956846249820172) (lf 16712016073) (lf 16712016073))) (node (node (lf 83418980840616371656237060) (lf 3252619) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 129753983254668) (lf 136352327729216) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526426865689) (lf 16577003528) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007251) (lf 8191020979543525720078) (lf 2007251) (lf 2007251))) (node (node (lf 14698143901) (lf 1035935127282958366) (lf 14698143901) (lf 14698143901)) (node (lf 2023575) (lf 7895918118056491204636) (lf 2023575) (lf 2023575)) (node (lf 1576329145255452758) (lf 13289021510) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17114816747) (lf 8191291198819703324692) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225564) (lf 1144021520621748288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 6862999535715749363752) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8781316786604770230280) (lf 6913040483) (lf 6913040483)) (node (lf 17249050817) (lf 130852890460196) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 140753327095916) (lf 9740205152082650513412)) (node (lf 828755251310133384) (lf 117659019165736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698602707) (lf 7822320312737077985344) (lf 14698602707) (lf 14698602707)) (node (lf 68726792429613) (lf 9445453618654073847820) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080579607) (lf 3178881) (lf 2080579607) (lf 2080579607)) (node (lf 1071952929991475342) (lf 125358687682646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709622493385) (lf 1112497969007476748) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121131061) (lf 7674611224670521081870) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394717) (lf 878297596391964716) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 8264916049926136627228) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 15973376110) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 8707601881097975398432) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008911880453079192) (lf 1026938375871692886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231119008) (lf 8412616109902717845544) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134706081112293) (lf 93467615510536) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326217) (lf 9445795905419894161444) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 8781623050071129653290) (lf 1204357)) (node (lf 125905692565667) (lf 85772107743256) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 6862999537914772619308) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11543879812) (lf 3277151) (lf 9445732879214366670928) (lf 11543879812)) (node (lf 1053944579064422562) (lf 102266258800686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 52232641372183) (lf 9371909869724328706120) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252200188107210772) (lf 878287699444989976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557072917) (lf 6641530511643681980440) (lf 3557072917) (lf 3557072917)) (node (lf 14967070931) (lf 806234503990509600) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 9445732842930482954254) (lf 974935) (lf 974935))) (node (node (lf 52228882882575) (lf 1116999921649516590) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389091357) (lf 9371909845535072895004) (lf 8389091357) (lf 8389091357)) (node (lf 70925010214945) (lf 1153049059969204328) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099733975230) (lf 9445669802431304302624) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3408169) (lf 130855172161606) (lf 2483200005)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 9372080991117006307372) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 8707863076682223829000) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 7315234829) (lf 105565599039546) (lf 7315234829) (lf 7315234829)) (node (lf 48934106603593) (lf 9298276029010826690656) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248919761) (lf 9445705820233207054348) (lf 17248919761) (lf 17248919761))) (node (node (lf 101715631349897) (lf 878300893853155356) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 8265006119719660945432) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 972875936809287716) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360920) (lf 9445498659048394145812) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122606218043535) (lf 1035935129162006586) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 6420241649148895789096) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 9445363544462503018504) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067261) (lf 93469494558756) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 127558113624156) (lf 10134560903)) (node (lf 2751766537) (lf 105563719991326) (lf 2751766537) (lf 2751766537)) (node (lf 893021) (lf 9150620984139798331438) (lf 893021) (lf 893021)) (node (lf 9150634525732254580904) (lf 7674512144379207122956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 1062947927477813256) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023603) (lf 6272613639069771235342) (lf 2023603) (lf 2023603))) (node (node (lf 14698373279) (lf 878297596123529256) (lf 14698373279) (lf 14698373279)) (node (lf 3825639465) (lf 6641584557038233780252) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 13959618640) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846119099) (lf 8707836061681529323540) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910173) (lf 1026930679290298440) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 9297969753449839362088) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 8117288043145546956808) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171569856) (lf 7969930278730879074340) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92919001325703) (lf 3260743) (lf 8191345269503022563398) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 136350717116456) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 15906726061) (lf 7969732107153134878732) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 4362461229) (lf 139652339056726) (lf 4362461229) (lf 4362461229)) (node (lf 119311307448473) (lf 1112511163147206668) (lf 119311307448473) (lf 119311307448473)) (node (lf 7852564565) (lf 108861181181966) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361933) (lf 900827139401121836) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 7822203199355556839452) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 936857586157355078) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975708) (lf 8560054950105794822176) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11208532131) (lf 1144031966183538774) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 8486511172588747358248) (lf 1859779) (lf 1859779)) (node (lf 1099008067021611234) (lf 8560054936911655288840) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260685) (lf 120957688315946) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 8781650071668893925418) (lf 1335431)) (node (lf 99517145063557) (lf 98966247473176) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 9297996777246626889772) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 8781587002582412951560) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 148436083138566) (lf 3375457) (lf 8560289168072744091736) (lf 148436083138566)) (node (lf 3020251149) (lf 117659421818926) (lf 3020251149) (lf 3020251149)) (node (lf 119311441748167) (lf 9150611991234194735176) (lf 119311441748167) (lf 119311441748167)) (node (lf 131407411994799) (lf 7674737324360576057356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954929301) (lf 878297595049787416) (lf 88520954929301) (lf 88520954929301)) (node (lf 828761849185206420) (lf 7895909108658213191704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2056411) (lf 1112503467907874848) (lf 2056411) (lf 2056411)) (node (lf 2023639) (lf 7674566191972782178324) (lf 2023639) (lf 2023639))) (node (node (lf 10805829775) (lf 900827139937992756) (lf 10805829775) (lf 10805829775)) (node (lf 4362444829) (lf 9150611967044938924060) (lf 4362444829) (lf 4362444829)) (node (lf 123710025212121) (lf 1153052358504087662) (lf 123710025212121) (lf 123710025212121)) (node (lf 70927023841401) (lf 8781623044573571514400) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 122059750096976) (lf 10000375941)) (node (lf 11342766243) (lf 105563585773596) (lf 11342766243) (lf 11342766243)) (node (lf 972891882211819656) (lf 7084387489496965791790) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16712016103) (lf 8781713103371979554824) (lf 16712016103) (lf 16712016103))) (node (node (lf 29138736029715) (lf 3162479) (lf 29138736029715) (lf 29138736029715)) (node (lf 95119232770189) (lf 136351925076026) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 9372063008604333998182) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753462198480) (lf 8707863078881247084556) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 6789122479188201341064) (lf 1144021518205829148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 9150485864056349065240) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520860) (lf 1071955128611618852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302006923448) (lf 120956211920916) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 53328528793625) (lf 900827140743299136) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 9371720700947792756776) (lf 8523341871) (lf 8523341871)) (node (lf 123709622460577) (lf 7969633025762309292040) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358969537) (lf 8707628904894762926116) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 127558247841886) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 138549069316126) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6510223433) (lf 7822284277342989189172) (lf 6510223433) (lf 6510223433)) (node (lf 15906726059) (lf 8781316788803793485836) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384971431) (lf 136352864600136) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509781) (lf 1112477078286237708) (lf 123709622509781) (lf 123709622509781)) (node (lf 1859795) (lf 8707583856803861233678) (lf 1859795) (lf 1859795))) (node (node (lf 119859250954386) (lf 954870334661230632) (lf 119859250954386) (lf 119859250954386)) (node (lf 8120705081) (lf 7822176177757792567324) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 14765416540) (lf 122610245099679) (lf 122610245099679)) (node (lf 8658067565) (lf 8560280123490093989908) (lf 8658067565) (lf 8658067565))) (node (node (lf 123708011454623) (lf 1144024269602144328) (lf 123708011454623) (lf 123708011454623)) (node (lf 8657575969) (lf 7379562412976084877352) (lf 8657575969) (lf 8657575969)) (node (lf 13134604257418583777378) (lf 90169080578056) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3514795) (lf 8707836070477622345764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 756688309476966532) (lf 3211601) (lf 9445777909713082318918) (lf 756688309476966532)) (node (lf 1342104577880981547) (lf 98967589650476) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121510599237843) (lf 9371909865326282195008) (lf 121510599237843) (lf 121510599237843)) (node (lf 15906676909) (lf 9445471633052583362572) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (node (lf 1369129474180087848) (lf 138553498501216) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 136904298930329) (lf 1071955127001006092) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114389) (lf 122055320911886) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537312397) (lf 1026927928967725100) (lf 10537312397) (lf 10537312397)) (node (lf 12819325099) (lf 7084387479601361141788) (lf 12819325099) (lf 12819325099)) (node (lf 70925010329681) (lf 1153030368271532102) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 120957017227296) (lf 2089087) (lf 2089087))) (node (node (lf 15235113123) (lf 1135030264486920288) (lf 15235113123) (lf 15235113123)) (node (lf 1468220762355195910) (lf 8486529186987256873000) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1099008066820260004) (lf 118756383326216) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211535) (lf 130853293113386) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 7969930282029413957674) (lf 155653)) (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575462789314) (lf 9371981909726180720680) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108203214782563847118798886) (lf 130851011411976) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900812294652502148) (lf 3359063) (lf 8560262142076933308496) (lf 900812294652502148)) (node (lf 129205167038635) (lf 123156845821996) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098999269854716114) (lf 9298276011418640646208) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826438291503) (lf 8560054939110678544396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 136354877866086) (lf 434227) (lf 434227)) (node (lf 9150562459341049888920) (lf 16577052686) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16443547861) (lf 8707754993589701623822) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682637) (lf 878300895061114926) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362559517) (lf 9298023790048298139676) (lf 4362559517) (lf 4362559517)) (node (lf 53332555800609) (lf 1153040263876182104) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138711701987074490430) (lf 140748226822176) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 873787397950718084) (lf 3326241) (lf 9445804915917683802154) (lf 873787397950718084)) (node (lf 125906229436549) (lf 125354526933016) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013063) (lf 9150539918246993887276) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755017) (lf 8707836055084459556872) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11678113926) (lf 3375461) (lf 8781650099156684619868) (lf 11678113926)) (node (lf 3020251149) (lf 138550143057966) (lf 3020251149) (lf 3020251149)) (node (lf 9076798002144061571270) (lf 9150593983432754987092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248936173) (lf 8707754992490189996044) (lf 17248936173) (lf 17248936173))) (node (node (lf 119307280507017) (lf 954870333587488792) (lf 119307280507017) (lf 119307280507017)) (node (lf 516153) (lf 7822176175558769311768) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1062947929088426016) (lf 8389369941) (lf 8389369941)) (node (lf 113643749955258445950812216) (lf 90169885884436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014166282383) (lf 1035935128759353396) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389042205) (lf 9372080982320913285148) (lf 8389042205) (lf 8389042205)) (node (lf 141302345490649) (lf 76974940848136) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023611969) (lf 8781641058972081029152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 120960775323736) (lf 4764803079)) (node (lf 15503515811) (lf 125354795368476) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 8486403089496225153070) (lf 1794243) (lf 1794243)) (node (lf 15638241449) (lf 78074720927756) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129753983303844) (lf 123158187999296) (lf 129753983303844) (lf 129753983303844)) (node (lf 66526963769429) (lf 806232303356608520) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023669) (lf 6272559595874242691086) (lf 2023669) (lf 2023669))) (node (node (lf 7969822190145161560200) (lf 878304192522305566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2023615) (lf 9150548914451132366872) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 1062947929759514666) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 140747421515796) (lf 16980599019) (lf 16980599019))) (node (node (lf 53330676293657) (lf 1035935129564659776) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 9150368779262130241576) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191840) (lf 7674512142180183867400) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224751841) (lf 122056797306916) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 40134926082057) (lf 3277117) (lf 130857453863016) (lf 40134926082057)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 9150449853951027707962) (lf 14430150867) (lf 14430150867)) (node (lf 16846250155) (lf 8117288045344570212364) (lf 16846250155) (lf 16846250155))) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131404458745999) (lf 125358553464916) (lf 131404458745999) (lf 131404458745999)) (node (lf 136903762043081) (lf 12013633548) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389599349) (lf 8191093037137563779086) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521685) (lf 1116999921246863400) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 6641602571436743295004) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479582) (lf 16577790056) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 90170691190816) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008894837821505688) (lf 1117009268907638868) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 140750441922744) (lf 9371810772940340330536) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307766132963) (lf 8707601867903835865096) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227913) (lf 8781650068370359042084) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 8191327239711350259754) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 7379481350381815316524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777063) (lf 8117459179931387346952) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 3277145) (lf 9445723872015111913552) (lf 95118293049477)) (node (lf 1053937981860438178) (lf 138550008840236) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1098999269854716052) (lf 9371900862525073948744) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1648386740300070958) (lf 118756651761676) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 48929945329673) (lf 16644595832) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466531) (lf 139654620758136) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 1071955127135223822) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 8560280120191559106574) (lf 991351) (lf 991351))) (node (node (lf 52229017165847) (lf 963877534318641198) (lf 52229017165847) (lf 52229017165847)) (node (lf 8389091381) (lf 8486457122796149047324) (lf 8389091381) (lf 8389091381)) (node (lf 70925010280529) (lf 1062971569863491678) (lf 70925010280529) (lf 70925010280529)) (node (lf 140203773386943) (lf 7969930276531855818784) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 122059079008326) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 139648178307096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125705) (lf 9371954890327439704108) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738601) (lf 8781641045777941495816) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3359079) (lf 8781713150650979549278) (lf 1543675923)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (node (lf 9076798001593970114710) (lf 9150621011627589025888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248936145) (lf 8560262104693537964044) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715094446217) (lf 1035935126880305176) (lf 101715094446217) (lf 101715094446217)) (node (lf 516119) (lf 9150359763266782461976) (lf 516119) (lf 516119)) (node (lf 139103053766813) (lf 16577232932) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905641238713) (lf 8781388850795878055956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095695) (lf 963877535123947578) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 8190984947447971807240) (lf 123709890961617) (lf 123709890961617)) (node (lf 70926620958785) (lf 8707908125872637149216) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764917767) (lf 3309873) (lf 130856380121176) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 139648446742556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 761937) (lf 9150593962542034059310) (lf 761937) (lf 761937)) (node (lf 16712016041) (lf 8559928838321111941132) (lf 16712016041) (lf 16712016041))) (node (node (lf 86321931657363) (lf 3375481) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 936847137911209992) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007219) (lf 8559955861018387841038) (lf 2007219) (lf 2007219))) (node (node (lf 12550643859) (lf 1135014319085289502) (lf 12550643859) (lf 12550643859)) (node (lf 9076653869361316282518) (lf 8264852999531353325596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576312652513853470) (lf 16577511494) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17114816731) (lf 8560226080294565445652) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516225560) (lf 954873085252239432) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 7084360464600666636328) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 6272613635771236352008) (lf 15504023779) (lf 15504023779)) (node (lf 17249018081) (lf 140748495257636) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 140753461313646) (lf 79791760605869319544422404)) (node (lf 1044936279962468516) (lf 123156577386536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430134419) (lf 8412616123096857378880) (lf 14430134419) (lf 14430134419)) (node (lf 1639378441399468076) (lf 6272631652368769122316) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5838675991) (lf 3309953) (lf 5838675991) (lf 5838675991)) (node (lf 1071961176664260750) (lf 126458199326806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136904298930389) (lf 936847138179645452) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389566565) (lf 7969759129850410778638) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946329101) (lf 878300894926897196) (lf 1946329101) (lf 1946329101)) (node (lf 16711688377) (lf 9150359765465805717532) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051161) (lf 16577839214) (lf 53332690051161) (lf 53332690051161)) (node (lf 139104664527069) (lf 93469226123296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453062808) (lf 1035945575126450262) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 140750441873568) (lf 8486403086197690269736) (lf 140750441873568) (lf 140750441873568)) (node (lf 130307766132901) (lf 7674611221371986198536) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 108863060230186) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 8781641064469639168042) (lf 1335429)) (node (lf 125906229436579) (lf 92369177608216) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 7084360466799689891884) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 7969930263337716285448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11544002701) (lf 3293535) (lf 8191345279398627213400) (lf 11544002701)) (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 8486511190180933402696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718439) (lf 129751768203276) (lf 17114718439) (lf 17114718439))) (node (node (lf 84628054252196339615170568) (lf 878288798956634136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93091568007182266614972436) (lf 7084252369413516525592) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 12013797408) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 9445777878926756741134) (lf 2040055) (lf 2040055))) (node (node (lf 10551960982613844549654) (lf 1135014320159031342) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362510381) (lf 8486511165991677591580) (lf 4362510381) (lf 4362510381)) (node (lf 106390194929471084095537184) (lf 1071986465699643500) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445881518900173848766) (lf 8117540257918819696672) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 140750776959046) (lf 9463472261)) (node (lf 3154452519) (lf 95667980976156) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035209) (lf 6862999539014284247086) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757367775272) (lf 8781650052977196253192) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1237139) (lf 3309929) (lf 1237139) (lf 1237139)) (node (lf 3020201997) (lf 116560715481146) (lf 3020201997) (lf 3020201997)) (node (lf 66526426882133) (lf 9372063005305799114848) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248886993) (lf 8191345237617185357836) (lf 17248886993) (lf 17248886993))) (node (node (lf 119307817394313) (lf 878307490923020316) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515687) (lf 7822320290746845429784) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 990890335318802468) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 108861583835156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365592719) (lf 1116999922454822970) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 6641602578033813061672) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 5460875831733246869512) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304359002337) (lf 7305676355290286866468) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 129757136912476) (lf 11208302727)) (node (lf 7046766629) (lf 117658348077086) (lf 7046766629) (lf 7046766629)) (node (lf 761869) (lf 7084387492795500675124) (lf 761869) (lf 761869)) (node (lf 16040960235) (lf 7969660049559096819724) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468943) (lf 123158724870216) (lf 7449468943) (lf 7449468943)) (node (lf 103972048137830297584173128) (lf 1071955126732570632) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056419) (lf 87970459942926) (lf 2056419) (lf 2056419))) (node (node (lf 102265185861778) (lf 878300894658461736) (lf 102265185861778) (lf 102265185861778)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 16577593424) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 8781623037976501747732) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954589) (lf 1035937878545055816) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592289) (lf 7084387486198430908456) (lf 4362592289) (lf 4362592289)) (node (lf 8634112179769926238370) (lf 8560009900915381501960) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3219847) (lf 8117504231320823922724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92919001325701) (lf 3293511) (lf 8560280150977884684358) (lf 92919001325701)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 8486457142587358347328) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104127639781) (lf 8117306059743079727116) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671562903) (lf 13087604776) (lf 10671562903) (lf 10671562903)) (node (lf 4362461225) (lf 125359358771296) (lf 4362461225) (lf 4362461225)) (node (lf 136903762026649) (lf 1044933529236733964) (lf 136903762026649) (lf 136903762026649)) (node (lf 7852433461) (lf 114358739402766) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805813397) (lf 954870334929666092) (lf 10805813397) (lf 10805813397)) (node (lf 9150449853405299277976) (lf 7084360458003596869660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690018385) (lf 1112510067527876678) (lf 53332690018385) (lf 53332690018385)) (node (lf 1153060609606910172) (lf 108862389141536) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11476967587) (lf 1026943873429831776) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150593959243499175976) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 8781415865796572561416) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 122057199960106) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3211553) (lf 8707908131370195288106) (lf 1597575)) (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333810761) (lf 9150449846254446313516) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 9445669789237164769288) (lf 1908841) (lf 1908841))) (node (node (lf 148437156880390) (lf 3440993) (lf 8707863120662688940120) (lf 148437156880390)) (node (lf 7315234859) (lf 123156980039726) (lf 7315234859) (lf 7315234859)) (node (lf 122610110881991) (lf 9150620998433449492552) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773485231) (lf 7969885229540465754124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122774184073) (lf 878300893584719896) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098979476296319140) (lf 8264843990133075312664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 1112507865954451488) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8117288049742616723476) (lf 2039929) (lf 2039929))) (node (node (lf 12819112095) (lf 954870335466537012) (lf 12819112095) (lf 12819112095)) (node (lf 8389140525) (lf 9298185919634883772444) (lf 8389140525) (lf 8389140525)) (node (lf 123710025212113) (lf 5239505895649074839560) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841377) (lf 9445705831228323332128) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 127557308317776) (lf 11074117765)) (node (lf 11745435815) (lf 109961632350236) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747592) (lf 9297996778346138517550) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 9445795890026731372552) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739125925) (lf 138550948364346) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348761) (lf 9372081023002843512934) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753462165712) (lf 8781650055176219508748) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7969714099905612644488) (lf 878294296917508126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466535) (lf 7896161310237346398232) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 1153019921904435236) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056315) (lf 122055723565076) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293663) (lf 954870336271843392) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 141302345441441) (lf 8190993954647226564616) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 108862657576996) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 129757271130206) (lf 13355835527)) (node (lf 92919941079177) (lf 139648580960286) (lf 92919941079177) (lf 92919941079177)) (node (lf 184724396580936) (lf 8265006135112823734324) (lf 184724396580936) (lf 184724396580936)) (node (lf 16040943843) (lf 6272613637970259607564) (lf 16040943843) (lf 16040943843))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015105904783) (lf 138551887888456) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441764553) (lf 806234502648332300) (lf 119311441764553) (lf 119311441764553)) (node (lf 1859763) (lf 6272631653468280750094) (lf 1859763) (lf 1859763))) (node (node (lf 119859250970770) (lf 963877533915988008) (lf 119859250970770) (lf 119859250970770)) (node (lf 8120639529) (lf 8264898035527627112476) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 16577691740) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658067549) (lf 8781641052375011262484) (lf 8658067549) (lf 8658067549))) (node (node (lf 106113677893785) (lf 963886881576763476) (lf 106113677893785) (lf 106113677893785)) (node (lf 8657575969) (lf 8265006128515753967656) (lf 8657575969) (lf 8657575969)) (node (lf 107598678076773038304280612) (lf 7674584199774221926408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 8781623046772594769956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803497552822404) (lf 3244369) (lf 8781713137456840015942) (lf 900803497552822404)) (node (lf 1342104577746755618) (lf 102266124582956) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 121510330785941) (lf 8486511185782886891584) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980484269) (lf 93467883945996) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (node (lf 167128854790184) (lf 139653010145376) (lf 167128854790184) (lf 167128854790184)) (node (lf 136903761928345) (lf 1153057303689166860) (lf 136903761928345) (lf 136903761928345)) (node (lf 16712114357) (lf 127552879132686) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832345237) (lf 1035935128222482476) (lf 14832345237) (lf 14832345237)) (node (lf 16845856939) (lf 8264979100320919928860) (lf 16845856939) (lf 16845856939)) (node (lf 53332689952801) (lf 1044949474772582480) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023726687) (lf 122056528871456) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8338730055520019054755) (lf 1144037463741677664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229558448218118) (lf 9150611973642008690728) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1099008067021611172) (lf 120955406614536) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244303) (lf 140748897910826) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8117504234619358806058) (lf 286725)) (node (lf 55528894341157) (lf 1117019164512288870) (lf 55528894341157) (lf 55528894341157)) (node (lf 963880284776317062) (lf 9298275998224501112872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214755541699262988326) (lf 140746616209416) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155085) (lf 3424599) (lf 8707836094666878156880) (lf 1155085)) (node (lf 129204361715875) (lf 125355869110316) (lf 129204361715875) (lf 129204361715875)) (node (lf 990910679573217428) (lf 9372062987713613070400) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 201219084509286) (lf 8707628891700623392780) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (node (lf 483379) (lf 138553901154406) (lf 483379) (lf 483379)) (node (lf 9150593986187843141784) (lf 936847138313863182) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 9445624756539425865742) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572181645) (lf 878307492130979886) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140539) (lf 8412616103305648078876) (lf 8389140539) (lf 8389140539)) (node (lf 70925010313297) (lf 1112511168515915868) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985951) (lf 7674737335355692335136) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1089541) (lf 3178789) (lf 114362497499206) (lf 1089541)) (node (lf 6641602578041397330052) (lf 126454038577176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035271) (lf 8265105209906579554348) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500754985) (lf 8781623031379431981064) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11678236815) (lf 3391845) (lf 9445732885811436437596) (lf 11678236815)) (node (lf 7315234859) (lf 139649654702126) (lf 7315234859) (lf 7315234859)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040960209) (lf 9445624755439914237964) (lf 16040960209) (lf 16040960209))) (node (node (lf 88520954912905) (lf 963877532842246168) (lf 88520954912905) (lf 88520954912905)) (node (lf 466983) (lf 8412471985918548705304) (lf 466983) (lf 466983)) (node (lf 6241820701) (lf 1112518861070893088) (lf 6241820701) (lf 6241820701)) (node (lf 113643491687329514818043960) (lf 7674584206371291693076) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 8388976669) (lf 7379454321087469649950) (lf 8388976669) (lf 8388976669)) (node (lf 141302345490641) (lf 7305541231908302716936) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889590881) (lf 9445723845626832846880) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 122060286967896) (lf 1543626759)) (node (lf 11745419399) (lf 126454307012636) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 9150485876150976970798) (lf 1925315) (lf 1925315)) (node (lf 136904835899593) (lf 7969633027961332547596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371656237074) (lf 3342703) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1062944631225090188) (lf 125357211287616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332377) (lf 806234502379896840) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056437) (lf 81373390077966) (lf 2056437) (lf 2056437))) (node (node (lf 10671595667) (lf 878307491057238046) (lf 10671595667) (lf 10671595667)) (node (lf 1368215) (lf 9150593950447406153752) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 1071955129014272042) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 7969930269934786052116) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625612834976808796184) (lf 1116999922857476160) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 9297942731852075089960) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397716005126304) (lf 7969660047360073564168) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224751809) (lf 127554355527716) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740061028098481635332) (lf 3309885) (lf 140753058660456) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 105564391079976) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698586323) (lf 9298023806540972556346) (lf 14698586323) (lf 14698586323)) (node (lf 9224444023324234498218) (lf 8191075021639542636556) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855780147877691534) (lf 138552693194836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441666201) (lf 9396215820) (lf 119311441666201) (lf 119311441666201)) (node (lf 8121131109) (lf 9445471634152094990350) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830093) (lf 1135014319756378152) (lf 2214830093) (lf 2214830093)) (node (lf 16711622837) (lf 7084324429206577840156) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621446814) (lf 15839158380) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224719085) (lf 7674584212968361459744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8265006124671624773784) (lf 1144030866671910996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231119008) (lf 7822320299542938452008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108474425509) (lf 8781388844198808289288) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260681) (lf 9445732855025110859812) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1161947396767268868) (lf 3408153) (lf 8560262121186212380714) (lf 1161947396767268868)) (node (lf 88255274414894044227608580) (lf 1144050657881211000) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 8486285994806401679404) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 94568470126724) (lf 3195229) (lf 8560289163674697580624) (lf 94568470126724)) (node (lf 1053944579064430763) (lf 139649520484396) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1761367) (lf 8265105225299742343240) (lf 1761367) (lf 1761367)) (node (lf 16040943847) (lf 120955675049996) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233353) (lf 16913031292) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466515) (lf 139654889193596) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 1153019920428040206) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 8707854072781503954958) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165839) (lf 1008913530592428078) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959791645) (lf 9150539909450900865052) (lf 3959791645) (lf 3959791645)) (node (lf 53332287299617) (lf 1062977067421630568) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106334) (lf 8560226086891635212320) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 127556637229126) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 86871887822876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 9298276000423524368428) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 9445723832432693313544) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10134659219) (lf 3408231) (lf 8781713156148537688168) (lf 10134659219)) (node (lf 368653) (lf 126455917625396) (lf 368653) (lf 368653)) (node (lf 1777753) (lf 9298194964217533874272) (lf 1777753) (lf 1777753)) (node (lf 17248919785) (lf 8707836057283482812428) (lf 17248919785) (lf 17248919785))) (node (node (lf 119307280490633) (lf 1116999920173121560) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123072213014) (lf 7084333434206809341976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 891811143516471332) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956185305) (lf 93468420816916) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966579343) (lf 1008913531397734458) (lf 14966579343) (lf 14966579343)) (node (lf 4362592315) (lf 8264916051025648255006) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474265) (lf 8559919828922833928200) (lf 141302345474265) (lf 141302345474265)) (node (lf 14167680482238421270592) (lf 9445777888822361391136) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 4765048839) (lf 3326257) (lf 140751984918616) (lf 4765048839)) (node (lf 1384489) (lf 94568603549726) (lf 1384489) (lf 1384489)) (node (lf 893009) (lf 8486529190285791756334) (lf 893009) (lf 893009)) (node (lf 15638012073) (lf 5903624713299868942348) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468879) (lf 139650862661696) (lf 3154468879) (lf 3154468879)) (node (lf 53332287234073) (lf 1044933528968298504) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056439) (lf 8707529813608332689422) (lf 2056439) (lf 2056439))) (node (node (lf 14698373277) (lf 1144021518340046878) (lf 14698373277) (lf 14698373277)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452702) (lf 13959299123) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 17114816699) (lf 8781587009179482718228) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516209176) (lf 963880284506996808) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 7379508369780556333096) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 87970057289736) (lf 15772459235) (lf 15772459235)) (node (lf 17249018049) (lf 8117459195324550135844) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205152083657170950) (lf 3162439) (lf 7969930297422576746566) (lf 9740205152083657170950)) (node (lf 1044928033423917192) (lf 125355600674856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698569875) (lf 9150485886046581620800) (lf 14698569875) (lf 14698569875)) (node (lf 15906726117) (lf 90169349013516) (lf 15906726117) (lf 15906726117))) (node (node (lf 5838725143) (lf 13087473688) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176664227982) (lf 136353804124246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622493337) (lf 1112507864612274188) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389566549) (lf 8191120058735328051214) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237020685) (lf 878304193461829676) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 9297933718055750565916) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 17181335680) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 7674611234566125731872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 1117010368419266646) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 9150485872852442087464) (lf 1630403) (lf 1630403)) (node (lf 134705812644005) (lf 8117333079141820743688) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 114360618450986) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 8560289142783976652842) (lf 1597573)) (node (lf 99517413531813) (lf 94568200896536) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745223) (lf 9297969755648862617644) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076843046387410583718) (lf 8191291192222633558024) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 94568470126724) (lf 3318163) (lf 8781641089758406606936) (lf 94568470126724)) (node (lf 3020251173) (lf 109962840309806) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215052822) (lf 9150593976835685220424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16040911023) (lf 130851279847436) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054252200188107210760) (lf 878294296514854936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101716973625493) (lf 7379400274593406222360) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827035) (lf 16577200160) (lf 1827035) (lf 1827035)) (node (lf 2089207) (lf 8781713106670514438158) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550765582) (lf 1144021519413788718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362510365) (lf 9298167905236374257692) (lf 4362510365) (lf 4362510365)) (node (lf 106390194929471083827036192) (lf 1112519965682810988) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9408965512754617893054) (lf 8560262115688654241824) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 118761215164496) (lf 10000343173)) (node (lf 6912548903) (lf 98966515908636) (lf 6912548903) (lf 6912548903)) (node (lf 128107668906121) (lf 7084360467899201519662) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257893) (lf 8707908112678497615880) (lf 15638257893) (lf 15638257893))) (node (node (lf 1728659) (lf 3195245) (lf 1728659) (lf 1728659)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (node (lf 48934106603545) (lf 9372081019704308629600) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753462198504) (lf 8560280119092047478796) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 119309428072601) (lf 954870333855924252) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515671) (lf 7896107267041817853976) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520916) (lf 999897534573559844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445854497302812229816) (lf 114359142055956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843072142) (lf 1135014320964337722) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 8264916056523206393896) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 6051171642093026263048) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002305) (lf 7674611236765148987428) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 130856648556636) (lf 13355786375)) (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 892941) (lf 9297996781644673400884) (lf 892941) (lf 892941)) (node (lf 15906726115) (lf 8191020978444014092300) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049810447) (lf 125357748158536) (lf 61026049810447) (lf 61026049810447)) (node (lf 103971162662587912732344344) (lf 1153019920025387016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 7305631307199385174030) (lf 2056403) (lf 2056403))) (node (node (lf 119857371906194) (lf 878307491728326696) (lf 119857371906194) (lf 119857371906194)) (node (lf 8120639541) (lf 7084306414808068325404) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 14496981080) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 9445705824631253565460) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910169) (lf 1117002671837872200) (lf 106113677910169) (lf 106113677910169)) (node (lf 532513) (lf 9297996775047603634216) (lf 532513) (lf 532513)) (node (lf 1876069) (lf 8707583853505326350344) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8117540260117842952228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370117) (lf 3342663) (lf 8560289158177139441734) (lf 110511187370117)) (node (lf 32438747504683) (lf 139649252048936) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127639725) (lf 8191093036038052151308) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 4362444841) (lf 126458870415456) (lf 4362444841) (lf 4362444841)) (node (lf 136904298930377) (lf 1062947927746248716) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980582645) (lf 118756785979406) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813389) (lf 963877534184423468) (lf 10805813389) (lf 10805813389)) (node (lf 1531963) (lf 8412526031313100505116) (lf 1531963) (lf 1531963)) (node (lf 70925010329689) (lf 1044943977214443590) (lf 70925010329689) (lf 70925010329689)) (node (lf 1139548161054703836) (lf 114359947362336) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15235063971) (lf 1035951072684589152) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 9298167911833444024360) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040484) (lf 108860778528776) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326221) (lf 127554758180906) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335443) (lf 3244321) (lf 8781695107665167712298) (lf 1335443)) (node (lf 125905424130181) (lf 109961363914776) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933703852041) (lf 9298023798844391161900) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 8117540244724680163336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 148437157003279) (lf 3490145) (lf 9445732883612413182040) (lf 148437157003279)) (node (lf 3020251173) (lf 125356003328046) (lf 3020251173) (lf 3020251173)) (node (lf 119311441649815) (lf 9298276015816687157320) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773452463) (lf 8117459182130410602508) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507029) (lf 878304192119652376) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098979476296319124) (lf 9150287705672744402968) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057749) (lf 1112510064977739808) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621024345) (lf 8560009907512451268628) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14966595743) (lf 963877534721294388) (lf 14966595743) (lf 14966595743)) (node (lf 8389140509) (lf 9150620974244193681436) (lf 8389140509) (lf 8389140509)) (node (lf 141302345490653) (lf 5460866824533992112136) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 8191345248612301635616) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 129756331606096) (lf 11074183301)) (node (lf 11342766215) (lf 116558702215196) (lf 11342766215) (lf 11342766215)) (node (lf 1044953874296258696) (lf 8265006131814288850990) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257833) (lf 9445804897225986129928) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 3244399) (lf 46732801155093) (lf 46732801155093)) (node (lf 130303739125901) (lf 139650460008506) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882121) (lf 9372081032898448162936) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753327947984) (lf 9445732841830971326476) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 7969822190145161576596) (lf 878296495940796446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466519) (lf 8265096191712208519192) (lf 1466519) (lf 1466519)) (node (lf 1135030266232471708) (lf 12013879338) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523849851) (lf 127553281785876) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 963877535526600768) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 8264925063722461151272) (lf 12953575611) (lf 12953575611)) (node (lf 141302345375905) (lf 8559928836122088685576) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249067201) (lf 114360215797796) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 130856782774366) (lf 13355901063)) (node (lf 128104447402149) (lf 94569274638376) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206729) (lf 9150449850652492824628) (lf 15101206729) (lf 15101206729)) (node (lf 16846282987) (lf 87970325725196) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458746027) (lf 139651399532616) (lf 131404458746027) (lf 131404458746027)) (node (lf 119311441764505) (lf 806237801183264780) (lf 119311441764505) (lf 119311441764505)) (node (lf 1728691) (lf 90169483231246) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1008913530189774888) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 8486258964412544385052) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 14899634270) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389501021) (lf 9445723839029763080212) (lf 8389501021) (lf 8389501021))) (node (node (lf 123705863938201) (lf 1008922877850550356) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744801) (lf 8412580081105698816040) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134568226422340206628) (lf 7969732104954111623176) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3383707) (lf 8781641061171104284708) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812293645844612) (lf 3293521) (lf 9445804931310846591046) (lf 900812293645844612)) (node (lf 96218878664867) (lf 105564659515436) (lf 96218878664867) (lf 96218878664867)) (node (lf 134705007239381) (lf 9298167925027583557696) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104127590573) (lf 7305676342096147333132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 167130062766124) (lf 126459138850916) (lf 167130062766124) (lf 167130062766124)) (node (lf 9150593986187843240136) (lf 806234502782550030) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16980549861) (lf 129751902421006) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345229) (lf 1116999921515298860) (lf 14832345229) (lf 14832345229)) (node (lf 1126004372998078634) (lf 8412553052910864777244) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 70925010329633) (lf 1062963873282097232) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747998) (lf 127554087092256) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1351717) (lf 1035953271707844708) (lf 1351717) (lf 1351717)) (node (lf 1468229559387742214) (lf 9298185926231953539112) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1892455) (lf 122054918258696) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 8117459198623085019178) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 8781587021274110623786) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1135033563021803622) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 9372062974519473537064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608643271) (lf 7674737322161552801800) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3020136461) (lf 3490135) (lf 8781623070961850581072) (lf 3020136461)) (node (lf 129205167055019) (lf 126455380754476) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098997070630109332) (lf 9372081002112122585152) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 201218077802542) (lf 108861046964236) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 18143619751945) (lf 15302418532) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 139653412798566) (lf 1482931) (lf 1482931)) (node (lf 9150593986187708924056) (lf 1044933529370951694) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443416757) (lf 8560226076996030562318) (lf 16443416757) (lf 16443416757))) (node (node (lf 990879889489035404) (lf 900827139535339566) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959857197) (lf 8486403079600620503068) (lf 3959857197) (lf 3959857197)) (node (lf 53332555735073) (lf 1112518865097424988) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887647) (lf 7969885240535582031904) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3195173) (lf 118760544075846) (lf 872488965)) (node (lf 8412526040113757855906) (lf 136349643374616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614601) (lf 9371909854331165917228) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273269289) (lf 8191345235418162102280) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95668115988614) (lf 3457381) (lf 8781695135152958406748) (lf 95668115988614)) (node (lf 368677) (lf 102266661453876) (lf 368677) (lf 368677)) (node (lf 9076770979996205891734) (lf 9371954913417183887446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248936169) (lf 8781587004781436207116) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715631349909) (lf 1008913529116033048) (lf 101715631349909) (lf 101715631349909)) (node (lf 466967) (lf 7822194189957278826520) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 806237802793877540) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445145505848) (lf 7969732111551181389844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122608365609119) (lf 1144021519816441908) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658630516849915559964) (lf 9297915704756752678942) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123710025113761) (lf 7969624018563054534664) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889590849) (lf 8560289137286418513952) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 127557845188696) (lf 2617368583)) (node (lf 15503581351) (lf 136349911810076) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 8265096203806836424750) (lf 1925339) (lf 1925339)) (node (lf 136904835899561) (lf 8117206980551277395980) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129753983303820) (lf 126456722931776) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526426865737) (lf 12013600776) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007267) (lf 8117234003248553295886) (lf 2007267) (lf 2007267))) (node (node (lf 12550660253) (lf 1008913529518686238) (lf 12550660253) (lf 12550660253)) (node (lf 2023591) (lf 9298167903037351002136) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 1153019922307088426) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 8117504222524730900500) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 9371729708147047514152) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397715736690848) (lf 8559955857719852957704) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249050849) (lf 129753378816036) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205143286557491204) (lf 3326269) (lf 130857722298476) (lf 9740205143286557491204)) (node (lf 128105521160329) (lf 109962437656616) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916691) (lf 9371810782835944980538) (lf 14295916691) (lf 14295916691)) (node (lf 1941613) (lf 8560009903114404757516) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 1071961176664260774) (lf 123159664394326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136903762043033) (lf 16577036300) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 93468018163726) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521677) (lf 1144021519011135528) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 7822194192156302082076) (lf 12953526441) (lf 12953526441)) (node (lf 1144036915530088606) (lf 16577822828) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719069) (lf 8117306070738196004896) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1008911880453079196) (lf 1008923977362178134) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 140750441922720) (lf 8265042157312772997160) (lf 140750441922720) (lf 140750441922720)) (node (lf 130307497681061) (lf 9445471630853560107016) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293449) (lf 8781713118765142343716) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 8707836073776157229098) (lf 1106053)) (node (lf 99517413499043) (lf 1144052856904466556) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 9150368781461153497132) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 8560181037701221892104) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10470137988) (lf 3162463) (lf 8707863116264642429008) (lf 10470137988)) (node (lf 1053944578930204834) (lf 98967723868206) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 52232775721031) (lf 9150548940839411433544) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718443) (lf 122055186694156) (lf 17114718443) (lf 17114718443))) (node (node (lf 84628054144109948558278664) (lf 17047249022) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 6420169582758764707864) (lf 1482805) (lf 1482805)) (node (lf 1810651) (lf 12013699092) (lf 1810651) (lf 1810651)) (node (lf 974951) (lf 8781641049076476379150) (lf 974951) (lf 974951))) (node (node (lf 52231030448159) (lf 1026927929101942830) (lf 52231030448159) (lf 52231030448159)) (node (lf 8389091373) (lf 8265105201110486532124) (lf 8389091373) (lf 8389091373)) (node (lf 70925010280481) (lf 1071984266676387944) (lf 70925010280481) (lf 70925010280481)) (node (lf 9445881521099734106302) (lf 8781587015776552484896) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 129755660517446) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 92369446043676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107668971721) (lf 9372062976718496792620) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 8560289124092278980616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220755) (lf 3424615) (lf 9445804952201567518828) (lf 1220755)) (node (lf 892973) (lf 138550545711156) (lf 892973) (lf 892973)) (node (lf 53332287348821) (lf 9371981940512506298464) (lf 53332287348821) (lf 53332287348821)) (node (lf 15906709713) (lf 8781623033578455236620) (lf 15906709713) (lf 15906709713))) (node (node (lf 119309428007061) (lf 1144021517937393688) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515699) (lf 8264979098121896673304) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 936847139790258212) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956054201) (lf 8117333085738890510356) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966841503) (lf 1026927929907249210) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 9371720695450234617886) (lf 4362592287) (lf 4362592287)) (node (lf 123709890961569) (lf 8707493781512778776584) (lf 123709890961569) (lf 123709890961569)) (node (lf 14167680482238152835136) (lf 9445795903220870905888) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 122060555403356) (lf 9597689991)) (node (lf 3825541157) (lf 102265185058846) (lf 3825541157) (lf 3825541157)) (node (lf 663565) (lf 9150611976940543574062) (lf 663565) (lf 663565)) (node (lf 136904835670185) (lf 81373255860236) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 86321931657349) (lf 3424633) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 116561655005256) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 1112516660436992008) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023635) (lf 6051252710184853962766) (lf 2023635) (lf 2023635))) (node (node (lf 14698143891) (lf 878296496611885096) (lf 14698143891) (lf 14698143891)) (node (lf 4362543157) (lf 6346436651858344083484) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932668993566) (lf 13960110160) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 16846250171) (lf 8560262109091584475156) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357631641) (lf 1008916280780783688) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 8412526037910170271784) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 7305631303900850290696) (lf 15772475619) (lf 15772475619)) (node (lf 17248821441) (lf 8191246171619522560036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740205152083657170948) (lf 3227975) (lf 8117540278809540624454) (lf 9740205152083657170948)) (node (lf 1044936279962468488) (lf 126455112319016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8043744303020015894674) (lf 9298059838636526469184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980484331) (lf 7305649320498383061004) (lf 16980484331) (lf 16980484331))) (node (node (lf 84023517438318590189256710) (lf 13087506460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3154485289) (lf 138552827412566) (lf 3154485289) (lf 3154485289)) (node (lf 136903762026697) (lf 1112510063635562508) (lf 136903762026697) (lf 136903762026697)) (node (lf 8389566517) (lf 9445498655749859262478) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361941) (lf 878307491996762156) (lf 6241361941) (lf 6241361941)) (node (lf 16711622825) (lf 6641611578635998052380) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 17181892736) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609606975724) (lf 8117333092335960277024) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2885984291) (lf 1135024766928781398) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 8412724196293774934056) (lf 1728707) (lf 1728707)) (node (lf 134706081079461) (lf 8191120055436793167880) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 118758665027626) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 8707863095373921501226) (lf 1204359)) (node (lf 125905692598437) (lf 95667712540696) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 7084387488397454164012) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 8560226073697495678984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3342687) (lf 9445723876413158424664) (lf 1171471)) (node (lf 368683) (lf 116559910174766) (lf 368683) (lf 368683)) (node (lf 122610110882003) (lf 8486529204579442917448) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718383) (lf 140746884644876) (lf 17114718383) (lf 17114718383))) (node (node (lf 84628054252200188107194376) (lf 878296495538143256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702322458773) (lf 7822122132363240767512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794259) (lf 1112497970349654048) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 87970862596116) (lf 2023655) (lf 2023655))) (node (node (lf 10805829783) (lf 878307492533633076) (lf 10805829783) (lf 10805829783)) (node (lf 8389140533) (lf 9371954881531346681884) (lf 8389140533) (lf 8389140533)) (node (lf 106390194929469984315408416) (lf 1153051258992459884) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 2105473) (lf 8707836068278599090208) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 120960238452816) (lf 11074084997)) (node (lf 6912598055) (lf 102265050841116) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766045382) (lf 9297969756748374245422) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835916005) (lf 8781695088973470040072) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 7315234829) (lf 126456320278586) (lf 7315234829) (lf 7315234829)) (node (lf 53332287348809) (lf 9150621013826612281444) (lf 53332287348809) (lf 53332287348809)) (node (lf 130857723298000) (lf 8781641047976964751372) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 119309428007049) (lf 963877533110681628) (lf 119309428007049) (lf 119309428007049)) (node (lf 2023609) (lf 8265042148516679974936) (lf 2023609) (lf 2023609)) (node (lf 1008927827197329564) (lf 1062947929356861476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9187586568371679461560) (lf 118757188632596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 1144021520219095098) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9297933724652820332584) (lf 4228243487) (lf 4228243487)) (node (lf 141302345441489) (lf 78074452492296) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249067257) (lf 7969759141945038684196) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 140752253354076) (lf 10134610055)) (node (lf 7046766601) (lf 126454441230366) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 7379562419573154644020) (lf 1712209) (lf 1712209)) (node (lf 16846266603) (lf 8559955859918876213260) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 96218744414351) (lf 126457259802696) (lf 96218744414351) (lf 96218744414351)) (node (lf 103972048137830297584074776) (lf 806222408020246540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056371) (lf 8560009904213916385294) (lf 2056371) (lf 2056371))) (node (node (lf 119859250970780) (lf 900827139132686376) (lf 119859250970780) (lf 119859250970780)) (node (lf 4362543129) (lf 7379454319987958022172) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 16577658968) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 8191345242015231868948) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863954585) (lf 1135017070347386952) (lf 123705863954585) (lf 123705863954585)) (node (lf 1056833) (lf 9371783751342576058408) (lf 1056833) (lf 1056833)) (node (lf 59930430971941) (lf 9445453616455050592264) (lf 59930430971941) (lf 59930430971941)) (node (lf 3318163) (lf 8191327236412815376420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 3178833) (lf 9445732873716808532038) (lf 110512261243017)) (node (lf 1342097980676988962) (lf 95669054717996) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 12544308436063486623764) (lf 8486466149786613104704) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980484325) (lf 8707601870102859120652) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474180087848) (lf 136354475212896) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 123709622395033) (lf 1112518859728715788) (lf 123709622395033) (lf 123709622395033)) (node (lf 16712114405) (lf 120955809267726) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378013) (lf 1008913530458210348) (lf 14832378013) (lf 14832378013)) (node (lf 11585104751532957909034) (lf 9371756723147742019612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 1112516664597741638) (lf 53332690018337) (lf 53332690018337)) (node (lf 1153060609204256988) (lf 118757993938976) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 11476983971) (lf 1117015865977405536) (lf 11476983971) (lf 11476983971)) (node (lf 1468229559387750471) (lf 9371954888128416448552) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1099005867797004452) (lf 114358336749576) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162383) (lf 129753781469226) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 8781713122063677227050) (lf 1597587)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 9371810775139363586092) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 8191327221019652587528) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 96217938911367) (lf 3514795) (lf 8707908156658962727000) (lf 96217938911367)) (node (lf 24741897609229) (lf 126455514972206) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 8265105231896812109908) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144045712696983726) (lf 8191246158425383026700) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954929289) (lf 878307490654584856) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 6420178589958019465240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555767837) (lf 1112511164489383968) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943320) (lf 8781370836397368541204) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88521357582479) (lf 1008913530995081268) (lf 88521357582479) (lf 88521357582479)) (node (lf 3557138461) (lf 9298275991627431346204) (lf 3557138461) (lf 3557138461)) (node (lf 123710025212065) (lf 6051162634893771505672) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808609) (lf 8560280130087163756576) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3309867) (lf 130855843250256) (lf 1105927)) (node (lf 15503532199) (lf 117658213859356) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769480) (lf 9298023799943902789678) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016101) (lf 6051171644292049518604) (lf 16712016101) (lf 16712016101))) (node (node (lf 46732801187861) (lf 3260783) (lf 46732801187861) (lf 46732801187861)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106505241) (lf 806221308240166920) (lf 48934106505241) (lf 48934106505241)) (node (lf 958563) (lf 8707908114877520871436) (lf 958563) (lf 958563))) (node (node (lf 7969822186296669536392) (lf 878297595452440606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564839) (lf 9150539907251877609496) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 936847140192911402) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 129752305074196) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528777241) (lf 1008913531800387648) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 8412499016312405999656) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005191888) (lf 6051198663690790535176) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358772929) (lf 118758262374436) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 140752387571806) (lf 13356032135)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 15034097864) (lf 9298023803242437673012) (lf 15034097864) (lf 15034097864)) (node (lf 16040943787) (lf 7305631306099873546252) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309074) (lf 3359103) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403384971407) (lf 117661971955796) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622509769) (lf 1112482575844458508) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056518695862450) (lf 7305649321597894688782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888187405) (lf 1026927928699289640) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 9150341751067296202780) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479638) (lf 16577708126) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768237) (lf 8560289130689348747284) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454621) (lf 1026937276360065108) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 9150449844055423057960) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134604257418382426148) (lf 8117306057544056471560) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178761) (lf 9445723847825856102436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793297612932) (lf 3342673) (lf 8117540284307098763344) (lf 7379454317793297612932)) (node (lf 102816082665643) (lf 109962706092076) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237781) (lf 9371954901322555981888) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135037413930598572) (lf 7969759128750899150860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429708439) (lf 13423370312) (lf 14429708439) (lf 14429708439)) (node (lf 167130062766120) (lf 136354743648356) (lf 167130062766120) (lf 167130062766120)) (node (lf 8265118743802991411352) (lf 806237801317482510) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980549845) (lf 130851414065166) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223348365) (lf 1135014320024813612) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362559541) (lf 9150422815860589019164) (lf 4362559541) (lf 4362559541)) (node (lf 53332555800657) (lf 1112519963803762768) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457138711704186634747966) (lf 129753110380576) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 29140078370853) (lf 1117018065000661092) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 9150620980841263448104) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 127552476479496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293455) (lf 8560181056392919564330) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p37570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee15c923983e60a3a457c8d1115d2136434884ca46f079c0f1836907c5478e00791e2a46b166423f8536a467095c87a5231807205e405780e2a45f006411451e38032089245ac8b511b6478a916c47b06fa48ae90886dea45323043f2522781e646b2912c45d157d488e12b9221821a01b290fc577021a071a90ec01b0891200e3f087e391b6200a037c8c90fc601b6037800100d9486e1a083e0a4331f8c4648846a3031c648c052178abe1c6407f84a6900b23244025215919e226a442c8d11109484e0f9822aa4230fc43308448a41f198c33086dea41b013c05151998a124662905c04f241300cc03e482390d2208a903c449240b197432d86dea403107c900488187aa0722406c80d1101480e2d9845ea403095c03451ff83f20a428fec78b0ac51b4e36386d30ee9025601d82b9012947ee3a3837ca3f30fc436f51f78cbe47ca8fac65f089147ce15c8b2aa3e307cc112486191b621828f7cbd506fe2f428f6c36907c147ae092807aa3d3103422f51e785724452431c8c110c51fd643487f4a3cb230440f51e3908a0bf241bc83711b2210a446c8db1119478645788d111c9477e8e5800f014147762848562a3b714243c3859d0ac5476616f865f1655475e37f876ea3ab02bc5f151d3809e02828e8c65f0521473e05791cd8a2a05528e5c183011d4726425887ca38f1c6438a855ea38b0cec36d8612a38707cc16451c19cba163474551bfa08616347bc51bd8bae3efa397c72f0a0946ee0f98228a3730f741ef834aa36f0c341858022a36b0f443e85091849a0c02425c895109542260d285608aff422484885730afe4292848d089211615ac84850898aea162c2c09088a367004404a51b184ce04ac03f51af8cb211228d6c07d00f60db409e51ab833e068c1a551a9846a42c28d3c4470ac146963478448a34703ec25251398e2a0f2489c47918e2a1e4218dc7470edd083e184831d063600f410780af004546861b7826ea33f0c1c06883630639467604c919b80ce1fde3fb88d90fbd46662cf8538a32f1c4c27a9108a32b01a48c9c8c90fc51ce6389836b0c921ce28acc7130e71237e8ac88dea323236c45a50db8e26436a8c7c37121b546362e5911ea2cb1be48b2518b87861ef41f4518987820f828c3c8e111bd4616389836f0e65460e0ef83e6a213193c884518181fe118c253517f90de23243fd517d825a01ea798c2cd1e6121464688850a2f718f48bcc23f0c2945de2a3902aa2eb178c36f51358e260dbc89a46478e26191c39951738e2644d28b8c43108bd45be24d8560a2db10c4137516b88f21b7a8b4c13300f5458e389836f0dea458a89fc6fd227d459e33d822ca2cb1c4c1b791638c961cca8b0c36710a5457e06b853691074564441485387860f8a3edc7db10a5457638a87410f19456e46e8880a29f453c0894855865a1c9442a915991c2232a419c8c71065455e1af83e2a2ab19ec3b947718dfe1dc2467c8d1119d454e37e8770a2a31c048a6514f8fb22352190c30706414536183835f0639452e33c822aa293213c46651478e021dc2407c8d1101d451605b8110a2771c4c37b913b06661cca8a1c7130df60d94399480d91ba20328a0c51d1f8144fe33b876ea27b213c406513b8b961852427c8dd109d44e63a687908fbb1f7442a832c915723844555137848e1a5430b51358dea1cca408c6d706951f663ec8810a2670c2438a874d0dbd44c6183831a863f0c1c18f512f825a01fa896c43500f944ae22a8e00a253238444142eb8e821e3a174c2e9067e0baa893c659165544962d78129224706040f54b2b83e60a2a593cb2b09862c9a890c1f10495201e4608806a203118c2434be38a1e05523bbc30906fa1b341a54319860e0c623b9c7770d8a1dca5aacb5517960e245e945fb8dfe1dd22fac71322010fae38b82430ba2184a0a1c5f50d8e17ea09dc143066a04ea1f3c3eb06620f9a5efcbe317b61e7c5ef511f8e0617c288ec36d04dd446e0a0813f02ff05fc88cc039011d22ce24d84048faf1f5c4595117857e445601d8090a2270d9c1379111867e0f8a24ac7110929443e01c8185011d44361b58738880f0fb4203510b8e2644261b7873889170d9c1b681e8890b1214364848aa20f1b1436a848284e308fc30b426d84da0ccc13850ff86de1cda59fd0ff167e2d0c2578b44a20b035c243510386e21ce2880c3710e6d43fe59d8b4109662cf259dc4b909862cea87ec2470b96184a87dc6f70e6143e617d90f78fda236c42250bd8142028c03e807b01fe0f2c1b690bca1eb106486f50f387da016c011808f028a028241cc8d9106d1f4e3e9883904ed43c60248098907f1f5c41f50ef8ca61122876c12501b520b644a882ca1d7236c41c50e98082026a873c04921cb0b4c04d50e3813643068608838a1c3145422450df808601a286ec2cf04ed436e37a8734a1b3004c86bc2bd0121435603e807b21a70db413550d186d20fa2436c8d910d9433e08381c6a19b20dc46c87eaa197012404d50c984ca01f23d9c3cf0e821eca863c7eb218b23643fb50c3823e0d2a860c8db0ff120a64648828913b227c44e50bf88c2124a3d9c7150aae1ecc3c840cf8196033c01150bd8e2e08fc1a5469d8e2a1a7485dc2470c3142e611f8612a16f139485950b5894612ac07b8506a16703dc25250b18b92180a38fc70b0e3d) (ReplayFast.packedGroup 6 0x4d3e343934d91861ffa913d22700f54d2e988809ca693010498a534780ca0c3c1268224a68b166429a5343849a081a9a0c0ff095149e612f9278a67f04dc091834aa67b0d8c18e533b878a0df299cc47b25c54cde0f982bb0451495e16b9256a66b12d40e3533388d6490a998c17b265f02bc0ac529984c6010c2479298a65b05643a7837ca657142429a53298426008a993c5ad0a694c9602b805906954c8e1e4874d06f94c860959284a63f07dc1a5531d803208aa097c12f023a0d2a984c47326114c6e16a829f2633430404e531787da43ba98ac18d0aee4c4e98581c7262347943fe530fa18a4c2a897c035225d42f60bd90bca61b017c1a5530b831a0262984c10901854c1e057803508fe04b406e53058ed6120429d53038ca643820fcc1f90ba54c0612a90f4a5ff041c03352fd84760b9a97dc28b051e08ec97cc3c505d902e6166809a801b07bc14a82070172003297bc2bf0076023297ac6fb06ca1cd2956c03725594bce24792e4a5e30d9c13552ef81b61c1c06e52ed834a474a975c2e12356474a974c5b50a714b9e1b09130a5cb17fc1fb52e38cae195436f52e181b603743839130a5bf1c1419052dd844a08a42f7831c853f0a7c94752db90960bea96cc48f07f14a3e0f7928ea5af19fc3b486baa5ab14641bd8158a5a74a4c968c7f700c94b3e1368a66a50f007411440e5a50e0c7206fc0e50022037a966c199014d4b2e28b86de915b22b444785daa5931dac936c76324fa49b436f52c78bd2178c93e85390a6e1d8c8b550f9a1f20222962c48f15a14afe95f8300a58700241fd50cd805e07bc04490cd21b94aa616692bb0ff21fb487592a901114b061b0870706394afe1e881e8a18f431c04452bd87921d343ca51758bd245d295dc2cd21954ae6050805706954ade23184a4a18704c486152b58a96224443852b3829a145c28c828f03f21b7a958c0d906394abe43687dea55b099403c52ab80aa01ea954c00504ed1e1e3c3855ea45316ec91440f981f203f401152a7a18a0262952c19b02b20df443486d50d8a14e429d85af090d4a8e12682faa54307bc13b529f8c12100a94ec05500454a6e24d8402a5331f7c43683f8a52f0b3487188eaa52b4a1403c529380824392948c17322094a3e16a8276a51b07c4011525f82e642f2929c03d251948b62ff83faa3f70fec8e1c6872363230c43951a98bfa1de43425105815e055285fc12524a5049e020809882330464093834aa17b02bc06e50b58c16092a858c00101352cee32f91d123860a32475c2cd04f12386169868891bb182420348db80b6028246cd0c50135234602a83ed25152326184922c918f013c85e48c18e3242d245cc0352361229e38791a8914b1c1c882489f899e2cea388c70f2161181638786048c071c3c3014377860a0dda249c71109251e0638890be8e471c2c39147278e161c9a390c70b0e411c9638587248e1b1c343c047838e1a1e0a3bec70d0ef91dfe386877e86270c0c189486b82e6497a434c30923f520d64358834902721ac409432d91a20cb2433c86910cd21064348840905f21a4417480190d22002413c8db104d221e44f8886912b231c453488f91ba229242dc8dd10b520564708814911722544754865912a2192444c8c1111503be46480ee801b2324006486f9192222242bc8c910dd202e46c88b88fab2364447432d90ae0cb2077c80b01dd00363ea800ca34705d4047518f8e26463a39cc7cd0e7144263899108a2f31c5c8bc517b8e2e45ea89dc46b23450bae38a82ea8c8f0dbc32351378e2e44da31bc637227545863de9160a2071c4c88150fb8e2643ea886c713221943fe38990fea1fb1c5c87e42718e2e09c2205c3ed0815100e1f684028f1b1c543c647958e2a1e523c7c7150f1d0df6184837c88df0fbc23747378e261cda399c7130e651cc638987308f271c543c947358e261cd218ec3070639185638b8614a1771c5c85d46198e2e1862308c7170c2142e638b90b88c271c5c30946178e2e185a204c3ed081110161f684048ba70fc42e941fb861607ea85bc719216d42ce38c90b289471c6425144ab8e3212aa252c719094912a638c84a8a38b1b448e251638f82458a893c2bb224d22fe45f889191822242946c34b024e0c5406d527d8a1a49f2945c03703e6008a461c89511854a263bd8688a11314242cf9088a50f00f4114528580a2014c1a552838052042c0335281830649fe019808e8fd321a43f440838e3a3252040c081001e020a935c10d0b060732131c04324d508be131834a844f08bc009822685c3016417080a2a4fb142c36f527b886a01ea93cc26706952166196886b10b148a63968506903f48a440f51d98572476293bc36707c147fe33091fea4c714540d69262a4eb095c03652738fc21fb646d87eca4e3085c136526f87b61d5c565526d87de1122935c10d082e019a934c0272465499e4df89c90f3e2712932c5090a6d498e0aa9261802e028292fc19923a949763a58790a4b730145fa879f1811496687b82fca4af0b6c1a55255809e494e01a8078a45b14e429b87470dfe48b2922c3c1248a06d2928c369243604e2927c10d00cd49364a7896f05e625a2925c75b159549263ae8acaa48f2b34561879f1591129e38c846309b6129a922c33507c1490e38c84a6a48347940e2523f87aa0bf291ec6630dbd)) (q (ReplayFast.packedGroup 6 0x21f443b88c30faa15342a48189091a029c20582cb0bfa1a2aa4dc3550625216618283b310b1526611a86058b92181291cc2bb2471525e1ea8300a6ef4fdc024937710e94ad620b8043091e4ad41fc54958b42117a7d6c43100663eb49f7549382ca02229ccc18927314dc63ea90c50ae24c2c0c6803f26e1501e43690c500924fd404c848d280d52462d5948f8846117aa46c04307f5522e2cd845ea9130f6c2c781cca90f07cc14451b9814207a402b80592371136626c84a4a35b01ec20280f72359521608181eaa90702d423754818b1a10740869467a8ce116aa3fc1a511b54e4e284859d272551f628491ae992f0d4c64b411781da1e02087c117064e043aa3dc3550e454c3602e930ca8f305f49d4547791ae1c92a3ac311054e2d8aa39c2c724260b2223ac46108e951c68248e01083a40f2a37c7e908b551b61f6844896230c44588546b820e0732a34c1611e7d519e3f4806ca8cb016c202546381ee490aa30c34106620502a2fc04325b1517644788cca8b7291c51e84b3147d5166007931ca29345241895457803a08aaa2ad31d00f14df601a937d00f1514e326826ca8a30e04554544f891a4fd2a26ca11146a02f451e544b82d651261598088a88f18f420354458306024aa21c4c90dce1c8a8c7c4f9231d155e2ab83cf0f25510676e8efd0bae3beaa1fc4ad094a227a953c1f1088600dc0298022983301049538068856f0a8c15b901a982f113c6a74b41855a2d02608cc11183a30541bf8c189823304460b838b182530461c28397182150f620e8417204950ee813841320692d0e06b8b42a873105c81640f181ea03c40114cbf88aa32fa8cdc0412336026aa1bc695080d33f667e804119890b762268d6485b30b6416e834aa86b17c415d85f6a517110c94554338bae3a42a18c25306220832a17c3111d8950b612982511b8d178e2f1927ca8571fb40445429808201246d24ca581f6008a647c44f2071323622a8b45889e40f25a1c707063d2d0615782a71ced13365418a8109722a2225bc4b7099a2d0459b84b916712d0626084bb1929133625b8c8d166a133c64744b7896e13345a084cb1685133626884cd194912de25b84bd097e2d12a13c5410f0150968c38898a8471aac21b54218f9207aaa0fc44f1d0d506ea0d844d283b113c749541ba07a503622a8e8897372e6c6fb841920492e6e208841f1be92df620d940c96eb2e6c5ba838b16f94d9e3749366a83340ec2278e909c0f381c5f55417805650560208068a8270174203541188aa338a836c03d01b5382622a8e4e9c0f382470384150832384a703ce0920da10847034e098822107c20d8e08844308840a14ca38bae34a259fc2fd2712432a44fcb3f113e504425d84b51945504665084c51949227e264889f0982327aa07c4551ac950362089026a8174a1403f540988aa4182a03c1890ac15016019807aa80701241fd540186f20dec3c753ff81fa03cc03d50d380f601f411d90d2a44f01ec03e922704764cfa9fec159275e05529fdc011011d1fd63fa88c4a7f305dc5f153f7891e4fd602483f8a7e714540ce8560a7e3196414753ef884e117a9f6c77b172d4fae0cc80a0a7d306648e952a5a54a05529f3c4e9086d4f9602183f8a7c7003c00b850f02fa11240ac8be3011a14e41e3828310d14f8611a862104b14f7e11282290c7e450a9eec7930f1a0cc43628734a1ff193c27790fea7b71b9438f53d98d2a091c30948a1822a165440988a0a7af14540ab53d5804646dc120834a8e8b118c26e92428e871d0c3a28448a7a70ee43bf53d1801e006411653cf85c6068c0524279859e09e29e6c42d00aa23729e5c1830a6d4f263748724a78f016c05153c58e7a1dfa7d6c055080a138403d4fab9f563eb43ab8f9ea7871ec41e6869705d54f068d2878ea77f1b0c3678486a77b130c3914c998e02467a64bc0bd02212fae64b8bed17d618745f44c97993218ac3128c969933326c3108c98a777142422453b98bfe18c43eb8872a76f0f3c3ca53b58b5a4e4a9d9c17d01254ec68d3855f079e1e3a9add35b22094ebe1e38868a75b14242b053ab82ee4ea628785369063223c41853a78b3a1e1a9d2c039030a023297fc02925fd4e8e28a93a182f2441209ac50f02b1048609a812106954a9e95387dea73f05cc0ce9104a73b0694050539b8db219929ccc2cb01494e5e400887e905f20bc45b47e98fd221fa9cac5090abd4e4e3b48534a72307bc105538f90ae21ea9c6c02923264bfa9c5c2fb013a4e268628842a6db0b34862883921ca00249b6520787da481a9c3c60d06954e1600b807ea70714540da53818cbe438294bc29b252d4cb69968448a39f06b48e753758e0a4dd29bfc37d0e9e112293dc12d24f54a6620b9298836306c4050537d802e03829bdc5130cc611229bcc435010148d6284818524694dde400930aa6eb087c8985349821a4d229b9c1b323a54dc62a5848d08094dbe169809ca6db0a6c13b48c780aa101c4638404a6d701541f6842b11654da60058276a6cf0d54390536585aa432a9b1c5cf0815019e03380c2a6c314e429b86ff0e861b7a033c00700cd4d7e3a7828326754d761f6842911650f263a683c90f1d4d6e1e38158a1c7438c947535982fa023a9abc1ad23a5207e40f81c6a6ab06342b89312a6a7010c0148419245a4abc97f5351813a) (q (ReplayFast.packedGroup 6 0x212c020825100560c0417d806907ae0b4c20f90692236419a591c2cd017223769c482fa903f1deca64445996463dfc46e815d08b215a40be817920a6207c79f803b020e0f540e688211096534c8f380911fee0a4ca014b2382ea237646e8f7f29d611648e585af0b66443c01d8f3f00d62d0a46ed45311b92ab6222869e91bb53ac0498293036e11640308fc700d60944015808f2232003c79f810711ba40f42d5859b20922c8c09d905b25321084a238a1291bb3f1c128806b0ad2115ca748aad0826237481754eb903e514e01d808ea2371a9c83050cf82c6433a22cc4590076023c88d81751efd500e18082fd04ae0b3c83086a920cd446ea0184590076024415c8ff7011e06dc1ea911b28a653aca77c17d20a553ae20685830b1241248348423085e1aac817906120ce470e2ff82cf2385514e0308ac307ce1acc355906120ce095c1678a6b15360d9c11d826ea807117c88dd11b2733534c829511b88b22aae01d935888b33f1c035881f04a2443c79f845f207a2d0c555902f00b64f1c20386950d6e18f4533845914d52d0e7e3825100c2412408594711647287488d8a6695573f1c015825100d62aac22f903c955712b402180610826299c034826d0c96190c3ef861b0c7a2b6456a886d15ae1b942e493e50bb21234447850509fa23341b6872516860d545554aada07a01842b485ad28e251bc55648dd8d72237435e4aad80c24124a389220903f2c8c7bf905300d63f1c0158251294a40f422f8569280640bc0218aad001e00e40508f3f0312041c0b1881f00c92ab62b48f7f011e0244a2987e70fca212c8f2849d27322ab2a29cf7f0056098c82485b707ce492aa01c56900b64f1c46d840505960624246855520b6152c44988971096208c24e8aad01252c8e82994d320a601ac7e3825100c2117c0bf85b91e7e1214824810b08e6500c20b8421205e418402d88db080e075c31e8b22a8072ccc5f2911b86da446c1a282688adb169c22f406b9f8e0944030840d28a653ac035903d168a3a4c95f8efd0ada416ca528569221e3cfca788f7f0b1a041c8248a1309ca06b49d6456d881a4afc77e857b0ada3dfc82991cb2603003c9f552bf8ad200ac1288041183201a422587df20a6431443692930172419c7fb865f257e416c2a193f5205e143c1f691f4a57f14249dd940707da40ba035d4eb00c2514ca6d8fc704a201ac74982a905922972035c40d04a201ac7bf92bf00da1f9c425930107aa2992980c3d1054e0c0295fcf7f005609440e1810d14ca4124211842f07ce40bc83086ab21ea419a035c569081a00ac128817f054e3cfc035810302164124211842f205e418402192bf28063bf295fc02b04a24c0460c87e70312212c95f5403820615a4a01819903d1500e1e894030146029400781d1011d500e16582f9108a210c423882710da48b483382df001a3fda035c2a70ad21034015825100c2500ca778efd29e6108c217902f20c2010c03587e70fbe212c436922d20ce1aac83494f720a615bc82d81a5014a53d40f454f7a396060c00781eb014653d61e882cb05f153cea799048a807500c82482a7081a094403094ef1dfa53cea7990690d6610f40cc88daa9e715d42c0905b20a653c60d291dea9df01b43f387df10964314180929320ce1aac1eb9068a807103401582511aca359c27d8423085e40bc830804300d61f7c436922d20ce53bc77e940314da187453854ef85c24f3c09054eb80c2514ca758fc6a9db0d8c18c54eb881a00ac1288a6b08ba40f422d887d10f6212c8c980690082010c77e902f278e0b2c15382faa9d3094422d887d29cb212ca4b4aad82ba220224ec293247d02fe02d8d651ace4f1c46d83cb017e10ac2028407093a1a54123834b267e020413386b50d6e16dc22f40bfa78e236c1e581890596016c6b28d6720925394206842d084e418481e86b705be0b8434a8ff70816123407f834b29d253ac7e3803700f2040c861836302563dfc79f858d08b621ec43f886f1046135c26a81c7017e29843128aaca9d70a5412987d2a9d33fdc12682611f8e0a543e9c1ef05f61f4c42254e5a0924f1c46d83cb03120b2c02d8d651ace101420388c701fe1a541238025006600d401b834b1d263cfc7e394e50102099c85c86b50d6e1b6425294e78b4a117aa72c2a91aca359c08190c31efe057c04487f30fe2212c8f282fb05fa071c12983db0b1a418483486b32079527602d949ca993532404d539589364e52a71c05500f95386024922ca9bf00e404854dd88e62a5a925c51b20d21dcc1ec924aa9b719040a154d982ba05ac0b88f3f23aa414aa6bc77b20d153560968080a9a7112c81e54d189f2440aa67cff705463a4aa66c0af2522145c5f194cba5de120c06e522f801e48baa64c7ff11861a22a63c01907d6101aa62c02b260152365388a6b14ca1cc43d486f514e5470e8e1948ca9871a1c420c841118953062fe85ff297f40bca5ec4272977015420354b988ba2bdaa5bc6c90daa1dba2e5c5cb0c2152d62dc845ea967225c4008098a963114c74954af881a480aa23d02f288e4182a56c45d15ad52ae9068efca95300cc048454da61615f43bd818d0ffa22442a650f58086106487a92af2459529e0be927ea94b112c82941978166065c0aa54a386c20c62a50c1691101237602d88dca93f17bc2f386dea93b) (ReplayFast.packedGroup 6 0x4184a6083f91efe2b8c77e80bf241a40bc89b9351081a10c4824858320a6142434388bd10ae4b9424684b90abe1edc581535187f6416ca73903ca2fb00d48be4ae3a07a0fec82d85a50d56545a1fdd03d00d638041fc8f7f07f615a42bb917120910fee81e86ab20ce01ac70086b320c253041fd8efd017e483489b8af508ba16dca8c904887f740f4355906700d63804359906129820fe47bf818d26a10fe681e83f920b6169c22f951d07f61a5c165903d00d638041fc905b25da3bf42d3840d084e40bc86587fb10ae4fd424685150abd0fee81e951d0d5641a4354906107f2416c2d3806b1c020fec284845f20a610c4a8f90490e3a160454d8af714d60bcc39c8ac287f740f4a8e86ab20d21aa4830806b1c020fe482d92ed1dfa169ca89840d084e10c4817904900921c74a9085610abe062404c87fb10ae4fd41fd8ae32206242c8d24ae3a0c241a481e806b1c0210c4824871d2a461ce43989109228643ec37c86f5291a4df429a86211e7e414c2398ae2aa472bdc25d8a26aa4340f435490610d5641a40358e010862412438e8427205e103424693f510ea200495d8ff723ea006c1f780151216518c8848078aa3f41a4830904922161c742c08af6aa3b01ac70083f920b64bb477e903d0b4e545e833951708bd546e12382ec834f1e240d38562aa3341848178415152a44dc56b5517a07a01ac700840d084e10cc81790612a2b439c024917f2459544e1fc905b0ada40f2a88c43129290fe681e806b1c020fe4a87c43129694a2e569808100aa101c03d823f006e050c1358af306de148e3148af687f340f40358e0107f2480c82990490ad614fc2918055017e10142038efd091a17f4945906705a6535c3bd90690d6616f454d93d9048e1b6417683410949535e34588bf0a914a2e6b3806b1c020154202913b017e3bf420383ed209240f435486ab0d2a183c346906120d21c74a6b8aa1059a11247fb84692516129485983352a1b09ac04054d7a206442c0404523a07a0fe49019053209215ac29f902f091e148c77e804929ae439483386a90d56418483484150e3a2b4456c84a9066a4562a6bc48f207a1fec3fe885711224fdc2a4841520c21aa435994d720cd52cea59854a912f200444b452380d64fa470043f9a09214fc81e806b1c021034213845d086640bc830848f0a464fdc97283f91dfa419c01f80a1033e1aac25490692a1715d45734523a09201ac700903d084e40bc247843320c214fc43a88010a4615d483486ab20ce53048738efd009e0284906819f226e12a45754523a09201ac700903d084e40bc247845d0a7e359c573913b0952128c07f86c90daa118c9fc877515c2414c2918af8aa134424a83d10300f140f681e941d273201aca82d4a71c01540e04e9501a7120bf2a7fc3d70eb61eb2a7ec43520c153ee1538fc6a9f30ab474954f5854e48fa5a1c17d011923ae03d864d00f111660f790dc80d711647498b4511d61164749802700d6418412b82ad05f60c0416583d720d21aac83390f505a640bc9e38efc80d71acc83483d70d52419c0358efd05a623ac22c8b431d25536628494d880d71acc83488eb08b23a4c0358f7f07b653e4a7a80a2a9f353e40c486b320d201ac7bf83db11d61164749802700b640bc1f382ad2926059418087ef0fe2464c8f28263038a4124031842f157d53e6359906900d63dfc1ed88eb08b23a4c05294f585962d0e15682fc80d71acc834806b29ea23ac90186410c9a10bc2129049205e2d0c05080a5001e0064165822905264ad61eb82fc968706240d2905b0aea4ad2035d4f511d611647498fc700d653dc1ed8b42a9ef09441548300a9eb1164a79d2bf1d2547de08591f6a8d716241ed946aa9a7016c01152bf88a6414a475c8eb1086431442287ed08b23a4ca698efd257e53cc04380270332524c7bf54f388b23a4c42287ed29d7009ca74c2ad01114afe22c8e93108a1fb401392bea9b3166c2b152bf855a4afaa69c02700824a4c87481270172419c16581891fee197c5958293257f536404448eb908a11647498fc700d60aa4227903d08a6414c4758b43a4063dfa475c7ed093b009ca49445988b23bf402088eb1efe4afc833849d1086211c862919301362d0c7e38251005601940838f3f288f05e488c449da57e419c22c8efd11d63dfca238fc700762d0c24e8090a88f23ac7bf825128070a9ca4b52bf88b223ac7bf8efd00824a4c16987ff0ff6212c8c9849d0122009401c803b1e7e3f1c083825100c94a8e08691f7884201b25a1c2cb059a47dc7fb48eb88b23bf40ba88eb011e024c01d82931f8e09445a19067240f4a4c16988dc96873f1c128806b00c21aa422f906104da16e45338421209123ae22c8efd008240f45a188eb2526026c05c906705963fdc32f91f31f8e094401592bf28de01a2475cb4308b23bf481e81750ff21ffc86287e321d6212c43b844b08b6414c2b492bf0a1e14dc7e38471221e00ec04a8f3f011a3fdc0148293059a09dc47582fd00160e0c1bf80c69687116477e903d02ea01040308d651ace1034a388413083e40bc83094472806062404c87ff1096112c82985af0a7214dc37f8479240e419c35c82d30e5a1d8436f860716863f1c01d85e5011a194414992a296870a9c5a154478a1e5292a01c17527f6055288dc03b23952d0e3fd91930ffe)))) (q (q (ReplayFast.packedGroup 6 0x3be01a811b015a037205dc3d3031e072405d81ca8157098412d834a809702ac0258105092203ba897c435225d56f616f80a2ab7703cc1a54315862a41b291fc2af247d56e601180ad24ad0a8615092a0a70f10b445c9387080d56de1e282e68abb15743e855a9806e0984ad455b585be4832930c1ad24c2056a45bc2cf0d11219e43388b6ab6711fc91855b181e602cc5f1425d87b615f40e4422f84ba08baad7c17d2b5b143c29d55ab82c20732ad4c3150449569e3bd94d6ab4b02bc0bc80dcab47143c0ab55718a2a55c2aa7c8db2a9e4f1aad0c2cf0d0d567e0bc9520ab3b1a1c4058842ab3705940e453318a1e4cc2accc58907b2072278cc16502d63c62acbc04f006e46daacac04f00b610f2994c22326514a1e0089286ab2755c40c341b180ae06c278dc1651e3556461f6843b11fd563e38b871900b6102aac6c19902ad3c6e0b8816b1e3549560929254ab173e7c0b68f1cab131c5c20544d988c61362ac3c1890a9d5616186830902b1560e2bd8591214956060d680a0aaff05dc0cc926117c555f61308078aaf714649655579888e19faabbc1ab2659494e0cd928d24a555d60d280a4aae700540108224aae302bc0ad556f8e0a44c295cd1ab2571553638c80ff06955336079813ca87b05cca665431806250c2959c44725654c6616a9318a19b0a6486641a78b52069aa1dd43d287550e62109438a84f12bca1353bd8dce4ef2a8fc2bb2a9952fe257951ea9370ec4a5f473f876a1cfaa4cc62129314f26374949aa4730d549e448a78c42229a8c7c65924711f0e3e1918e83f319840fc474581ee1d1289dc7192275191e37b8646aadb2c2c56687a7161903960728226aad7143ca36530782f64c1aab4c0f30369559e28781770a7155961ed82fcaac70efc17648b387da22ca92fc035024a497aab0c4272405542e247950aaabf167c29b555d885644baaadc0330119556608380c0aaaf107494151d582f64752aaac5ab08bd4d1628493449193166c46455538aee123c2a551eb806a47aa93dc035009e49eaaa8d1d3241a553e1e582e6aa9b00dc13281f32a9717ac1145169809e45a2aa4c133086d071e08481c6a35b00cc02a84271f5a46b2aa3c2bd011955160668022aa870104985535d80b64d72aa0c44923f30fbc8fc50f38122108c02d93c721e6236c2038241079609f434a82e6aa7f0624050553d82fa143c0478093002200545f18159089206ac141932ca4634e940c28039015e143c9d0923102b2037429d8701078e21a41b182b92261288e2678a22aa771be439851a989364a6c8d48564a73f14549cf55398cb20a2aa9bc251008200aca9ad53300d152ce0c68571296554ce3ef9531a18a02e2a97c15f269154b623184a2aa57075c03d5529883248b2989c18d2625549e27090b2aa4b09fca91c3c510d154860578152a51b0fb402f928c8d371a6c224551f8a86045a99ec70701ae4cf2a8ec6e50c5654661ad8720a8870d74a215351876a4d42a8bc6e30e4543fe37c90feaa27192c88554f986be2ceaa77c7c506d6436aa3dc6e928f5539e37a8730a9830f343c954bf8f3a52ae39e870ca6334c64947473f8e7e1c32a46c70722014ffe2299042a6fb0d84382821b063d4d4639f85450e19492e2279034865b1bec9254047808a011c19652a986ca0c72925c3650e6d489e1b286fb226143f60f78206a1ef1c1c06c914c96771c04898485385324aa23dcc3ed07de518a291c90500450fe61b587b910a502fe2c6845a80d735946b3806b1c0240f41fc8f7f017e41a41ed85231dfa013c8e9920d167642c422e843108664124830858f0e3a1ce6561873915ed42c61e5807b00fa4ffc913812b04760d2a59dd0fd1d2601ac70085231dfa483416583f91efe02fc83483db004a00d401b8f3f1f8e057c1548a5185fa43dc044452387f23dfc05f906907b640f40358e01012e148c7fb82cd14a23a4c019809107ce0a4c54982fd05d21a5442190c5257652fa528c5231fee0b341fc8f7f017e41a41ed82992a060bf40c4818d108a210c82d87ed218a1454528815d02be441479f4a51a1620222291c3f91efe43f474980bf20d20f6c29183e7055a29f2291c52307f23dfc82d818d21fa02fc83483db0526540c16582d320ce3a4c1fc8f7f017e41a41ed83e7167605945288147147143f61fc8f7f017e01ac7008033011e0f9c92594ee8a470fe47bf80bf20d20f6c0358e010a4643f483382d32a060a4c9a850fd8cbe0fe47bf80bf20d20f6c1f3924b11fa4eec8294523a07a02fc0358e0103121454291845d08661584a9086b48a470fe47bf80bf20d20f6c87e82cb0a4640bc86587ff10960bf4149806b1c024d46a5494f8a1fb0fe47bf80bf20d20f6c87e906705a64a2e1f38a92a1fb148c817903d0d52418487e85a12702412420a88fea1fb117c81e4ae385a65322291c189207a025c05f806b1c020fb402a842726d6101c20284a10a464e041fc8f7f017e41a41ed806b1c02419c35a82d30c7a2a4c040807d06d200d409e4523884e015420385150d2a546c35a83c50c7a056c008807c87f711fc27f40bfa07a1aac833806b1c0202fc16582d3295502fe81e86ab20ce01ac70086b320c253041fd905b0b4a02fc54d8af527b243f489b86c715e64dac213928b0bea148c56940bfa07a0fec82d85a50d56419c0358e010d66) (ReplayFast.packedGroup 6 0x19f6185830927e10b7633e82dd2c1e34f233ec67d04e60cec19c96dd1a020b941668d1306720cbc1f083d515255b76689803306720cbc02791b707c22b161ea88fc8cfb5bb433e832f067609a41848307158a0f546888251198729841bf8a62958b5bb433e8339065e0f8419d826914ca0944694467d86720cbc1f0833b04d21b6c36583071986331415383d514fa5b74b728ac50cfa17e2b77c39517915bb619c832f07c21b5c36591171a260f54b7296d90ee95bae15c8288add34304150428986760ce4185830905120a3c32f82ecadcf104c97f560f8cb2583a848c84b21215b9618483072dc72aa4558838b15955b8666982511a715b7e9c4923eadbb29941018aa8ac1f0c2c18482bd051d362e184830d2c1d2e0e184830d1706362a94ec03325394e0e19c833d06120c340a993832b095b6e2278ce2a53b0c2c18683ed25395b660be96d6a4c314549304b838a2a056a5bccb8307162de2b6bc50f2b095b5606e836301c55b4e19983e5867e0f92b68cdf9083637fab67c41f083a411a73cce791ce94e6e36a939aad9b03fc2525369a6d2030ab65c5cf0c2559960b18e8c89331264b3256c983120dfc0e256c7889a3dfa2f1c5e90bc55b1614e92a0ad87112c74656c18b1a51bc13156bf889a3a4ab5ec44b1ef15aee2258dfaad73112c79c56b78056493ab32c0b52cc957c61b195f0892f166424b93b0ad6b233c40b5529889e39721ecc0432a510ad60b08311056a1d641ec56b3a2762f8ab58cdf72d5f113c6d156ad891e517c3bd96ab90e222442a45273893a49cc97f56a780565a9ab54c453206d5a9e12a90f4aaef11447bc4867a6b2143c0be8011002a55dc5f143d987b2219c33556a588aa5a8e2288e8cad4311546d1569f88a240dab4ec45120855a6e2288f38ad3311447e0569788e6287ab4ac4511bf54b0e2278e94917b1a1c45d88bd21d6215c9618276ad27114c6ad56918fae18cab47c45520cd5a3622890668a9f1dec2ba848f0a9d529622694a4ad17113c8125689889a01aab43c8912aa55a162278e6cad07114482852f3882a4bcab40ce6d089e3ef2a61d4c3254159fe226940cacfb1154745567b92d6080c4bc40c18062058418880c0acf303dc254567785660a8c7d85675acea393c0188e6caceb00bc0168f22ace7209c40d56718bfe1a1a66fccdf19ba0d2a73cc77b1cf159bea768080acdb03cc9704d9588625552692cd931b2a0d2a691cd231a4a0d2ab35c37d02b542762bd909cab07161cac148118d9a2042b34c6c70cc9599e1cb8b6caabb0da409e40b188f602c406e525380aa55725c6c04125fd2e2e0c0925296b32d645c586251719599623c846ea2df14248b75663945e1884522566180aa109c202565f868a0ccc09e565da7aa09141a5565b80aa109c8f5565980aa10ac03f91850a0d30a626484c5185142762c8909ca523166c948555f8a120604aaf4ca7891e15d43bd8ca6acaf111c29d56558b4245bab29c1f7052149962cd9264aca310b4202564f8d9e120ab26c18d21e14c8601a807d26420202b25c37109f204f2a6ac43529a959261e381b4ac8f0f1c0aa564586920cdc09e5643860e0c2c11254e3884e538a9c8c25527214ebe8ea9331275e48f2b20c7550751582e183960a87b31d641ec83a8ac7f03cc09c563d8ef2491c3d087a315ed552603c954900f958ee3628320ac730c241858290ac6f17e4328563580aa1022667c60703f133366678ccd069558ce2648724ac6316cc29c519d80824672b17d34d25114a46284940698db1e743cc8c6ca4a7143c0cb8181007a143c94880af24a517d698688b289e71be427985f4a2470494891562d8a6a45ae23e916aab5b013c90690b1a162474a91ec17b2b5935ceac78d72a3ff0a448ff923ca657166c99555ed809e04c401b92ed07da563cacb95ecac5709fc05356298bfa194299ac4af2669589e2bb8880ac4b0dd49985623809e4322975c04f02624baa8e7c17b239d588621588c6ac3f10d4864561d82ee568ab0dc3c504fe0b9ab0cc5af08fe14f2ac6c1770a1e5632afdc12908fe57eab0bc25721e958561ed81cc83eb0fc40fa8022ac2715f41ed81caac23091c30b560f8a1e056aa12c70d284a164ab06c12d08fe141ab05c35f069558262c8845aa19300dc8644fb985520a647dc560780b6101cb02d3c7048e553ab01c17703c94c0698091a2ac030b0ca2250c3a18649e403c55ff8e321c542b255fd855e1d74335460d880e236c30681a3033e49e48618080abf7060406e55f983e60a42afbc2c9051557d63da82eaabe706649fc55f1a67a0c74380853cabdf119c24355ed87da4f1c46d81a323564f54123957da276102a098c037026255f2af5c23b04d557a61df83e2abcf1c4c28255e587ae3e42af1d0dd106e4cbaaf0c10d020e3d12aefc463248557763e783e6ab570424ad555db8b5a14e2aecd1e51091575e1e18792abab12349f255d38816182422055c9ab921102ae8c311040d174e0fa85d2ab9f0f5499755cd892e1e1aae5c3db0ef61eb2ae4c49b081546ee01d82b923754cbe167829705f922b60bc932e8c0717244568602862b10a4203412b82560c52ae3c341068a0b9aae2c6d90be1570e0598022ab830f6c2c881caab7f0c1c185822a89230854a5143d380660b0c048418f8bfe5682082c30706161b2c36d85f10455)) (q (ReplayFast.packedGroup 6 0xc74362837d012a1b0cb0587050eee0c1c5b3801f250e570c117823b1656449c72a83bd06c60c74362837d0cbe04fc0f081d51e1213948d382d9175601ac953c4551d1d3c2622f86b696cf07540ed8363063a1c141de86c32c161b141be80950df61b248a881e12be21ddc99e8103060e055422392a70a2a19fc595813f05b20b2c11d824724ae091411480252f0613f42068b671cab0ab41578e9296db0ab41578eb896cf2eac7848b6702e205bc72a4b6796d22db428e8b669e13389c8cd8f08af0742dc20384aaaf030354066928d095611a4882477783e207cc3bb42d9877a0d7c183871526464af4b0581f705b2197c1455329a65255baaa2c0d52a8908e611e8238aeff501c3ef577d82664de2bbdc13300aa10aca0257798d2e0b9abbbc48d0bfa58d2bbac7690b8d557e23f955eaee706349b75771842a30aabb7c07706da193413742398472008a446c701063914a60e6881b111a14a2bb6c7490f19535613294d489a7123c2ba84d2aed708ec17657698b6a1da429e57678f120f2c2b1576591b6028402b84a8aec71964146420d80560192104c20d000a0822b68d7632da2377abb1c25304a238a2bb0c5d720a15d7e2db948ea3630b548d8539187da10f28ded1bd208d31ee2aa934098ef00ac9c84c7398f631cc2578c76a43b487405145d1a08e50e46ff4401a276008c2008101095107ee12185d103f55d7631682031f894e861be80af0a324cb29bfc33f066209a2860c0b9052a43027d7c4511f5d06be0bc8515274222b40d7809526fd55063b1866f0ed65502609c5a7034a06c4052839f1826490ab94c03921e54c560249314a61f4c3c412538fa71e116ab5ad3fb17c54f6623e9344a3ff0b8c0534c1588ce11940ac4c138daa1444b9c8562873f15842b285132e710e661cc8c13074a0e7c62f4c13873230741d18c1287330e641ce83951829314e38184890db2447a615c3611675309e11d9728832703b425c81932d6a1c8a612c63927b12ebe1d0838f18a52eb61bd91fe8f7f1efc3c94bab975630945d6854718552eae6138bab0a822eba613c5430a8a309a62ac38107360e4c62a5691ad2221ca86fc02b04a2437ab93c2512da3095c7e256218f425c9aa69d4d32c415b3eb6796d0ae9b07448c4404b8316012a9f1c01b27c5231ea6988c6a6b7167cba64459852a1162379c0af26b50c4e37983128933145c24c56a9889e5aa218ac05b06294cce007935881f703ec9994d7d946a35f2464c5091191019e0148066a6c3111c9b0575b8e9211221fdc5ab07f55d6694982d3269d5d5e3fd825700dd517e20b945eaeab54048735753882a5452ba8d4bd006618f4a71574f820e4672ba6c509279545f6215917ca3e70b2c8f953cf85c24f3c95c538780aa4e1aba5c5b9291d55c60d783792ae1432602a90c8ae9300ac1288068902f205c0c9541784a2505aba3c14d051d5d1615e8659012211240098151051d082e155820aae8756f432f82df0032006c22480a502a24742ba0c42f2aa9490692087fc80bb0174059840501fe2f8ab9fc1e303ce0da409f4fb985623ee2b9ec30706c246aaa95d1d3009e54aab9dd17f27e946c6a7091b12ce15ce634b83cd0f1d50cea198e6cae6f004400b807cae6b0ac403557339d1a11cc7275731877e0f2c0f4572f85d20f14147572d8db242cab95c3cb05d95ca61e5954cae4f1e643cf8c7cae4b0cf436e84a4ae470d9caf457219d0e012472148dd91ba026ab8fc2cd27e202e20e3c577038d4d560b19354ae3b0fb40be850f0b56126422493e326c2173c203519d831a4672b8dc4170086517c9579282ae33017cb6548bf917e1a12b8bc47f0b565c56287817b0a6d1a6634c82472d955c4e1ea9502a5d31da497455db8ed2576ab6dc17524fd58662558500a24b44940c096db29f25862b88d27d27695c3e16982fcae1b46cc0aa570b8a2a51b292cc3db24b15c2642582fcae0f1fac8629292ab0356040d6926100b256dc052564f833a4fe2adcc6f90e6d51de0d68562a50b009c0445107809e029a42cc1f32b710d4e07484d110b251da189c353017a0c4a095c6390e62456436383330c25046e31f90fa81af1214057812b2c9e5c1c8838037250a5c2406b811b069602ac0f8822b00461c0c8fc5709890a02bcb279707220e4bbc24191f908ca008c0ac81f306f9593e361964eae0f1b74365848281eb03cc07a80a0ae0b1e645655181ac7a2bea3c3c5090f0e46048ed5703a1ca5c069cb845aadff028c1e580a0ab175bfcac58e66adff5bfc75a815f1eb15bfe0b181671cad4c7601b931d00fd570e01b822906c202ac94295c2ac2b1624b0a56fd8cb2194c7fc56fb889a28d2b7cc04f06760ce4184918f05ce028ab7bc05b080d5b6e0c08129254311fc06f4a359aca5b6c51a82dca18343049504a35860e445c0bf8d291a1e0c44b6b81751ab205bc51a56f584a254d2876c03521d954d60209534ade70c2c183803b057e0892b78c2991a81534e185830d07da534ab6bc1772dad5bb632993ba99ff0b2c16682d319fd58e612982fa9b271964b1c4d7586222eca6a2d0dd059e350e41b82fa99ff0c2c1848d4323a2364a039cd45059e0b4c67f407180e601c40114d2d9aea094c69651c9a392116ab6ec10d14414fc69c482f696f30c241838b7916e5351668582cd1a890b7622782dd19c5) (q (ReplayFast.packedGroup 6 0x2d5c5af46039486291c3158a2e89fb28bc3bb862f0c5a2e620c9cc9f07822e740fb933d06c6064c223815702b6076c64c919f01a22eac00883e7027a1b1436386fb0e0a53b49938b4d0c064a1c8dd82bf2e6e1994218843509ee13948fe8a5315e22b5215bc2b7055e3afa0c9cc9f07822e740fb933d06c6064c0ed8c99233e03445d5813d0d921b1c37d870529da00dc5168bff169a180c27e8bff006e2e1402a842b00f92e160fa84e5222e15945298af195e2413c3ae806a95e32c04584862b14e513f65ff84fd086210d4272856514a62b56846844b214113f601b84fc95a711440354a2d8326076caee4603842a024227ec4fd2e6e01f40ad80550a2a23020fac61b0c2a2b3a0c9c46f193e0f040fa8b9d03260eae5208a2d0a8a292a0c9c603196e07dc64f83c102ae054c00b83632a420c7438286fb0d8e02d4a7695f90a1e00448a893d703ea064cbc183ab17f6295456986a30d5a184a569ca47148229243d2905e94ab023c1634a458e3e28fe46f873e8eef2b4c5c243ab842a023433f877683270d8c18e87050df61b840fb8cb729da57e48a881f5193e0f041d58b9d267a13f409e81b714aa064c10a867e8c0732dc0fb8c9f0782054c1b19521063a1c1437d86c70dc202d4a7695f903fa45449eb81f5173a42dc56a86670cfe085451f83e7027a04e4351842b0c32290c5198a4b145e2914b3182330c0528fe1e083ab036e07845a48193948e290451f8a2d149228bc3d2835b03252b560fb8c9f0782054c05a93d7216e055c1b19521063a1bec287801122a207d45ce933d15aa295409c4ad586c6548418e870502a6004403b808f058e2fea52ac3c103c20f740478a3d148229241638ad48eef2db451841f583ea11be0f095dc83eb057464f83c103ee54843bb40d5862e033406a83072a8a07d422184450f7211ba3bbca5507ce327c1e08cb7173a07dc8a8815d27ae53b41b18139006e0574047933d0eee0d8c18e86c70d920574af8815302ae005c00e844705220e3435686a30c265e0c5298f1b1d6529560ae8c9f078232dc5ce81f7267a0d8c1ee8a55063a4544af886c90eee054c0ab93d70022005c00e8447259a0a440478af108be42dc5298eb302d63d5a578cced1e5e3d1c7ab8ec715e23d72676c16b1d192bc62bc82cd15350e36163838c8eef05743bb8f0894b705ac7634a5583ee327c1e0815d2a41294e52a8af114b615045294af18a8615145784c9f83ee0d8c64f4cb783ee0d8c1df8c9f87c2582c0ea81db0d86548418e4b898d920c725b4c38f16d12b562b28b4915aa14745c44ba38f3e2e8a5d5c36317552ffe287853497f754840a9928729d92fe60f8822897d7110c29b4adf898e12f456f438d97d62aec1c68a8a97d70e941c88a7a822f151c08b4b93ad9e40ea52acafb15ce151c52a4b878eb61d648294b5d9bfe40b4209903a96b72d642618b930c4a2d6a5abcb570c4618bc5ae4b5796ae18945c3446f88de1d4c36f4b9d8e2a0f0cb054b898f4a42925afcb8916be189c5ce4bab83b62e460688138969b03440c34b4b8f322fda570cb5316c20e3c5a74ad596d60e3c5bf4ad396ae18ac5c44acf83f22faa16cc16b1e7107e60fc861f0c5a18a45ff41f983f2188c3138bfa83f32fe43178cb683ef0d8c1de81f922621b0c362960b06fa07dc16c861b29da0d8c89886c315c20344913956f07c207840ea8129024a441413684432a8a092421e845f1c0d0b661de81f929da0d8c89886c32c161b141be81f715c21b2406880cd01aa489cab7933d07c20f8c0db81e103aa04a4092939f0f2e468c88294630886111caa28239048a0a2c16486a3257a1ac4356843b0ba22b4c56e8ad5159e299c5688ad90a82547426182d895c30d8c18383ed261a5512408c059014507e61de836303f20f823bbc5270a422b82301c6830c0514966ab8d530836358a117c22f19b205a4677422f82e2059468e41f986c60ef43bb81e103aa076c1178b91273e2d2c5a68525169207e4b05881119e202541be41f983aa076c1de81f88a4b2e4499e81e103aa08bc8ea8317025203540ed8363077a2d2c5a68d812c1620441be91a319de33c4676852511b62eacbc29127216a33da5d5c3bd06fa09fc5d5923705da0abc3518cf68a4b15ac674848f0a4a327a6c0c1d5045e076c1b183bd0eee07e61a38317060e441422187510a2e4b2caa293a10dbe087c12481f897234cf40f081d5045e475409481db06c60ef43bb8d871b02441422192cb17225512965c443088e55149d08245165536061de960b0e321c4caff8d851b0205c4a2d4d8783c2075411791d503b60d8c1de87770a7e2d2c5a68b4902e24b2cb05881106fa0ab45d582bb08aa361a965cb49062e0ef496582452f0a2e445d583a515f229642a28b0c97230c5c183821f17214b2eaa2844322092e5e247890297230d1c1248b910ea244125c8c3bd06fa44140fc92ca969b1ef489c4b4b845e076c0ea83bd0e325e04b054b4996922d2c5c78547172d2d2e2a2854317212d265a58b490a822d32bc2c8690e8e449c3ba55c380b202828d3cf091482147451e50b58eba3c265248ae50a3e2be2117c3bd06c60c74362837d045e07840ed82bb012a57c4b52806a96cf1154746460f849642d4307954887ff0ffc92142d991962354894889d022e2954516851f0b2508be0ed83bd06c6) (ReplayFast.packedGroup 6 0x2e545cc8c0b188a19e430e8c409733187c3118c0f0cf2313a5cacc43181a314433c862918992b863688b53049a2b84197833b04de2e54a5e8b9895c31b446b486d1172a19345708407007e093455d8d0095c309345704b999ad22b866808ae11a912e5631e91c4970b19ec3cc89c696c300dcadf4b53adf6353a5a8c307061a43b21c8c45519f10e26184830716b22d543e6838916a60e2c1c88b5096a70c241838bc907462d4a41bc459106e0be25acc309060e2d641c196ee96b30c241838b5106fe2d4a570c04915770b4c46e43898f2e0ce41978309060e1ef43e487cf07c230245ea8bd1180a2fd41c4936716c2232c0e8918726a22e9a559cbe117fa30043e6861d18092abe184830723de0c241838385072e2f22530c6d106760ce413982cf08b20b9c5d88bc7107219ec4218bc50f3a0be2368c6db0d960cec1978ab316b21b4453086670d4a1a8cb078a3515c2445c13787331a7e35ec55e8d2f155e18546b894c50fc2209c63b85d516ad2abe5308b590da22acc197833b04de2aec53086a50cce28d45ac86d1222e34bc5598abd1af61a8c19786cb0e660cec1378ae12c1e2abc02d8b9501452abe0158d3f06760ce46828aaf05ca2e12530ca611ac92e5634a8b56970b5bd45df8629178529865308b5b889a353a530c6d115661aac5308b5a96f31d645bc8c650712317a5c1c5d714d9298619786cb067609bc36b8339060e0f8c3b78a4f04ae2984532839714e52d6e5598d6095ef2af45ab4a4f949e3352368cb59253a2acc368809717062bdc3338a351af635c45578b5b0092237257bcd7d253a00cc19d832f06122e5457b865f247609ac5c2803f009246dc69688f2970b11345c24af7812e0cec19c82e514ee2e2457b82c2972b0c2c18482cb059a474469e4b8991ee237401f91b6970b025c6bd8aaf1a5e094c46e4b838d4a1aac36586d706720cbc1f1876f149e35b25bfc32f06720f8c5278d908da32d6455996fb1a9e340419786cb0d561ccc93f86a50066474c90686d1009e5d3434b8d97236e23f448787a112152dee86593892ac92dae01b810496bf33fc1ed9503031206345c14b5d808223725accb590d4a199c51a8c1719d52d6e3338a3506160c1c12682531a5e00dc8a5822496b350445804b5794e229bc30e8a6c9603503c67a4af7849a0412368c6ab23a6529c365927f065e5d34368833d06720c34019804f241a4f5439986d70eda2bdc6898d6d160235625a6c62313fd2c063ab83db138d2bde93f86cb0dba0cf40bf950f25da074c0e78489287e3552570ca3519961a946684abdae4e0cec19c832f067a33341298cc495771b6c36596f30bed2ae601d95be95671a843548d7d089a1aa46a74aaf86160c2416591d11a0a0b3469f48b58eb20f5c45a866a94c7293c6c14a5ba1960f5ca804a59955e0dfc55d4a4f87ae5b92523c2cd2dd24aea1dbc3b701d21f722c2c5850b123dd2520caf715f21e6457d4a3785360ac473d4a2d95b62c141fa8aee8eef10cc0a146038f3229d2293c7050bf110fe1e187908767114482743ab9e363974b328e4e832700dc0c9438d97362d7210cc2ab04310c161e083bf220d08f63d2879b185d086614d8e6a83ef2f5c13a8bc68327096c5fc4191a31e0b9a0a9c5810ad63af206ac4450cfd03362298e8e811b0d8c99e81f703260cfc1f081e103aa076c066823b01aa5484a76937d042a08640468153234e07dc1b18193067e0f840f081d503b6033411d80d52a424df4a768215043202340a9831d0d924cf429e823f047a0f8c9eb978308161ef41d5904e82a753b4a4381572af20e3206ac19306c60352066c3630326033406ac33f0f920f8a066c36303260cfc1f187cd03ee03540a98abb03ee2ae406681f70322298a118c73d0a8a0eeca12419186c6064c19f83e103c207dc55a81f706c6064c19f83e307c206dc0ea8527149e1e5c2618ad511aa22742c9854506c6064c19f83e303ee1ef455e4153819a0e441b18193067e0f840f08af906c6064c19f83e103aa296406680d5060a0ecc53981f706c6064c19f83e103aa076ca9081f706c6064c19f83e103aa076c0f0933d0a7a06dc1f18231063a1b84382851f0f2e054c00880170142023c5808b090c565474385843f06b6232c3ee819114b6391a06ad33d15ca03340fb933d01a9084e2a283bb295503561c88ab2819b0d8c0c9833f07c2076c99e8a3d06c6064c19f83e103b6078406a8b5f019a0f8c0ea81f70f7a084a21fc4c30e3e48542c94213842629021d5cb490a7e0d8c5b584ab02522e22109ca470eaa2d3499e83aa81ab2d7c066819303ee0d8c19f83e103aa0f8c0ed81e1267a29243da8a41146e2dfa066c36303260cfc1f0861b019a1bec196812906390336066836303260cfc1f081db0c05033630d836303260cfc1f1879707c2076c0ea81e1036e0d1c0fb933d0e0a55bc109937504460c74066812502520cb494687bd0f922dac06a82490eee10fc22b8ae116b22d5c5168b5b15aa48542ca4a37947a1b9c52343ab875628dc5bd8a3c96ff28dc1d58a3d148e2dee5228a4a96d714fcb3c8b48948b130c3cf8a4496d329245258799148d2d7e1b186fb063a1f341f381290e692d5e5bf8b9f071e2daa5a6c6e70dda2e7a578c35b0466096256ac35b2779294e3d2879b1741290e14882c2945b2dec5b48b948eef))))) (q (q (q (ReplayFast.packedGroup 6 0x102a082d1171a5d022e3cd925a80e701cc08286d11ad101ce3688b5301161abc8e28073297a5bdc22e8835278d0416197833916a6022c35888d907d21abc36587330da24714039833b0612041400780a305ce463c33e826b0cf219ec5bf8acf15ee00d436586dd067a117421880752486121c44f8a62820b0cbc19c8b5301161ac446c83e90d5e1b2c39986d70da21e3c039833b020a483402782e7236e19f433d8390820b0cbc19c8b5301161ac446c83e90d5e1b2c39986d70da21e3c8e2833b04de041455e81f508ba08f45ab832f0d961ccc6908d9107b62f7a0facb5301161abc197833b04de0ce435888d907d21b2c3998309060e07d433c8677182107d636d833b03e923665a9808b0d5e0cbc36586b10e6601cc368833b06720c2446c88e104de066405282e7231e1b6c365833b0bee07d60fa8d6091c3117c19d832f23a65be40eb950c91b301cc9f488e116a6022c357843c847b0cbc19d8b5301161abc137845d081a1b2c358873306721b5c368878f0cf219dc33e8bb5176e08f446c48e18da22d4c039808b08ba1034357832f0d961ac439991c50db60cec8b8826f106a364c051800f11b2041455e85f716ae0ce436b86d116a6022c358878f0d5e35045308fc4820b0414adf48d99a8e36446bc91c319a920d6197833b16a6022c357826f0d961ac439983390dae1b443c7830905ce463c33e8abd0cf60f8c6b68bdf24b61e743d387a919650e2601396168117022c1c48b008be710cc22f4389a822022e03986d10db61b5c19d833901160b9c33280a3014a48740078149011d022e3688b5300e617cc8f3808b012200e419d832f04d234a41c48251198d0e261838bb30622343a045d1e7011601ac3688b5300e617cc36d86cb0bf20cec19782690dae0ce4184830707122af4359876f07c620d41eb8b78906b238466a438986720cbc184830716b22d541f186b307121f248e28ca315662dd41d18bce81171b445a98073065e479c19c808b003620d405282810892236498083e091b32364b7288d906761b445a980730be60cbc13483d7155e2af43598a4f11c3094469d48d98dae1b2c2958774906b1b445a9807323ce022c19d85f3065e09a436b86cb013e5d3441a86b30ede5b945578309060e0bcc5484835957a299455e8309060e330a045c08b067617cc1978269014246dcba688350d662af44794835906a35b466383d704a2255241ac6cb0dae1dbc69b8d3b07ae1d644e345f38db61b2c19d8339065e474c906804f295200cc93f974d05ce46dc15c85f9120e17cc0358ca31ac117ce36b86cb06721acc21988eb0f1e1dbc22f8b9b072335b41eb89c5138e1e644e441058cf2590a039c33b06721b441768b530dae1b2c197833d11b220d430d8d0111c204140398d250d621e3c3998aa51b3101ce08286d116a62b8446c883500e652f468088e106760ce41768d490c361b2c19785ff1782303412983910d6219e43998c4d0c5631421c8c61b16d634da082c6d116a62b8446c883500e652f468088e10c360cec19c82ed0cce0e44a0880330be62e240828d2c8be717fc54f43918cce186c19d833905da17cc1c88033020917ce333861b0db61b2c2f98d3904a6175c5df407391b220d430d8ae106760ce436882ed16a61b5c365832f15722d7c6848cc10d62364c12b878f0e6634340398bc7172a2f0c22e879f17792d7e55c88d9106a2b8419d83390da20bb4197833d16be095c0208abb1a4a364c0398a5e96bf2ae446c88350c360cec19c86d105da2d4c36b86cb065e334c66882d30d621e3c3998cd5154b2e5422e8a9b15421e7c5524ab991b220d43688ab9174232fc12b804115760e4255cc8d9106a186c368866715c20cec19c82ed0db61b2c5af85f115712d7e30d86d1157a34045af85d71a7233f455d4b5f8da23404333861b0d961b6c2f98abd177e23861698d6891b334045a986d106761b6c30c91c50d5e1acc31d8ae106720cbc19e88d9253a015420294111b2e2d7c691977d0ada5c9246cccc706721b445a991c50d661abc570833b05da23646b4483595c22d4c368833b06720cbc19e8835173a1acc3588d8f1a0e33346c682d32526010446e87f90ffe2af48c8884b05fa11546798ab92dd617546a0866b070a4a5a46cc04105a62aec46c82fd04a223825cecd0106721b5c368883515c20cec17686cb065e0cf45d3807305a6364c6928d9907ae115467c96eb17392e9e41a8cc715c20cec19c86d105da2d4c6b086af11b20bf417d82511ad2238694987f90ffe46444618ba71a7634dc1ed845111c2344469987a30b662a6a5d3cba711c235b43ce866b0baa2ae4a084ba787ae365a5ced6e107c61dbc3ac8be091b3010446c8842906b2b845a988351ac210cc5ce80809743115466b4b9d8866117c35786b308661b6c365963717371b2c1978b6189f21cd2578c459107e1ffc873483596a6018457086d1006e2d84b218679106a0412548ca8f06fe2a4241ac1fd06760ce417686d70d960cbc18483070d6618fc1f1876f106a2bc461a8c39071630fa578c309060e2bc461b837f18752bc61848307072e0e146194835906a0bcc557483586721b5c3c78309060e20d46308c870716319a41acb9b15960c24183883518ba0e2c63148358dc62bc43cc883511ae54625cdc309060e2f2c5e9838b17c12e66a088cf4972b) (ReplayFast.packedGroup 6 0x518c68284af096619244fb4d05a09a008400a89e7098627b497a91090c8a2674115895b13d233de1018fca99db273c25784c5139a1ee44904b978b72169c1f783ed094640cc8268b9720bd32fe65f801523463a5a65fccbf19de38141f6903319da16e415692850fde464c67b4ced82ba33b267bd26920ca33d6217845e997f413465f8177197e12b467a8e97088a110c1f88cf32c6212046b68d6f24da33e265fc4ad197e33d600a817f23961212677c3ef07da543c6778cf50b66169c2518d0d1a0a341c24284831d4a3af467b80d90dfe123c0ef899d13de0e5c4de4d0daa1e4132682c3ef2a1e0fb467a85a7094616cc67790331d2e415c82f817f091e3d0c23989da99eb33bca87845f086633d46828e97209a341c684c9dd19fe278a683d50f02fe4a042424d05802a006ca844cff87de0fb426784b91246518c4ed4cfd8dfa17c267ac47119de543c2218e97209a4f2c0bf8cf520ad33be6778cc099f311548344cef82ee33ba67bc01507de007c09294ca99eb11cc7a14cf388860fbc24284870dfe58c2677c8ef19db05c482b801f08860564ac296310b661d1c29b86ff1ade47e2675d2571859337e075835d0982453c3914cdd80aa59425b1cb632cce2d9266dc50f262d0266024818d0132335e988888099ab14d406c853899a70c3405a949e99a33a342258e88999b17ac7484ccb88a6413a662c45320a9330e2298dfa9983114c82b4cbfa0ae114c74b4cb7ad26339a659c4df081532962298da29947114c72748e7ad523a223e2c7c511cd327e289949e992f5b3c63bcdf7084240d2633cc011dfd318e227904098c3489c0704c5d8cf61f043b94bdf86da2f7a195c541230e44a4a55832b284d31461b3918a989f1f241af95e898471d1c3ba4b27964e13142678c22989b264c3d38990901b1ec4175446186ba453c23047dd8a2a51da373c465090511de1e083bf014911863739632875f03a41d787dc82271184089880d08ed311637187a50e45310e298813e98830db4a664c3b8d92571209fc7c722a903c629985fa80e30db40788071027d30e61b383e2986f076c8f64c3586be0f82619c5090a7130c60208b22985f5d6c9e04c2da64a029a387c4511c450ede3878237076d307e2f68bb2983b1174320843698374dec9154c17a0a65d847e04c0f87ae0a5caf146bf8552178614a8e7a8bbb177435f85e0981b0b347fa4c0b831a4e2a602d20d04765542600c2cd05a63fe25fdc2932952086610c8fb91d0a0a5473b42199f7208625fac45120512ef622a806a976f2ef45db44ff89fe45942824be18e32579a5efc23b07952f5e1298bca97ab0b3c9444abd957a595a5e9c1a503c92f462d985f289a71c7426942498c2e44dc12480a297970aa416687d288071c6438b840297931c742ba94b8978f32cc65a87a718fd2f168c991f69787197c8f94bc1866a0cc40da4b9186c62e425decbbd183a1e6460d4bbd8f421e746164bb79862307c3d38c2e976b0ef41df91d097670d7c1b3822a97570054048475f8ebe1d948fc4ba7a6fe49da146c2bd0cb20b7ca9c828d003200840538151235d2abe14a8aae974309440158a4e973b1d0c8eb4b9b867e0cc413745598ab25b325ccc63d21712e5611b86830e212e2606894ec96ff03dcbc141b9898a06e25bcc3c103692dd61eb82a705f92dae0bd850f23aa1bcc0da4b6180aa10b403f4b5f85562d66128920696ab05e41974b018e0e4ac2548ca9128292bde2278f7495c314442244acfadfe0b9a55ec447260a4ce255cc257240d1a2e169877b0d152ace2ff8aaf859e530a552c2bd2a7122f62ff82cf11792a7e15f93a495231fdc04d4a639a861162530c2bd2951293e02094150fee4392512c0f10279220e20d845a90b300f442c41b98a3a06e43cd8230822f1b9c259811711061c8a473c36b0e650f2e1e595ba91c30d9437d80e5244d2366277953a910f0c4c89e8c96822b03ac08a48358a8e0eec08b94ab110e239a36ec37116c11b6e37d92a88daf1bec1b2831e8da31b9426887248203040465246cb898a03a40dc8c96822703ac25a811287230a5c13c432f8072551a144c57505110c2e21184068513105cb5641f796062bac2608a24820b07640504073820a01cc14982890cce19f451a81f7052a35043578d3e83ef0a243338a3503ee04147e286af1a5d0a260fb807305120aac694428983ee01cc1538d3683ef01cc14981f70cce19f488b8a3505121abc67582991a7d0a2608280732de233ca0fbc0732e6a07dc144807305260c2c18383910c860cbc116439180e60a4c1858307044a0cbe01d8b98851301cc149833b065e09bc1c841f783fa04140398293006e590c13281f71b1a0ac43658cf283ef041403982930cfa5bc4a548cf2820b01cc156861b00e60a4c19d8339065e0c2c19e83090da204140fb86cb19be336c144828f07221114acb826e8d9701cc149833b065e52a413783911a5107de0fb829b00e507de039829306760cbc69b8cf5072252a413741058da2041403982930cfa349c88b8cdc820b1b440828ce30c360cbc36586b10e660ce436b86a50f1e01cc149867d06760b9c18494a904de445c69c8d3b157a0b3c0fb8bc30ef61c743cf8d351a6216845de41058cce28d40828cea8da30a9c03943918db61b2c18385f1044d08f62cf81a523b907d602d94650c76)) (q (ReplayFast.packedGroup 6 0xf9433b867b00e6044c30d844507e2008400a83ed0c1e18ac4ac87150e824b248a3822d12e21a4e349861092e300546b6897a92b319dc33d899b0c5e1e843cf8625115225844fa895908ba2ab435d495986ce008400a8c4f045a57aa454c3f107da185431bc333222118be1f883ed141245e44b3462587e20fb44e1917912a9183e33b899b07e20fb44fe86110c2a1a4c199833f14060f8c3d089c087cb0c4c089861b13360fc41f683e5049a189430886150d2a1a4c35286370c5e350c21d860f0c5628043cc8a028c1f0cfc199899b0042005400d8a0b141a1e7430789c48c5f18b431789fe8c6f0fb430d83f102260c4c1f286250c221a5433c863713220bbc4be463787da186c1f8811306260f9431286110d2a185419f83330d4a1a4c38b824d00e6266c00a862f1a8610dc21d8637115213dc94a48a9ac422f1c50787a9139118de1f6843b067e0ccc01080150036183e30783e88c4b093430d899b002a006c1f68a05140e18ac31787a513fa274c4fa845d1a8230721f2c3130226186c4cd890907e20fb430883f107da45e4349896312ca1e644b343138c36266c1f883ed062618448bc8615184a1a4c31b8333067e45cc8ac83e507c6271c4aa89c1139218b43cd89b909ea26fa1f2c99b06a20f94179899287cb266c3d4879d13f6280c27a862d15b90d464b2879d12cd0c4e48481138c36266c010801500e625c408983510626035411691350e020f9431288a90c3a1e8450188d98e2a1d048fc48a992e2044c30d831301aa44d44854625938a18744e043e592e20c4c089861b01aa44d431285fd0bbe34da189c11312e217f430d899b0cf60c4c38d861d12b20f94500845d0f4e1aec2ef89c08627242c189811306a2085433d8971115228041cb89a09153044c1898351042a19ec4b8899b0042005400d801f0c3e22a48cb890d0f52148a454c9d10fb70e5c4cc43138bfa044c1a8861b11b21aec2ef821503fa25c44e289c10c3e172418945dfae46458455643138cce11148c295130dc21be42ef88a90fb60c4c1fc97230d3d0c4e4cb89b913760c4c27d891e91b319ec08989710c36266c1eb89cf07ca544c46c83e72a1e444a4e8ca010c3e275a4e7c9cf1416271ca8984312225273e22e899b13a2273c4fb49d1aa2610c488988fc939f27143cd91611419256630e89f30f4a2802312c97d0c3a25e21a8c97106a2241c30e890a87cb0f945a689d087cb187c69e43518c36044c13689711336544c1b7826b06a21a94a87843107ca18941ed88d99382187c4dc462587da3dcc2ff8f8086a3186c1b7826b067e0d14af59513230a1be43629163228609b42fe899b002a007c35d8aad0f224d1431288d912b226844e78c6106a224a24e7c133025a592c2c289f292b3187c4cc8959124204cc096964b0b0a273a4acc015003e040c630835091b3272c30f89de8c4b186c8c286f9268a450c1368015003e01dc63088ed11f224041a8c0bd2d723cd2089c9710c36008400a83ed1ae219ec4ac86210c4a189c50089ff13a2450c46c822b1342277c1a886ef1af210dc21d84ad09c613ec03089e9022624a26bcc62113be189c4e88a01088611744f9853504a645024acc61b0042005400d895f0c3e18744ab896311b2450c115895312b2541c9c8495992b225942218015003e13d427d853512ba318448a851d017a3ce26b8c9710c3603546b88d7912be18744b1914322e6254c1b5839312a935e630d86210c4a27fc8b9836b05ea27026b8c9790c42253a4b8c61b0cf225c469f8d24822702f40894d4f9fd60a64743497192e2086c33b867911ea24341d088f892e325c432386770cf217f44cd8445002a353c34f9723176e35b60488d65855a0a9c7364d4fa2c2351e486890b0f4e23f26a1c9d513ae1e644ec49718c8e19dc33c85fd0c36266c35d8d3712e1313662689849a6f005415680911a8525c669b897f12fa25c43d2845d12ed34d669a89649a4b34944794d4387da3a1c2ff8e949a8310ec27b80789a7f0fc4010801527be1bdc2fb4d3d8c3a275269dd6770bc109d613a86831ff134e68318ff505aa3bea699cd33140d34de4be862312f534d64aa87a712c534ce50287a7138534c64dc89d50f4e275a2f0c5e11cd916162c290370b223de2697c443003e073c0ad4d2da87637d46fc840f1bed34a62298f789a4f12b41f783ed1216133c25c88ed28c6240a692c6251215348e00d80a29a43005400d90b09a3b110c2b1856709c21ee2689c0272335344616997549a1f1c041154d0d8e0e0c824b5c96b12de0e1c4cb496b87020dfc4b54d07971223e24cdc99b1f06266c1f38ac49a0b002c1034ceda93e08a24cdc99b208233b400a8e972396112c82b4cf987da33de1c6959099db266c6314b9780e6117c21783ef00360fb405180a1273a067c16b8bdf234258624cdc3ed2066266c83283f1172e3a5c676861120d633be2ff890899db1a9467c4b97802a468a4cdc99b172e33d265fd06908aa3a5a4cdcb97197e33bc010801507da40cc702904d082e33b44e58d09087a4bd48848645133625641158cf713bd33b61f69033209a33bc7028417172e32fc00a801f19da10f46828d07098a132408589f71e864bd40704d07a09a008400a8927098624b497a91090c8a246c115891519ee24a2682ccef07da2e5c82690331c0a105c676843d07de) (q (ReplayFast.packedGroup 6 0x44e1de829081ab28dca6740a78226035419280a7049a0f9c352801500360fb4307d54919ed044e06a860f0226418c30c8efb05a623da30cc01b0146183e307832500364fac1f3460f864a0efc31b82ec8aa7154c30789fb0f3227e2307c79f0f4a283a2a9ca0b141a1e6c4fb41058036041206ac5530c1e1a84192899b088a008406a835f07c657a41e183bd1a460a441c088a881ab0c9431b85530d4201cc22280210c3219e432086d10dba0bb406a828b0702261a36ec44508860fbc1a183c3077a1d4c8ba40d58da218643208679014e093406a83250c6e1abc35084450042005400d83e305da0da4145807f07021b7415389688da318642f486410cf2029c12680d5064a18dc1f385530c1e1abc3508073133611141f8802107de348c1df95e905ce0cd419b828f0da244cc6a186dd054e25fc4be879913011b761f68fbb1f7a104c6ec4619814e093406a86a107e20fb419286370c32154c30786af1336194420686dd0e4a348c3d3c3bf05cd1c961f682e90702263c4c189931322080c3d28fbb1f7a3f2476e80492e051b7635083f107da0c9431b86190c1e029c12686510aa6111433f80d507ce1abc03981130cce008400a801b057a1b7414883bd07c60cd419b90c307da10e4256890b11f2241c91c820311a622542ee46dd864a18dc05383e70d5e01cc1df95e9066a0cdcb4082512d621b4600a801b2185154e3578073064a029c12684430cf619dc2a994f905de34ac7de95410c53112c7e0460f864a0dac31445d9a95237622abc2971f61154e01080152a9512561f883ed0d2a42ea192c35111f90bbeb3d81ff0402268213ac6ff0905064625989e681ab008400a85eb0455029e4cd83d701aa029c13a81910226266c4aa864b2786271433383f107de0fb44e4879f0cee19348bd89bf138226e44e186e50b921764451888f115623341778325123e518c4de83f5097a409a192c35d0da10bbe37284ad0e4a0c941ae8605123e0fd427089bc81ab029c13a81910226199c4cd83f107da0bbc06a864b0d42190c326917b1a6234cc1a889c5126627044e3860f29821bac2e487a5128a14fc2ec89bf1146154c89489bd07ea03b425e849486a30f5c4cd42ef814e09d40c881130cce266c1f883ed12aa259469a83510f521a744ae89610d421924b9c863f0aae53044ab86c512be24ec29f85530dba1bac2e4895b122a17641fa80ed097e228c8948494814f09d40c8899b00360bbc4aa89510f4e1ecc4b283510f5225743508557014d1ece4cd819104ea0bbc4aa87a70f66008433d8677129e23841c989528f6725444aa801b1a6a258c3d587a112ba259c3d986a1014f029c1c047a7888a008414582910cf6266c434835085df064432582ef088a0084148828b04ea06444cd87a710d224ce4e28b8513911e9e0c882ef088a0084145899b12661e9c506879d0cf6282a3d3c7a70f4219ec5074933888a008414888698d425002175c3cf05d5183e4cd89c7138a1e643d289c90aae26fa177c2750322266c17786a10c963134691838198ce30041678ee686273fc41668ef685df0bbc4cd819104ea0c4c00a867b01210c4e1608d650c9603544b7897d18561e844c0932312d625b2177c27503220c4c2f5899b05de0c2422283f100420054434874706864b248a391668627064413a899b05de19ec47e88f5070223ea177c64b1a8d09d60c88445004223cc1b3827501aa0f8caf483e7077a0a4432682ef042a243447d838b11f10bbe00d82c126fe49fc0ed940481ab190c06a427591e60d9c0c883e300360efc1e183c1077a029c222802105220fc41f686a10cf645ec13a897b130225a43418c6684eb1114010829111ee23ec4848275121d06464cd82ef032219ec33b831307ae25ba0c8c2ef0c1e03540c886471a7d06464cd8191121a34d41b08933132e0e844b749338f4e242a307c2ef1336183c0c882ef12e20dbc4cd8933130a27143d289be930b1e9c3d489f69267266c17781910cf225c41b7836102260fc41f783d70eb627144cb90510f320e8c1c589c9126626a42978709226525c64cd83d712a90bbe0c8836711e506461778113133606441eb867b0cee0c4c4a7896f12f6177cb91916120c625a434189808627044c6b08d6307e211149648021002a0a9c14b8fc51fea08b48c78747228d064617788f30322177c1894959a7120bfa189c90d11e606441898697022625647be83ed205a266c4b88d231df6012460688dd189a0a4c32380d492e3044c4cd84450042007c14891392c9e1d6c828495992b2266a189c11311e606441778d611ac6266c55695eb047609bc18992eb1efa25661ed88fc86270b2c1f6902d1df6012404d87ff10960f5c17f41918226266c35d9063032218a41eb83129153264c4ca8799132118a6221801f07c618961e083bd02b50c4e4cd89c9138e1e643cd877b138a26fc82c85a122b106460899063133606441898f7d18a20f6c4c282cf05a63fd477d9127241a09b2189c1910226418c35d899b22c20c4c307c3d7138d0f964298ff483235ce41e695eb04761d340c8431380360f94169831287cb266c4c28c4d0f5245642dc898c8627028c77d42ef8bfa266c45483d70c49044e1f883ed0c36044c18983e50cf60bbc30789590c5618a44e9917912ad0bbe1f883ed140a25f430891790d2a258c177899092b3) (ReplayFast.packedGroup 6 0xd7462288cb11aa461c3ec8213099623c447b83c1184e240c08a81b707c1149637180a70f2e0fc429288e5119e1c7ca3d861d123624a410d87050bed149639e80a70f2e084c48984cb123225146138681124a15043be44cb8d064f4a087c0a70a5a2b1408742f187da0bc20e1c021002a006c00f81c285e301dc21d410f8996243c053823707da1edc3dd82f1087601dc21b8061095a008400a801b003e242c47e852311da0d64622839b072e235447a88f90fb208541b08319016e043a178c31b002a006c292807b11fa23dc178839d072e23d447788f9042a2e22292c23719f1132e11b8073002a006c05180a109961814292871517be01ec67c452580360284051824d002a0fb431789d9071a434c03d826117be309c29289f122d20fd468b4605921e06dc00d80a300e61c546908cf8899708dc302801b014608ec05080a70042005400f83ed0f7e10ec21b8061095a243c3db87bb0d2e22d42ae85010d6e132c8c7826b069a190c38881c391fa148c0e188ec8e231c444de838513551c4608a8669923e0e1448e4643814e1e5c40988d72a2e17b64e283851365132e22283f107de44ccb0d85ec846f08dc2658605814e14b63de890e899708dc48680a70d4e1e5c26583bd0c86186c1f883ed22f61cf4296976b1212241c47b8b950d0647849e9452d846e132c1de8367003602840cc83e08997193411b83670c86192c30d83f107da45ec03980a70f2e1f3c3de890f0a5a281c4eb8a0b140226d44fc84cb27b6232c4559187172a1cfc9a889930a82252c61389ee8a5b186c326864b0c8608dc1b380a70f9e1ef448787970e7a0fc41f6917b00e6008400a801b003e242447f890b120e23ec29184cb076a4f6c46588ab230e2e54386821311ee15044788c27120508de00a80a70d5a19a411b80910a5908de05386a7003623f411b80a30476586c4a8890c846f23f433480a70d4e1ab43cb86430c96193430d83f107da45ec01080150036007c486890911fe242c483894306b21c8446588ab12a623dc11b8b950e22181448782d307ea1eec48185230aba23c40dd8ed3072e079c68381e892a708ec17683c512a30e1447d494584765caa2aec0a707de0fb407f92430956168c2ae46698cd2085447e890d072e23e2334c1fd0c86192c30d83f107da45ec194c0a70f2e2434484890b120e23f447a86e306b219a42e4872128ba176a11ac4fb00ee4e42119c0a70f2e0fc41f68329046608d434e88f71212243c85d8681278908061f684391a5a23fa0ffc1fd03fe080447c956f120d1a761f883ed046608d447b869d121111d625684f109ca2404481851d297e11d447880b72c7d250e1f886e10dd61b8c2fc89fe9283005400d912c9277250c1c5894092670d141998140892f142c24b4915888e4ec2470c80d2b5922d61e69778915312b4684488f898633fa195c79b0655221e1f78ae090230b5c40848698832470a406d52b08bd1f161cd8bae84271e6c10947bf84765dba3d9c59922dd1e1e01c95a487870f0c3df474d8dea1f122acc4690ab11d061e195f48e4b108cb8e400d9052003224bc6d5092d1c0e0b193088dbb16743c346d180525562349d6d71715193e0b495988c730a9ca1842ef85de257c4a98205129d18561de91568bdb1c0c33f446f87de11ba1dbc3ed08ba4f9a1d7c35707e20fb41d783b7046624248bd88f28aa702841744325864a499a237c4ed11490fe638a874100e647e21a8c3f10dee18fc2f84325864a27ec3d089f6864b1eac3d18a0c814f0d44053431b879a1a5cbb540a7814e23f2172c64f0455044eb4d8f3e820b008400a86fd1a1d029e1f38325014e0054082836b0c9218e4089808f07f257a48c18aad08be1ae2089c2e5014e04141b5844500420f8caf48113058d0b960538325020a192c5d58021002a4f7c31c836b088a2d041fc95e91a460a2c4b48aad0701041618d8bab014e266c1728d23020a0efcb9195e906be55cc5a0897d12ee1e7c2378697130111be3cf87a5130220344bf42e586362eac05380150c6e11bc1df97232bd20b941af91f10a5b2d0447a446f86362eac053844500420a2c30a431b864a029c00a86370aa61dcc237852d0d5217b4ab191cb088a008400a82c705920a441de831b183e0f8a2f6c773002a348c8e5845f2e46313c32094728a5b029c35c83250aa61dcc237899b0042005400d801f23960b1c1648bb51216148c1f1879f1766243c3a0913e88df06dc00a83ef0036007c1f68c4308de07642d985af0a5a167c8e588eb0872037425182c922a207f448588ed11f223c447f890115be03a44434553864a029c221801f0bda154c0ec81df02a9154e35486371336111401080150036154c1e1878f2bae0f8c22f874d273a19041768bb3148517b619280a71336005435c86930aa60f0c8b0869722ae468c22283f1004200541f782c7059251cc14885ed22651a4e00a81df011e506a30ac0d511e9177e1f883ed0d250c96053832500d6266c00a86b50bbe0b2c34b95e906d60d7c30a82af11ea22d42ea94728c2b0f9c4cd8015011e472c8c187730aa5177e1f883ed0c6e185405386b5064a111434f83f90bbe186669289088bbf029c19280150036111435a83f107da18dc30a869f07860f8c1b4807900d6266c0108dff0eb223cc48697270e8244fc5d9432587e20fb48bc85df0d69)))) (q (q (ReplayFast.packedGroup 6 0x29c3cb83f107da45ec48488fd11da0d9c3e687bd04de0444485890f04760d74391873d069a23da076c07701ce043c22f80a70d5608dc1f883ed22f6110c01080150036007c1e881c3039e10c45cd80ed21fe1edc27191a10abe0d1411d80a3036a243c4768523120206e447841cf87da3e547cc8cef1f0d03b61e8823707e20fb48bd826d03fa0e5c48488f91216086c10a89070c3a0ca203bc0e7021e117c05386b1046e0fb41b6823500ee0444136843d223a07f42568345027202dc07684f1014e1e5c01080150036007c2918901039e242c1ac93bc839f232c466912922b611d2076c0a70f2e242c07588f9011a23f2075c355229251ea073c10f08be029c35586b108ae08dc1f680e706da08d403b8111173610f425684e509e204a407587d1036e110c00f80ed039e05649f992bc85830e7447740ed8886158495e87950d8a0c7449d85f7014e1e5c07681150a861654160889b13c626ec46783590e450b0605387970f02221444d8595022b0edc4df40eb8886007c0ea81db02a9039e073836701d6045215bc3ef07da03fc25541158886007c0ad974d02b103ae11b80a7021e1ac407387cd02220f743de845f0d561e5c1f883ed22f601cc2228021002a03ac16082b706fa468c18d828b2bee085c10a82f113d627c449289e713da262c39e84cf022a0d3646f84ca85e30fc41f783ed0e32128c36f84db0e110ade08780a70d56039c1b383dd058203ac3de87cd08be1ac411b83f107da45ec0398021002a0fbc36686c50be2468c5d6831b05e20b1c4f589ed12ea27a430e82b68637110c0ce856285e312ac251834522d90b0600d82c081d708dc053810f0d62039c3e6811107ba1aac00d80eb05834facbb5411187e21b8437186eb0be227fa075c443014e039c3de848d0abe1f341b381b7021e1ac422b83f107da45ec17880eb088614d4280889f21261d7484d40eb8886029c07387bd091a157c1f883ed22f6043c22b81b706ce1f3417886b1002a468c5b6879707de044487b87070a7244c4241890b042a12b407589168223029c08786b10886039c3de848d0abe0fc41f6917b08ae06dc1b387cd05e200548d18b6d088a008408895f705810bc6178892f0a82249a178c2f1014e1e5c2f68115119623548c3889d063627d44fd898d0e7a132a18dc0a70f2e15042a18597129a1484ba6893885e328342a089f68223043c00d80a3014e039c3de87cd06ce06dc22b8797046e0fc41f6917b00e60bc40bb817302221212178c01b0146029c07387bd0f9a0d9c0db810f08ae1e5c11b83f107da45ec039801f20da33cc088c4ad121603ac495892f0a4a249a075c0eb022204561ae87228223232c46a91872252227424985950d8227d44fd84cb1319039e0db80a7021e115c1f8807307de07ac0f480e70fa2157438a8903022214fc3c286df0dc2051c05387970cd217b408a890b0e46235444e8595120904460878457014e1aac07387d103d21574481845f0d6208dc1f892bd276e1b142f882f10cd2045408886e30dd627fa08ac35d06ae2712088c6690bda00842228291014e1e5c0888723121504462f680eb03d215740db80a70f2e00541f783ed11aa1f6444e81150222018405b843d0a02122428d91cb0b2e0b1c4df839b12ed0bc605386ab03d24edc36292bd0e2a01cc11d831b116a46acb9e834d0a5a0bc448f891b06fe2472296c6ef0dc62692178c1b70bda03ac3218111016e0fbc22f83ed022a018421e8b970912146c22b80a70f2e0bc42968597137d17b626084bb13ed14b607581b708be115c053879707de0fb432181150222018405b843d172e122428d82f10b2e0ede1cb899e85e3029c3cb889b119e1c8c2f640e7821e117c053823700e6111422183f107de0fb4389836f21fe1edc29a82f10ea61b7c39486fb01ce0d040d392430bee240401080150036007c25a890f0a5a148a073c45f2722029c358845700e61114073826b2bd6594cb6d8bfb05830b0447a40e780c207a40db80a70f2e096c055954d01ce0eda2fbc9bd0b270e5c4ce44b5896a12bc493452d8a82147484943b78042005400d801f11fa243c47685231202240c1ab84c50a822282178c1e9028e07aa087c0a70f2e08dc1f68021002a006c00f810f0ef214b42fb8437095a0bc40db85bb0fa243fc27185231202240c2a083b689bf08ec05143b78a3a0cac44c859285e308dc2fb82f107da10dc296810f0ef2029c2218021002a006c00f83b70fa2148c0e190ff09c614d448089030abe14742a08f9c876f043c29688fd076208dc2fb82f111da0fb421d8061086e029c3cb84450f96137c1db890b12062404371944319be232c05b80bd230e23e49e2849126fa1a0433f86b68bef043c11b83f107da45ec03985f68c0b0ba41e2918e8bef1de4222801500360fb448488ff19f201ec2fb860517be1a7c47b868320c640c4208903e8c0b24243bc83ef00360fb44788d1d16fe240c1fa91768bef0fb438c87131206242c1fa86231aed14b6087873d0ef2029c3cb823707e20fb48bd80730886008400a801b003e0d9c3e687cf0a5a33e403d890911fe242c29186e30c46349c38f88cb230e084c26588f111ee309c5ef89030abe15046c4452d814e1f3c3e68367021e1cf43cb823707e20fb48bd80730042005400d801f087610dc1788061095a2424485852311da) (q (ReplayFast.packedGroup 6 0x4f241a8899f039e27ca11bc0eb040a266c0dd807300ee0c9447a8137030e03ac10281bb00e601dc46c8237088619ec6118775058e564c39d827306ba216c47d83ad06ed0d761ac88e3119a4ef41ae89b707621c3429f8541056e26aa1aec8e306fe0d74088873e86bb269c06c89e4846f01dc46c899b011a110c4e4832512de19ec6118775058e564c4d4873b04e60ed41bb885b11c61cfc29f82b7046d0c961568cd90ebe0b061578f7e840b1c6c19241bb80ee04dc04681c31932241447e81bb11f223c40a3837f11f5064625688a90f720642075c0770dea03ac4858905133602343d588fc81d701dc38086f50dfe04dc00a801f030e038410280eb095a22a43dc819113ee12bc4f6419189860642102c0770e0223e2075c077030e1bd448580b700ee1d943cb86fd0dc2023407581fd059208144bc83931381081610288f4826f023403b8015003e0b040e181eb026e1bfc38092ef0756244449a8931017a3c5a09bc08d0582070c0f5807300ee110c46c8905121e04dc08891c71a3d04de1f883ef026e1b7a1abc08d11f90d46372861d0e410c96046807707f20c92195c08d11fa01dc3d183f9121d0bce3d5890a8583023403b8443003e4ff4ac292d511fa23bc16082f1872a23e2160c021003e005400d852300ee110c1f883ef267a1c0448088d90dbe147c48791c70222361213ac6b30d5e1dca11bc9bd0a822722119c3ef04e904de221801f0e8e0562069c0d3026d084e3e483e6826f1bfc091c3ef0a66122208ac6f5121504461ae8236811b01dc3e480a680ef01dc47980770222045400a801b00fa01e4278890100ee044408a8941002a006c03c807d09ee13ec053808d0fa2177c2788443264e2434119851d0c324142046c077002a006c088807900fa04542728123026e04cc27d84f7095a243405387970f7a023429682c104260d6c39188cb05e60bc44ce832b134d0bce4f389fb106a46244a342f187460e2c17889ab126e0ef461b42f1a25252fc195894d136e051c49c42c180ee005400d811100f201f408a84f1120108ce03b8111022a005400d807900fa13dc482421380ee005400d811100f201f408a84fb1215045648680a700ee005400d811100f201f43dc823304261f2c3e68649065a0b0408a84af12050b0603b80150036044403c807d0426192427989008427084c4854233842601dc00a801b022201f41198649121508ce82382c1014e01dc00a801b022201f4119839a858301dc00a801b022201f4053890907e20fb431d94230c21084e03b80150036044403e80a70466084c479423387da1ab4358843684270d6c11982130e36029c1e887d10d3a01dc17988f7092a186408880610042007c00a801b0a46243403c87b9120612e462288d3106609640fe807d08860fbca6d82f1114a240429a82c084671c6c05388fd0466186c356890d014e0e841dc88f6846701dc00a801b0222029c38d807d07e20fb421b86ab0c221864053811106b62434371879700c2546446588d3230e20cc1a8823304b10d460538077002a006c088807d07da10dc358821300f207f43bb9047120a1ee41f784b9111e27a4452820313390b0628e9042842701dc00a801b0222029c03e83ed0f9e117460e84370c3618ec1ab88fd014e1e5c48686e32a32234c419835b00ee005400d811100f201844838909073a0e5c9f088ef11f207f45c44111814e0edc03b8021002a006c00f88f3121a0ee447b8495121204443e587b70f9a0d44291890f11fa241c17a88f50426239445788a70d020e741c283a511dd084e10984832935044603b88f3121a0ee447b8475076e0e8447e82c100ee23cc1db8475121a0ee447b83a111fa0bd447a879712161b8c1ad87211196461c00d8111120a1eec487873d07621dfc3408385074b23ec0a3827f0aa5044603b88f3076e11d448683b911ee0e8447e82f511ea15a43e88385022223ea1d0c79712162434371807711e60d6c39088cb230e008400a801b003e1ef43e7890f0a46084c478835d0e7e23ec1ee88f5074a0e84477974d06be23e21eec01507b90ee63cb8021002a006c00f82f311fa1ef43e787cd121e148c48583b91a4e0d6c37187231196461c10994ab09070d744784475876e0fc41f6861b073633e4484846f8d5618421eec27f028e29521dbc0a70d5a1ac467c439b80ee23cc3108d2506a2241a1aec53f0a820adc48141cf843e073a1abc07711e50d560f090d0869b1ba40754329877a0df2178c8f311f2080c48342378a8a23c20e7c3f10a4d044613f9322821f0b4c1678ee880ef243411b83f107da45ec1f780a7021e01dc22e87cb0b6e169425181111216242447f8623208d044605387cb0222073c48580a70f9e0bc44dc89cd0966272c23787da85e312f426389bd13b611bc2c941cf802a006c1f6807b125624b449086230ba1044608889d5097e27b2088c4c109a22732073c335068a09ba03bc0a7021e117c03b80e7095a073c08887b71a4e241211ac8a9046a132426289f6846b12b4493888f1259073e0dc90ff039e249425a8922839f073c25a84bb13b9073e4f384c513b506e60dc85ed13ce133c4f641b9924e24b425c89248223110c1f783ed094603b692180ff0ac5039e03b80ed03860d9c0738443003e18941f040ed81ce043c22f80ed08623dda076c0ed00ee043c05386b1046e) (ReplayFast.packedGroup 6 0x5460d44c9802a30ba038c01500e1131e00a8b9c81f3005407c44c5802a5972080c015020112f600a8a24835f00540d74239802a08e225ac0152a8912be00a9328892b00548774401802a1002249c0152e89120e00a930288eb0054b764449802a565a222c0150d35110e00a947c87f300548fa43f1802a4e021f7c015236d0fb600a874287bb00549dd43bd802a4f521dcc01526590ede00a937a876b005487043b1802a46921d7c0150891033e00a80ce8047005401143ad80922c8a1d2c2d523f50e8e00c95a8874358941c8439d802a013c0f982bb224e56a442c439b853a4a3a1c5d4a32cdd0bc6a9496bd294e0bc21bbc40f0ae64e3c96c4373a5761fe487582cd2d890d76096878686b30a5c1abc87910ee43ac86290dd06a30024872434f87ae1eb21a6c01523a643bc195c14924fd0bc61788dcc864b445c7bf431fa1b22a9218dc509274d0bc617896c6860f0f5c997430387ae0c02178c0151ee65af41788219232621ec209845b06063df4b538f812dda1a8c7bd85791f050c0e00a82190fc243ac3508f8108b23daca3e8f7b0af20bce3568f8285e354a488b8f6285df0a9c6ba42b7859e094414a8a6285231964148424b8e0e0d8418f420f802a46ba07ec185274a143c079c015015e00e445681550de606d45e080f301fa4bbc10780da81931e743d08b08818b13b409d40038192000c0624237a72e5dca11acbc12cda06d2119c01507925bb489c421b802a4974bad87908433104c86f4217883e116a102c2531bb1080671b82531bc907fe00a859b089248448e393608387014c12541bb889641520dcd05508a63a520c8c44f1d1504de2258ff08247115474341178826368a08ac4591ed50446225904e820b112c8214077891e01da078c44b205103ae2bd905881a7113470040a788964142046c27f05d101de02494b28043114c751401f866a486a00dc2971ffd005605380150f8e01da00ac08d11fa008400a801b003e148c069807706561eac08a40d381a601dc078853312020fc41f7899b0ece1d8407588f9069e0dfc47d8309028e44cc36f88f1121e1c643898903022e242a078c0d300ee110c47785370dfe08144cd82f101d701dc06987610ece02341f883ef060e1b7c38c83370e26223407581c3037203c4299847f03d6346a078c7130e3206e45f585010302346a075c4431932457a069c077002a034c048808f011a110c01083ef0036007c1f688fd0a4619ec62e91551216349c3cb87b10e1603ac47c8111060651ec3a381472a4a232c07888f10ac623dc8948901297e0ebc48188ed216e2302075c0d300ee0054047809122aa1ec4487808d11fa317448587970cf6008400f801b0a461c0464c83510eea23b4480873b046e510a069c1bb133603ac09b807707e20fb43e087b106ae04148bd8123011a01dc22183ef003604440a381e90ac6034c5bf890b121e23c448082b71205044601080150036007c291890b1a4e243c47d811111f228fca3d4123811a01dc3808c9918560d440f4821b028e008400a801b003e148c485890f11f60444480890712121b9430e8a44820b04141ab81bb133601dc0758137011a11141f88021002a006c091870119320d440f48079028e0a3c0ff82290cee17c43598641032107fe03b870113361ec43e0807307e20fbc8988201066e1d7c36f82190e7625f44a7898112ee25e411b951c8247041403b83f100420054112812305de1bf40ff4123826e03ac0dd8357020a048c0108015044a266c03b87b10f82023422283ef003608cc18d86c50eca085c0a381e9046a0a2c24a8b7f168225f44c08973127a25d415bc359022d08d61be8219078a4932119c13701d606ec082812300420054112899b00ee1ec43e0801b07da0c6c10b8c230d5a1ac43074217826e03ac221801f1a5e056c11a82b70a023efa0e7c45f0d6610f2091c99b00ee1f0404686ff0246034c11980b706e612b40e7420187e207fe33b85f8839f242c47a88f911e607fc1a6410586ae06ec4cd80770f8203ac09b83f1002a006c33d82c9058e07f408286fd286a073c10b8c230c361acc32082f300fa0d646978201024608cc05b84ad0e4e233442793c911f108060dd899b01d606469148200820b01dc09b867b05920b1c1ab81bb13361ec43e08445004200540c881050456308c3ba82910e7612541a8890b06b224141ae8325046e243a1aeca0312be277c11b8ad486a303640914325aa3a0d444b042378762232c8c381110e19064603b83570376266c3d887c107e20fb48bd9771032227dc4fd89f3133e27d41ac861d06a2232c1bf88ab135a2e54a92898c832301dcbb883f107da45ec09b867b059207f41ab81bb13361ec43e080eb011a08dc3a38147184654942fd81e90dc2242c00d83ef0886158c5bf835903221c8c46591871206243c1ac83b10a820c943c189e10d062622192c541022e1e0c4a48683127d08de179823713420dfc4d742f3934a0dfc4d94237846e268c1bf89b0846f1b941ac861d0b920d4446988952d4a176a0ddc08d037623f41798904837701dc37a820481d703ac0dd8205865624120ddc99b037601dc3e0890a837703ac09b808d00ee11140108205133606ec03988d9030e0c9411b80b712ee26fc4fd867b06b20ec4611877505920b1c4d6873b03fa09cc1488377092a21744fa8851119e))) (q (ReplayFast.packedGroup 6 0x1ab47478e970ef60f6c72783e7062231d462c963b0f1902ee74780bb03171ab474b40bb87b61dec2bd84131b4633946b293071c9e058418880bd1086206442f88e9017502f63ea880b0a920fd434240bb874e0ea4ab294030f5e09740e686ed05a2093c1a9404b89e603ac74a82f100963a547458e91017615ec74740bb88b621ec8c98219017611fc23e8da3086a393c3568e9707ae0f9c31740bb9d1e368c21a8c890d5a3a5c3bd83db19160f0c634404b81d63a2c748847109e603ac17882dd1d1e339c2bd845b10fa21ec43f888b2326208c10c8da3009e10d402585e30bd24ed474b877b2b960f6c3aa87af0a76057412e81cd0316118405b80bd0642132a025c0eb08e20bc4747857b08b621ec8c982191b4610d443f882310fa222c4258ce119ca13cc35685d91d2e35941eb83e71c9e1decae5956528061ebc63580bb00961bac168824f10a9176617884570bb248f4bba97148bb344bc12694028a4b39b42928e930886103c74a80bf10f243ac22c8e7a8a4b3a2c16e8e931d2210e62cc8509238e0ebc33486ad0c8503ae27980eb089a10e227bc2bd1fe510e62ec852505e210e437286ef20b213dc31146ef8dca1bbc27b86a12a091bbe350905a8dcb412435090468bb3113429286e505e21bbc1ee865f08ea17641e98e008bb3103c2c685d88ddf11d482446e588ea3f1a292c44d0a491b0693f8dc08a4b0bc416e8525221e1b0479f80490dca416cb2687fb23265b9ca8246e982c20262372cd670dc70f742cc86e18cb619748b594788d8311d436086e10d424164b2687ff0ffa212c8f286a3031a15ec37183d502c20722371c18d1b823d0c019825d02ba551c5ba82cd1e591b8623a841300561a8482c919d020e3cf2360cfc31e460634b2687fd23ca05f428795db1f9617de0b0825c8a4b0b7429286c11c0253f42fb46c18d42188ea538dfe8a4b10e403582f10d4211d482c857b0c4512f60be850f2bb510e67e286a11f8d03ae22684f305e203ac18f90670a6e3f1a18fc4f301d60bc418f843905e214dc7018033097a147e15e8b42897b0f54153809707022cfa21ccdd91f9200cc16990e70ffe0f5442582fd05262d0a18fc0eb05e210e42098049012e5d243ef90c521960b2c18f83808873104c7e4804921ce443c3fd938d1e4503ae03582f101d612f415e851f08721ab42928623295237fa34dc3d52b55188e20985d9a8de0862292c58d0af6110c84c443985e2115c29285d90b1a103c15e93a514c204ec6e08439088604242e38b368bb329846fc4525857a4e94178845700c2104c021813b0a4a16340868439166e110c2e3452585e241342c8861c8a3f4e947e286ad0bb23efc20780430a3d12f60758525097a188ca53864e8c470bc4209802b2d82412c10c87e121d6188a327c6ad1bfd188e22c8fee897b0bc422b83e70c46193c25e85c707aa2b0c2c6909c8c9f3bd42078eff017e21e487584591dcd188e311864e897b00cc9b9910f009e483417392fd0666090425e80788c9f380c312ce051bd207bc60746238c460bc2292cfc50d5a1492310c3330989149629286208c3319d455e452581d60bc420980430c320bc428485250c1f19c41d74525a74a147e7df8fcb1e461894aab40eb85e2147c292860f0d5a03ac5308dfe81d71ab420984430432464c43d80eb08b5183e530860f057a4e941788e051b820f5c1f38161054e05f45b2462f86420c4462b460f85e2104c02184430d821872292c2bd274a3f143568f231f9629846ec8413008618ba28fc2f10c1e193c28f86e10a4a15ec35690588a4b0b7417885250b5a1ab477d869b081a3fd46ff82cf0066013c8698a9a8d371a6c22d46e185e2104c02186e10c3a15ec15b8ff28dc35d248c9887b08b615ec82e46cd860a49da28fc64f05e2188c28f86c18b2215ec82f451f85ba149434d845b081a147ca538e048a3f0f6c360851f107243ac42188bb0d9a3be41c092888d9b482ca54824d05260c0228fc4590a3e3b9c410920b054e4242360cdfd1bd21a7e16784590d3b2104944469b90f221fc875882308b2147e6f48ff51dce10d428f45259dfe418c2928e028c47104c02186228c9f1424327817d2bb5193e33482dd0c9d19a63b593d88c9f166428491c7075e190e24b92e28c5f4bfc312c7e92c11188e30e85911ff60adc835461da8de5d22307c2f11f8a1ab4307861d0c43529c6ec461d882618667e48fb11f963f0cb04877b10fa230c45b460f8b3214240be8c3327fa46cc33a83ae89e713cca52435f86be0c622fcc189220d17de0198efd1ace56b22f6c40f017d177e3ad8af88ba302bc2e4c6f3077116968bf90f08b2f439c2c9c2d32dbd1576008938489e7112c27986a120a113de015929889e713dc178844b09e63a322a9c251290113ce2799043081e13ec05f44f789ee1a84053428b85be0a2a293d3110c9d13de05384f72d860bc416e844b0a4d14966b58033086a013c93d920b295201ec2928f408a4f41547e085271dee14de87382d30a671ffc296c84b29e9149e6ad8033086a013c93d920b295201ec79c852584be124499f83d506220c145544523854e0c443ad83a88a3f00cc027927f00f60574081851d87aa073227dc87921d641547e0845914c23fc227bc2f1089613ce7e08dfb043209443f384ed9096500a265c3e718ad0e9602483a4802b) (q (ReplayFast.packedGroup 6 0x12c6d18267089e012c1d6831f1d1a0124227804b06ee13b422780eb00965d4c74a431f875a099c1d280eb0092113c208804b07e60c7c17886e50a1b13b4746431f8096113c746844f00960c7c276c4751d1d0c7e227804b1d1604cc2d780eb04a6113c208804b0d463a5c2bc845b10fa21dc42590c5063e0f446b28300874b03ac1d68267089e10440258e950bfe53841d2887310ea215c461880110f61a14878845b0a8a13ea1d6c26709da113c02583f30a1a0bc41d68e8d0a4b143c24a43ad81d610442c6845b10f243ac075844f00963a541d6845909f5143628684ad07e64bb48e99341095a113c07584110c36012c22b83f3086e4b14747450d889e13ce0258e4289db13b422780eb0096390c02795b504a6028c1658e7b0d7e1f4a276c267089e03ac02583f309e60bc474a85ff155e13b427dce8d1cf6110c74744ed81d6094c208857b09da116a279c267089e012c74a8e4325da3a3c025844f1d1603ac2ff8253089e104430d804b1d1a16bc89296751c9e359418884fb1096230c3eb83010d0a13cc31983d10ef23a5c38d87690fa113ee12985ff082221cc43e92e5245a116c0048541040e1a14405882489e7115c3cb86ba89bb476c18d8189091a5cec87843c38a1e0fe21d6c4110ae64e3c979431fa1e20624b0142d18a1a0eba133c44f0433012cb5f41e980224ff2075c44f01d50796188934281d7079402583f301d60b440698e951d2207a4745840f089a3a4c13382191b464bb4747848f0ae6116c18f887d10ee3a5c46187d52512153c16585f88433103c025804304320ddc24690891d1d099e207804b07e6390cb90970304bf162c0c541e980963a546738ce30b5e113474983ad1b4604cc1e1977d04ce097c8d5910703d25cc435683e28787012c74a8e4321ce0b4c3ff884b0d5a2dd474b43ad8096104c021861d04322e842468e4321123a3c2bc818a863f16d43b48ae72a5a128c2858534860f068c88342d1809639b2148d5d52111086610c92af27c9079622781e5040b012c74841e5889e012c22682d082af07b414840d3ad86012e22683c302ae10441f9808500964a04075817d25ee01aa025c4dd02ae104c1e183f3009613cc0c192f701a5012e0ab841309ba0fcc2088dff07860214025844d1c02511415e862482af0f0ca5383c302fa514c26e8307078605f4287808508ae0fcc10281570096186c35d87690a7215a422d887d109617b20abc3c30a1e511c1f993010e76055c1d783290b5e3b1418f83ad03c90ca60be850f0a7219d48d993fc840b1374042845707e60ca49808205009513761e1850f092a5a221d6d71b1b6d0ca61838524863f3b8c7648eed0c4636ea0f2cdb91dd6188c770415782fa143c974859f23324d6c0ce84fb0ec6055c11983290aca13740f24307878605f4b4492f70cce02141f986fd060e00cc940955b2a8e0c7c14995151ff20eb41298fc8860f1bf41e1817d2d124bdc22b83f3060e186ca8a826d0876299c30d825704010c1e1e1817d25ee199c287808507e60c7c974873b00921c8c95d87ff0ff6212c8c9871f06e60c1c7e447239ff23ec45d08de88dfb0f0c0be968900920fcc24186fd00664a04aad954705e20a4c3728ff325760b341ea95008dfb5a241e1848302fa4bdc024850f07e61cec39186e50dfa4ba4178472380921c8a37ec0490e4e37a437e8fb08e7705f438447239fe64aec3fd91930e451c9e95d87fb218a464c43b845b0af21c7a391cdfd2e923f0a38fce052e923f2a388c7ff059a5c2227dd64f0b3e06749eb80fb264615920a5c1f3224e463c0a583790046118602982ec87870f0c04283f309f6104c208871108c113ee38f844b1dee1c8c980844d20a60d349ab83f305e213ec390c721209d1c8e1f9871f089618a43918ef726020bc422690531bf65314b53919320aa21ec24186a32b06116a391c71f010a0fcc23093010bc51c862bd845a8e3f02141f9871f08c2112c390951520a91c861f9871f089a0bc4225804920a6120c372904e8e3f1c440ba871f294a551c0098aa50596432c3fd9193282e18a238fc44b1f8254dc7f84711adb65aea386c2bd2889081630d843b04da0812385d11700d51c2615e80928dfb18742bc8ffa8c4b380c6ec86ad0c491bee96d87e68ddf37642eb8e008ddb15e422d46eb8af21872372d30b0af65c02321c18525ee00e4aa38fb08c5f061401c95471bd1188e01481ef052a086412887e1104e5742102ca6704ae08122f6c45707e609b421d83f305e217a46ec83d504ae2f64aee8be689db13b443e45e984a6500a2f1c44b1ded176628983ae8a6f2e1c82b452f856e3b9a279c2f1222e13ca292c44d1df913ce29291e7089a38042798043108e17b48c990492dce56cc79f4525a3ce21f4425844d09e70f547fb932f20cd132e1ea8ac288c303ac1e196c287eb05a41ea926a8787445ca5243538d5a4bd2075c0eb0096113474882d18d423a4a025c44d009502eeaec81c4809703ac74a804b05e214dc736404b81d613cc1788e6d0a4a012c74a840f017e21fc41188770faa21b443e884b0b1a3a3c24783f70a1e1a6ca7a8e4f0d0605ecac3910480970bc427980eb0a4a39b474980eb1c8613cc0758e9505e2012c2098e8b1d2202ec7478da30af60b4423f847d0d5a3a5c1ed8e4f07ce0c840b0831116e614bc62d42d1a60e) (ReplayFast.packedGroup 6 0x14ec9e684a7014d041620d8104894f16b429d96bd00aa120c253840d080a123408886851126212c22585e91f81129e24185ad2d7a19d443f88230dca3f042538fc28dcb16b4b5e84830c4a19d2342c18d0af6152a33ac44b0e41189643e884b0bd1188e02a917c8bf300d418e45d982c22dca29dc6a10a75129e2c384a68a7717e42ec853b022e00cc15e844b168640a230ec3d52b3517662ec85f9822e40922ecc5ad05e2045c32985f90bb23b7c7d982cd07aa540c0c683b51f9d176608b8ef1022e17e42d682f10ca617647ff82cd07aa187483984750bb641d230ec587076a41d40c6934b2941180619983e08bb316b408b85f905e23fac07884750bb240aa2fcc2a7052e3eca2f6c2cd0bb70634a8145d984a60b3460545d396fa40b22d6d6db0b15164608b80f08b17162c66d88e70b16336c26b419b862205ac0cd458b822e409429dc117283d135e22796c2840b05dc102419b9a0a031a06bc037024a497c0b9943d0336035a102c50f2549045e08b91170b15045e102811687ef0c84383876b0a750816102804b07e61a841fb420589ae529c102458b89ae08122a7c57d0dd1151644b854a8a1b0634b4387fc89af114c29284d689ff0f9c53244fb82ca214a05cd2792641003612880b92a661fec006806489e72a940099546822f1a8408b44ed805a057c863930a89af012c81b44d5882a4dda253c18d2941125e15482991f69045e08b96a90409045e88b804b07e60fdc0199117022e435c02584379fda0dcc7de44138e2202e208bc6672d52045a208c6d50d8a1222207c57101310c760578022822f0c7477e831d0d4a045a18ec31d00d50cae1ea95e4863b0c74352849500960fcc88b832b07ef10ec1c683a5259d0cae19591d2874b5c9c6fb431d8d4a081216ed7331d1508c614b8fec840b012c744411780963bca075c2971cf5039e2628c2c81a710d439685ad2c1902f697183ae8097113c025404d959e028a025c44d0096039c08b80bd01a60814024804d1d261ab474b85912e05039e22680bd012e039c02681b701d6012c74982052a3e1ab417483e707aa0e045494205809608c410280d32a2a02f2069c04b01ce3a5205ec04b1c86113416e804b1d263a3c06980eb0bd6012c0738e95009a15ec3568e97063a1dec43e845b0826368c05e951f108603feae78e7a81a7012c0738e9508ae01342bd8ce701a603ac1188e9108b603fc43e8da3118600dc027818f1cf607cc8c782bb0cb2008c96b837b19a50b7622682dd01a614fc073851b009a06dc0258e931d2a470474584fb081e116c1bbc87d06b7212cae7431f89024ce216ec04b01ce034c02681b705ba16642848e930cd2471c1d792e3092e086623c939281cf039c10c41338a1e0eba073c52501a50136226804b1d26039c069804d00961a841188133218a21dc22d831f1d2e15e4276431f8d460132099c0eb009604ca073c44d01a601340258e93063e010c073847506ee3a3a073c04b1d26034c02686a109da0c7c069804b1d2601341f982f11d1616bc24a850b1d22115c03083f3087614fc209804b04ae1a8c74b85790dda2f9c43d80e7232612ac036810309fd0c7e18f83f305e2012c51a804d01d6339c9758e4284b3501c3ef923282674aec1ad90ca809b08642a283f305e2013412c80d30266104c07585eb09e60e941d6c1f30576449c8c786590cfe0f143b582ed2ed60ccc0724133809603ac2f584f300920c7c01b82652a3e0e94206840f1cf63a2c87281330ffe4c742ae88c32bf6568436d9628874b0124025838121ca5c0c3fd85692992215c3bc93f5091a1504747819d0ac90966026825886b70b2c8938e7a852315e474b425984b2081212fc2bb224e463c0c992f884b3104402595151c8508c62088e90809b151406983f305e20964026841306b608c41d282910096097c22d42918826012c43b886d05223a3a1d2c04b1d1508c62098231009621dc436945f1d150d6e0698259009a199c51a804b08723a3c07585eb0d5a104c0258e970af2116c18e887c869f0044a2b431d9116230c74b877b0af20c745ea8e7a863b0aec32c867f0eaa0d3a138c6570bb1096e32a85d284b301340258457283203fe0258e950086104c075804b0bfe47ec165912710d239ea026c0970cce0fcc17880eb009603fc666831f25da013c10282652a3e588c21a92ad081a040cb3c86ad074a012c74a804d0463012c22d85731d15013607581fd009621f443b887b118621b44378231091e0ddc2b984d509ae29a457483f7009a1bc41ad86010bb620c412c42319d622f5473f40ff8cce28d41f982f101d6012c22b861b0822034c28d80ff063e4bb41388ebb19e217fc35d8ad70f2e16d43b48af5160a0c745838437009e04c401b84ad026608c403c8a5704b646aa07fc0d30822186c1f982f101d60c7c13880ff0bfe151207fc53f0a360bc422b8ad70d761e5c2da876915ea2c142b9831d160e15041188aeb14ae03fc9a084a70956142c993431da57a1ef455b8385158d09c60278131006e172c30883eb04e21b1c1159255063903ae025844f01d639b2133c469094503ae226844f00963a4c225854f089e012c286826701d6153ca62919310f6113c02582170af20eb22a7c0eb04ce5a9c227854580963a52133c44b04cd0eb63518e96874b390c9768e8e863f012c6d14267889e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c35d85b5049e1af435b424f801a01ac46b92812819011ea8f941a808b235c9408307086e01142f08e6d250239ec0238e91279a10b474a8aaf0bfa52ea023c1ef1d12094c2268d4500d6003474a4045a7d2113c46b9281086e0c1c0db84971fda3ef46a68d5108fa3bcc9e68bcb059a40fc127829f28361ebc98d90eb11521ab41dd88bb008a011c8209289102d18362318534886f235c94087b7089e0c1c21b92ed0c1a40e4472800d0d5a40fc820877b0f8910de2278ef3086e4092306c8d725021edc2278307204a40ec4728fed1f7a1dfc3de447d9de640ec7f68bd71f790c1e46b807308fa013cade83070c1a0fdc35b48d58d5a506a183c8d7060e4a043dbc85d1d1113be27787292e210c1e227830687ef143c107430788fa013cade903f25da239444a86ad060e4bb481c86ad20821dec46a8f351f7a235c188816b07ed11f646b928111be225423e8e6d1c863a5447284430d5a3a3c3db8e9691cb235c940941a917341742b9904a912b235c46f86bb112a1ada31ec253271511f622788d725023ef47448ef311be40fca0d82a911721ab482088e508860b4c6a9807307ae11f4469863d1e692396779903f05a6238e52d902491731aec44ac5b50d7b1da4ab3463d885a015401a8125030222e435e92e10c7a44ecb1a447d8b5e05dc9d484992ace4b1c23e87631129237e46b928111b30034a0d46e7a5de1b9c06e48d7adb61e1a3e3c7c728411f6e157831104a6175c3ed48d5809e00d409288ea8d7b00d40928b608d771af400686ba91a70ab4016816b14a1233616982cd2001232e38a875f060d231e88192f5221643eca2a48c1a24e1814a8d48bf8b520674b2781772ace03ec0f387b50ac922f628d87868c1b013c216958f0c190b660b882d88f0b1e1499b48b7889e217245ac161038d22be01994d28bd301542f448a9821e438a453c41927c92296083810d1e6d22860b58f32913b05f428794790a721d9caf793fc912f563c6a54895999e1b7a447c26516c122160c185b50a1e51e4ab3876727fa02bcaf7487ba7325294b4f45539ed63ec42a98fee90bf1f4c9e68efe8a0b141c42f850490df1b4c67e485f88c61c8242ec04b1d0d216e234846b02b1067e46d819f006e534caf6485982e6078a42ac04104a221461538aba909f016caa796052afa4a32420c33305d9082e12985d7041520d69a0976490671a6c016942b1035120e12b848325091bee12b86fb23ed0c161828c3690631fdc941482f82c22c42391c1092bc2384a00ec01d0e45204e82c85d71f851fa621690c88fb757f441782088fb353d4aec869a8fab17f4ace47d3806610b446347cf84ae30c23e6d76d0f1a1d2e3a583ae8f9322fc2a4455d8aba056a3e2cfbd1fda0b3c3d647938af21deca4e40f1809603c2183c79329820c1a3dfc30507c51eb63d684588f7b003481f47bb85a60104a64469d85aa1a741cd47b9801a06ea3dbc2d3251223144268b7487ef05dc28783f716ed1ebe16a829f0f5b21043444791a57a5304bb14711964e1c423c3d6a919a11e1689387838c0a5daa2d1c6a3075d11262d195cc84035c9c10041ff8a1207fa1cec44907391e0614d88bc8eff0a54559446d861211b2391c0110e450ca632c83288efb013c956475f88924baa145c65f0515096e2f3825a8ea701ccaa04751801a4b5a3a1d47f18251cfe22590248b170cdc1a3826e801b003488b858a8e7b0bc47c2472788a640a2236c75108da1b7a2e9c5d320491c8e23587208a4b149456d4721820212aa38fc53519aa523238dd27d041d1c465948c2918411bf62888c9e8de3496c3cd87a5180d1bb6923963d23021eac5854385956a2b0c1c28af88dd7007caae40c9aada0324b828ac88c0729cc3018a708d43496c5a58bf28ca70f3c10d458594a62e8c5cf452595b21e6456e4397835647fa1c9c7192b110e1eb1e956c86ff0dfc146c28d070e5142146caa707262ac20e4d6e314b20e141cb8aa6822f045c60887c518be0e1c632411787a23154608400d8a4a045c8128cdb0d4207242928df70a4a3ef4292828d0b164c5c2c2817503920e94329800d2a8e003c0098aa505961bac20694368dd700ac77986e980822a42006c02b1de63fb40068f348ca7511c2c545858a2a14940e483a50b16194ca2385850dcb0af486c974701250a362c593170a4a072414693010a2a0e94a238585805640e481b8f751fda08c479a81690ae20f540f78311020e0734b3982068a4b14942c246a38ea20df22c2c5850c511a160838f328b23041c02093548b0b16142c8467580b632ccb7b458583921614b5d45c580b65724b7b45858d421a8c2c593170a2a07242e285852e4e1a142d6844b083e3bdc827905700821baa2c2c26d0a2a5c9c2c281750cea0a9c5a7467585260af433a468596aa537c149867588963bdc1898b5c8b8b0724350826d0d46162c98b8515260216162e283e72e4e16145ed83d507ae3e0a2d6d05102de3cf2006c04100191616ac185851f0514ee0b5942a86ff29e453d837f14f9120e5e287ee869b06340b2825c839307241a6852511ce07241a68482894f106c05f4483889e1494b6141c98a76336c2d684a70a764f3481d8fbd1de640dc1298483207205a415383d5031a15c40e4882110960c022d6c4a70b5a3dd22f4c42b0809129e29d84a719b6178a253c53b19b6) (ReplayFast.packedGroup 6 0x9b422b82730cb20af431787511b82376496f82ee8a5f115c0068e0305a614bc6f487ad0ef61ab4702452f88ae003470182d3057a1ab47028b4302fa0a9c1eb801117c60624a8144ef88ae00347018db705a6110c28482e91bd20ebc14a84938ce229da072c1f30576196433f876b01c910760c5841d1c0111260f782951a89107618a818b222e115c0068e03092637a4167841d1bfa376422c82950f5a20e43bd88431c0a0bec129864e8853062cb5d441d889637ec20e841f82fa4bda20ec457001a380c2258dfb088637a4167947f1b9a37644548459052a381441c83779086559218ac18b2d5d0a468e482fa8433095c481421785a60b3480e41bb837604340858f1e83773d4c0838f98831701ac0dd911703150646822857b1eed062ea0e8457031606ec4778a35001a0ba41c092c30322113c7218ce71d1e010404d97592992112c3ff90c50bfa1de43bd8e8d109621dc12d8e970ed21ab4748841f04ae085c54a82ff0ad2110427791b4832323bc0c58457001a4b0c1c082e903760fcc2278e430082026cbac94c90ffe1de442581911d22107c54a87870efa11020c8cce703fa186c2f586ad153a3a5c2ee844b11463a34455850929321d4c17f879d1545062e477941d08ae0034961818b08ae003410c88f90522113c0c88e911cba3a3c12b94810af64f1cb028e8b0b4619d4535429188ae107ca0c4191859e113c7488257032221f4425829705f5064622b845b03221e1c2b486bc843317140c5c457001a4b0c10c88f9059e062c18a84290bfa1ab4a32848d089e3a3c74b85792b4d0646227845b05223a3a0c5c18b083a06420c5c44f1d163a3c2b9845b0f26062a10cc457001a016c04b935d04320284b02954f081624cc227855511d639748e096dc8433115c22441bb91de28d40dd821906ee3fdc7e38efd059a14ba1bbc457001a0e041bb8edd1f92010404d87fb2326154cb938fc51576480414994df0f5d154e1bb8edd08ae00347e497590bfa01041c0809b218a21dc2a986ad1201154e2a98fbf08524a6a2a9c457001a107405f86290f7a3d8a1bbc37708ae00341c08eff1ff214be02090c086ef094415b88f31dcd086622b8219001a507210cd68504a21afc96192070a5d06ee4778a35117223ec0358457001a06ec10c8fb11f8a3f247e193011ec615ec1bb82168433115c006826d0aa60864831455388ae003413682b71fea086610c8457001a5c9c02d87bf054e581c52e840b0cf2138c5ab421988ae1104b0341bb88ae0034b93958f28fe06ec7b194811f7e086431441bba8fe115c00697272b1e154c7c09481209608640dd4553a8fe115c006958f056e154c10c81368b8b115c00685c4889311243c348b991de23ec0358457001a22e4b0283149173239c22b800d11723ec47e48fbf1f8610742b9845b10fa212cae793011ec522e64738457001a0944482841d1172115c0068905083a0adc7f9857308b61ab43c98ffa920b3fbc15b904a917322e4a33810b021a3d040bf8f8091cf115c006809728fe4d742a988e71f923efc7b182cf083a0434225858d017e3f0443e887f0a1222a442588231f961474ab295c105260624b8648e784a20adc47394811f0123ee477941d08ae00349619685056e23e62278e7a91df01ac47788f911f521063c1860510824b72481c029149d23ee88b873b11f5240676e8fc31f9223fe7e588fd8ef61eea47dc457001a18a4128844b1dee23cc82a48f9892623ba47bc2a71ec523d61538e7291e70a9c90348f1801a01aa477d41d07ee135a476c3d729ed23ae721935d1d15239e77f935d20951826304929f28261292472c17d2d69238e00b913b2ba6101246fc47f0252449401e90bc8bb30f9c2ec48d7857a0a3a46ac5fd29ad232e1eb88d2851f196400c805f051e4be4a9c47bd8a120ebc32a82710306167c9748915238e1ef2454c00d0d5a1716b0285c48927124c46d4895835a236a40bc50f02f6174200ac76700291f1613881ad0a2a4984052820f26751efe46d84932c091126224823c8c33061430c93a4889309c4221800d278e0f343c782e7048e1ab42e241e98a1e05f49ac81e90a710c6e0c1919926b61bfc2cf850907ba471c26392050636112436e431b87ba196c0c1935b0b3e46649b084c7093e0c6a3dec49f26c114760ae851c8f6f1424aba844504791ece083810d1e4d12660be850f0932126c2cc970b27c6471c9b193608f5f00ac0148f228cd300ac0148f2a8433142433487b30efa09c41d792e3036608643c7477d8b324e523afc6ff22011d3e0ce961c8d9b143c29893fc8c430f1423e45b580b6236c9e3954f2dfe06a40a286208b472e6c97e44a1a276129428b8154892f0b54944447d86fa1d3c2d144378a2a17221ddcefd25ee3b72183c189219d0c160ce93fb23990a7e02786cd060a01e20fdccdd094210b4a5d8055270e17e4ab881fa849f05a42b8824e82974bdc01b814a849f063466b9772833f3aec73a84591d0104c62eb8638808f00dc0558078808b235c9408045008e067c3db844f008a011c6a9875f207e067c81292ed2072013c14f961f206a123c3be96790262235c12788cb20821efc1eb877b18f1093e94088d4808f011446b9281112a011c02587e9283d011e44a88d725023a24779824f207e01140238fed28361ab4820829905a61fa4471429f889e)) (q (ReplayFast.packedGroup 6 0x217c81840f1889e062c07f80f1026e04443e9835281e303c409bc18b294e03fe22b878708ae062c022811101fe10d405396890cce28d40068e430c9e10e40258e8f1d0e15ec66e96f7091a17f43568e970ef61f2207fc0ff031604dc08882370fa603c211bd6c301ff062ca538237031604dc088804b1d0e10b407f423788ae062c09b80450c9e044209bc0a71c86178c053818b1dea115c0228ed30b1a01841ea85731dce573c42491e502fa443cad586c08223044409b84572d1200348314111889e04dc05384572d1200340c58eff1d2a044453080451f923fe47c08253052a525c025884b206221f445784a7209504de22781372d12062c148804b06ae08dc26b429186a608de09b968903160a44025823706af044453088af0c5e0bc67dd84291fd508de09b86bf05220bc4025818b1d0e10ac07fd6f70bfa08dc73d95a1118a213407f42f183160bc44578e5c8523029cb4486671df6390c2b98ee7085205f41dd423787ee5a2209bc44f026e08dc25e845703160114148803306a64d5c93f85c1053e132a1a9c0a70bc50a4609b84d6846f115c0c58045014e5a243338a35001a0bc468a8ed31cba298401985b5011d04de11b8111026e115c0c580451d22102443e884b01ff5a241fb80fe846f062ca53813708ae062c0228e6d1d221894204413788ae062c02294a71cb902fe0f984b523e1029e2279689017e08dc97b80a702fa04da11bc4572d12003474a80a7889e029a0c8c3530ca1052e1ed84128223445cb4440a7ad1202fc88b818b017e029c3f4885c814f113c05382910322044422582910096062c814936b085611248274111ad1202fc15f82370315041616591270701029e2278111014e0d5c08294df2d850416148810509ae052c1ac4105897a041422d4359812e115cb44800d07020a4425e8877218a026c000800710fe208c43c87e309ee14cc38183591fdd14ce1ac8f2c89ef410c34d8f38897b06dc2c391be82975a2405f818b012e115c006814a8223062c05f80372d12044474882bf168504461ab84bd08ae044435d44bd831602fc11bc0371685044614881b7012e08dc8e0811086af0a440db80bf2d120a4c15f82bb08120d5c73d441b9186125a1c9d4c70bf10a46227818b08ae011405f9689222e3972088c4572d120034221859d05d20e0454d40bf822202fc09bc4570f725a22088c44f052202fc088809708ae5a240068e951f9241740c683d5054e540c39d83808223113c05f804b2d12115c006818b02224dac8184111852202fc2849689012e062c088805508860e4cb448667146a115c006904b1d2a3f241c0858d075e18643ec8f408223012c22b9689001a40c205fc137017e0a440c580f126d610ac2248110826f113c05f82912d12062c09b82d30322106c25e842b089253d442290eb27660e6c27b44bd809640ac0c683d5054e540a20dc18b00964dac2cc92351e660f5415394f50622058442288610d3106460c5885d26d610ac2ee4137817e0a4402596890cce28d40c58e6d1f76126421584491f8502fe05f8629032203c40c58055083610b420385fd155e04da20dc44b20a210a47f8419183165a2453084d7017f113c14881b7012e115cb44800d031602fc25e841b085a14cc2ee81910ae60ba41c085e107ce0f542e38c3c8bc31ab4b444191836e16340c845dd88923a3a299c18b00aa10b4b44809708ae003428484430702101c2fe853300660ebc3388b428a6717843df441b8c86106c82c82d30a665dca20dc643097a177404b84572d12003411b841b08b621f442593b3057a0e04a7a441b881a106c2249044846f06dc20482371d1d190e2ee809708ae5a24006844305d20e0422b86bb0b3a2a6a2eec1b72d1216340c89047088610a47f744bd80963a1c813858d05a61f648878f32817f0a440259689031639b47dd8fbf097a02fc20684491f86110c7d894bb2b9e17f4421880b2b4112f6b4482910b1a21fc1ac88230c861a6c7914409a382220c7454291889e1d4435f82910f265af4b448457001a3e047b18f7b0ae63dac34e84bd1f050a4635f96bd2d121e4c0c587510d7e0bc4148842d00aa115c0068f811ec623dc2b988a31ed617f498c8409031244ec0be8be28ae71cecb44429188ae5a240068f811ec63df47bd8f770bba15cc12982d311ee0a423c9c6bf1cb91d4635f96bd0ea21e4c35f818b00aa10b420385fd2d12110c451c4572d1200347c08f63155e3daa3dfc4572d1200347368e7b29863a523c9c7930d7e5af23c9c6bf2d12110c22b9689001a3e047b18f7d08523daa3a8c2f10d7f062c22b80448d3359042aac50f0aa919d6413820a8c9f062c72e87d305e118be025902c8bbb3df420d8f768b8b48fc9b688428b4700cc2bcc2b9168515560be85388aa740c40248efe8a9750bc76e452f917e593c0ce874f079203ec2b244ef9cde3a842148e7c889b3f342148ffc889315ec0c59773031a0b4c3ff87fd1186224434397770a9510a61298448883b09341a7418b889a062a177c0631421062e025818b1bea062c025902f0096062c22b800d20621074177818b009610a488b8fba8853012c15b873b1fd510760c588b685df03c40c5c18b05de380218ac699075d0bbe20e818b08520c5488b8457001a380c6db8dd909de37f42978dff04a60bbc2248de885df37642978dff04a6) (q (ReplayFast.packedGroup 6 0x22e48ce82ea90a3522c2068ba08e471abc6cf8dad08520fdc6d0444f9c86113c6d38e7116be3ab2227c8ef00821c8c22784250d66522c4288b5f1d25214673c8ae2889f23bc086844f005621443a388e690a3522c2068850889f113c428887e8e471a0445b840d0e4523be6d78d9f05560b4c22b8dad11de1094359948b1b6236ac1ed85da91df36bc2cb8da491cf4674747487f889e21fc73748b981563a42428d4290b3614247368851280e3a1a428c7df2d6e368a426c13700a2390c42886af117252f42fe88e705a61a1c462884d29e9239e1698e770d0e2314426923e91733a4c2cb8e8690a3390c45c8eab1ce2094c2148e7f08ae3ab432c88512ad63a6a428c04910a1115e12982ab08ae000455d48b991ce22e21c9c055084e0e4a475c8a91d0d239e7488e6d085222fe1fb8e7a917322a43408e8700aa109ca6385f91d2239b4b3a84571d2522de22f85b10d69115e12982d30556115a455d0eb08b23a0a454d7531d21228e2cd8c32910b5cb485c4883acc252f421394c72916100243fd3771ce91fde20a94e08f5b10548d88e7a84c70104949810d0056094496840bf8fee098a056c055006e23448c79127057602b41e28783017e011a110c42125260434bab406f80de1fea028c1351ef2014409a822108963bdc3d687bd8076468a3d6cfc12db61c363578dfb16be414a110ce8d026b014409a8e5d0e1a08823a8c59b24ca131c619470d9da610e435997510d5e0b061698dcd1f064a4c1eb82c12a01088672e8ed3294e3ddc110910f0ae73c5c2658dcc84433dcc20b8dcc826b014409a840d0442480c3d686c1250234b42b982d325261ffc461868116a61ab43de80f125121bba2b9c18325ee4a043408cc709ee1ab43de82d30ae61c343a847ada50251c4360829103060b4c94987ff10962d7c2998095055e0bf41eb888501e11d1e7458da3082e3a1a227cd9f082e39ba09ac0510442113c3578183011e00442d981350aaa51e43a386ff0d661dba227c17f089d13ce0f78c0f0ae5113e22786c0821f0b2c279810e889f0a440c194531742113c265857a8e1b1dec3d6870d0b8d08860288221026d0d4e1a9856083cf1d0428486b30d5e079c088487d85a6012487394c90ff61de442b944f0abd08861108e42903f0b4c40f42218e821acc3578e87044239546884741884a480a175cba11ce9079e2d9963105d61d040f34879974239c2391cba11cd9012e02587228463012c11843a580960e92195c04b0655043e025810e90ef012c78c48618096578242fc04b1d4d21760258f8e9083012c730483180963aa2411c04b1afd1f660258d188b2b012c2ca47d38096423a3e4c04b21091efe025907e8f73012c8454793809642023a8c04b1c291bbe02590388d83012c77946bf80963cd235dc04b20691a760258d528d33012c7a4467580963d32328c04b1b85193e0258e508c87012c7a2462f809640fa314c04b210d18960258e188c33012c7c845e380963e2a2f0c04b1f19177602590028b8f012c6f545b5809640122cfc04b1ed9163602590068b0f012c74c457b80963f422b9c04b1c3514ce0258fbc89ef012c6ed44d780963d9225ec04b1f69116e0258fd2889f012c79243c18b3e14240bb8197033a5cfa110c3d71d2d014602882211ef10e8603d94c7019d0886028905100a20e841108dfb0842410a1d1c4191bf50e8602882211d1a41440bf8ef71bf62ae410c8ba1052644547944221adb63a34028c44f00a2397411094a71efa37342108f768443397411083a31dae374c1d08ed71ba601047ca84bd1e390e8e1108e5d07464e947698293157237321d1ced31b9a086478b43a1a74a4a4c5d087f91f8a43ac15c83a11ee108867be8e5d221e46b47b995151da50236221840080a3113c02894af0306514c940808d1f8a3bec5d08dfe811b060ca29928104da511414991cb002605fc340808d1572095c77a8ec50df6042c1658381154a0882046c6811b6e376416982530852023415e8de880a3113c22d8e9107460144055c4d71d15014620681810b66448c0928b5123d602040f1805300a2339c97883c101550e8e72182d3074606042d98da32526095c3ff87fb1096464c17f806d07a2521225ad5151d0d0e8e0c085b32ac2448c0928b5107a2078c0c483c11c86049401a82d32a2a4dbca818ce90ffe0a4c42582ff049a094c85f9295074639ba22dc45b1d163a4425a84d78842368a25ac4b51c96395c7558dad0997010425ec831252512d67218e4f0432368a22dce91089e116c7459561082a3a1a22dce432ac2116ca8a8e9a88b75584ba98e86889f012c81b8439089e05fc09b444f809604dc940844f1e963c1c8418e17252601043fd919317264a0a227c1830d02113c0258ef300964a0463b845a894f012c6fb445b80964a041d28291149e2e840148f2488af2aec17d80090cea2112227d2f70d6d088601d822128822c942a594ed179d023601d826d002208843778bbf011a04d2225c04b206d112628787532acd10e60258f748813012c81d435980963fb21abc5090ea646621a9c2eb0abd0a4602592811bed08de01b81a1a24e07cc15d884083173a2cba98e42826f012c74441118b361424a6c855f0342577c92194b7265503fe7bb92811d1503c60259040814f4094025c44f009603c408880a708ae5a24006818b1d2a) (ReplayFast.packedGroup 6 0x220e48285a708a64144ba993ef20511fde35887231d223a1c74b82530fee17fc441418b895a3a1c0c58e90920b12b4748818b1d0e2406213856c91ab123446a48c9ad4a414a456c45308aa414a447c10b1a25220e38e96908e0f1abc74844f788a23a4a24fc787026b240424f84f7095a146c456813489ef1abc256851b026a13dc42a888283ff499423d81fe89ef1abc5e8912a893f240427b84ad0a3604d424f8f7d11a218047b1881f006a12b43408d150552094cba98abb1ee600fcb3094bd084e11aa24fc90109ee12b428d8135093e1c1c1549727240d1c1e01388c91f89127e383849f120a207e40f8dfe86af16cc28491c706ad127e7e28dd92cb6127a383c707120a223c22b8e00920b16cc0c081252246078c1e8818905a60aa4a814861a3321f1c35a470790c2596c3834901895a146c09a890115ed240e0c491d4920312b428d813511f6010429982a904a22aea47dc045094d23be8a1953b01bd13de27b88ef11f624046e08f2316be1abc79f4901895a146c09a88fb09ee240408587ad0d5e220a480c4ad0a3604d447d88ef09ee11543578e0091f723bc29986bf11ce129a47cc6af177923be256851b026a13dc4178bd1115b1abc300482f808a2bda27bc4ad0a3604d441784f71f8a22b46e382a9285a481a456c8ad11cf042c3d648ad88aa38d4169816b115a43343f58df1218a1964865956b1c1d13de41784ad0a3604d427b8dc111a3009c464c4210a775c9c52744f7919212b428d8135105e13dc29d88d1055222b43f9884b05a658e2468c2d311a60f5c3588de68a7714ec464c421043114ee016886105a6094c15482fb0a76211227bc02d074a13dc45bc421149d13de27b82d305520bec42288b18fda22b6017944a911f115471a488388aa3f1a430c4551bc520be256851b026a20bc4308f7d0852115c7b583f71efd21863a38861055200bc816887fa1ce3cf443cc53b0ff1218601782a905a65d4c12988a121f120be7e2849f1ec61d1eab080448e0f127c7e2460188aa3dfa141c17d036e1944383816106220f541418b72876f014408081b704c6529c3a3817d0a1e0edc7df817d0d02194416982eb0c011e061ea82a705ed18060db86011b891d1e887857b036e04ec02586430e0f05f4328882e8c03058418883d516e60efc5b7426380a2040403781b7294e1c1c0be850f04c60ede07e88ad0de6166c8e388c884c71c1c0db813b076e098c38381b702760edc0db813b02fa19443a38dc0876f1e04300804105a64a4c3ff87fd118647943598fcb07b6163c94494c903960edc7e146018f0205f43408dbf05a606dc1ea816116262c3c1dfd563077e18023d6c02b008209449694707a21e05f40db813b009628440b086be8ca30c8438087072b5d012e430804b0ca11e0608681091b7d1d1e084882e8a3f05f40db810902c22c3c5498283ab625572110c2210a660d645578a470bfa029c21694ba844300cc110851f2079088601982af05a60f54a818189031a1bbc1ee817d16860a0cad1406f80de088477a86fb84423bec11086c10e8e445c8f38efd0d02205c76283811b6e0abc37d474780761a0488b91e711063bf47738ef1082a1e02110d4a7044237fc94983d50ffe212c0be8095265e3fd2110d4a7044237e4949825705a60f544ac422182fa025497b86810702088470085c51bd10826340838080df01bc77d8ef5041209b476e8253221e06dc09d854b142518c62108db68a9704340848db284133bec01986810d8252a4887888305263bd476e8ef1082a1dfc104944121ae3b9a104c5ff04a618c445888270a960822037d4a700de3f143a38e21008209445af802b2526427c3fc87fb21d6464c22c8065201a041c15e93a51e9d1d1e1318dfe80df01bc3a38fbf04a610a46fc8fef008200ac94982bd0ff64e948c988a500c91d1e7df8457209101be3d6874700de207e21483f71bd11eb63a3845700de38023a3cdd900df0434b939293084201ba31ac26d074a1104533850b992e2e4a24fd7531f750c5e16982eb84a24a4c1ea82a727e1071e0c697732622071a080ce8d00a204dc1758e4302020c5c285849f0d6618d40208e8f103e3a5a31acdab1b62181e169962f2ee5127e0808e8b1b46043445c849e8a17522c20684251b463a2c086849f9d225d5c94943b78ef20624a6c43179d1604043a38e87062e04042cd85090e8e21f218bd3771d1d040672187ad0d5e1eb408094bd0c0e00dc447966104ca10cc3408317227642cc46886d50a1619941d7431781ee181c2fe86b3080606dc2cd849f0c6a01cc28482d30d020f7434388c510024dbc0c491dd09921d2419886650dbe04f418b921282031eb401b82d31d2604047478377adbe5dca080ce9305a61a0435985971d4a040473e936d05360dda080c59b0a1207cc1db83af122a040492195df0d921dbc99547ad9c861eb4745485185a62136873934d2ce11eb601b868111d65984a5e83eb0802033e213840300aa52f4b3081b70d02127c067446b87d6008c200846b019f166c28483eb238a0ebcb6585cf06660cfc11f93612816033cb2f47239d0e1054748444f8f5a3a1a175c13700a2213422782eb1c8a1abc6cd8e3f04a209b4725842908423904533844308ba39242bb8a6a85d7113c1758da710f202ac3578eaa85d7113c357844f0e460434736802b10a2)))) (q (q (ReplayFast.packedGroup 6 0x12b404b88a10201062e38380970842062c47389071142174c25686af0df5241e94987fd23ca04343d6870311260fd47e048e7804a12b4030810d03164a4c3ff884b0d46228445c813b05a6025c45b868102fa02541748b0f247e51a245cc2d3116e061404a8816916f48fc82948a1a5261ff48f283f48d4704343d687031f8e224cb4c418b8e0e1c0c03084ad012e04040c588b882ab05e405781550d46567a449c4ad012e146c1314707804a1c1c21c488f88a23dfa383c703021a1c1c09b87ad099614cc35f9117221e21ea3c2c45108951c1e08680610e0612b409b82d325261eb43ff85331096445c91f94708e07009401387850e061804449870c8e070434383810d0e061e1420684212916115494987fd00d647943579059031a584c3589064910b1abc7e24785804a10e494987f90fda1276156849c8e0700943818d288e1b1abc7be4703821a1c0c383c2d31a251c0e21096a9115a114c2e9c6af20a115ae0038702895f597c040449f810a59fa08fc61b095a10542e940eb804a180206bc4730d7d02ae50e845d144100960558453023e025c34080d701d6127c88b802508da39ec14b8ab90e0d11b601e86590576463c89381f30f0a0f143c185e70bde0bb4112834706660914257846d075d00960558097023e127c88b851b0d0212b4b998485004a0ba41698a96804b127c08f809701ae445c0758681034200944498706893f1a0404b811f01ae06dc386844905d203ac03086af04da1186169890481d7047c24f91171b46127c08f80d7222e15ac04b80eb0d0212b444286af08c2113a2b5c49f01d63a3c6d180ab0ad6146c2568097090a5ccc08f80d701d61a0411b82e905a6311c2de87cd1d2e1dec624449f8156047c0db80970d021c340bf844905d2127c0ba8de905aa146c25684851b8211cc0b78b70893f025c0db96db0e19112615e81750125035e08f80d711f606dc04b849f02fe239a0c8c45906b1035e88b81368157047c0c886af095a06dc04b805101ae223c22488a10d02025c08f81b7010a02ac08288b7004e43a43fd885728be224c6b18693205922de04b81b7010a02ac6648dff2ea61a4c6fa44498322047c3578681012e047c0db84ad00a2021405580d70322041445085b3116e009c4498d63089122de4838dc0914337ec45b9050911f064406b81b7012e12b4028811f01d637f401388931211064606b81b7012e12b402880850156047c075844b0dde1a7425388a121d21fec42b945f014e064434986be832306dc04b80850156047c0138893081217ac07586ef114243a43fd91930ffe230c02084ad0216223c032840d049a1ab4078868b092e17f41ac81910576089a450c2cb05aa21fe893835881af06dc04b84ad00a20214055811f0d02011443f846101ae02bc0b9850f27fa58c2230c6590576463c89381f325f60f1423090be90ff047c02286af0d0212b404b80eb023e06dc02880850156011401b81a105d2221416982ad11425d4c43f802d1e79228681488a102ee28ca43fd75310fd24263579058910b00dc3f4819687230abc55c411f80d6114408f4197884e0154b3094bd29c6221403d411f836e025c256845500a103ae256811f01d6065c1c84905ae4e297a473c6bf11ce14ca1c8c90925261fe4875890501d606760ce851502ea4f5c0aa837500220e44aa383589213047c253419782fe169c0ce851502ea065cb9f490580d603ac04b84ad036e02142288050878319641da40eb920a0f0435781b7012e2ef40754905836e025c0758453120a06dc04b80eb12124a4c01388930ff2414487584431fea0e441ba874e92130f0448281b7012e03ac16985a7023e37ec483939f1b81241e46983d70d7a3812482c1b7012e03ac08f912b004e224ca0443c1823e12b43c3819d23aa0f0208fc1b7012e5b6c08f42b388a240f20cdc2b3033503ce0bc80f287330e645b14901adb21b8a463c037118d148e1eb852291df15f4ae54725adb21c92475d10311dd145e28b948291a31a94006419b805a066a291c16f0a45130e8938c8c823f03ac09a80450b4e17cc22980730986047a430d0512ea640a2261c9010089047e02285a705a600dc256868108aa218435888c711a20ba45508a9b099e12e42618a1715322a5c08f95de91a307cc32c8443224e0aec13888871ab61e0c6764861a0c25d4c8174357824a06041ab88608dfb06040ff40eb826a12b408080eb026e062e228890481d7062c47584ad02021a047488ce719c6368c55c8893052600942288e9301d607cc32c828f075e4bec01186fd250d062e02285a70be612b408088d10315113e2278e9091ab12b445c48d1920222f245bc0271127095c45b488395fe288c57947f784524b041164135815604d4694870d815639720a9c45308aa3e82055c49f026a1c34055815308a611542a4c6af20a5054e0558e6d120e12b408086b302a60b4c7478e970ef61fdc3bd84ad02023a1c24785491126222ca7f47f7acc22354a5e40ab81561fdc22987d585a641447e082532ea60aa481482fb0faa52f23fbc4ad02020b4c7368e8f0ad6114474987f72cc252f424685fd0d62535c3bd8e968e1b127c09a888311a22424229870d1f81242673689079b462d7c482c6af1d2523462d385f29107127c09a8883015702ac229905111a237ea055c4ad1cda3a446d180ab1741) (q (ReplayFast.packedGroup 6 0xf7435583f907ce0f543488ac31526163c79844d58536104a249c3d50eba14a2235c59d0dba51e222bc2cd1525033e28483f9095a05f422b859b019d115ea298634889f1094304929f00ba216cb2484a0886f417470187af2339107e000862e8803000474a43bf8a1e05ec05783f90b910d46355905684c714540bc83f10ba1088634694bc83171aac2e1413588a6428a075cf3d1e761354799408d895a06ec0848dc8804b5b240ad400181d6000404b84ad0442014404281350316098c01b8025055a0b4c3408f790d5e3df4ba98f73084e52f4b3094c70bfa02347b595a111762314875880106a209da075c001012e12b411080eb00a10bc67b988511ef908861df851b095a12140128681012e0884174800105a6537478b42218442062c53082f087cb180472e43bf844217140c543a18d623e0a0c5c001031600946e64379a4fe00e4ba8842700aa0e82178c001004a223a131c025000210e2110c001004a114c72e415586564a2a079cb5529be05e4887927f046a02bc0bc803901e61b9ca30956902a907eea9c972f2a35071e53e83bf14ed044e2cd817d012a033e44e8750815b5d440cb4001895a025c06780850226000428d8262800300940c580ad0002033c08981c702120b4c3408097044246b435781fb10c1071e6e091ad29523ccc15f82bd1e462bc47964113819e044ca538025031602b400080cf022612b404b82f100de05840e38dfd02fa0bce359875085e3370479f91ad0b2e3cca089c2d3019e0004056818b004a1a0404b8113021208848d694a9052607ec43090290d662cfc1ed90568443042434081fb1bf5044e0568112819f0004056818b004a1a04256809706f2088408082d305e2033c084815f038e0bcc20f84430b360ba43578437080200041bc8097095a088408082f1019e057c20f86af08865d4c1f24437884e522a20fc097095a1a04012818b015a00041bc822102020b4c17880cf0212057c0e382f3005a1abc82c9753205652f42fe841f1fe60a64ad087f50111107e287852c87d70aa431e42f3827637f450b844305d1033e17884ad06f20004056818b1b820bcc79d84431e5a1abc79e975308523ccc7918037019d0bce04b84ad0442113c08042f1812e12b4110810106f200040568f3905a61ac482b83db11a5088605680250d02025c1698221021207ea110c0ad194500062568097044240f417880850002112c131c41f04c5000605686bf0b061a6c40d88190fc6431487280010ad50bc6110903d015a1afc08482d3004a1a0404b813702be07ec22581c70dde110c1ee82e906b20a6424941fb895a146c2398485152e07ec50f4221895a025c22a813708a2112c0378451089602b435f8455026e0b4c0c584a70d0212b404b82210b460ba41ea851e83f7597c1768341066204f2056c2f3015a07ec11ac179015e2d5421b41fb815a062c0fd85c5221e37ea0fdc5c5049e37f2056c2f3015a0b4c34084ad012e07ec0808457046a11b417482f110c20fac235975309f63fd2235c59b08031ac481684ad20660f6c2c7871d187a443462543eb88ae0facba990e70a1a41621f5c1fb05e2025c2568101089e40aa178c681015a151401a845707d508d62a2803505e602b40fd8457012e12b408080250faa11ac11a840108860bc4ba98fc515e23fd2178c2f1205911ae2a28035015a115c0128681095a52f421380552cc2100c235454585e602b40fd8457012e0b4c0c580250d0237ec40f8dd908da0ba43588e0507b64a2a22bc0ad0d5e0bca227c577031a5dcc3fe91e50c3908d604b84ad03f604040568025031a5dcc3fe8891046a113caa98fba889f5dcc3fe8891031a4c6caa98fea846b554c8148d490469100604b902b209e3f0c6ae90e70ff243ac22c82351fe507ee05682f303161a0404b81fb007a11b435784531b46113c1f5c42700aa531c18e41fb85e602b434084ad08ae00d40fd84531cda3a4445484291d0e39eca5e96610cb20facb85840083f7115c17980ad0b06025c0fd84531cda5c8474390e50ff21ff4875889108b239ec32c8545076a3a3a2a2c18d2aa507ee2199661080612342298ce30a8a07ec7474545831a1514bb9452d8cb251b222bc18b194902b617984ad012e02b4042845708962a7c131445785e602b412786ef02f2537c5aa93a325ee0a4c1ac8189263214ca056c2f305a6062c3408097094e2d4c34e8137117a112c22b852d08125d4c05380ad05d20d6414c8a770ce20f741ea85ed0ddd14b6a8f87e906b213ec053445785a614cc01782a902ca022429687f285e7062c1bc82f30b8a3802179c3790316114417984570b8b05e493f445785a637ec0c2923f012a210c9b68de885e711441bc808505e6062c4498fc11bf6115c82897510b2e40a21bcc4ad06f201ac04b8455020115ce0178fc086f31144a5842f385a612b404b941b010a40f4228844b04c6061404a85c506b108d68ea9331015e05ec1bc81ff0469062e03080250e0e062c35182f30ae6108438642f38d4600940c587031cba0bcc0bc92f685e71a8c012818b25261ffc42582d31ec623dc1288ab905ee3df41eb82f28d4700940c58703012e12b44478050899711447b4418b83161bec94984cb0ffa4794351890725ee0afc1fa94df02fa3ce2351c18b25261ffc42584cb05a61bec35188a1117248fc79f46fb8e06) (ReplayFast.packedGroup 6 0x12b4030850b0882446c0a1826d074a2fa4204831f8bae14ca131c2630f090a46377848f014d098e0108291003d04461368a6a8043008403540838aea020a02ec05d205a542c832405d80ba16949fb405d979240ca010c45528360444131941b0d520084746941b003e3a4c088805d0b4e12b4748831f1b4610f412b86ab1d2e160438e8be72216325218fce931d223a342d384ad0d563a5c2c087570e3a0c7c7488e931cda50cc0a1825317de442c654431f895a231c3b98cb08043506c749811100ba007c25686ab0041017602e82638d521c8a02ed6a51d1e1aa400f85b31d0e3a4402e81b98d563a5a02ed3f710e2222400f805d08e24eaa088ce932d46506c00f95610d5204446d18e9104ae3a4ca19814304da29b2088d41b003e55846d186a911aa3a4412b81111c9e339c349411180521ba416683c31cf5008628483b10221007e000801f00423e02091d4b9193903ae2298dd0819b223c7bc402191a2007c7bf80212aed02fe6eb810b1e410276075842703150086000801f00423e02046c6ab076214a42af94b708c64caa010c021003e10e43548f7c80430084887808d0842007c1e18f171ed600a412b9534811b007c6e694a7004101de93f818523590086000801f00423e0202ec41509a50086468801f0c02397400fc09d003e12b404b80f30042000425680770276023402e82631e810176010801f013a107c02e83b50b360ca202ec001004201dc04e801f011a017405f80cd082e40c2066c00102fa4bdc21b405d8002008403b84ad013a007c09d808d083e05f497b850f2ad614b419485b1019a109402e81231f9211947fc4123812e0ba40008e331802048c0c68b79163d03360008e030cd203342109062819b0104000919d249e54cc80c4077803e027401081b9083e52a48d680770ce20ed203bc077019906e6a53809c836b0cf419c81b51b15027601080010372007c04e831f0886205a18fc09d012e05ec9c1801f16d60d24151c50f041e0ebc18f93ae813b0004010809d003e107c24983b50802380c7a096fd00820a8c939842109731abc83144938002100482e8e032a5e3d020dcccc508010276010809d000206e204ec50f003e008400084ad041e205c20f809d09263d0400081611d2a3fe442990308927166c8e386af041e0ebcb3094bd0d625b2c3a9867107ce0cfc38f847d022d0276000905d00023d040c68097116a2064862838101390086468801f8002008400f968d019b000482a40bf8002380a00fc4dd017e03340108001095a143c0be801f11461d44249808d02760f5425c8b1302c23d0225cc59b0f6a0a0c2af449382fa5b640ff8816803f137406680bf00420004256809701fa023409d83d5003e05847b084931b91007e0be84ad16260f9c00f92450b6212842aa8b1b163253bc25c8b1c89bb529c0664493821a15dc0c695432622072a1f8c0012d1e3a521d9c427255501de000905d00ee40c2131c4ad090a287c110c47320a9048e04b82e90002300459683db20d50336010800120ce11540108400817f00043178021819a008413180be81d74fbca5e96610aa215aa066c123019a1aac1f340cd80420f541f8844e8043008406683b320b5033607580cc823f108493a40cd804202fc1df80cd11910086010810d0aee0634110402189ba008470085c5017d008626e8e010926047c829905b00ee008208fc3c3092617248298169004201dc08f8eb88b93205c05f44938246109c24990530b06416c27dc18d26e22064a5044dd817e511cb528493877e02fa232c04108c911ae22e8a6a8317062c22f40b1894659e4058446584a254cc1064123824621ea227c2c701aa29f2091d41b01d7443c05f40cf85362c8a05fc0bf1e7e5a6c05f80eb09f6033a075c123019e02fc075435188ce119460a9647077103ae79d8577031a03ac6e0810d0443550c3fe91e507aa072a075c6a9235a03aa091c0bf1c123cfa067c6bf017f033c084847302460d4405f84ad090a088409d8a1e819f033c05f905286a3033c05f94f2824740f4067c123017e04242568485019e088409d9697021237ec227858f06a1113e05584210d524142110c0bf095a121435491ad0d560f9c110847307aa2b02110d0512052415c20a83db0b1e48945614123817e0424225858302c611cc249411f90a6405a067d6a5017f047c0918221095a04ec06780be850749943af88a2819f1aa406740bf895a025c0be850f07f20a0c22780bf1fe637a4b8d8fea817f0584084846b00524d2481580bf257511ae6fe93151be90a0e28783af07f205f408482831fe637a47fa8577084202aa141c109059a05843488b0e8443047c256813b0212143c1fc80d5058e2852091d41b095a04240be9453050614ca08fc06b294e137408f81230d52088423545298b36142490b94d888d71154391412389ba047c2d186a90246105402487230b92416208fc4dd081a12b4b3f852907ba1744235811f0811174634694ba8a5314a4b3f45c9856213b226ed4a709b91516355905e89bb15142e482210246052e28483f901aa012426e84551cf6052c74b422184420f722e4c5450b46048c9bb92a68b4752f4287856b8d1a51b2235c50907f200cc9e68b4308d60a4c053835901e20b345bd4545a94e59fa294c0330a3f1bbc286c50f16860fe4149835907aa17b227dc5090b36))) (q (ReplayFast.packedGroup 6 0x41420a5c08908a615ca03bc8d100ed044e20c8c1880ef044c03b8e9308a20efc7464113a88e01da07fc42309f5033e2298f3880ef23440358077022603fc35f86a91e7a095c02080cf1e5a197c1ee969a8227115403b800102261aec74586a90369044e0898077005203fc0a582592e961aa4039831b08a21aac828902920ae095c91987e710960abc1814259867a03fa0dcc41904b1052e03b80ff2d4a04dc28486a907f23a4451b87cf1cf5044e03b802901fe0104000814b0d763ddc74588a50226410c0b1846d208e095c03287e523ca5854355904c822701dc45280010d7614241fc8fef08ca044c7df414b80ee03fc0a5831f0b421aa41f881b92aee2fd428a822108325a0a110d77f171906e618f85a10a12471c480414b80ee00a407f8041026e397435481071d22095c03287e523ca052c1d58e8d2c2a06e20a5ce5d026e0884a458e87081a052a18fc78516a61a7437140ff81fe382407f841f1e7a01dc020806104ae033c79691e71e4609b40fcc143170503fe20f8077000203fcb3e81b58002411c020806104ae033c7f791e704da050c8de8a6c81ff11540da81f90b7201dc20f806101fe0c7c35583c323ce09b4b41877302ea095c5178a7314d6148429b43c3ad0605d40309453012609b40a1829308550c7eb5280ff836a07e403b841f01fe0f0ca2282932406103488d814300c209b418f842b8f9e3ec412b8b82863f3f14a9b8ff481ff339c67180fe83f359fc20f840900ee010412b80cf06b20f0c22580cf06b20abc3ed831f11b906d603b841f0002120c0da8f77208a550c0c687fd23ca1aac2fb904c836b115403b841f090600a402081b51aba357c7478f7b20b2041c12b80650fca4794200904f02c658542a241b580ee107c241842b036a1aac22041b580ee107c24185ab0052018404b81b502660ad42aa865b0e2e1c4c68a8d630b1633f40fc974e885700a472e842b2e9e16ac8f444838052010437784390812041caa187fb2326095c032441f883e1aa435f441f883e11b600086a90d75107e20f86a92cfe1e142d78b530d3a0ad220fc0770d52107a220c451209e3de41ab905688573a3c72e85911d19107e21c86ef0d4e0d5c07841118a860442200c5ab05690fc6211929b0d1a5c2a1d8c2af25690d5e083818d2a864c44b0940ff8b56559c9d5813307da03fa03bc0771c025a5403b8e012d4201dc25380011bf216ac6638cc9056b1b8409940ff8cb645aa03bc06b08aa01dc1ab82b5000203fcb4e800101fe543cabb40ff9b2a03fa1abc45500020d5c74594a72d390d5e15a8d95086206dcb5294a92a22117c35583e722aa15a41ab903324de40a21abc45124fe057404c904e856b40f4b3f80450872029c81e8033056a1e1218fcbc30a650ad602486bf207a0ad407886a708120d5c1ac865f0af20f74299831f0dde4c3c31c435780920f5426a42b580920f6c26a83590cbe0f742a786ee84bb394ca878e4c8387182c0e14077977a01da105c18d04b901de03b800104160d5c6fc8e011b823764ba586a91b9a37fc35585d7056a38121abc00105ca3a2c74982e529225a8a172c4372359082e03b84a700024f3435d903d026e1afc204853308564dac2f480332ef600c4377848d08720b9422594b326e20024412820a85cb143421c42218efa02c628483b080ef2ef403b409d800211548244077816201dc04e81e788a2380204ec0b100ee00046fc8dfb19921c946d14077800201dc28d809d1f5a13da04ece8b086e027203bc00100ee3eb42d18e8c80ef3a2c821843700ed02c625382b3006e0114010936b087204dc28f844a80bb00046fc402180021aea00fc01f15a2130456c401f89a212fc576400180ba114c02e851b03ce008400f8001095a025c74a817f1e821214110844905c90176010800100ba3d0482a8d691ad60a8c0f3405d8042000402e835701623f2412880270082042c03288b10fc102c61ab81e707e2008400f8001012e4154082840108da060417486b10d5e41ac25680b120c510061f8805d03ce00840008f41055a05ac24184b886af0fc40f38021003e000482a8e950b6611240f440b191d61c74550405d80420004701805d08a6100202ec41f006a007c09283f12cb6079c0108001095a415481885b303022f441ab86b103c623ac83180b120ba062425b841500b9100600f841f02fe100220fc0210002107c7018453003e5b6c200441f8042000482a80210002380c01080011e82007c1f89561083e16cc0f38021000212b40bb93a90a5e1ac4a96905d20d640c4247857502d62e3a20fc01f25021006010840087e30004010862e83cf0084000906703ce0fc2172c2e907022a5a0f3c02100020b9400f862f02fe3d04833841f1c0600a40858041095a060ca298fc904a201943f088270262418c3a081e720625c6c82e441f8042000400f928107e3114482a434984423d6a172c3f1004323440104263a5ea0b92010c06b08a20d2413180210d56107c35487730286110413696d1182e14dc5fe4441adb6007a21bc03324fe0ecc0ee93ee883f0d24010801f078658021a4c01f0f7a0082131c2630042007c19ecb5b06361e12131c33d0d4e12b413185bf0afe1dcc57c87590eba1ee2131c33d0042098c35380410dde03c415783d708260d6432f956b221e029cb8d86be867b1e141318021003e) (q (ReplayFast.packedGroup 6 0xc2c0679717010e2ae42e940cf81d6041409a811d053e0c2c94987ff11861fe43f682d300fe033c28782ad093a4a1478b815d25d24a247a140cf80fe033a185c4550616115403f8f3e86175c5c95f4245a24e07cc3028023048a0bb214fc105023a0a7c2299717209d0a7e03f8f3a823b041404b96a9053e0aa423f91d516d605ec18d8bc1023a00f49508b3b24790aa603f86be853f041403f88df0d7d04d609a84a6832f546c1854135826a04142978df4826b44ac6fe81350ffe230c07586af1bfe17fc34586b11c0904d609a8049020a37f49858dcd11be330a09ac07f1b81041602e809d020a000435786ba820b03ac000854d208d03ae0008077209601dc229905500ee18bc03b97171e8201fe08282a900fe1374a488cc3055213740828423292a0aa426e8105292203ac03b84ed026903ae0758107008204140af84dd05524c4c2b4948e820b0aa4000819708aa41243578104832f01fc02e4105820a01fc0758107016e04ec0009047032e01dc0758001208e412c14f83b30596449c7f743b381d60b5414f41978c36095c1368a1280ff01dc15488f9032e0aa426e8427291613741548197000201fca48904a80ff03ac03f80010766411c8228fbf031a0b4c1f543b389ba0aa4a488197883e114c29082a9198a1ac425c905680ff01fc0008077209613741549661076613848b8407f8a8a13741548681016e04142a886af00fe52f4b30856b22e21a0401b81968ad7549c27086d92cbe184a03fd4bd084e1abc9b58681006e0154b8586552d9642e4b2f807e8aa3148404e454589ba0aa41d9c037076514bea488cc289db137415480eb0082115403586b1292213b2290c8ad0552524426e40eb8a4203ac0828f7d0d5e0aa2075c10500023ddc297854505521374082854d292203aa2a2c2a91b2a15122a7c4551f2d15361568ab88a8b0414694452f820a149e03b8f808a3f00047bb44dd8a3e137408280771f0200b487382ad10f1148608286008a3f13740828f7289db114c82b854d209d137627687270a3e13b429084531bf61374873452188a6057c016808508aa414c873885310a21fe47f890510fda547c6b280888a3f114c03b905509db01dc276851f0a4e057c016902b0a425dca293c15f005a439c290c7f90fda53a228fc2a909da0b4c0af851f10a6213422a806b08861abc7fa451f85a6057c154802d010a115403584430d62353c8199259011113b60af84ed206214fc429851e89db025c2a9905d055a13b228fc45520ba3fe422190668417082c988930a8a1b0b3404b8d390d5e407a269d0ab2032449c7f142a9820a00b41fa850d0552134c57b815f01121fac86290e72d15134e0828af70a1a0aa41fa84d300420414016815f01121fac86284a726d6142a286c51f0a1a14ca28fc10515ee057c28f80a710a60d6228fc15f07ea134c0108105005a129c1ac936b0532431c285450d88aa134c03b80b7012e129c11b903c8a1710e4bb986ee89a7134c3f590c509f74a4c1fa44d3820a130624e8438853f041c020802d21d2344c3ff87fb1186464c03286270d0d041622a829f020a2d121fac0770c5d0a7e14f83f5020a00343174493a53622ccb8c83dc820b114c2498105022301dc82a4105820a134ca4a811100ee124c82e4127a6c204ca088d6d7092614fc26985b900ee0a7cab381772756115426087690ec61e340b581110fd64314093818927f22d2400ec0170e3200748b581330b9e0c2a269c41f053e134c0c4812709bb1fe43f6811089ab000482444d38b6602dcab393ab27f21bfcaf744c180ee419a082cbbd020a124e14f83f5ae0e04460b594ea820b01dc66283f5085e108c2dc8077081a0a7c030802d012e40c48318257246630643ef90c510da4a4486588a720ba041408843f580020fd403b904a87eb103414f80010d5e0864823429f91f60fd414f86b10926543c000904d09730b4c465449391f60fd403b950f08cb000482543f5853e23ec03b8e0305a61ac44658e04871f38ac7148ddf085237b214fc455168a000422a904908aa543c700423180ee38e206bc0450c49012e360844b0d76124c15984530872160c1ea83f5009608c4019935724fe0a7c2e0848501ae31c2118c3d502d2061c32784730212121458b86eb1701012e21c83f5071e05a402583d50b06073440d84a70d7e18bc1ac8231005211cc25c438f82d2012c232813b07aa160c1c7804b07aa05a42c181cd103a464c88b84d3094d0e3e15e960f2b1e083c28a85c116362cc459492b3029a0f9c3b28b2f071e2d1a1fac43907aa160c22983f5006a04dc9ab927f0b820a7c56143f58872114c09b84a707aa0fd4410884b0981134e29980a704a2010c10644c189820a9c88b85328983445c2998251060112e616784b8897f14cc15b835889731f8c8759368896f095c25b80051a8912de167825705f6351442380092329124e980878685ef05fc3c3415785ee081c16581568907000484995431f250a9600085e30f2617740c682a5059a5c4a236c56f204111960c383d5147249445084441855e0c02215d7271c42094c6ee441f80024ffa1fdc52721e10fc60008e8a8787079c6fd43a388aa23c219ec8d100d501de03b88d117790c7e218812d006a11fc2d5960d07f6450c00e80e0863742f408e8b6a8607543c02242599b9a10647be41b58746) (ReplayFast.packedGroup 6 0x29841da824f1c3d0b5615482d505a60bac02f42d581e6017c0e380011f6e2d5432c8a611e4e0ed46ee85911fad0aa6079800105524a4c3fc90eb08b23efa154c0f30026071c0008df9288e0b9481383731f7d03b636a8513042e03b42af42178a261d241d741a18db2199444340f388a2071c01d805f036e000404b8077048a412416982bf01e60684a548f3705d204ec6fc8107142d04560008451201d017e08a845100be00041549048822b045402f8001208d0456228811500be091208ac05f00020454824805f038e000410b911708923fbc2ff8001155e3efa10bc05f0a3d045608a861b042d0a7e1bc82e4842f017c0e3801300023ddc8139117086e3efc21588f31bf1045626a805f80260a7c08a974b00be085c16a830508a240bc1ec887510024a4a182c2d506090c3622890aa860b01dcb4642d5842e186c0e38077222e1124136809705d20e044824217838e004cba5807703ce445c2248e031bea37a43bf8dd880bf004c08a805f053e085c16a8e2f0d5e114471842d580260b543578dfe85ab114400985b900be01dc28d82311c6a1acc13a8e3b0ef615bc1eb875b196a575c63e4217838e004c08a829f08a20b5488b86af2e4e085a16ac2d525261ffc44581c70026017c18291e720c21acc42a8fe11fd21dec2b794fe860b0b4c0e380130b72017c03b809705d22a6c182829714ee1ef41614305a036405c359846c85ab004c02f8077060a0b54128830d042f071c0098077012e1abc224826d05d2085c52f430d8b72146c85690ab0d6609d4857830b8ade177a182c7bd038d0b564428fe6822b114408a4197857a196455288d72e5e065a08ac115064a071a08acf6305aa149c14f8013022a10345d083051ba5045608a829f05aa09b429388550a4e0b4c16a829f00ee071c00980971baa374c129830b057a0a9c29f86b11bae1e443bd8bb88617094c6e582e9155e0a545dd8bb10c3e19e45df4115853e04546e64305881a108ca8a8dce822b3dec29392930ff243ac16a802b0a760a7c03b81c7012e3dfc206811504b23dcc46b88b285ab223c154c6af0025045608a8f62853f114400981c72952543c7d680771ee63dfc7c082bf057a3d8c7b5839b0efe511c41e8f7d1e2e218c35985231f05071e22881c6851f3a542ff8e90838f071c0108e92838f01dc01081c71d1e06d404e80130d5e0a3c206829f0846008425a429f80423a42147c013292a0272043c5ff010d09c62c483db187907ae0108e9711fa368a0e3c1c700423a5c358801283c7008455c83d9054e39ba0e3c1b505a615bc3bd94ff11d2202c34441b580423a520cec0771d5d04be0108da2813b00841f840138042004c09b409b8a66445c81e4013a88e02743338013025e445c1fa800109ae15ec127809b1f8504be1fa82d3013a199c0098077012e07f41538439049e0f5409781c706220af4174816795260d7c547412f8002190c04d8698813b004c1fa800108a2223c3e4824f01361f4a009c451207a004c02088fa80270fd487287f921d605d497b8013025e027425e412fa1d60fd41cd8358802705d497b8077012e0af432c954700262a94b9782ed06660c6435f816f28ea14ca04ec09d07e9049608393470da1026e81e809b07820d62075d11700fd026e03f805f07ea026c9b580eb024a1fe442290e72b9e1cf2092c73f087243ac02492f7057e00cc16a809700ee09cc174829707aa4374b8f8a9303da093411282290e0a43dc1ae914c81d7026c9b583f501d61fe487380a68137129c1fa82d500fe010404d91170ff203ae875809d88b214ca043c2d5269e4d9203fc021026d017e010939f00fe017c72784f70042543c6d1802900ee3a5404b86af1d222ae4b0b929304320a4c74387ff081a22cc94d88c3051e17f4ad08e7a80ff008409b83f511f613ec3fc90eb033a0aca02fc17506090086229812f013a049403f8bbd0042021c35780eb0d025c5c28a82711fe241446ac949500be10348d89028826b06d4814412f8042021c1e08bbc80ff04bc5de809d0042021c09286af01d601fca4a84231e660e2479e412f80fe00846e0802119860274b8b81258042129c1548453013a008404384fb08961fe43f6955f0981017e21188b300be100c24d85a12caa157c1e7878f0bea04bc3974105825a00d42d5847f0d620414b2c9253297a1b1c5cc410588861ac418f40bd861a02d4abd80bc8043027408280211b2a45c42d08cca820b041404e807f008a1afc21c862305a6029c09a90ca820b027403b807f020a3d02067c00100ee18a204ec09d0002355c6aa807f1e6e114c15190428043114c00080cf00ee412c82181671eee008403f8f37030216cc09281eb07a2078c0c482d3055a540a0b3c0cf02ce091603b846482cf0634156814b85a65c4a010c021019f033c0228439019e01fc35f80cf008a14fc1fa850b026b1fe43f6813502ce4c1c225413587ea188c053811d0a6653544288408823b00bca2440cfaa1e033c08e8453260e3de208ec07f1e2d033e29f808708aa033c03f8f3f00fe01dc7a097730ffa47941a686b11e85033e03b80cf020b114c9839054819f0b4cbb987f90fda43ac067829904ee00160029492819f01ac22997730ff21fb401a8077012e0ab49838ff102ca052c0578244810f03ac09a92930ff21fb401394e908a603ac0828135023a))))) (q (q (q (ReplayFast.packedGroup 6 0x74a8785b900ee0084b6b956727561dac23c80eb036a368c00d81fd00421eb45d09293020610343fd8be110ae4b8cab581e31d2103ae357801c810f00740798105010e1abc00d81fd0026008416980eb11ea3ad41ea8ab91b524dac59f8e9c81d7007407981050d5e01dc02480ea810f1abc03b80130042398c73384430092021c72f410581e6007401081051cca043c3588e68821f006c15382d30026008473183d70d3e396c32c8b3f2ad6397a082c0f305a601dc00d81fd0026008415383d5020a3acc59f970f1d3e2114875850f0a5a067a082c3d500360a9c079810185a6176a075c01d003607f401086af088613bc873808711561fe200ec07f003640f400e80d78026112a00ec17d0e12007403b80eb01ae163488782a7008200ac12881ef0cea0c441039531104903ae00e9281054e03ac5ac84f30b8d03ae009809703fa00841db85af0d79007600e807710ba167c21481ef181e17843568618803b05f403b81fd000206dc287910f0ca2007431486752bb60f5418885d8803b025c0db807705d2004c01083b7021e576c0aa401b803a006c075903c803b006c385801c81ff125c7d2406f80de014207ec22d0fee223429a40e58e4a108c201401d80423a4c00980210002025c00e80558202067200ec01300423a34072950f01e601dc0108097003a1ac435780fd010e015476040fd820a08da043c021010e39ea02ac2d300ee008404b8ccd1cce097c1ed8e83052e2cfa00ec0e5006e10c403b80210d621abc07e8cfb1d4a124c02a801d2cc103f635780e52a1e03cc03b802101fa110c0248e7d01fe1ffc8728009181d03fe0108e5f08860d6c73e40fd8d5e1ac4072950f01e601dc010809701fa397c18f8e9f2ee608dc3ff841b1cf903f6357803708620154b308403003b531c03985ab0a1e04cc3a980230cae007429a40e581ca04ba079c0770369039603b80211d2a01dc010809701ca33341d686af0d6201040108e831d820f5c14b841281cb01dc04b80f30cb20aec595918f0cfa0f14460878305da096c1a3833301ca17bc38d40f3804239ec030802101e63a3c35881ea81e7186c03b80210092525420691b11d0d012621184928037008473680490a66006c7e3405f8a1216842b6818326b6228c26d84f10f8e0d4a00dc05f002600047ea84750035017e0098fc10b42142419483ae809314cc02480211cd901267e380131f8201dc7e4804900be01dc00d910f29221abc7e28dd901331ebcb0b8fba80bf4a047b14049a94e3f0c0db8049012e03f4791404980ee006c2d58dd906ae3f2c3b485548037004c0108001012e3f541db8fda80272b4c00986af15a6004c35880490132017c00d90e70ffa479416980ff038e03cc85483db167e0a4ca6f94a91ebe38bc0b1946a81e70264428801a8093026400d90e70ff6215c02480f300ee004c2d082a9032e17fc1fe848d0461065e0cb82a90026071c56980f30b42026402f801b21ce1ff48f2804905a6145411a94c90ef2419479e85630b120c1a0cbc01301e654446ff401b95a6004c358801301e6065ca88822100360bac707401b832e0884569809900be4a4c3ff884b049e41e41ed970f076a196400d424f802603cc16a819784422b4c04c805f01fe03cc03b8013038e025c83a8fad084638bca639293032e1ffc1ad901484432b4c00986b104420264169805f01fe093c94982570ffe212c17f83db20bd093e1108ad301320b4c02f80ff01e601dc00981c7012e093c7d68423298e065c6f78429222e3782127c1b71c1a41dc53083db07ce093a175c01301e60b562d08077093608c2154c01304e31ac4569422180262b4c358805f01320b4c03b8097044206dc1f383d5049f0ba4549422187822b4a0d7c107018503fe02f824f01330b54079801301fe09c404c8077038e16841108515035e06e40158fc88443004c03b90630d5e5a3207fc0ff044201dc009906b0d66418a110c2710132106417582a901e6017c00985a10a2a0882175c0771e8103fe138805f01fe01dc7a0805f04e202640208163020e00a4b0a8819103a43148c992bb219648cc032825108a20b2c03b80130a1a134c1da865900d509c613882d580ee417404c805f0ae20634aa187fd23ca5282154c07700be3d042c8905c84e301dc009845104e21ac4833427188a2004c07985a100be01dc0db8097076a08c424d907d20f6196417488cd07ce09c2118c3b50a2a05a648a82170abd026603b8e03002603cc0b485b7012e01dc04c82e900be54443588231059a2a6c2b8830c8463004c0b486b1013201dc228901e82d3025c03b809905d2017c0db83d507ce05a422b8df282d3017c0db83e707aa05a404b80f300ee0ba40e380131f5a544454988cd059a0124811820b2031026602f80f300ee071c0098451055202647d6951114c241ec85590af01ff06341fd409980be05a4154845101e601dc00982311c7a19642c483b51c66026407f8e1085531144079807700be071c009816905523eb4a888a6120f6103c85542a988a2004c3588230822b199c0db851b0ee60f9c1ea924881e7091416a811525261ffc42582d300be03cc00084511fb2059e1288780822b0b541548001022a1c3c0e382d505a6017c07980012952511c1ea824f08a2426c7ec8f51076a0c44140816685ab0aa400082d51fde017c0e380010cb2) (ReplayFast.packedGroup 6 0x1dc333806125260e443ff884b247e010402f82c1012f1acc7be40418036025416992930ffe212c91f84390002021c04a82d300364a4c3ff884b076203c41c8923516a61afc0208408812b021c28480010b3248d400d80770cce0fd4a888f411ad2380c24c8029206206e40be82f320c5021e03f8077012a021ca538e32810f021c04a800100fe006c6fe83031f5a3dec2cb902a812b01fc377809505a6006c03f92930ffe212c1d8923f07222d7c04b817f0306446c04c8fe4812f01fc7d386b31f51025603f807720b9021e03f86ee80bb05a41d7400180260004821809d294e091404b801300420144169801b00ba5b7c949407f80ee000403f904b010e03cc04a93a50526025c481807f002600840a58050812b01fc04380f302fe025429f801b00ee004c00090951f26164c241407f80ee004c03f9055012a4a4c3ff884b00360b4c03f808701e605fc3338013015b22dc7bc407f810e5c5c03f4095810e14fc00d80130042000404b80d3013a02b406787bf01fe0edc0c281b7012a0a92056c08701a6027401c853f003601dc009800102fe039493f80ad030a41bc84a85971f25039602e80d38042039403f8da300ee008474a80eb010e543c481802105a64dbc3ff88c325121a1c2fe94bd025e034c0878e6880ff01fc072d447010f006c3338001010e03cc0808111026a16c4a5394790aaa1bfc08981051bf203946fa85971b9a446c3598321028609b46ec8dff0622175c1298bce820b044c0438101026a0444079817d013204140098021012e014407286b305e1026600d8b5f0026008404b81b722360144a48809902a9044e0808135022203cca53808700ee09140728e03206200a40828f8122361acc472820120c6062408941558d66514c7e2410587aa05840824135826a0444079801b0cce055408794a70581055609a810101e601dc04b815524fe0b940ae8f810aa6082c8354155826a021c03b8f811c060d5c83541358222040403b8001026a412c0b1801b00ee199c35a4135803604d4079811122362d7c47f4135820203cc0889281026a06dc0aa8dff02c710bc901415580ee004c0108001012e01447124135803601dc33381548223006c03b8667022204d40aac61b0d6904d609a8077002641540cb811101e6006c0098b5f0f761dec3de8fde826b040409a8155032e543c2dc801319ea38a2088c13501e60404088819d02c6004c359945302ea3e7a0cec07700261acc853416382aa004c0b186b300362d7c7e2416382c6543c3598e2882c71acc7cf4111826a05540808087002606740b1811110aa3de4009950f1bf50676079803b2346065e00981351ef106361c8801a82c7055403b80131fba3d9ca87974b1bbe3f3420c821882ab01dc00980210002025c0289094826b043c088c013022104160c681072482550a080c10100360fd408284388203040400d80770cce1ae2080c0f3010e006c03b86670d6e01cc3178041836e03fc2dd817500360b4c06b94790aaa1d843b3847108f223ec27d869d0dbe01040148b5f0ff21ffc15785330fc6212c55d80950bca0bf41268359040a0d3c94b80a9061e0e0c06340ff8026008404b8051019d03ce03f801b0cce03fc08080f3026a0f9400d80210c0e165c75241358d6603fc08080f3025f0b4c010810f1cbe2134733410f803604161698376820301dc0108e9501fe02741818105021e00844288dad02025d62087c0211d0d041635981ea820301dc010828e81ff0274a4880ea810f008472780ff00ee04040828f1f2236021c79541058202041407f810f22363c5a087c01b16be3c8a082c0ff020a06dc940911b010e36fa082cf1702030f540098f390042393c082911b0201041600d80771e463d0415582d30bb6021a080c01b00ee3d0478b82af020103fe0098f38810f01dc7a0801b16be370404392811e2d021e00d807700420004327825d1cb22d7c6ce405585a6540a00ec4470caa195c337962c8037015400e806b010e1cec03b801b036e025c17486b107aa0f9c6008a928037043c00d81050852043c139801d012e006c0fe81050d0203fc03586af05d209b42308dfe821f0154043806b003a025c00d81fd020a1abc39d868101fe0ba413681fd08c237a2082c08700d6007402a81050b561cec0f4410580ee0414035805500023e642249010820b021c02a801d000209cc08280771f3216cc0f44105810e00742d5805504e607a207fc087294e0152043c06b00aa007400d8013021e021c09794a914c25444a878fad05263dbc7ce81051f124a3c3bf90eb1f3e22ec35980fe810f06dc03b806b00aa007400980970d62021c53083e705d20f541898a92810f01ac00e86af0d6201dc043801b03fa004c7158e2d071e181c32c83b51c4d04be04380131bf5043e043806b00aa006c00980210002025c70e94a914c201dc1499009212a1164028883907aa210cb87408780ee043c04383170035043e0099054810f01840358055003a006c0fe8013012e021c082844900ee404c35782e9059a09b44824105802601dc7d14087812e004c010805100c201ac00e801b17424a4c3fc90eb08b2021c7b7974b0d5e04d2043c01300d601542248f7880ab008474980130042000404b808700a903ae00980211d19021e00e80872a1e01dc00d81fd002600840758eb711ea2d646d440eb810e)) (q (ReplayFast.packedGroup 6 0xec15c9117168621ea04dc2af054e026a10cc005094e05c409b8179043223c481e862f065e4bdc25f421982e204dc9188784840b032c1028515035a0ebc930935f014908160b88137019606b428a970d02e204dc102817d0f09082e0b88136840b032c3e2903c82e3032c10586ef02e210e4102815d24c505c610586ef01960e8c0b887972d5208f41e4874e82e303c410586ef043205c41ac42198b52032c04282730fba4c8c3a7878684171154478862f02e20d64229844b059e0a64065849f207a082c21c821901e24a2445d90eb04f20dd4ac64219841610e40bb976882e30214a0d96a9041610e41568005094e009c0b880890fe6212c0bb821882e3032c0b8816b089621ac35f4219855a082c21c8005094e5da407780f111da14ca105c165040b0ab400284a7250a1fcc4258205292d012e478862f009640f2102c49f11e218bc81e8005094e4a143f9884b04a214cc1ea82fd00970b2c167887e800300040254201800218c20fbc0010a9507be00083ba83d70004a2041e98002340a0f2c0011e190656000819483c7000478141c780023b620dcc0011a0106d60008ecc835f0004773419f80023b720cec0011db5065e0008db483270004785418d8002390a0c2c0011d8905ee0008eca82d30004787416380023c020abc0011dfd05560008db6829f0004768414b80023b0a09ec0011e2104d60008ed4825f0004782411d80023c52089c0011ddd04460008dbc821f0004789410580023bea080c0011dad03e60008ece81e7000477240d780023b7a053c0011a150016002800d014e506a002c0a70f0e029c09b80f901ae057407982ad020200b404487f310960f5400282ad08120c0417e82530596130c29940f981f2323207fc2ad01fd03e606b815d01e60ab40808005088603e435d88330aee323a07cc0052a3e10d429980d702ba03cc1568101005a02243f891e50fe62194416884b07aa143c0028311074e03e41ba8bff02ae15a4126861d039a0624081855c8203035c0bd86be800b00141ac40ff8aee20ca06bc0a701ae04da07cc0450eaa1da419583a881df0aec51840d781ae011400280a708720d6435f83d501de14cc46982cb224e506a077c0d70d7e029c1888787008a10e41ea82ad01ae21dc35f802d01121fcc43283a706ea0ea43aa87f123ca14f42b488810312568a075c39d1919035e00080cb009e00d41f780ef000a17e405780dd2daa04b4025850f0de61a7498f8358800b18bc06b80eb18c60b3c075829901e60f6c17e88450fda43ac00290dc81e720bc07540d7814e506c06b850f01d609cc0228769276a4ebc29a924b10ee15a457b829910661afa075c0a7026d035e3c380a78066035c9ac80a681af0a4ca5440a78002032c075804b115e029c31780d70a661e1481e8a6106b21dfc0f78459081220ec1ae843510521afc905803103c903ae06b80cb001a56d41e940e5801a0aca06bc03326b2034e88b887a819f032cada80cf10ce112a067d1170565032e00086c0815b005c00780da813b00a40d740998002115477e409580023b4a043c0011df101fe0008ef480ef0004778405580023bf2020c3e707aa31fa00dc45d1921004e6fd801b0026112c010804f008200dc340920d2dfe015460295c705ce01e41a38333077a01dc065808f16cd01de0278333180a01f4218807927d204f202ac04123ce2d9a020c667008201dc1e9805480ef010403b905100fe16d4214845a80ff01dc828804f0082199c340920d2dfe0b9c12394bd028611342ff8c1715f901de020868100ee10cc602920b2d4901de00080410d02012c2da845b086a0b3c15088391086115417d8e8d049a482a020c0412d4a0084019804f07de112c906843329525bfc13f88e1101a01f4359915524ee1b0c97381c88083414402086670286305c542404180825a9202ac00108aa391a020c0011dee00cc225804f07de199c34091d3241a3f0416b827d0bae094c86a80f9004610c421387771ab640a492b80fb2086584453685ff06da0dbc0fb401b9bf6004c02090530896006c010804f0d02483460296ff05ce091ca5e805500ee2a1c82885ff089901de33c8681241a013cb7f82e7048e52f41998c050d62414422685ff14de2bf4315862d16062b5c218915880ab48341238241009e474c01b825b004601540a7860e80ab00dc19d8347044a064c33687052af60eba00dc6590042015400d918e80ab00848288a611f824834165825305f621143f693e91d1a3de40b2811c80831524225402180023bda00dd1d302a20eba009cdfb055a0a4ca548e8c8003006c157809900260104010808700020254217807f1c4e15b46e886b31c5a0f6c2d080771c560b4cb878055167e210c0c48e0b101646a204cc021002601dc82a92930ffe212c1698001010e0254217802100fe006c3338013209e15b40564095808200840098dfb004201dc0099055031a004c0109050810f008406b404180260084225800106060104010807f00ee004ca888fad2952428c7ce907105260b4c4288b3f21420f6c35990a4808303ac010c021008201fc74781370a1200042cc80771d2a522ca48840d10fa3a1a020c041013223ec04c8041012a021c000801b094e10e49b58597014d02660208095010e000400d80772a22017c6638dcd0932165c6fa4041812a0b4c00d80870002) (q (ReplayFast.packedGroup 6 0x144422f84e52485005e9ce8019001e005caba81b1034a570c0188121098a04640388363044a586c93040d396a6034c081947f0e8a06942d495ff2371034e10594f101a5040e2d493f280631edc01887b725da069435585a70e86117caba88d12bfe01cc34b839f0d52138c9e7848b0ee6040c03584510a6e415c828825724b504be37a876c824b11142b340bf80c202fc083810d1ea902fe05f8f9a8227479c01d90f3109d044622393eb0332005c052815b078a59aa087c7530a6903c63bd80f082030404701833d021e5a84a9e8154821f37ec0808e0308a20cf2081c1030786129c0808e0302aa0f742cd868f0fb9040e08088d11c0504060aa80ef0202004c0f384a70206368c88b8dd9054e37f408080130d021abc3588dff04da38143e682530eb615bc3bd8bb9181204fc5fb41038202114c009410182aa0404a9e8da282030554abf850f02020ac414c8e01041e37a2080d12b0a1e37346648cc70546083c6e08de902be00b4044835b0fe503e693083c90fb903ce2ff8cae81e3123cb5592f281df06b493083b5014a0a1c31040a98f1e06cc05440eb88465bda072c45100a9019e033805481af11540c640cf8016031e229818c818b002c98080028183352c6b196171045027e04f804d028a090401140b7879a086a059d3b70f2a02a61e680a48057016c015409d8dca0eba025d301001500aeb02840a8017002c46881568017002ca5481550056002ca6f402b801652a40658681222e027430d8257005611243d7809521ea01dc46b80a9081a108c037807f0276012c01040a98cb2531c0fd84068057002ca549117013a186c13682570d020ba41c081af0056067a04ec0cb01371abc082402b852a2ec2005c0cb013605fc0db82bf057a021405480510d5e543cba580b3035e116441d8829013a04440bd802b04a20c4400540b3833a065c7e2886901ad02a604d8067015205d40f740a981961ac404d82bd02fe06bc22c883d030a058c4318522813b1dfc03b409b812a026c030809d0026032c340829f057a0afc35786b10cf60f9c1ea80a90eb602ca054c0a9022502ce1748381187d02a6079810f0efe04ba04ec0cb0d5e032c04d910f0d020a7c15f82bd00de10c41c586b107ce027407c814f02021dfc09a409d8d020ba404e83d515260b3c0ce8311029501be28d808500dd026e15f819f0196026c12982510d5e044204dc09b057a082204dc681057a0ba415f8a5f174e2a4c1ea809480cf032c032c451001b0084555819f001a026c0aa861b03fa026c13682550c3607f433381f8801b003401085ab19ea0412006c09b010a0144033802102aa01fc15b8251055600ac04d86b3001900fe2bb858f0279003608681b9035e058c2c783db0602211c424919323ca4884032851d03961034006803f080a02a40ff828281530624b59400d801a055204ec3d51551026e03094a708a2004a033c18d00de064a025c58303ee02aa014c4a309521b2419a8736804b539ca9d932a801b105c03b400b853a43f2004c1b70005001614c84b6800700242998003026e034c004853300062aac09b4003855a02143c3800d094e009c21c802902be4a143f79193020e00142388805013a001c032824d00060c3c00580a900ce1fc48f287f3107e021400485330d3a2d4c065850f004a09ec1ac804b06f6026c12b840911b634b48b585e5044e5164b15409b828e03bca0d404ba31e506a012c375004900a635f843902ca00342538005093a1fc48f2809b2d5100360068009000a10e402586bf019614cc34e80eb02ca0ab4042862f06b21e1c23f96250d7609e441e91e50051012e21c80090a663234333804b07aa234a006c0090a6623c400680cf2cfd026e065847f23aa473c35d8189243e1bba006c00d00630394225400d8872032c01888d901362d4c34e84a7001a0014999817d0a1e205c0998351072e0ee435f865d0cb64d84059810722d6167406284d90d76238c1488b18801b10e41ea88f1001a001407883e70eb2131c565409b82c2205c35f403191e2002429980cb23b259fa017c47b0902483a004c0090d7e00bc018910f089500c601780090d7e05e421c82b3001a2d54317927f06b2129c22c82cf1072210c0b3402f80121afc00284390f0e0a9c09b8165005e02243f891e508fe1aec014c0cb23aa473c0c496270ddd00261538439000a11c401881610012129c014810302121aec04d813701121fcc3f7882d100a066c126825326f2102204dc0cb08e20024253804f0622058401880b707aa07f4019807b00f213a421a824b0812026c40480c70152529c9ab823908961bbc978857118b5026e416883f0262026a014c009094e0c440b08003100a2074014409b91e240f43178a61032100a6065804f07aa54fc0e240098622058401882a704a2041c0e68003040e201c00487e500c9001621c800502e2129c09b820504321afc01481070136049429982510622073410380090016019440180c0839b041c415882d100e1f9c0608007041904960b881370136001425381070dde0f540b08029007608841ac822d0cce0afc0258b43089615c40e6881b103a1f8c875919304ee002400581ed024908b60028171026e129c08383d50442026c0b0903d08a2112ca3c95af0ad21d5436681cd0152206c41091910fc6212c33586d106021754187841c8443) (ReplayFast.packedGroup 6 0x1dc0ab84150bfe4bcc43988c30fae063c0d78237033e094c319871d0d62058a020c04900aa00340808185000e021c020818d02d60ab4942810504ae032c3f9884b06021ac41eb816280930034003808701ae010606580950b6607a40dc800b2502446c02a8101033e019412881570d521aac0f5814304da058c5f78575080201fa006c00d000e061402a8087008201fc005818d02be03fa020c087036e032c2d588d102ae1ac40b1857d0ef6010489c915d2bae0e12016c6af0195003601681050196146c3548157001a035a016c0cb08aa06340328157009200b2029cd95020101260dc80cb0b5607a415a402d88aa06340c28007010e06dc03f85770212529c09d820102c2032c0be8b1508ba2c6a003c0490132001c35280ca800f012406580070d5e0262003c005019654440828053009206140ab8005019601fc046840d084e01dc084802d02be032c2cd850900de02243f587ef0fe221b440291e525ca48b424680070ac2030c0c49334811b522c065406f85620a6402a8443035d0126065859b031a012400285f32a2201bc0ab4049831a002c28480cb075e014c2cd83f90092196c08081b900aa06140d7829b020e1aac354868f02c60414a6c855f07b6095c0c480a70602057405d40538a7e00a2024c2e52a22166c284808c808f0434a4440318092032c2568031008e014c08180b9047e020422e80c682070ccc1a291590e6e019c35586c90d8e4cac30884a52cc1031e21384ad068a227c1ff84a90db2221c346861080a702e40658047006208fc256805306660d140638427020606dc00084a9020a046444f85bd023a00a403b8163091e1c74650411d823a008208cc1190195040e0108053047e031c0c280cb0172011c0814119a2b21cdc363846e820711cc04a85830212117459e40c7a412031c0c640b98172040c08c411d88e6061208cc45f0195040e05c84ad2cbe011c9d584ad00ea597c06391a30319031e22980208173032c256965f006216f40eb81dd29a200c406580010b6649fc0c68345095a1284b308105047e014c22e807d006e02e427e818502da008205cc14311a2172a033c6f50e6d011e12180530bf212b40188067018e032c2138053067e0cec1a383452cbe02e4023861108ba12b4b2f83332b7223448c681eb1105031e0658427047e014c85f848501721844346813280cf12b402980cb00ce47ac901848481731b64363848680cf019c25680492cbd019e11f80808093014c12185f88063032c0188053047e10cc0334031819601841218247047e070c02480310866480c04a4031819608fc21984ad036e00c2033d209018d0126009816880630cfc19d8347068a02e42574029812a00040434025804a4434a9d802929ce4f7409594ad18e600c43d487a3197500c66398cad0f3a32ba002c0cb0062186c000806702ae0404002818d001600340e381e500de012491a81e326a606d2002c0670042032c0188455291610340ab810100aa110c00281ae8063032c08286af00aa00c40ab4067818e055c005806681f3095c08f92190881020ea5c808281cf02bc05080a52a42003c02b8309078a5b5407340f78d8a59a2079c4252c0d02d62cd86b3016903c639c845e81d315d407840d38cae0eba04ec77b01e5014623e81ab078a029200ac659013900060008015019e0142038c1052212231c095819f04a62fc202fc1552a1e01fa028c00100aa114400ac01500a216a4038800100be063428481830a72002c88d9445075e01cc3d882c30cc2029c2af405f80be000404c405f80e21424028817725d101460008021000201440c6800b03061d4400a405180a2115402f40b58a12017407681a10169029e28491c701a5017e053805e81a749942319360814f00543a7823308fa0f1ca6c4051802a01c428483f9014e014422a844300bf000402a4051800206dc0c6805f00a1029e28485a707f201742218001023a029c37e8455031a017c0c18282816b490c29483410f1d01c600080208063019406b4017a96e183200ac0cb000300c400080150b4e03e200ac0010062005410b80a8802b0004018823d0d7203143c3400180e6005c0d285a92bfe00c4038810301a6000435d850923be069c074844305922d0408c8015244e02d45e987110302343205ac0f706c633aa00ac119002e01c40d2803101a600048ef80e908862d0416485090b5257fcaf98177016a00541cc411980e2069401880d3000203a428481a70b5257fc1ef81b119d503a6038803101a6000428481a700620694ae182e72ae9034e08181a50b5257fc24d80d30e8a46e2069c103093612b403880170b521e5c97681a5036e14fc07480d3074a09b421d838d17da2e945f38be50b2a226c44c88cf102a4ef419183270329034e0d285a92bfe040c06984e52371034e03880d30a121ab443d40d381d216a428381a52bfe069c06940e98206126c2568071002e06942d4879725da06dc29f84e30e5a139c1d2826d071a2e945908be717ca03a42ca889b1132203c40a86cb032a2f3419191450dad040e0d285a92bfe46e40188071034a16a49d680010aca1e24aff80d3824201649ce4071834a16a4aff947f036255d48dc80d32ece0f34038856481a716a40d295ff2b8646e409085a928fe4bb40e74017834a16a4aff810301a651fc0d88073237201c40d3801680e3)))) (q (q (ReplayFast.packedGroup 6 0x64c0bf8037031e02820cfc04f032605fc01b804d047601f20cec17f08bd06161b082150309066e1d780890d221ad204ec77b0bfe02743d58cb881d70b3c12888368057041403286950d2203ac015411787c20df408b400d801a03920ccc10d1cb9019e03395b92655065e0048840832b0ccc19882e6830300dc0c0817b00f9064e02780a28323013c01a80a10146063e03e8bdf00f50636024808280c3018421e413980c204e20a0c061028104ee030813a83130184137418580c209a2080c06104d901ee03d810080fb01f4080407980f20402040c0810201060e130810083030994080417f88620402096c12d020101d603a810082f710cc0804177885a04020bac303020100ce0198100806b00d40804037806e0402027c04f020104c63228262818304c406040a981521f3205dc713017505c612b92a2810f07fc043407f8ce601fa079c6a901e501ee027807a80fb013c03e4079809e01e20aac8fb0005048e0aa808680b700247bf402b80b6048a005c8d10262143c005802d0a5a043c95b802a8247102c2ac946c821717342f840b38166198c3a540a9842e02a2072c0e50769035e06b885881f710bca5a40e581ca05c40918287014902e6348813281130ebc24a86590099021e00180fb05ed0116022810100023a3c42f8289106100c6a238119006101fe2e68cfc8063479c01d9117222a00940ba8031043e21bc016810b187612ac629806124e2021c020807f0392059c1b583e080ff01840bf925103020f9a018c03b021601840ba8087005a009488b818301722e6c93b809b234205ec04a8031070e022422e8add18da01fa05cc061004a514c01681830076042c0ba808723ce445c0bb817f0db602e4a2c80a10146052434883ae82ff05ec04a8031070e022422e8add00fe3eac3cc825717d905de8f3803b02ce0f9c61a86ab017105d688a945323ce0104016802500c205fc0c1818502ee1b6c248817502ce30d20bac17b012a033c22e83d5070e417c0ba83851436095c2b881071eb105de030802d0306479c0208177173649dc0e44177a3ce00ec05c86ab02ed06160168061172249440e441838076042c8f3911707da17ec3b987750b6e1aac39486c90e0212ac05c8501013644720bfd11528a6479c02080250076042c88b80610422087c6298c3b0e4205fc928886f039105ee2db86ab02f61f420bfc04102fe17c467e86f702ee06062db850082ff01042e686d3075e05dc0a486ab02ae02943d381c882f702cc3a48519075d05de1f381c882eb06dc1ea84fe81cf1424133400581ce001204fc09f000902ce0598004805700ac0024171ab020012054c0a9000903ce0798004809b013400240eb81d60012088c1110009044e089800482db20d4002416b912e00120b4c28b0009059e23b800482c707d40024161a7d600120afc8110009056ebb2800482af570c0024155ae5200120a7d7430009052e9e7800481eb03d40024147adee001209fd6ff000904f66b98004826b581c0024131ab1e0012092d5bd0009048e930800482434ae4002411fab2a001208ed57f00090466a9e8004821743cc0024109a6020012082d3c70009040e92b800481ff0b8400240fb90d6001202cc059000903be16d8004809f013c00240a5814a0012050c0a10009028e051800481cb06b400240d783320012069c1a30009016e02d8004819f0f54065ca1b157e018c53240c784ae4ee41ec4017800a005c41a40c384920012055c0ab000902ee1b883ca81730014115945903e20132055cbf9245e0132053c005014e5bfc580945880af00141a280570099029e002834b00b2570c89081450779026e002805909bd02665428a5d151213343159046812b001432980b701490236086810b1e39022604487a50f3e1eac643408981121e8c3d48cbc8113320c3cd8c84810f09647b94083800a5194b7b93c711b6156418a405d8b36142402e407f82461e84637407787da14ac3b780f7075d01c60858f7680df1e543a482d080cb236c002405f942228840e08a1a80ab28ec1778a2e80a30574836958a80830144002403f966a2ce42598b3280633ebc7d2401b8ef6105c247801b194d00b6002805703520282014c51901a50096077800480430d2484a400d8016003200bc1b124850036002800d0a2a06b409280fb000a003416f81ad0a2a056c171847c801b00140d680a4801722540024007800a06c4a45859b0a121094359805d002e490a002c0cb00421abc06580210d622344006800507e6002c0c6802d020a055c03f81630bfe10541c480250e3a04040038c9b08ba00c42c78575005100c601088d1005a01fc00380cb0d62324c0388caa800f00141f980310c2d001600280cb01360082002c00502ae23440104005801a001401680770e8e01fc0038181019616cc00080210402021c358861b005a001c06588eb02c61c742ba8082800b0084065807700821ac402a84210d020184002861b04ae0254030802d0196043401f80ab126644742358a6680ab00b403f40418c36015408040218042001c04c8040804303940104055800e032c1df83928093109c080402d809200b422880498042001cb8b80ca8083443c0c6400d801a0082016c0cf00a9001e00680070041003606780e4800f012402a802d00920154065800d012a001c043810500820184ab0805f11a2) (q (ReplayFast.packedGroup 6 0xf9c3a892f514fa02545448a8d0f423e0a00ec05d023a06f40df8a7d150616c41f3401783323a2a005c11d0012002c018801d002e013c09f819300e6002c0bd97410d52013497e834701020644b2f4017809e064c0058017003e067422f802b00ea0134120831d2cbd005e00b801f8b62064c00480b90d69005e0c9804f027e00240058031033a117c0c6801702da00ec00f82c5006e01e401592fc803f03545418a1515022a3425d85412089005e00480d500620f7407686912736065497e8665002e019c16385cd0131002e027812501ca0114005801f032606740398133005a0a1c998802702061b3c38993bf287e355a013c01f001606740468009009e049422f817b032604cc140804902da02cc022805b004e2d040358813151a2a0c2a08a80808b0114027805280b7013c09280e50012002c00f845f02f6064c046850f026648441408287050a4cc40228061223e01fc29a4045803e064c099828726620a1428792110016117c024819d02da0024027812502f61ad405080732c8a01d4022805a80c300240308037030603f2030cb4105922a1202dcbff0266145c3b3920e80a7049407240458046119c0a28126803f0024046801d832e115402d400b808a05540278125032604cc140828708ba4cc49d9802d0a1e013c05085b10152002c00486b5003a060400f853102b2004403d8c4100f901160aa85b1032600240998281276632fa013c0370305007e0048b4107ce2eda00ed5132c960202005c5ab02a9002600580090b5616bc00140098016046402288d1003a0024013801f0d621ab4060400982ea067400487d8803f007400f869d0e2a1c4c38b88d10d5e358c0b58d6b1ade02746af401d8a1e002c039801d075d007e005807307ba14242cc91c70039002e029800b00ba1abc07780610d62047446880730152030ca458ad715ba05b41fb8057003e0cdc0ca8a9505461a0c09d81bb1439007e8ac80410282299c50e8257003e411a005c05d0d5e041c005405d823a000a029c11d07ee143c02788d1032600a41d78089027e205c0ca86710cde026cb2f8079006e0c6408b404581e201140ba8053032d0116078804f11a23a2c02281370d62063405080bf00ba3a447438e8f1d2a03a474b40bf8e3231ec073801708c6043a022c0f111a21abc0cb8001008a161c0bb8163017e083c09a40459d161abc356819711a20112089cbf70a862ea2078c0f10d5e04da078c0f11d21041e2d5845d010503c609b86b11d2e041ca488e8b01061c7422e811d1cba0f6c2c780f0820f23447488e871d2a21a445f40f786d60332079ca2b144e1e6451440efa87206a482340d380b2013c9e8922f06c20622067c7c129cd00ae01580610172064a058c0b1012903360b383e8800f479c00340bf8ab2056a04ec5ff04ae1dec04e8c03190202d61b38040814f03bc06980a480ef479c88b803080df059c1ef81208083026c0c4403b8d2e01ba018c0070212000a010c00f0145001e01886a90062041c0848057000e003c01c803b014604fc0ca92fd0272008402080a907d201dcba0842f1f063d8c128809f819629d43ce87a114e629c41f6812e80ef015c09c807704a23d8a03bca751426299405f87a10f3a29c486d8a7280831acc018402180621acc0188107000e00e401d800f014604fc97e810900ae065409c83e907aa299450d80cb04a210bc3d9400780d600c4083800700ee042402b808f0122114435980a901e60b0c1f383d50042029c020809f016a4022053c107034a3fc204fcacd0082402c3bd9010808304342c78a1b158605041b88c430191008601880070d663fea003c1090062041c003807700822b4c0104041a21e5d04359813b07ce0f5450d8a93059e06ea010c08f02f200c43598007014a023c0848031020e01dc0a483af273603dc24483e707aa2a4c56082cf004201047ad4077a6b201da003d359000e01de08480cc800f0244047800708be310c018809f00b21e9cadb819500ae041c0848077027203440e440778062001c083808f013e01643d3845f0122310cadb80cf030a0722003c09f00b20b9c1e6833906861e9c00c81950122023c02b8031020e042421781410226443c359800700ee0b0c09880a707aa032405f8a1a814f10bc079816d011e1acc02b8107028210bc22e863b0c8219341c380a7113e3e6a089c057021200c40838195085e050404f805905ce0f343d3806b08ba1acc3248275070e3e0c0d38115021a425a04fc08f013e0282083c04f032600cc0bd813f0d524bf403e408d80664d62018c0311556068a038c0711e2d00fe0809727114a284a018c1a300620424083803f004a062c0158060807f041c0188109004a044c030816d08be1ad43e5819f007e04ec030808d143a50e40d4c419204d023645281bb1ee621a47b5403f890a04ec0309047011a50e401f419f82f2514a083d4530076013c0c980a1013e1aac07f9453009e02840d481928063042408381a30062013c0c9819f014203fc35581a98292066a0d1c0d5058602440d18032834f0f5450d41a5ae8200c20d1d72702022972083c09328a60b0a020d447005a0f540208107034604e41b4836306fe072416182750061068e06a8a1514360b0c1f386b30061060e0c1807881ab0354149911503460aac14d8fb08347035414991151fee0a547e341a1809e) (ReplayFast.packedGroup 6 0x3dc012800d003a032c1ed8e5d005a00ac275802722861abc0a940278006000400480af0026006406f80e102ba003c01e928501461fcc165884b05f60944b938f670d5e132a012c7970049007e3cb801f004b025400494950025007e001800d0f2e45543cb801b87ce032200cc17f003d00060068797005a1e5c00b80030f2e00041f380190756061c01340198f2e00041f38013019200241eb879707ce007400c802b08ba13e40654019806605fc03e40018026003400487970b72006401680010055006600c800d0f2e00240b380130b720f8c61c802d06d60004520800302ea16e42c286f104ae03ec2d640018002025200cc0030012059c1e8801302ea16e4000800d0f2e07440ed83e3187200b403280a1014a0dac007801905961414217801b209e40a4828825705f2210c43688a7012a044c04586a08037002400985b900020744050801903b61e5c0b3800d07c60dac032800f0a0a10bc052802d187205d400d856f20b21d6c12b80b724b5006e0018009002616e400081d1014200640ed879702ce00341f1836b00ca003c282842f066a00b461c817500361404208843f1481006e3cb816722ae12ac23486c90daa10fc3509727075e5164338810a8027000c0068797004a000400981670036121401781d103b6077c1f1815b005a0dac44f90450616410a017c0250212000c00d8485005e0b7451e80031c9e05bc746402f80060094000801b005e121400984532086413c79c857505b21e5c0b3915700760da4a26403b80060004827816700e61e5c090814b02ae1f3482a81d927d900be0018cb68037004c01281730f2e059c8ab801b01ae075491b401b82ce077c0ec8355015a0282009c02f004a00043cb809501920094017803b00061be43cb87130002002404a8073003a00fc021814b22b204ac357814700d605b402287572086413c81490550036004a022c147145a2bbc5728adb0962409a021c3710e56020404180ef15b62b743ce8abe807f192408f816080771e5c0178025001a1cd4398833306de1e5c97a800902361abc354864908be00eca39800f02c100ee01d80a50146074c007808e8077586c0e4402f80061e5c8aa800c804b00340108025005d00d61ed80ca805f000c3cb85c3012a00ac016c00322a900ae0158acd15961e6c561402b80562c343d48afa80571e743d18af8804f292c51c879d1491007e096803500f5007604d80730e26192ca89836f00820684135400d8012007c546800d14fa1e743d187a115162a0c54491630f86117400e400d801a00863cb83e6803f1e5c00bc0170129007650a8a5d14fe018c040401781521e2c26486970ab60292006c7970002003404a8a8c801b000c00480010ef2005c541801f001a413c354877b20a9005e00480010b72117453f801715121e8453e81e103b228540ad8a4d09a22a042a39044802f00242dc845d14fe00043cb92f52a26046c53c822714ba2a14101975d1f861aa43bd8fc8801b1de400480010ad216042b7801f01f64112004c00d08a600240628136801b000c225400b82d20064092400990f6000e001800b0f2e0034004805d2e821ad2001c11d0006002400b814f0039007e5418a8d0f3e1e8c3cd8a8914fa1d34545401d80120b1c0058797023a0f9c06a800d0b5602c45418a8d0f46113a005c00b001204747bf81190039005e0a78030801706dc001800b002e0034a489741003e3a1c7488e9704ae1aac14780c307aa29bc05a8ac6803f00245de4017801606dc006910f002e007c00195552e82069420687af055e5c9c01094e50fcd0086034806d00861a1200fc00d2922000a00bc00900d50036013811d001600ac0068e8b221e04ec010802d003d0036013800b021a00ac00b815d00ba0024017803b001a3a4a01dc027023a002c887813b003d00361ea810d001a3a5c74780f929121d647488821111623bc3548e94805f009c005810d00560174004806b005a0f5407c86b31d2100b6004805d004e002c08e910f000e04ec359803e8057009c005801702ba0174004808508aa412472a92850fde1fc48c991e502e2011c83086b320d1009e08e80091efe00740be801680432294038401d88aa397200bc11d0016005c09d8817023a002c00b813b015e03d40a08363066e01cc0999331005e0a1c01080e2802f002400e8027005600b48878017029e0b1a016c8a50015005e013800b0056043400e8073023a00248878017058e0b240af808703e600f405980af0046037406d8185005a059402a402d80ba0474004811f0d6604c482683e7098e0322015c02b023a397408e80090c0100ae013800b023a443c0384027803a017408e800b0012009c01583ed005a2864bb8870114261dbc12b8096805b00ac508811d072a084c50d402b804e017451488a3005a16c4015402d823a0254515802d07ce286a016c11d0f3a3e0a013c11d003e017408e85b100be084c015401d8012024c00e8e551429007e1f381a6803b002c08e805d0126002400b97351462007c53c801d0d66009a00ec00b023a024c00480172e6a007c53c8a31003a009e1f3839514f9007602e8a31003a16c454180271512033c015c50f0a71009e08e84cf1eed007e005811d00ba024c00480172e6a28c400e801f0b621acc541832d1512133c2a7401f8016047402e80930012005cb9a8a31003a))) (q (ReplayFast.packedGroup 5 0x19fc32b8110801f00340058001052601cc0af80a7001e1c4c00c812106de089a007c797002e0014064800b00020a4c3cb800f27a21854a4380010526002c007922f0f2e5c8a007c161001b00143cb800d002e006a006c00b00020a4c0048797001a003c0f9801d0451003e14980d511a20074055400d8f2e03dc000800f006e00f405180a100220354468801700ae065409c800c802301cc3cb815f002e02ec006c003000a00ac0058001052600243cb801d08ba089c065914305ea1abc04f400b80020a4c00280730f2e0034005815f002e0044009800f0146032431f87130dee1ad40cd85e72af5006638983650241004e006800105260064008879703e6005c9ef8012803300443cb8017000a191c0644011801a1e5c0b380111872059c3cb80010526455c8f840118f2e005c002800f006e0874008801906d60da430186410a4a018c0794011800600041499115001e00f400c836906d6088c008800502c2180c12b8051030e2da200cc79702c20332006c0010f2e035446885ef0bd6005c00c800d001e028c02681950c6e1e5c399801280331e5c00080d5002e0014468809b230a0134027804106ce0322006c0010526035446885eb0f2e003402691e3228600640b3915680331e5c00b8013800a0322006c00101aa179c2f78059068e07c405e8022800b00041498013000a035401080ff0136003433b80aa801b007c3cb8021066645cc00696d30012026c1a28001002e00641498013222a00dc01e81390dda117401a8e5c8043000c000800501aa0fb43cb82930026007c8a988d101a6013200fc0090002001435780d4800b006400082930026003400291151cb9001600183db00020a4c0099115001a1e5c1f38773231e083c002814d14710016001815d231e083c01481510ee20eac117800480330ab400040138032004c69d80008033000c000801307da003414987970122003c1f391470146548c146401380061e5c00980150ee5004e6b28000801b00043cb800305261dcc1f68677228e012c0b093d11ac900060048013001a16e4000812901ad0036006801f0cf6008400c401f8f2e0f9c00187970ee6006600c87970026007c27a80170055007e3cb8017019100660008013001a00243cb80190246525488c801f01a2036401286af11a219c415e9143075e015c28184690955009600180190002002488c801f01b203443cb8013292a0254057800d22aa0f9c01c800718c2032200fc0030012006422f87970026525404a8001015e00348aa83e70072032427c84eb01c100660018013001a1e5c00f80f7004a006427c91550055006600180010012004c00c801f0f2e) (q (ReplayFast.packedGroup 4 0x12c022802f008e0004018802d0efe234401a4005800a0282003c003032500160278003800a11440048041000a199c00c8029001600c400381050086057c01382cb00720aac128802b108e464c011803b0286000c0808421244600fc024800c8017001422a80168013002401d80230031002600286670c36115420c80170062001c0a78003018e00f2002c00500d6007c0098020800b01ac88b801f002a00b4012800b11a2001401a4007800e0022025c073031d0126039806e800b0014075404780920022022c17b0011000e0018c1680875d7c0044041800604f201fc00517b900f6001905480030004819403b8006414201cc003208500de0008d6e806b0004835402f80024192016c0011ff500ae00282f88053000c814402780063f02012c0011f95008e35980088043000474b401f8d62002200ec0030002002403586b11981006e0009068800b0f5400240198002000c82b401780063a32009c00300023302002c003000200146608009000a1ac45de4005800a0424008c0010006002474682711d2d0016002888f0019003e02780a1032600cc048808f050205241d74005800a003c0628840801f00041d0400d80063de2002c0031a51000600080051aca002e0058015055e53ea005c2a70aad001600280010526002c006800f01aa) (ReplayFast.packedGroup 1 0x422a801d000300440008003001e00c2000c01f0032004c0108001002a114400d4001800e000c0028013004200cc03b8025006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37570 : (runProg 6 (evenMask 217) (s37570,get4 s37570 0) p37570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h30 h34 h38 h72 h77 h88 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s37570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,Z7603,(R u1 Z3 1)⟩,⟨Z896,Z4688,Z896,Z896⟩,⟨Z1811,Z5410,Z1811,Z1811⟩,⟨Z2606,(R (R Z6845 u34 34) u98 98),Z2606,Z2606⟩⟩,⟨⟨(R Z192 u72 72),Z3708,Z7798,(R Z192 u72 72)⟩,⟨Z1072,(R (R Z4805 u8 8) u72 72),Z1072,Z1072⟩,⟨Z2162,Z5746,Z2162,Z2162⟩,⟨Z2806,Z6966,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4016 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z4892 u8 8) u72 72),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2272,(R (R Z6130 u34 34) u98 98),Z2272,Z2272⟩,⟨(R u121 Z2979 121),(R (R Z7136 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z710,Z4368,Z710,Z710⟩,⟨(R u30 Z1502 30),Z5139,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2447,Z6636,Z2447,Z2447⟩,⟨Z3234,(R (R Z7451 u34 34) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3473,Z7631,(R u65 Z33 65)⟩,⟨Z928,(R (R Z4744 u8 8) u72 72),Z928,Z928⟩,⟨Z1838,Z5474,Z1838,Z1838⟩,⟨Z2651,Z6865,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3764,Z7833,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1102,(R (R Z4823 u8 8) u72 72),Z1102,Z1102⟩,⟨Z2214,Z5793,Z2214,Z2214⟩,⟨(R u120 Z2886 120),Z7005,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z598,Z4084,Z598,Z598⟩,⟨(R Z1358 u94 94),Z4942,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨Z3074,Z7201,Z3074,Z3074⟩⟩,⟨⟨Z757,Z4448,Z757,Z757⟩,⟨(R u30 Z1518 30),Z5191,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2466,Z6718,Z2466,Z2466⟩,⟨Z3271,Z7476,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R (R Z7747 u34 34) u98 98),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R (R Z4761 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1870 u98 98),Z5545,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2685 120),Z6888,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4850 u8 8) u72 72),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u57 Z2924 57),Z7033,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z616,Z4204,Z616,Z616⟩,⟨(R u91 Z1388 91),Z5029,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z6434,Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R (R Z7255 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z793,Z4532,Z793,Z793⟩,⟨(R u91 Z1585 91),Z5335,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2483,(R (R Z6754 u34 34) u98 98),Z2483,Z2483⟩,⟨(R u120 Z3301 120),(R (R Z7525 u34 34) u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z141,Z3599,(R (R Z7763 u34 34) u98 98),Z141⟩,⟨Z1029,(R (R Z4786 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u57 Z2067 57),Z5607,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2745 101),Z6938,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨Z1193,(R (R Z4869 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2256,(R (R Z6061 u34 34) u98 98),Z2256,Z2256⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨(R u30 Z683 30),Z4296,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1422 91),Z5086,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2430 u103 103),(R (R Z6554 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3187,Z7285,Z3187,Z3187⟩⟩,⟨⟨Z822,Z4604,Z822,Z822⟩,⟨(R (R Z1653 u88 88) u94 94),Z5371,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2567 u34 34),Z6801,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3352,Z7558,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3418,Z7612,(R u1 Z10 1)⟩,⟨Z905,Z4708,Z905,Z905⟩,⟨Z1815,Z5417,Z1815,Z1815⟩,⟨Z2626,Z6849,Z2626,Z2626⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3727,Z7803,(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1089 u69 69),(R (R Z4810 u8 8) u72 72),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R Z2168 u98 98),Z5754,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z6993 u34 34) u98 98),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z578,(R (R Z4032 u8 8) u72 72),Z578,Z578⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4901 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6158,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,Z7158,Z2998,Z2998⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R u30 Z1506 30),Z5154,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2451,Z6676,Z2451,Z2451⟩,⟨Z3247,Z7455,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R (R Z7735 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z932,(R (R Z4749 u8 8) u72 72),Z932,Z932⟩,⟨Z1852,Z5491,Z1852,Z1852⟩,⟨Z2661,Z6870,Z2661,Z2661⟩⟩,⟨⟨Z406,Z3783,Z7845,Z406⟩,⟨(R u24 Z1107 24),(R (R Z4827 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2221,Z5840,Z2221,Z2221⟩,⟨(R u120 Z2891 120),Z7015,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z604,Z4100,Z604,Z604⟩,⟨(R u27 Z1371 27),Z4959,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2352 u45 45),(R (R Z6362 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3090,Z7209,Z3090,Z3090⟩⟩,⟨⟨(R u77 Z761 77),Z4472,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u30 Z1526 30),Z5207,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2471,Z6725,Z2471,Z2471⟩,⟨Z3280,Z7482,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3548,(R (R Z7751 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R Z4766 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5558,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u120 Z2690 120),Z6896,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z485,Z3854,Z485,Z485⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4856 u8 8) u72 72),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2239,(R (R Z5992 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u121 Z2933 121),Z7048,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 Z648 77),Z4236,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1392 91),Z5065,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6534 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z3142 121),Z7267,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4552,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z5340,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z6762,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3305 120),(R (R Z7529 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3613,(R (R Z7767 u34 34) u98 98),(R Z164 u8 8)⟩,⟨(R Z1036 u88 88),(R (R Z4791 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2102 121),Z5708,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2771,Z6945,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z518 27),Z3887,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1197 u88 88),(R (R Z4877 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2260,Z6068,Z2260,Z2260⟩,⟨(R u57 Z2950 57),Z7099,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4316,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1426 91),Z5095,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R (R Z6562 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3198,Z7408,Z3198,Z3198⟩⟩,⟨⟨(R Z828 u72 72),Z4628,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1657 u88 88),Z5376,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2578,(R (R Z6808 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3359,Z7565,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7616,(R u65 Z21 65)⟩,⟨Z916,(R (R Z4733 u8 8) u72 72),Z916,Z916⟩,⟨Z1824,Z5431,Z1824,Z1824⟩,⟨Z2641,Z6854,Z2641,Z2641⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3754,Z7811,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1094 u69 69),(R (R Z4814 u8 8) u72 72),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2188,Z5767,Z2188,Z2188⟩,⟨(R u120 Z2836 120),(R (R Z6997 u34 34) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z588,Z4052,Z588,Z588⟩,⟨(R u30 Z1324 30),Z4908,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2313 101),Z6294,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7166,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z742,Z4412,Z742,Z742⟩,⟨(R u30 Z1510 30),Z5171,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2455,Z6698,Z2455,Z2455⟩,⟨Z3260,Z7467,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3509,(R (R Z7739 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4753 u8 8) u72 72),Z936,Z936⟩,⟨Z1862,Z5508,Z1862,Z1862⟩,⟨(R Z2670 u56 56),Z6875,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1111 24),(R (R Z4838 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2225,Z5850,Z2225,Z2225⟩,⟨(R u120 Z2899 120),Z7021,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z608,Z4140,Z608,Z608⟩,⟨(R u91 Z1379 91),Z5005,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z6374,Z2371,Z2371⟩,⟨Z3099,Z7226,Z3099,Z3099⟩⟩,⟨⟨Z768,Z4496,Z768,Z768⟩,⟨(R u27 Z1560 27),Z5313,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2475,Z6730,Z2475,Z2475⟩,⟨(R u120 Z3292 120),(R (R Z7491 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R (R Z7755 u34 34) u98 98),(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),(R (R Z4773 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5578,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2697,Z6909,Z2697,Z2697⟩⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨(R u24 Z1155 24),(R (R Z4860 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2243,Z6018,Z2243,Z2243⟩,⟨(R u121 Z2938 121),Z7069,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z660 77),Z4260,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u27 Z1396 27),Z5075,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,(R (R Z6539 u34 34) u98 98),Z2409,Z2409⟩,⟨(R u121 Z3150 121),Z7275,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z806,Z4568,Z806,Z806⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z6787,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3313,Z7539,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z175,Z3647,Z7782,Z175⟩,⟨(R Z1041 u88 88),(R (R Z4796 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2117,Z5718,Z2117,Z2117⟩,⟨(R u120 Z2783 120),Z6952,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3984 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u24 Z1203 24),(R (R Z4882 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2264,Z6084,Z2264,Z2264⟩,⟨(R u57 Z2954 57),(R (R Z7128 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4332,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1430 91),Z5106,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,Z6570,Z2439,Z2439⟩,⟨(R Z3207 u94 94),Z7419,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4648,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5398,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u98 98),Z6814,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3376,(R (R Z7591 u34 34) u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,Z7625,(R u65 Z26 65)⟩,⟨Z923,(R (R Z4738 u8 8) u72 72),Z923,Z923⟩,⟨Z1828,Z5452,Z1828,Z1828⟩,⟨Z2646,Z6861,Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3758,Z7823,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u24 Z1098 24),(R (R Z4818 u8 8) u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2198,Z5776,Z2198,Z2198⟩,⟨Z2845,Z7001,Z2845,Z2845⟩⟩,⟨⟨Z592,Z4068,Z592,Z592⟩,⟨(R Z1354 u94 94),Z4913,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6320,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7194,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u77 Z752 77),Z4432,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u30 Z1514 30),Z5180,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2462,Z6710,Z2462,Z2462⟩,⟨Z3265,Z7472,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R (R Z7743 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u91 Z964 91),(R (R Z4757 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1866 u98 98),Z5521,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2678 120),Z6881,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z462,Z3818,Z462,Z462⟩,⟨Z1127,(R (R Z4846 u8 8) u72 72),Z1127,Z1127⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨(R u120 (R Z2909 u88 88) 120),Z7028,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z612,Z4188,Z612,Z612⟩,⟨(R u91 Z1383 91),Z5018,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2379 u102 102),Z6394,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3103,(R (R Z7251 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨Z784,Z4516,Z784,Z784⟩,⟨(R u27 Z1571 27),Z5326,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2479,Z6741,Z2479,Z2479⟩,⟨Z3297,Z7498,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R (R Z7759 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1013,(R (R Z4782 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u38 Z2022 38),Z5599,(R u38 Z2022 38),(R u38 Z2022 38)⟩,⟨(R u101 Z2736 101),Z6915,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z504,Z3866,Z504,Z504⟩,⟨Z1187,(R (R Z4865 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2250,Z6044,Z2250,Z2250⟩,⟨(R u121 Z2942 121),Z7079,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4280,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u27 Z1401 27),Z5079,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,(R (R Z6546 u34 34) u98 98),Z2421,Z2421⟩,⟨(R u30 Z3173 30),Z7279,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z813,Z4588,Z813,Z813⟩,⟨(R u30 Z1622 30),Z5363,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2562 u34 34),(R (R Z6796 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3337,Z7549,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3690,Z7793,(R Z188 u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4800 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2144,Z5731,Z2144,Z2144⟩,⟨(R u120 Z2792 120),Z6958,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4000 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z4887 u8 8) u72 72),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2268,Z6094,Z2268,Z2268⟩,⟨(R u121 Z2975 121),(R (R Z7132 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u77 Z702 77),Z4348,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u77 Z1487 77),Z5127,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2443,Z6598,Z2443,Z2443⟩,⟨Z3211,(R (R Z7447 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z875 65),Z4668,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5403,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2592 u98 98),(R (R Z6841 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3384,(R (R Z7595 u34 34) u98 98),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z7605,(R u1 Z5 1)⟩,⟨Z898,Z4692,Z898,Z898⟩,⟨(R Z1812 u103 103),Z5411,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2616,(R (R Z6846 u34 34) u98 98),Z2616,Z2616⟩⟩,⟨⟨(R Z193 u72 72),Z3716,Z7799,(R Z193 u72 72)⟩,⟨Z1077,(R (R Z4806 u8 8) u72 72),Z1077,Z1077⟩,⟨(R Z2164 u98 98),Z5750,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2824,Z6967,Z2824,Z2824⟩⟩,⟨⟨Z565,(R (R Z4020 u8 8) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4895 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2273,(R (R Z6132 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u121 Z2980 121),Z7142,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z712,Z4372,Z712,Z712⟩,⟨(R u30 Z1503 30),Z5146,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2448,Z6650,Z2448,Z2448⟩,⟨Z3236,(R (R Z7452 u34 34) u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3475,Z7632,(R (R u65 Z34 65) u69 69)⟩,⟨Z929,(R (R Z4745 u8 8) u72 72),Z929,Z929⟩,⟨Z1849,Z5478,Z1849,Z1849⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3775,Z7835,(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u30 Z1103 30),(R (R Z4824 u8 8) u72 72),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2217,Z5799,Z2217,Z2217⟩,⟨(R u120 Z2887 120),Z7006,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z600,Z4088,Z600,Z600⟩,⟨(R u27 Z1363 27),Z4943,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u38 Z2346 38),Z6338,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨Z3075,(R (R Z7205 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨(R u30 Z1519 30),Z5192,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2467,(R (R Z6721 u34 34) u98 98),Z2467,Z2467⟩,⟨Z3274,Z7477,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R (R Z7748 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),(R (R Z4762 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z5546,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2686 120),(R (R Z6891 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4852 u8 8) u72 72),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2235,Z5970,Z2235,Z2235⟩,⟨(R u121 Z2930 121),Z7040,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z617,Z4208,Z617,Z617⟩,⟨(R u91 Z1389 91),Z5033,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z6438,Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R (R Z7256 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z796,Z4536,Z796,Z796⟩,⟨(R u91 Z1586 91),Z5337,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2484,Z6756,Z2484,Z2484⟩,⟨Z3302,(R (R Z7526 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z161,Z3602,(R (R Z7764 u34 34) u98 98),Z161⟩,⟨Z1030,(R (R Z4787 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u121 Z2093 121),Z5660,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2746 101),Z6940,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,⟨Z1194,(R (R Z4870 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2257,(R (R Z6062 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u57 Z2947 57),Z7090,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z684,Z4304,Z684,Z684⟩,⟨(R u91 Z1423 91),Z5089,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2432 u103 103),(R (R Z6556 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,(R (R Z7401 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z825 u72 72),Z4612,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5372,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2568,Z6803,Z2568,Z2568⟩,⟨Z3353,Z7559,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z7613,(R u1 Z15 1)⟩,⟨Z906,Z4724,Z906,Z906⟩,⟨(R Z1817 u103 103),Z5421,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2627,Z6850,Z2627,Z2627⟩⟩,⟨⟨Z290,Z3729,Z7807,Z290⟩,⟨(R Z1091 u69 69),(R (R Z4811 u8 8) u72 72),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R Z2169 u98 98),Z5760,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z6994 u34 34) u98 98),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z580,(R (R Z4040 u8 8) u72 72),Z580,Z580⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4902 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6162,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7159,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z731,Z4392,Z731,Z731⟩,⟨(R u30 Z1507 30),Z5160,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2452,Z6678,Z2452,Z2452⟩,⟨Z3257,Z7461,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R (R Z7736 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z933,(R (R Z4750 u8 8) u72 72),Z933,Z933⟩,⟨Z1853,Z5493,Z1853,Z1853⟩,⟨Z2662,Z6872,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z408 1),Z3784,Z7846,(R u1 Z408 1)⟩,⟨(R u24 Z1108 24),(R (R Z4828 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2222,Z5844,Z2222,Z2222⟩,⟨(R u120 Z2893 120),Z7018,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨(R u27 Z1372 27),Z4963,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2365,(R (R Z6364 u34 34) u98 98),Z2365,Z2365⟩,⟨Z3093,Z7213,Z3093,Z3093⟩⟩,⟨⟨(R u77 Z764 77),Z4484,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨Z2472,Z6726,Z2472,Z2472⟩,⟨Z3283,Z7483,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3550,(R (R Z7752 u34 34) u98 98),(R u1 Z103 1)⟩,⟨Z985,(R (R Z4767 u8 8) u72 72),Z985,Z985⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5569,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u120 Z2691 120),Z6897,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z486,Z3858,Z486,Z486⟩,⟨Z1148,(R (R Z4857 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨(R u121 Z2934 121),Z7049,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 Z650 77),Z4248,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u91 Z1393 91),Z5066,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6536 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3143 121),Z7268,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4556,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),Z5341,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6780,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3307 120),(R (R Z7530 u34 34) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z165,Z3620,(R (R Z7768 u34 34) u98 98),Z165⟩,⟨(R Z1037 u88 88),(R (R Z4792 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2106 121),Z5711,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2775 u53 53) u56 56),Z6946,(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3891,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1198 u88 88),(R (R Z4878 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2261,Z6070,Z2261,Z2261⟩,⟨(R u57 Z2951 57),Z7100,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z688 30),Z4320,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1427 91),Z5099,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2436,(R (R Z6564 u34 34) u98 98),Z2436,Z2436⟩,⟨Z3201,(R (R Z7413 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z829 u72 72),Z4632,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1658 u88 88) u94 94),Z5377,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2580,Z6810,Z2580,Z2580⟩,⟨Z3372,(R (R Z7588 u34 34) u98 98),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,Z7621,(R u65 Z22 65)⟩,⟨Z918,(R (R Z4735 u8 8) u72 72),Z918,Z918⟩,⟨Z1825,Z5432,Z1825,Z1825⟩,⟨Z2642,Z6856,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3755,Z7818,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1095,(R (R Z4815 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2193,Z5769,Z2193,Z2193⟩,⟨(R u120 Z2837 120),(R (R Z6998 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z589,Z4056,Z589,Z589⟩,⟨Z1331,Z4910,Z1331,Z1331⟩,⟨(R u101 Z2316 101),(R (R Z6310 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7169,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z747 u13 13),Z4416,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u30 Z1511 30),Z5173,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2458,Z6702,Z2458,Z2458⟩,⟨Z3262,Z7468,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R (R Z7740 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R (R Z4754 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1863,Z5509,Z1863,Z1863⟩,⟨(R Z2672 u56 56),Z6876,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3799,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u30 Z1112 30),(R (R Z4840 u8 8) u72 72),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2226,Z5851,Z2226,Z2226⟩,⟨(R u120 Z2902 120),Z7022,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,⟨(R u91 Z1380 91),Z5012,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z6378,Z2374,Z2374⟩,⟨Z3100,(R (R Z7248 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z770,Z4504,Z770,Z770⟩,⟨(R u27 Z1565 27),Z5314,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2476,Z6731,Z2476,Z2476⟩,⟨Z3293,Z7492,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R (R Z7756 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),(R (R Z4776 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5587,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u101 Z2729 101),Z6910,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z498,Z3862,Z498,Z498⟩,⟨(R u24 Z1158 24),(R (R Z4861 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2244,Z6022,Z2244,Z2244⟩,⟨(R u121 Z2939 121),(R (R Z7072 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4264,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1397 27),Z5076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R (R Z6540 u34 34) u98 98),Z2414,Z2414⟩,⟨Z3155,Z7276,Z3155,Z3155⟩⟩,⟨⟨Z807,Z4572,Z807,Z807⟩,⟨(R u24 Z1614 24),Z5352,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2537,Z6789,Z2537,Z2537⟩,⟨Z3320,Z7540,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z181,Z3649,Z7783,Z181⟩,⟨Z1042,(R (R Z4797 u8 8) u72 72),Z1042,Z1042⟩,⟨Z2130,Z5720,Z2130,Z2130⟩,⟨Z2784,Z6953,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3988 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u24 Z1206 24),(R (R Z4883 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2265,Z6086,Z2265,Z2265⟩,⟨(R u57 Z2956 57),(R (R Z7129 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u77 Z698 77),Z4336,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1446,Z5116,Z1446,Z1446⟩,⟨Z2440,Z6580,Z2440,Z2440⟩,⟨(R Z3208 u94 94),(R (R Z7444 u34 34) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u65 Z862 65),Z4652,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1765,Z5400,Z1765,Z1765⟩,⟨Z2589,Z6816,Z2589,Z2589⟩,⟨Z3378,(R (R Z7592 u34 34) u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3470,Z7627,(R u65 Z27 65)⟩,⟨Z924,(R (R Z4740 u8 8) u72 72),Z924,Z924⟩,⟨Z1835,Z5461,Z1835,Z1835⟩,⟨Z2647,Z6862,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3760,Z7824,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u24 Z1099 24),(R (R Z4819 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2201,Z5780,Z2201,Z2201⟩,⟨Z2847,Z7002,Z2847,Z2847⟩⟩,⟨⟨Z593,Z4072,Z593,Z593⟩,⟨(R Z1355 u94 94),Z4914,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2329,Z6324,Z2329,Z2329⟩,⟨Z3052,Z7196,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z753 77),Z4436,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1515 30),Z5181,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,⟨Z3267,Z7473,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R (R Z7744 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R (R Z4758 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1867 u98 98),Z5530,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2679 120),Z6882,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,⟨Z1128,(R (R Z4847 u8 8) u72 72),Z1128,Z1128⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨(R u120 (R Z2910 u88 88) 120),Z7029,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z613,Z4192,Z613,Z613⟩,⟨(R u91 Z1384 91),Z5021,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),Z6398,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3105,(R (R Z7252 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z787,Z4520,Z787,Z787⟩,⟨(R u27 Z1572 27),Z5330,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2480,Z6743,Z2480,Z2480⟩,⟨(R u120 Z3298 120),(R (R Z7522 u34 34) u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R (R Z7760 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1018,(R (R Z4783 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z5601,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u101 Z2738 101),Z6933,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨Z1188,(R (R Z4866 u8 8) u72 72),Z1188,Z1188⟩,⟨Z2251,Z6046,Z2251,Z2251⟩,⟨(R u121 Z2943 121),Z7082,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4284,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u27 Z1403 27),Z5081,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,(R (R Z6548 u34 34) u98 98),Z2424,Z2424⟩,⟨(R u30 Z3174 30),Z7281,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z815,Z4592,Z815,Z815⟩,⟨(R u24 Z1626 24),Z5366,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2563,Z6798,Z2563,Z2563⟩,⟨Z3339,Z7550,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3691,Z7794,(R Z189 u72 72)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4801 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2150,Z5733,Z2150,Z2150⟩,⟨(R u120 Z2794 120),(R (R Z6961 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4004 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z4888 u8 8) u72 72),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2269,Z6100,Z2269,Z2269⟩,⟨(R u121 Z2976 121),(R (R Z7133 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4352,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u77 Z1493 77),Z5131,(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨Z2444,Z6614,Z2444,Z2444⟩,⟨Z3219,(R (R Z7448 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z878,Z4672,Z878,Z878⟩,⟨(R (R Z1788 u33 33) u39 39),Z5405,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2593 u98 98),(R (R Z6842 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3385,(R (R Z7596 u34 34) u98 98),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7606,(R u1 Z6 1)⟩,⟨Z901,Z4700,Z901,Z901⟩,⟨(R Z1813 u103 103),Z5415,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2618,(R (R Z6847 u34 34) u98 98),Z2618,Z2618⟩⟩,⟨⟨Z247,Z3719,Z7800,Z247⟩,⟨Z1081,(R (R Z4807 u8 8) u72 72),Z1081,Z1081⟩,⟨(R Z2165 u98 98),Z5751,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z6968,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z566,(R (R Z4024 u8 8) u72 72),Z566,Z566⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4896 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2274,Z6138,Z2274,Z2274⟩,⟨(R u121 Z2981 121),Z7144,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z715,Z4380,Z715,Z715⟩,⟨(R u30 Z1504 30),Z5151,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2449,Z6656,Z2449,Z2449⟩,⟨Z3240,Z7453,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z7733 u34 34) u98 98),Z35⟩,⟨Z930,(R (R Z4746 u8 8) u72 72),Z930,Z930⟩,⟨Z1850,Z5481,Z1850,Z1850⟩,⟨Z2656,Z6867,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3776,Z7836,(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u30 Z1104 30),(R (R Z4825 u8 8) u72 72),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2219,Z5820,Z2219,Z2219⟩,⟨(R u120 Z2888 120),Z7008,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z602,Z4092,Z602,Z602⟩,⟨(R u27 Z1364 27),Z4946,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u38 Z2347 38),Z6340,(R u38 Z2347 38),(R u38 Z2347 38)⟩,⟨Z3076,Z7207,Z3076,Z3076⟩⟩,⟨⟨Z759,Z4460,Z759,Z759⟩,⟨(R u30 Z1520 30),Z5198,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2469,Z6722,Z2469,Z2469⟩,⟨Z3276,Z7478,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R (R Z7749 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R (R Z4763 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),Z5548,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2687,Z6894,Z2687,Z2687⟩⟩,⟨⟨Z482,Z3825,Z482,Z482⟩,⟨(R Z1144 u88 88),(R (R Z4853 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨(R u121 Z2931 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4212,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1390 91),Z5039,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z6442,Z2392,Z2392⟩,⟨(R u121 Z3137 121),Z7265,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4544,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),Z5338,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2485,Z6757,Z2485,Z2485⟩,⟨Z3303,(R (R Z7527 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3603,(R (R Z7765 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1031,(R (R Z4788 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u121 Z2096 121),Z5661,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2748,Z6941,Z2748,Z2748⟩⟩,⟨⟨Z511,Z3883,Z511,Z511⟩,⟨(R Z1195 u88 88),(R (R Z4874 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2258,(R (R Z6063 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u57 Z2948 57),Z7094,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4308,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1424 91),Z5091,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2433 u103 103),(R (R Z6558 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3195,Z7403,Z3195,Z3195⟩⟩,⟨⟨Z826,Z4620,Z826,Z826⟩,⟨(R Z1655 u94 94),Z5373,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2571,Z6804,Z2571,Z2571⟩,⟨Z3355,Z7560,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3433,Z7614,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z909,Z4728,Z909,Z909⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨Z2630,Z6851,Z2630,Z2630⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3743,Z7808,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1092 u69 69),(R (R Z4812 u8 8) u72 72),(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z2170,Z5761,Z2170,Z2170⟩,⟨(R u120 Z2833 120),(R (R Z6995 u34 34) u98 98),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z583,(R (R Z4044 u8 8) u72 72),Z583,Z583⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4903 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6166,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7160,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z733,Z4396,Z733,Z733⟩,⟨(R u30 Z1508 30),Z5162,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2453,Z6690,Z2453,Z2453⟩,⟨Z3258,Z7464,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R (R Z7737 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z934,(R (R Z4751 u8 8) u72 72),Z934,Z934⟩,⟨Z1854,Z5506,Z1854,Z1854⟩,⟨Z2663,Z6873,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z434 65),Z3786,Z7849,(R u65 Z434 65)⟩,⟨(R u30 (R u24 Z1109 24) 30),(R (R Z4833 u8 8) u72 72),(R u30 (R u24 Z1109 24) 30),(R u30 (R u24 Z1109 24) 30)⟩,⟨Z2223,Z5845,Z2223,Z2223⟩,⟨(R u120 Z2896 120),Z7019,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z606,Z4112,Z606,Z606⟩,⟨(R u27 Z1377 27),Z4968,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6366,Z2367,Z2367⟩,⟨Z3095,(R (R Z7217 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u77 Z765 77),Z4488,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u27 Z1554 27),Z5215,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2473,Z6727,Z2473,Z2473⟩,⟨(R Z3288 u56 56),Z7485,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3551,(R (R Z7753 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z989,(R (R Z4769 u8 8) u72 72),Z989,Z989⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5572,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u120 Z2692 120),Z6902,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨(R u24 Z1151 24),(R (R Z4858 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨(R u121 Z2935 121),Z7050,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u77 Z654 77),Z4252,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6537 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z3144 121),Z7270,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4560,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z5342,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R (R Z6783 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3308 120),Z7533,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3642,Z7769,(R Z166 u8 8)⟩,⟨(R Z1038 u88 88),(R (R Z4793 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2109 121),Z5714,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2780 120),(R (R Z6949 u34 34) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3976 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1199 u88 88),(R (R Z4880 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2262,Z6076,Z2262,Z2262⟩,⟨(R u57 Z2952 57),Z7102,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z689,Z4324,Z689,Z689⟩,⟨(R u91 Z1428 91),Z5100,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,(R (R Z6566 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3205,Z7415,Z3205,Z3205⟩⟩,⟨⟨Z830,Z4640,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5379,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2582,Z6812,Z2582,Z2582⟩,⟨Z3373,(R (R Z7589 u34 34) u98 98),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7623,(R u65 Z23 65)⟩,⟨Z920,(R (R Z4736 u8 8) u72 72),Z920,Z920⟩,⟨Z1826,Z5441,Z1826,Z1826⟩,⟨Z2644,Z6858,Z2644,Z2644⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3756,Z7821,(R (R Z298 u69 69) u102 102)⟩,⟨(R u24 Z1096 24),(R (R Z4816 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2195,Z5771,Z2195,Z2195⟩,⟨(R u120 Z2839 120),(R (R Z6999 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,⟨Z1347,Z4911,Z1347,Z1347⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z6312 u34 34) u98 98),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7170,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z749,Z4420,Z749,Z749⟩,⟨(R u30 Z1512 30),Z5176,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2460,Z6704,Z2460,Z2460⟩,⟨Z3263,Z7470,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R (R Z7741 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R u27 Z945 27),(R (R Z4755 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1864,Z5510,Z1864,Z1864⟩,⟨(R u120 Z2674 120),Z6878,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3811,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u30 Z1113 30),(R (R Z4842 u8 8) u72 72),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2227,Z5852,Z2227,Z2227⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7023,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z610,Z4156,Z610,Z610⟩,⟨(R u91 Z1381 91),Z5013,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2376 u102 102),Z6382,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3101,(R (R Z7249 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z775,Z4508,Z775,Z775⟩,⟨(R u27 Z1566 27),Z5320,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,Z6734,Z2477,Z2477⟩,⟨Z3294,Z7493,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R (R Z7757 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4777 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5596,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u101 Z2732 101),Z6912,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨Z1164,(R (R Z4862 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2245,Z6026,Z2245,Z2245⟩,⟨(R u121 Z2940 121),Z7073,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4272,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u27 Z1398 27),Z5077,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R Z6542 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3158,Z7277,Z3158,Z3158⟩⟩,⟨⟨Z809,Z4580,Z809,Z809⟩,⟨(R u30 (R u24 Z1620 24) 30),Z5361,(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨Z2541,Z6790,Z2541,Z2541⟩,⟨Z3321,Z7546,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z182,Z3651,Z7787,Z182⟩,⟨Z1044,(R (R Z4798 u8 8) u72 72),Z1044,Z1044⟩,⟨Z2140,Z5724,Z2140,Z2140⟩,⟨Z2788,Z6954,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3992 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u24 Z1212 24),(R (R Z4884 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2266,Z6090,Z2266,Z2266⟩,⟨(R u121 Z2973 121),(R (R Z7130 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4340,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1447,Z5121,Z1447,Z1447⟩,⟨Z2441,Z6586,Z2441,Z2441⟩,⟨(R Z3209 u94 94),(R (R Z7445 u34 34) u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z866 65),Z4656,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,Z5401,Z1773,Z1773⟩,⟨(R Z2590 u98 98),(R (R Z6839 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3380,(R (R Z7593 u34 34) u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3471,Z7628,(R u65 Z31 65)⟩,⟨Z925,(R (R Z4741 u8 8) u72 72),Z925,Z925⟩,⟨Z1836,Z5462,Z1836,Z1836⟩,⟨Z2649,Z6863,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3762,Z7826,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u30 Z1100 30),(R (R Z4820 u8 8) u72 72),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2205,Z5786,Z2205,Z2205⟩,⟨Z2850,Z7003,Z2850,Z2850⟩⟩,⟨⟨Z595,Z4076,Z595,Z595⟩,⟨(R Z1356 u94 94),Z4918,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2341,Z6328,Z2341,Z2341⟩,⟨Z3069,Z7198,Z3069,Z3069⟩⟩,⟨⟨(R u77 Z754 77),Z4440,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1516 30),Z5184,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2464,Z6714,Z2464,Z2464⟩,⟨Z3268,Z7474,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R (R Z7745 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),(R (R Z4759 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1868 u98 98),Z5535,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2680 120),Z6883,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z475,Z3821,Z475,Z475⟩,⟨Z1131,(R (R Z4848 u8 8) u72 72),Z1131,Z1131⟩,⟨Z2231,Z5872,Z2231,Z2231⟩,⟨(R u120 (R Z2911 u88 88) 120),Z7030,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨Z614,Z4196,Z614,Z614⟩,⟨(R u91 Z1385 91),Z5022,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2381 u102 102),(R (R Z6410 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3106 57),(R (R Z7253 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,Z4524,Z789,Z789⟩,⟨(R u91 Z1580 91),Z5333,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2481,Z6744,Z2481,Z2481⟩,⟨(R u120 Z3299 120),(R (R Z7523 u34 34) u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,(R (R Z7761 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1019,(R (R Z4784 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u120 Z2054 120),Z5605,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u101 Z2740 101),(R (R Z6936 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z507,Z3875,Z507,Z507⟩,⟨Z1189,(R (R Z4867 u8 8) u72 72),Z1189,Z1189⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨(R u121 Z2944 121),(R (R Z7085 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4288,Z671,Z671⟩,⟨(R u27 Z1404 27),Z5083,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,(R (R Z6550 u34 34) u98 98),Z2427,Z2427⟩,⟨(R u30 Z3178 30),Z7282,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z816,Z4596,Z816,Z816⟩,⟨Z1642,Z5367,Z1642,Z1642⟩,⟨(R Z2564 u34 34),Z6799,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3694,Z7796,(R Z190 u72 72)⟩,⟨Z1069,(R (R Z4802 u8 8) u72 72),Z1069,Z1069⟩,⟨Z2155,Z5736,Z2155,Z2155⟩,⟨Z2797,Z6962,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4008 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z4889 u8 8) u72 72),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2270,Z6114,Z2270,Z2270⟩,⟨(R u121 Z2977 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 Z706 77),Z4360,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R Z1495 u94 94),Z5132,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2445,Z6618,Z2445,Z2445⟩,⟨Z3232,(R (R Z7449 u34 34) u98 98),Z3232,Z3232⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R (R Z1791 u33 33) u39 39),Z5406,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2594,(R (R Z6843 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3386,Z7599,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7610,(R u1 Z9 1)⟩,⟨Z904,Z4704,Z904,Z904⟩,⟨(R Z1814 u103 103),Z5416,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2623,Z6848,Z2623,Z2623⟩⟩,⟨⟨(R u38 Z267 38),Z3722,Z7801,(R u38 Z267 38)⟩,⟨Z1083,(R (R Z4808 u8 8) u72 72),Z1083,Z1083⟩,⟨(R Z2167 u98 98),Z5752,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z6992 u34 34) u98 98),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z576,(R (R Z4028 u8 8) u72 72),Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4897 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2275,Z6154,Z2275,Z2275⟩,⟨(R u121 Z2982 121),Z7148,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4384,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1505 30),Z5152,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2450,Z6664,Z2450,Z2450⟩,⟨Z3245,Z7454,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R Z7734 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z931,(R (R Z4748 u8 8) u72 72),Z931,Z931⟩,⟨Z1851,Z5487,Z1851,Z1851⟩,⟨Z2657,Z6869,Z2657,Z2657⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3780,Z7838,(R (R Z352 u69 69) u103 103)⟩,⟨(R u30 (R u24 Z1106 24) 30),(R (R Z4826 u8 8) u72 72),(R u30 (R u24 Z1106 24) 30),(R u30 (R u24 Z1106 24) 30)⟩,⟨Z2220,Z5822,Z2220,Z2220⟩,⟨(R u120 Z2890 120),Z7014,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z603,Z4096,Z603,Z603⟩,⟨(R u27 Z1365 27),Z4957,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨Z3077,Z7208,Z3077,Z3077⟩⟩,⟨⟨Z760,Z4468,Z760,Z760⟩,⟨(R u30 Z1521 30),Z5206,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2470,Z6724,Z2470,Z2470⟩,⟨Z3277,Z7479,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R (R Z7750 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R (R Z4765 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),Z5552,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2688,Z6895,Z2688,Z2688⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4854 u8 8) u72 72),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2237,(R (R Z5990 u34 34) u98 98),Z2237,Z2237⟩,⟨(R u121 Z2932 121),Z7047,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z647 77),Z4228,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1391 91),Z5040,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7266,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z5339,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2486,Z6760,Z2486,Z2486⟩,⟨(R u120 Z3304 120),(R (R Z7528 u34 34) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3604,(R (R Z7766 u34 34) u98 98),(R Z163 u8 8)⟩,⟨Z1035,(R (R Z4789 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u121 Z2100 121),Z5662,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2753,Z6942,Z2753,Z2753⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨(R Z1196 u88 88),(R (R Z4876 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2259,(R (R Z6064 u34 34) u98 98),Z2259,Z2259⟩,⟨(R u57 Z2949 57),(R (R Z7097 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z686,Z4312,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5093,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2434 u103 103),(R (R Z6560 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3196,Z7405,Z3196,Z3196⟩⟩,⟨⟨(R Z827 u72 72),Z4624,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5375,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2574,Z6805,Z2574,Z2574⟩,⟨Z3357,Z7564,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7615,(R u65 Z19 65)⟩,⟨Z914,Z4732,Z914,Z914⟩,⟨Z1823,Z5428,Z1823,Z1823⟩,⟨Z2639,Z6852,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3750,Z7809,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1093 u69 69),(R (R Z4813 u8 8) u72 72),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2175,Z5765,Z2175,Z2175⟩,⟨(R u120 Z2834 120),(R (R Z6996 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z587,(R (R Z4048 u8 8) u72 72),Z587,Z587⟩,⟨Z1307,Z4907,Z1307,Z1307⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R Z6194 u34 34) u98 98),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7161,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z734,Z4400,Z734,Z734⟩,⟨(R u30 Z1509 30),Z5165,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2454,Z6694,Z2454,Z2454⟩,⟨Z3259,Z7466,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R (R Z7738 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z935,(R (R Z4752 u8 8) u72 72),Z935,Z935⟩,⟨Z1861,Z5507,Z1861,Z1861⟩,⟨Z2667,Z6874,Z2667,Z2667⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3787,Z7852,(R u77 (R u65 Z437 65) 77)⟩,⟨(R u30 (R u24 Z1110 24) 30),(R (R Z4836 u8 8) u72 72),(R u30 (R u24 Z1110 24) 30),(R u30 (R u24 Z1110 24) 30)⟩,⟨Z2224,Z5846,Z2224,Z2224⟩,⟨(R u120 Z2897 120),Z7020,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,⟨(R u91 Z1378 91),Z4995,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6370,Z2368,Z2368⟩,⟨Z3097,Z7221,Z3097,Z3097⟩⟩,⟨⟨(R u77 Z766 77),Z4492,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u27 Z1559 27),Z5221,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2474,Z6728,Z2474,Z2474⟩,⟨(R Z3289 u56 56),Z7487,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R (R Z7754 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R u24 Z1000 24),(R (R Z4772 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5574,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2693,(R (R Z6907 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,⟨(R u24 Z1152 24),(R (R Z4859 u8 8) u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R u121 Z2937 121),Z7068,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 Z657 77),Z4256,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u27 Z1395 27),Z5073,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2407 u39 39),(R (R Z6538 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u121 Z3149 121),Z7274,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z804,Z4564,Z804,Z804⟩,⟨(R u91 Z1598 91),Z5346,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z6784,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3310 120),Z7534,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3645,Z7776,(R Z167 u8 8)⟩,⟨(R Z1040 u88 88),(R (R Z4794 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2112,Z5715,Z2112,Z2112⟩,⟨(R u120 Z2781 120),Z6950,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z534,(R (R Z3980 u8 8) u72 72),Z534,Z534⟩,⟨(R u24 Z1202 24),(R (R Z4881 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2263,Z6080,Z2263,Z2263⟩,⟨(R u57 Z2953 57),Z7106,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4328,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1429 91),Z5102,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R (R Z6568 u34 34) u98 98),Z2438,Z2438⟩,⟨(R Z3206 u94 94),Z7417,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u1 Z836 1),Z4644,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5397,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2585,Z6813,Z2585,Z2585⟩,⟨Z3375,(R (R Z7590 u34 34) u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7624,(R u65 Z25 65)⟩,⟨Z922,(R (R Z4737 u8 8) u72 72),Z922,Z922⟩,⟨Z1827,Z5443,Z1827,Z1827⟩,⟨Z2645,Z6859,Z2645,Z2645⟩⟩,⟨⟨Z300,Z3757,Z7822,Z300⟩,⟨(R u30 (R u24 Z1097 24) 30),(R (R Z4817 u8 8) u72 72),(R u30 (R u24 Z1097 24) 30),(R u30 (R u24 Z1097 24) 30)⟩,⟨Z2197,Z5774,Z2197,Z2197⟩,⟨(R u120 Z2841 120),(R (R Z7000 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z591,Z4064,Z591,Z591⟩,⟨Z1353,Z4912,Z1353,Z1353⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6316,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7192 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u77 Z751 77),Z4428,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1513 30),Z5177,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2461,Z6706,Z2461,Z2461⟩,⟨Z3264,Z7471,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R (R Z7742 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R (R Z4756 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1865 u98 98),Z5519,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2675,Z6879,Z2675,Z2675⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨(R u30 Z1115 30),(R (R Z4844 u8 8) u72 72),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2228,Z5854,Z2228,Z2228⟩,⟨(R u120 (R Z2908 u88 88) 120),Z7025,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z611,Z4160,Z611,Z611⟩,⟨(R u91 Z1382 91),Z5014,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2377 u102 102),Z6390,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3102,(R (R Z7250 u34 34) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z777,Z4512,Z777,Z777⟩,⟨(R u27 Z1570 27),Z5325,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2478,(R (R Z6738 u34 34) u98 98),Z2478,Z2478⟩,⟨(R u120 Z3295 120),Z7494,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R (R Z7758 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u24 Z1008 24),(R (R Z4779 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2011,Z5598,Z2011,Z2011⟩,⟨(R u101 Z2734 101),Z6913,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨Z1186,(R (R Z4863 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨(R u121 Z2941 121),Z7078,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4276,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u27 Z1400 27),Z5078,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z6544 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3172,Z7278,Z3172,Z3172⟩⟩,⟨⟨Z810,Z4584,Z810,Z810⟩,⟨(R u30 (R u24 Z1621 24) 30),Z5362,(R u30 (R u24 Z1621 24) 30),(R u30 (R u24 Z1621 24) 30)⟩,⟨Z2554,Z6792,Z2554,Z2554⟩,⟨Z3326,Z7547,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z187,Z3689,Z7790,Z187⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4799 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2141 u34 34),Z5727,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u120 Z2790 120),Z6956,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3996 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4886 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2267,Z6092,Z2267,Z2267⟩,⟨(R u121 Z2974 121),(R (R Z7131 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u77 Z701 77),Z4344,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R Z1473 u13 13),Z5126,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2442,Z6588,Z2442,Z2442⟩,⟨(R Z3210 u94 94),(R (R Z7446 u34 34) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u65 Z868 65),Z4664,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5402,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2591 u98 98),(R (R Z6840 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3382,(R (R Z7594 u34 34) u98 98),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,Z7630,(R u65 Z32 65)⟩,⟨Z927,(R (R Z4742 u8 8) u72 72),Z927,Z927⟩,⟨Z1837,Z5463,Z1837,Z1837⟩,⟨Z2650,Z6864,Z2650,Z2650⟩⟩,⟨⟨Z343,Z3763,Z7827,Z343⟩,⟨Z1101,(R (R Z4821 u8 8) u72 72),Z1101,Z1101⟩,⟨Z2207,Z5789,Z2207,Z2207⟩,⟨(R Z2858 u103 103),Z7004,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,⟨Z1357,Z4923,Z1357,Z1357⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨Z3073,Z7200,Z3073,Z3073⟩⟩,⟨⟨Z755,Z4444,Z755,Z755⟩,⟨(R u30 Z1517 30),Z5190,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2465,Z6717,Z2465,Z2465⟩,⟨Z3270,Z7475,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R (R Z7746 u34 34) u98 98),Z88⟩,⟨(R u91 Z971 91),(R (R Z4760 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1869,Z5540,Z1869,Z1869⟩,⟨(R u120 Z2684 120),Z6887,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z478,Z3822,Z478,Z478⟩,⟨Z1140,(R (R Z4849 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨(R u57 Z2916 57),Z7031,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z615,Z4200,Z615,Z615⟩,⟨(R u91 Z1387 91),Z5026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z6418,Z2382,Z2382⟩,⟨(R u57 Z3118 57),(R (R Z7254 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z790,Z4528,Z790,Z790⟩,⟨(R u91 Z1584 91),Z5334,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2482,Z6750,Z2482,Z2482⟩,⟨Z3300,(R (R Z7524 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R (R Z7762 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4785 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5606,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u101 Z2742 101),Z6937,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z508,Z3880,Z508,Z508⟩,⟨Z1190,(R (R Z4868 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨(R u121 Z2945 121),Z7086,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z682,Z4292,Z682,Z682⟩,⟨(R u91 Z1421 91),Z5085,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2429 u103 103),(R (R Z6552 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3186,Z7283,Z3186,Z3186⟩⟩,⟨⟨Z819,Z4600,Z819,Z819⟩,⟨Z1651,Z5370,Z1651,Z1651⟩,⟨(R Z2566 u34 34),Z6800,(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3351,Z7556,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z191,Z3696,Z7797,Z191⟩,⟨Z1070,(R (R Z4803 u8 8) u72 72),Z1070,Z1070⟩,⟨Z2156,Z5737,Z2156,Z2156⟩,⟨(R Z2804 u102 102),Z6964,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4012 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z4891 u8 8) u72 72),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2271,Z6118,Z2271,Z2271⟩,⟨(R u121 Z2978 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z708,Z4364,Z708,Z708⟩,⟨(R u30 Z1501 30),Z5135,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2446,Z6624,Z2446,Z2446⟩,⟨Z3233,(R (R Z7450 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z894,Z4684,Z894,Z894⟩,⟨Z1799,Z5409,Z1799,Z1799⟩,⟨Z2600,(R (R Z6844 u34 34) u98 98),Z2600,Z2600⟩,⟨Z3388,Z7601,Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37570 ok37570)
