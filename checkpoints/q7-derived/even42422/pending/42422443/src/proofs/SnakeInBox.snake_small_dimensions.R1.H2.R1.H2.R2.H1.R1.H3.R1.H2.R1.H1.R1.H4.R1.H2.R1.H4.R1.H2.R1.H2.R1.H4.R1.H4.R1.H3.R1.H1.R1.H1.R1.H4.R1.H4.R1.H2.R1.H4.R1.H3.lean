import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s29871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831580246) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 9297996775047603634216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 8781388846397831544844) (lf 1581121) (lf 1581121)) (lf 1728691)) (node (node (lf 112711552868493) (lf 837761894164414504) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 135799081828364) (lf 26941189316623) (lf 26941189316623)) (node (lf 647183) (lf 738675006653104154) (lf 647183) (lf 647183)) (lf 16980517089)) (node (node (lf 12416458905) (lf 1008913531800387648) (lf 12416458905) (lf 12416458905)) (node (lf 1532083) (lf 135800692441124) (lf 1532083) (lf 1532083)) (node (lf 59930162520133) (lf 96762392526896) (lf 59930162520133) (lf 59930162520133)) (lf 3178801)) (node (node (lf 7010483411371519295630) (lf 1144008873016803372) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 1071933684510195720) (lf 1548349) (lf 1548349)) (lf 139104396091621) (lf 3539301))) (node (node (node (lf 1597573) (lf 878300893584719896) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 8855446056262632734764) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557105825) (lf 1071933684510670860) (lf 106115557105825) (lf 106115557105825)) (lf 16443547829)) (node (node (lf 783713206245908614) (lf 1144021519011135528) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819226767) (lf 98415820701710) (lf 12819226767) (lf 12819226767)) (node (lf 696389) (lf 738678304382681120) (lf 696389) (lf 696389)) (lf 3383707)) (node (node (lf 2214830107) (lf 117660831383638) (lf 2214830107) (lf 2214830107)) (node (lf 466983) (lf 1112519961656279088) (lf 466983) (lf 466983)) (node (lf 1099008066820260004) (lf 129749620490308) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277117)) (node (node (lf 10625756950164884652056) (lf 8412490000317058220056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810909) (lf 1071944679626637320) (lf 68723570810909) (lf 68723570810909)) (lf 69826438324327) (lf 3342703))) (node (node (node (lf 303109) (lf 878300893853155356) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 98417028366344) (lf 33538393350181) (lf 33538393350181)) (node (lf 1459221259480481796) (lf 6493992582353198022670) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8523833403)) (node (node (lf 221203) (lf 1135014320024813612) (lf 221203) (lf 221203)) (node (lf 11215908654132681343016) (lf 84670381850650) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 87966299488288) (lf 14698569883) (lf 14698569883)) (lf 3293455)) (node (node (lf 4093878285) (lf 126456924405862) (lf 4093878285) (lf 4093878285)) (node (lf 1368215) (lf 5369266227) (lf 1368215) (lf 1368215)) (lf 1974441) (lf 3227975)) (node (node (lf 8265006124671624773784) (lf 7084360458003596869660) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472885) (lf 5369282568) (lf 139101174472885) (lf 139101174472885)) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 963877533244899358) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218149) (lf 720652909616037900) (lf 15906218149) (lf 15906218149)) (node (lf 1925327) (lf 1062927584633323534) (lf 1925327) (lf 1925327)) (lf 16980484285)) (node (node (lf 5838675991) (lf 1080971125033140276) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766673) (lf 87965628260384) (lf 106114751766673) (lf 106114751766673)) (node (lf 8523538463) (lf 846766895268331556) (lf 8523538463) (lf 8523538463)) (lf 3211553)) (node (node (lf 18144022421519) (lf 1134992877669023772) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526441) (lf 129754385449040) (lf 12953526441) (lf 12953526441)) (lf 2056427) (lf 3424599)) (node (node (lf 55528357437477) (lf 8264916056523206393896) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 693631313126834188) (lf 8523358271) (lf 8523358271)) (lf 16175177905) (lf 85771571191836)))) (node (node (node (node (lf 90119) (lf 131951059927051) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 864783495485456424) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 8707655913298387664908) (lf 35738222010401) (lf 35738222010401)) (lf 8121131109)) (node (node (lf 918828891648401540) (lf 878307491728326696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049777679) (lf 76973800554508) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580942) (lf 8707655920994969059354) (lf 184724396580942) (lf 184724396580942)) (lf 139654890127584)) (node (node (lf 10404224882845128286218) (lf 105561169879104) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3825639461) (lf 1071955128611618852) (lf 3825639461) (lf 3825639461)) (node (lf 64328745918501) (lf 1071953475720052784) (lf 64328745918501) (lf 64328745918501)) (lf 3391797)) (node (node (lf 855771900802154638) (lf 1135006071808557108) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723839311931) (lf 1062927584632881160) (lf 68723839311931) (lf 68723839311931)) (lf 9298240007368016167084) (lf 3457383))) (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 8412526041208705155118) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953526449) (lf 5903651735997144842254) (lf 12953526449) (lf 12953526449)) (lf 1040503)) (node (node (lf 927837191354310790) (lf 878304193461829676) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458745999) (lf 78070694699022) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151175) (lf 8781388857392947822624) (lf 5839151175) (lf 5839151175)) (lf 3293449)) (node (node (lf 1946378253) (lf 1035951072684589152) (lf 1946378253) (lf 1946378253)) (node (lf 93696104730989123072213014) (lf 103359462211635) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 13208400242012121219110) (lf 130849266335814) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408193)) (node (node (lf 106113677910173) (lf 6862945485923151052828) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 1071946878649925640) (lf 106115557187765) (lf 106115557187765)) (lf 110620845065368920025317422) (lf 3391859))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 103366105989128) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821735768159698950) (lf 738668409583337486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846119099)) (node (node (lf 1946361875) (lf 1026927929101942830) (lf 1946361875) (lf 1946361875)) (node (lf 11216124835161333661736) (lf 1071955127940530202) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8389402653) (lf 1062937480237989920) (lf 8389402653) (lf 8389402653)) (lf 3227925)) (node (node (lf 88521223397517) (lf 1135039060579942512) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 129749620391987) (lf 4362543157) (lf 4362543157)) (lf 7315742819) (lf 3244363)) (node (node (lf 1335331) (lf 6641584558137745408030) (lf 1335331) (lf 1335331)) (node (lf 139100905971885) (lf 1071986461069115400) (lf 139100905971885) (lf 139100905971885)) (lf 62129856716849) (lf 3539325))) (node (node (node (lf 1188972293469052934) (lf 1080971123556745246) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103915728511141) (lf 738667308125552652) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053962173398220994) (lf 1062927584633421838) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8523833455)) (node (node (lf 14429659287) (lf 1144021519816441908) (lf 14429659287) (lf 14429659287)) (node (lf 7084346957107568115856) (lf 1062937480237834272) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1843297) (lf 1062939679261229092) (lf 1843297) (lf 1843297)) (lf 3457315)) (node (node (lf 34636696870927) (lf 783718703803252776) (lf 34636696870927) (lf 34636696870927)) (node (lf 1531963) (lf 135805658841168) (lf 1531963) (lf 1531963)) (lf 68726792478821) (lf 3244381)) (node (node (lf 88255274378863047984037892) (lf 7084333443002902364200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 6493974566855176880140) (lf 4228243487) (lf 4228243487)) (lf 1007715) (lf 107213659177000)))) (node (node (node (node (lf 155659) (lf 13087408248) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1008898683561574440) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568160) (lf 846753701128798220) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8389566517)) (node (node (lf 9961593097067773902854) (lf 1008913530189774888) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702671) (lf 1071955127001006092) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 84667093516314) (lf 5839167571) (lf 5839167571)) (lf 138554573062336)) (node (node (lf 120409073885339) (lf 1008922877850550356) (lf 120409073885339) (lf 120409073885339)) (node (lf 134702591025317) (lf 98418102419504) (lf 134702591025317) (lf 134702591025317)) (node (lf 13134604253569890156580) (lf 1071960072789721148) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408183)) (node (node (lf 35736342749209) (lf 1135012668878323776) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 84667764260872) (lf 68723570860077) (lf 68723570860077)) (lf 9298240007367613317292) (lf 3244397))) (node (node (node (lf 1089541) (lf 107212585238552) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 9372026976508780085344) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1597507) (lf 6051252710184853962766) (lf 1597507) (lf 1597507)) (lf 2023655)) (node (node (lf 97317584773261) (lf 1008913530458210348) (lf 97317584773261) (lf 97317584773261)) (node (lf 62125695688749) (lf 1062947927880466446) (lf 62125695688749) (lf 62125695688749)) (node (lf 135254360342678) (lf 8707655924293503942688) (lf 135254360342678) (lf 135254360342678)) (lf 3244301)) (node (node (lf 1946378253) (lf 1135030264486920288) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 1062952873400696883) (lf 1515671) (lf 1515671)) (lf 1108016365720846502) (lf 3178821)) (node (node (lf 106113677893785) (lf 9297915703657241051164) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 103358656905224) (lf 103916399665325) (lf 103916399665325)) (lf 140203773485231) (lf 3375481))) (node (node (node (lf 2617368583) (lf 1080971123422527516) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 16576446472) (lf 59926403915789) (lf 59926403915789)) (node (lf 876611) (lf 792711605111881742) (lf 876611) (lf 876611)) (lf 8389615677)) (node (node (lf 5704687641) (lf 1135014320159031342) (lf 5704687641) (lf 5704687641)) (node (lf 106114751783081) (lf 806241101060374560) (lf 106114751783081) (lf 106114751783081)) (node (lf 191323345518620) (lf 8781713116566119088160) (lf 191323345518620) (lf 191323345518620)) (lf 3490073)) (node (node (lf 87971467575436) (lf 1144052856904466556) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543129) (lf 130853897093188) (lf 4362543129) (lf 4362543129)) (lf 16040960235) (lf 3178833)) (node (node (lf 15235063971) (lf 8855211861385427648542) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 639588117464072204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1657386792527724592) (lf 3473791))) (node (node (node (lf 221195) (lf 774711497837576203) (lf 221195) (lf 221195)) (node (lf 130304812916909) (lf 792710503654096908) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 6936696432321592819738) (lf 5436465223) (lf 5436465223)) (lf 17114718399)) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 1071955128343183392) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510223393) (lf 1071946878650286116) (lf 6510223393) (lf 6510223393)) (lf 3309861)) (node (node (lf 4228112399) (lf 1080956279210246184) (lf 4228112399) (lf 4228112399)) (node (lf 12819341499) (lf 693631310173929480) (lf 12819341499) (lf 12819341499)) (lf 62129722662957) (lf 3162463)) (node (node (lf 125905692598437) (lf 8264952085320225423400) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 720652911562194956) (lf 12953575599) (lf 12953575599)) (lf 2056437) (lf 95667175841838)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287699444989976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 7084360466799689891884) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691323553) (lf 1062926485121695756) (lf 106115691323553) (lf 106115691323553)) (lf 16980549861)) (node (node (lf 87420906365063) (lf 92367030124555) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 806234502782550030) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 84667764621338) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 981886983952629915) (lf 1135023667417153620) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098981675520925874) (lf 96765009854512) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443613413) (lf 1071960072789819452) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 53328528777241) (lf 6198808653873847435288) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 87965493886984) (lf 68723839311925) (lf 68723839311925)) (lf 62129856929839) (lf 3162479))) (node (node (node (lf 4630585349) (lf 878294296783290396) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124076) (lf 76973799997448) (lf 128655344124076) (lf 128655344124076)) (node (lf 811075) (lf 720654010402734094) (lf 811075) (lf 811075)) (lf 206716307161144)) (node (node (lf 96767761850510) (lf 1080958476085649452) (lf 96767761850510) (lf 96767761850510)) (node (lf 35737416605737) (lf 806241100657721370) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843413) (lf 846764696245076000) (lf 1843413) (lf 1843413)) (lf 3162383)) (node (node (lf 270365) (lf 125357412778084) (lf 270365) (lf 270365)) (node (lf 1466519) (lf 4698177587) (lf 1466519) (lf 1466519)) (lf 1892521) (lf 3293509)) (node (node (lf 106113677861009) (lf 7822194192156302082076) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021037) (lf 4698177544) (lf 139100906021037) (lf 139100906021037)) (lf 9372026984762366017710) (lf 3473785))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 129754385448968) (lf 11879686285) (lf 11879686285)) (node (lf 1794253) (lf 846754800640425998) (lf 1794253) (lf 1794253)) (lf 16980599021)) (node (node (lf 10182981059645553180690) (lf 954870335466537012) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 132503030849681) (lf 87965494042656) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510272543) (lf 792723699739787300) (lf 6510272543) (lf 6510272543)) (lf 3277083)) (node (node (lf 1302559) (lf 864776900026302492) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 129749620408371) (lf 8120639513) (lf 8120639513)) (lf 16040943843) (lf 3293521)) (node (node (lf 55528088969251) (lf 6420241649148895789096) (lf 55528088969251) (lf 55528088969251)) (node (lf 1564735) (lf 8781289767206029213708) (lf 1564735) (lf 1564735)) (lf 1974511) (lf 126456924258315))) (node (node (node (lf 1206988891270258698) (lf 810740295393411083) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130303739076749) (lf 1112492471449255948) (lf 130303739076749) (lf 130303739076749)) (node (lf 647239) (lf 8707583863400931000346) (lf 647239) (lf 647239)) (lf 17114833089)) (node (node (lf 2214797321) (lf 107214866939962) (lf 2214797321) (lf 2214797321)) (node (lf 483379) (lf 846775147242684452) (lf 483379) (lf 483379)) (node (lf 7181492323) (lf 96761721421872) (lf 7181492323) (lf 7181492323)) (lf 3457321)) (node (node (lf 88521357582479) (lf 864785696119324716) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001394393243) (lf 76970377445384) (lf 138001394393243) (lf 138001394393243)) (lf 13429734148749317144620) (lf 3342687)) (node (node (lf 8412526040113757855906) (lf 9371756729744811786280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 738667309266403340) (lf 12819325087) (lf 12819325087)) (lf 2056403) (lf 107214867136570))))) (node (node (node (node (node (lf 90117) (lf 123158389719136) (lf 90117) (lf 90117)) (node (lf 3154452519) (lf 9371783751342576058408) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 792710504794947596) (lf 35738356260913) (lf 35738356260913)) (lf 9224480056518695862450)) (node (node (lf 95118293049477) (lf 878304193193394216) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 98415686500364) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 792718201376342042) (lf 7449731087) (lf 7449731087)) (lf 16980517057)) (node (node (lf 101165808427158) (lf 1026927930309902400) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466531) (lf 98417297113124) (lf 1466531) (lf 1466531)) (node (lf 59930162520101) (lf 1062946276331012144) (lf 59930162520101) (lf 59930162520101)) (lf 3211569)) (node (node (lf 720663361889681550) (lf 837768496401563700) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738222026805) (lf 720654007852449800) (lf 35738222026805) (lf 35738222026805)) (lf 139104396091565) (lf 3359079))) (node (node (node (lf 1204359) (lf 878304192119652376) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 1080958476622889004) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953559217) (lf 1062926485121794060) (lf 12953559217) (lf 12953559217)) (lf 16443416757)) (node (node (lf 927828394321764486) (lf 878297596391964716) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16040583343) (lf 78073312083982) (lf 16040583343) (lf 16040583343)) (node (lf 958549) (lf 738678304516898848) (lf 958549) (lf 958549)) (lf 3178761)) (node (node (lf 18143888236557) (lf 1135024766928781398) (lf 18143888236557) (lf 18143888236557)) (node (lf 466967) (lf 103366106054716) (lf 466967) (lf 466967)) (node (lf 1892455) (lf 130849266335812) (lf 1892455) (lf 1892455)) (lf 3309885)) (node (node (lf 10625756967207516225564) (lf 6346391615862070296604) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899919622172) (lf 90164517175304) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 61030076833839) (lf 3441009))) (node (node (node (lf 565253) (lf 878304192388087836) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 135800423710728) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940565910645915652) (lf 6936714440123032567822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114833147)) (node (node (lf 679955) (lf 1144021519279570988) (lf 679955) (lf 679955)) (node (lf 91882494649641645491191848) (lf 98416626106394) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16846119067) (lf 1062937480237973536) (lf 16846119067) (lf 16846119067)) (lf 3326223)) (node (node (lf 237581) (lf 1135033563021803622) (lf 237581) (lf 237581)) (node (lf 2023575) (lf 12013142084) (lf 2023575) (lf 2023575)) (lf 131956832239784) (lf 3342663)) (node (node (lf 8265006124671624773776) (lf 7822230220953321111580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557073053) (lf 129749620408328) (lf 106115557073053) (lf 106115557073053)) (lf 1974385) (lf 3375485))) (node (node (node (lf 1188963496369373188) (lf 1008913529518686238) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12684992653) (lf 806232303625043980) (lf 12684992653) (lf 12684992653)) (node (lf 1794243) (lf 1071934784022282254) (lf 1794243) (lf 1794243)) (lf 139104664527037)) (node (node (lf 5838725143) (lf 107214464286772) (lf 5838725143) (lf 5838725143)) (node (lf 132503030833297) (lf 87968916750368) (lf 132503030833297) (lf 132503030833297)) (node (lf 1576329145255379022) (lf 8707709969688055742500) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3277089)) (node (node (lf 2214846487) (lf 774706006990356510) (lf 2214846487) (lf 2214846487)) (node (lf 12953526425) (lf 129750358917200) (lf 12953526425) (lf 12953526425)) (lf 1941613) (lf 3473751)) (node (node (lf 55528894308389) (lf 9297933724652820332584) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 693631313797922828) (lf 4228341807) (lf 4228341807)) (lf 1974449) (lf 107212853870620)))) (node (node (node (node (lf 155655) (lf 131951059927107) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 9298023796645367906344) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 8781442889593360089100) (lf 35738221944865) (lf 35738221944865)) (lf 8121131093)) (node (node (lf 918828892453732493) (lf 954855485616971816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11142328850567662002214) (lf 135799081926668) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184725470322766) (lf 846761396904886298) (lf 184725470322766) (lf 184725470322766)) (lf 139654890127552)) (node (node (lf 10404224881745549475850) (lf 107215269593152) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094074917) (lf 98418102403120) (lf 4094074917) (lf 4094074917)) (node (lf 59930162274341) (lf 103358791188540) (lf 59930162274341) (lf 59930162274341)) (lf 3424565)) (node (node (lf 855771350710796430) (lf 864793392700719162) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504365) (lf 720660604922314760) (lf 33539064504365) (lf 33539064504365)) (lf 8855504637150434525356) (lf 3539303))) (node (node (node (lf 1597587) (lf 1026927927625547800) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 810743598491795502) (lf 11879653541) (lf 11879653541)) (node (lf 12953526433) (lf 693632412504244238) (lf 12953526433) (lf 12953526433)) (lf 974951)) (node (node (lf 88520417992845) (lf 878307491996762156) (lf 88520417992845) (lf 88520417992845)) (node (lf 8781505959783715618958) (lf 98415820800014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839052823) (lf 792721499911225376) (lf 5839052823) (lf 5839052823)) (lf 3326217)) (node (node (lf 4093878299) (lf 1080987063388209163) (lf 4093878299) (lf 4093878299)) (node (lf 1515699) (lf 103366106153020) (lf 1515699) (lf 1515699)) (node (lf 13208400238163494748198) (lf 1071986461069115462) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440961)) (node (node (lf 88521357598865) (lf 7084306414808068325404) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187757) (lf 96761587040264) (lf 106115557187757) (lf 106115557187757)) (lf 110621361578709332567638062) (lf 3473779))) (node (node (node (lf 1006706695) (lf 1008913529384468508) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 4563820552) (lf 59926672416781) (lf 59926672416781)) (node (lf 647235) (lf 8707601871202370748430) (lf 647235) (lf 647235)) (lf 9372081034554964132026)) (node (node (lf 5704458259) (lf 1035935128356700206) (lf 5704458259) (lf 5704458259)) (node (lf 97318524526761) (lf 1112519960179884058) (lf 97318524526761) (lf 97318524526761)) (node (lf 8389304349) (lf 1071944679626948640) (lf 8389304349) (lf 8389304349)) (lf 3277077)) (node (node (lf 103914654638235) (lf 1144046259834699888) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 129754385449028) (lf 3825639465) (lf 3825639465)) (lf 8255283307) (lf 3260747)) (node (node (lf 10699552943005363372067) (lf 8412471989217083588638) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905971869) (lf 5903597691702104670220) (lf 139100905971869) (lf 139100905971869)) (lf 62129722499121) (lf 3359103))) (node (node (node (lf 1188972293469052932) (lf 1134993975838007326) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318390243469) (lf 806234502648332300) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 1071934784022380558) (lf 15906480269) (lf 15906480269)) (lf 8523735103)) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 1062947929088426016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794705) (lf 1071946878650187812) (lf 794705) (lf 794705)) (lf 3195173)) (node (node (lf 2080595983) (lf 810740301567524904) (lf 2080595983) (lf 2080595983)) (node (lf 11585104751533025091634) (lf 1071986465699643500) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 59930565189677) (lf 3277149)) (node (node (lf 88255274414894044026257412) (lf 9297942731852075089960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 6936696424625011425292) (lf 8523341871) (lf 8523341871)) (lf 1007699) (lf 94567664214060)))) (node (node (node (node (lf 286739) (lf 138548129792067) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 9298167911833444024360) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779502624) (lf 8707709956493916209164) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7852564565)) (node (node (lf 9961593105863866925062) (lf 1026927928699289640) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040468655) (lf 1071933685114978316) (lf 16040468655) (lf 16040468655)) (node (lf 12470386349580669698066) (lf 84667764604954) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3162371)) (node (node (lf 120409073901723) (lf 1035944475614822484) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702859460773) (lf 96765009772592) (lf 134702859460773) (lf 134702859460773)) (node (lf 15906676963) (lf 103359462293564) (lf 15906676963) (lf 15906676963)) (lf 3424567)) (node (node (lf 53328528793625) (lf 1080987065535823968) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 738678302235164680) (lf 68723570860061) (lf 68723570860061)) (lf 1957999) (lf 3260781))) (node (node (node (lf 872488965) (lf 1135014318682636312) (lf 872488965) (lf 872488965)) (node (lf 12550791341) (lf 98418102820912) (lf 12550791341) (lf 12550791341)) (node (lf 565315) (lf 6493974567954688507918) (lf 565315) (lf 565315)) (lf 2023639)) (node (node (lf 87970662170764) (lf 1026927928967725100) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737416622121) (lf 1071955127135223822) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761493) (lf 8781442900588476366880) (lf 1761493) (lf 1761493)) (lf 3260685)) (node (node (lf 4093878299) (lf 1144037463741677664) (lf 4093878299) (lf 4093878299)) (node (lf 2023609) (lf 1062952878165819452) (lf 2023609) (lf 2023609)) (lf 1892581) (lf 3195205)) (node (node (lf 106113677893777) (lf 6420241642551826022428) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399665309) (lf 103358791122952) (lf 103916399665309) (lf 103916399665309)) (lf 140203773452463) (lf 3408249))) (node (node (node (lf 4764852231) (lf 107212853674012) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 12013060104) (lf 59927477723149) (lf 59927477723149)) (node (lf 1486246156383567882) (lf 8707655914397899292686) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 8389566573)) (node (node (lf 5704687645) (lf 1144021519413788718) (lf 5704687645) (lf 5704687645)) (node (lf 97318524493969) (lf 846764694902824992) (lf 97318524493969) (lf 97318524493969)) (node (lf 191323345420316) (lf 6936768495413189017636) (lf 191323345420316) (lf 191323345420316)) (lf 3162395)) (node (node (lf 103364831715482) (lf 756690508969213980) (lf 103364831715482) (lf 103364831715482)) (node (lf 8120705081) (lf 135805658841156) (lf 8120705081) (lf 8120705081)) (lf 15906726115) (lf 3211601)) (node (node (lf 1368227) (lf 9297933719155262193694) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697948) (lf 639588117598289932) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16175194349) (lf 3539327))) (node (node (node (lf 1155085) (lf 774711499381112872) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 806241099718197260) (lf 130304007577741) (lf 130304007577741)) (node (lf 663631) (lf 720660607338283034) (lf 663631) (lf 663631)) (lf 1148555360443678910)) (node (node (lf 1253401) (lf 1026927929907249210) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 1071944680231256096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1843361) (lf 846773491532791856) (lf 1843361) (lf 1843361)) (lf 3375401)) (node (node (lf 88521357615255) (lf 1134999474738790440) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 738667307118723080) (lf 105016045559963) (lf 105016045559963)) (lf 68727060930605) (lf 3211615)) (node (node (lf 125906229469349) (lf 8855247895680004816936) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 8707583855704349605900) (lf 12953575583) (lf 12953575583)) (lf 2007219) (lf 107214061830190)))) (node (node (node (node (lf 1106053) (lf 878294296514854936) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 7822230229749414133804) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575601) (lf 1071933684510654476) (lf 12953575601) (lf 12953575601)) (lf 16980549845)) (node (node (lf 96216999387271) (lf 92367030345768) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 806241099852414990) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 1062934181703188506) (lf 5704933445) (lf 5704933445)) (lf 3326211)) (node (node (lf 981886983818403986) (lf 1008923977362178134) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1098979476296319140) (lf 135801497845808) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15906676901) (lf 5369282628) (lf 15906676901) (lf 15906676901)) (lf 3440955)) (node (node (lf 53330676293661) (lf 6346382606463792283672) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 87965628104712) (lf 68723839311917) (lf 68723839311917)) (lf 69826572574823) (lf 3211631))) (node (node (node (lf 106501) (lf 774704900767711243) (lf 106501) (lf 106501)) (node (lf 128655344107682) (lf 135799081369608) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728707) (lf 720654011073822734) (lf 1728707) (lf 1728707)) (lf 2056315)) (node (node (lf 96767761850508) (lf 1080971124496269356) (lf 96767761850508) (lf 96767761850508)) (node (lf 62125695672361) (lf 846775146571595802) (lf 62125695672361) (lf 62125695672361)) (node (lf 1745049) (lf 8707709967489032486944) (lf 1745049) (lf 1745049)) (lf 3211535)) (node (node (lf 33537319477261) (lf 1135032463510175844) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 12013060164) (lf 1564839) (lf 1564839)) (lf 1974501) (lf 3342661)) (node (node (lf 123708011454609) (lf 8264916049926136627228) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021021) (lf 5369266184) (lf 139100906021021) (lf 139100906021021)) (lf 8855513644349823500462) (lf 3506553))) (node (node (node (lf 11208351879) (lf 878300893987373086) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 130853897093128) (lf 15906250925) (lf 15906250925)) (node (lf 1925325) (lf 8707709957593427836942) (lf 1925325) (lf 1925325)) (lf 16980598973)) (node (node (lf 10182981059645553131524) (lf 1008913530995081268) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106114751766697) (lf 98417028661280) (lf 106114751766697) (lf 106114751766697)) (node (lf 8523620431) (lf 8707655926492527198244) (lf 8523620431) (lf 8523620431)) (lf 3293467)) (node (node (lf 18144022454287) (lf 954848892573876252) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 129754385449030) (lf 12953526453) (lf 12953526453)) (lf 16846282987) (lf 3342673)) (node (node (lf 29140078338083) (lf 6641602578033813061672) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592315) (lf 5903651734897633214476) (lf 4362592315) (lf 4362592315)) (lf 16175194289) (lf 138551552344075))) (node (node (node (lf 9887652997285959254020) (lf 810740296400142376) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884109) (lf 76970377764876) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731143) (lf 8781370839695903424538) (lf 7449731143) (lf 7449731143)) (lf 17114734817)) (node (node (lf 3825410057) (lf 1135014320964337722) (lf 3825410057) (lf 3825410057)) (node (lf 417827) (lf 90164517298212) (lf 417827) (lf 417827)) (node (lf 6913024035) (lf 96762392510512) (lf 6913024035) (lf 6913024035)) (lf 3522857)) (node (node (lf 105014166282383) (lf 1080958478233501740) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325083) (lf 76970511663112) (lf 12819325083) (lf 12819325083)) (lf 13429788193594314407980) (lf 3375461)) (node (node (lf 8412490009117514285188) (lf 7084387486198430908456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 738667309400621068) (lf 17114325179) (lf 17114325179)) (lf 2056371) (lf 107215269789760))))) (node (node (node (node (node (lf 155653) (lf 125357412974692) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 7822284270745919422504) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 792710504929165324) (lf 35738356162593) (lf 35738356162593)) (lf 2007157)) (node (node (lf 774704907479523460) (lf 864783491727163403) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34637904994319) (lf 76971183071244) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 792718201510559770) (lf 16040714383) (lf 16040714383)) (lf 16980385985)) (node (node (lf 1269787) (lf 1035935129564659776) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 98417297195044) (lf 1466515) (lf 1466515)) (node (lf 55531981545509) (lf 1071953475719970864) (lf 55531981545509) (lf 55531981545509)) (lf 3309873)) (node (node (lf 855771900802187414) (lf 864790094165835828) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738222026797) (lf 78069889089544) (lf 35738222026797) (lf 35738222026797)) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 1335431) (lf 878307490654584856) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 9372080991117006307372) (lf 11342766245) (lf 11342766245)) (node (lf 12953559201) (lf 1071933684510752780) (lf 12953559201) (lf 12953559201)) (lf 1135041811574325428)) (node (node (lf 927837190414786694) (lf 810742495423397932) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040452239) (lf 135799216046094) (lf 16040452239) (lf 16040452239)) (node (lf 16376307922) (lf 738678305187987488) (lf 16376307922) (lf 16376307922)) (lf 3211529)) (node (node (lf 33537319477275) (lf 1144031966183538774) (lf 33537319477275) (lf 33537319477275)) (node (lf 516135) (lf 135802303053884) (lf 516135) (lf 516135)) (node (lf 61029808365639) (lf 1071986461069115460) (lf 61029808365639) (lf 61029808365639)) (lf 3350935)) (node (node (lf 10625756967207516209176) (lf 6346436651858344083484) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 90164651393032) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 4630814725) (lf 878307490923020316) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 98417296834568) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664488512300269574) (lf 738668408778031118) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980598971)) (node (node (lf 10403111059) (lf 878300895061114926) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126824) (lf 135800021450778) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8389402709) (lf 1071944679626932256) (lf 8389402709) (lf 8389402709)) (lf 3178773)) (node (node (lf 499741) (lf 1144040762276560998) (lf 499741) (lf 499741)) (node (lf 9076653869361316282518) (lf 7986610244) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1925227) (lf 3162443)) (node (node (lf 8265006124671624741008) (lf 9298113862040845713436) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472861) (lf 129749620490248) (lf 139101174472861) (lf 139101174472861)) (lf 62129856946257) (lf 3391869))) (node (node (node (lf 1188972292462395396) (lf 1026927928028200990) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906349229) (lf 720652914179440652) (lf 15906349229) (lf 15906349229)) (node (lf 1925315) (lf 78070694854670) (lf 1925315) (lf 1925315)) (lf 1139548161054703804)) (node (node (lf 84023517438318590189256710) (lf 1135006070465912884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751733905) (lf 98417028759584) (lf 106114751733905) (lf 106114751733905)) (node (lf 1576312651909808158) (lf 90164651655204) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3326241)) (node (node (lf 2214846479) (lf 1026907586123563038) (lf 2214846479) (lf 2214846479)) (node (lf 12416524441) (lf 135805524607056) (lf 12416524441) (lf 12416524441)) (lf 68727060930667) (lf 3178845)) (node (node (lf 55528894341157) (lf 6641611585233067819048) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 8781343810401557757964) (lf 4228341791) (lf 4228341791)) (lf 1007733) (lf 86871082819614)))) (node (node (node (node (lf 286727) (lf 131954482741360) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 9371810772940340330536) (lf 15503581351) (lf 15503581351)) (node (lf 35737953509409) (lf 846753700323491852) (lf 35737953509409) (lf 35737953509409)) (lf 8121131061)) (node (node (lf 918828892453707908) (lf 954870334661230632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 1062947927746248716) (lf 11879702695) (lf 11879702695)) (node (lf 1513271053890756686) (lf 846761397710192666) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 139654889996480)) (node (node (lf 10404224882845061103626) (lf 1135014321366990912) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568025198314593337380) (lf 135801497747504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13134604257418382426180) (lf 103359462277180) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522869)) (node (node (lf 1318945) (lf 1026926277821235264) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 84666958954504) (lf 33539064504349) (lf 33539064504349)) (lf 9298240007368015970476) (lf 3178861))) (node (node (node (lf 1597603) (lf 1035935126880305176) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1080959576134516782) (lf 12416524453) (lf 12416524453)) (node (lf 12953460897) (lf 693632412638461966) (lf 12953460897) (lf 12953460897)) (lf 974935)) (node (node (lf 97316511015053) (lf 954870334929666092) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 78073312182286) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 792721500045443104) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178765)) (node (node (lf 237595) (lf 1080987068958376032) (lf 237595) (lf 237595)) (node (lf 1564857) (lf 103362079621180) (lf 1564857) (lf 1564857)) (node (lf 16040911075) (lf 1071986461069115472) (lf 16040911075) (lf 16040911075)) (lf 3522881)) (node (node (lf 106113677910161) (lf 8264898035527627112476) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187741) (lf 96761721257992) (lf 106115557187741) (lf 106115557187741)) (lf 140203907735727) (lf 3539315))) (node (node (node (lf 4764803079) (lf 1026927927893983260) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 12013043720) (lf 33538124849165) (lf 33538124849165)) (node (lf 876623) (lf 792711604306575374) (lf 876623) (lf 876623)) (lf 2072701)) (node (node (lf 3557007385) (lf 1080971124630487086) (lf 3557007385) (lf 3557007385)) (node (lf 106114751783085) (lf 806234503990509600) (lf 106114751783085) (lf 106114751783085)) (node (lf 191323345518676) (lf 1062937480238071840) (lf 191323345518676) (lf 191323345518676)) (lf 3326229)) (node (node (lf 103914386186381) (lf 138551552344184) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 129750358917188) (lf 8120639541) (lf 8120639541)) (lf 7449960547) (lf 3293515)) (node (node (lf 11208532131) (lf 9297915704756752678942) (lf 11208532131) (lf 11208532131)) (node (lf 139100905906333) (lf 6051171644292049518604) (lf 139100905906333) (lf 139100905906333)) (lf 1657386792662171696) (lf 3383707))) (node (node (node (lf 106507) (lf 1135014319085289502) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 738667312688955404) (lf 130304007577765) (lf 130304007577765)) (node (lf 15839371404) (lf 6051252716781923729434) (lf 15839371404) (lf 15839371404)) (lf 14093884496544902529086)) (node (node (lf 10671546503) (lf 954870335869190202) (lf 10671546503) (lf 10671546503)) (node (lf 8855234388183685070992) (lf 1062937480976498720) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 794657) (lf 90165322760228) (lf 794657) (lf 794657)) (lf 3227941)) (node (node (lf 4228112411) (lf 837761899331797032) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 1112519965682810988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68726792478765) (lf 3293533)) (node (node (lf 88255274414894044227608580) (lf 6862999535715749363752) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 720652910756888588) (lf 8523341855) (lf 8523341855)) (lf 111830139851395718072385586) (lf 107213927612460)))) (node (node (node (node (lf 548883) (lf 138551552508028) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1134999473396580392) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238511067168) (lf 76970512121868) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 7852564533)) (node (node (lf 9961593105864873598986) (lf 1035935127954047016) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 806229005224329230) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 1062934181703090202) (lf 14698569875) (lf 14698569875)) (lf 3195139)) (node (node (lf 837756402579759250) (lf 1080980471888609364) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571364) (lf 96762392371248) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789605) (lf 1062952873400778812) (lf 15369789605) (lf 15369789605)) (lf 3473719)) (node (node (lf 53330676293663) (lf 1080989264559079524) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 792721498568917000) (lf 35738221977645) (lf 35738221977645)) (lf 62129856929895) (lf 3309933))) (node (node (node (lf 73733) (lf 1144021517937393688) (lf 73733) (lf 73733)) (node (lf 102266259734690) (lf 76969236594696) (lf 102266259734690) (lf 102266259734690)) (node (lf 581699) (lf 6936696425724523053070) (lf 581699) (lf 581699)) (lf 206716307161204)) (node (node (lf 96766755192972) (lf 1035935128222482476) (lf 96766755192972) (lf 96766755192972)) (node (lf 62125695688745) (lf 720660606197432346) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843415) (lf 846764695439769632) (lf 1843415) (lf 1843415)) (lf 3293453)) (node (node (lf 2214830093) (lf 1035953271707844708) (lf 2214830093) (lf 2214830093)) (node (lf 1564851) (lf 1062952874139287612) (lf 1564851) (lf 1564851)) (lf 15504023721) (lf 3227973)) (node (node (lf 123705863938193) (lf 6641602571436743295004) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021045) (lf 103359462211592) (lf 139100906021045) (lf 139100906021045)) (lf 140203773255855) (lf 3424633))) (node (node (node (lf 4764917767) (lf 1135014318951071772) (lf 4764917767) (lf 4764917767)) (node (lf 11879686309) (lf 12013142024) (lf 11879686309) (lf 11879686309)) (node (lf 1695949) (lf 846754799835119630) (lf 1695949) (lf 1695949)) (lf 8389500989)) (node (node (lf 10182836931263069306884) (lf 878304193998700596) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030849705) (lf 846764698862321696) (lf 132503030849705) (lf 132503030849705)) (node (lf 1567320846488993820) (lf 792723698934480932) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3195163)) (node (node (lf 103364630364300) (lf 774704907478728732) (lf 103364630364300) (lf 103364630364300)) (node (lf 3825541145) (lf 12013142086) (lf 3825541145) (lf 3825541145)) (lf 16846266603) (lf 3244369)) (node (node (lf 1859747) (lf 9371720695450234617886) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401632412) (lf 639588118269378572) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16175194349) (lf 107213926793227))) (node (node (node (lf 1206980094170578948) (lf 878296496611885096) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 792710508217499660) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 720660607472500762) (lf 7449747535) (lf 7449747535)) (lf 17114833137)) (node (node (lf 2214797335) (lf 1035935129162006586) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 806241101328810020) (lf 1466419) (lf 1466419)) (node (lf 6913040483) (lf 846773492338098224) (lf 6913040483) (lf 6913040483)) (lf 3408169)) (node (node (lf 88521357615247) (lf 783720902826508332) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107355) (lf 792710503452475400) (lf 12685107355) (lf 12685107355)) (lf 68726792429613) (lf 3277151)) (node (node (lf 125906229502117) (lf 810740299956912168) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 8781370831999322030092) (lf 17114341567) (lf 17114341567)) (lf 2056439) (lf 107214464483380)))) (node (node (node (node (lf 1204357) (lf 878296495538143256) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 8264952087519248678956) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575585) (lf 76971183226892) (lf 12953575585) (lf 12953575585)) (lf 16980549813)) (node (node (lf 96217938927759) (lf 107213658980392) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419407) (lf 846775145766289422) (lf 11745419407) (lf 11745419407)) (node (lf 696403) (lf 1071941381092147226) (lf 696403) (lf 696403)) (lf 3514795)) (node (node (lf 981886983952621714) (lf 1035945575126450262) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1098981675319574692) (lf 1062947930162167856) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443547813) (lf 129749620408388) (lf 16443547813) (lf 16443547813)) (lf 3522875)) (node (node (lf 53330676293657) (lf 6346391613663047041048) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 87966299193352) (lf 68723839311901) (lf 68723839311901)) (lf 62129856897071) (lf 3285391))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124066) (lf 98415820259336) (lf 128655344124066) (lf 128655344124066)) (node (lf 1859779) (lf 8707583856803861233678) (lf 1859779) (lf 1859779)) (lf 8523849851)) (node (node (lf 1204243) (lf 107213927415852) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 84666959159322) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843353) (lf 8781496943784004911136) (lf 1843353) (lf 1843353)) (lf 3244303)) (node (node (lf 2214830093) (lf 1144039662764933220) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 7986528324) (lf 1564823) (lf 1564823)) (lf 16175112361) (lf 3162439)) (node (node (lf 7084274890716363292816) (lf 8412490002516081475612) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138605) (lf 129749620391944) (lf 106115557138605) (lf 106115557138605)) (lf 9372026984762365821102) (lf 3539321))) (node (node (node (lf 91269532598407) (lf 878304192522305566) (lf 91269532598407) (lf 91269532598407)) (node (lf 12684992677) (lf 806222408020246540) (lf 12684992677) (lf 12684992677)) (node (lf 1695939) (lf 78070023749646) (lf 1695939) (lf 1695939)) (lf 16980549869)) (node (node (lf 10182981059645553180676) (lf 1026927929504596020) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 97318390276241) (lf 87968916733984) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510207007) (lf 846766894463025188) (lf 6510207007) (lf 6510207007)) (lf 3326235)) (node (node (lf 34636831121435) (lf 1026906486611935260) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622761) (lf 130853897093190) (lf 12416622761) (lf 12416622761)) (lf 1958123) (lf 3342675)) (node (node (lf 29140078370853) (lf 7084324435803647606824) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 6936669403027247153164) (lf 4362592303) (lf 4362592303)) (lf 1974509) (lf 107212585435160))) (node (node (node (lf 95118293082253) (lf 878300894658461736) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 98415686483980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 738675005847797786) (lf 5302181903) (lf 5302181903)) (lf 17114734785)) (node (node (lf 10330428900450345598984) (lf 1144021520219095098) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 98417297096740) (lf 417811) (lf 417811)) (node (lf 8634112179769926238370) (lf 1062946276330995760) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408175)) (node (node (lf 87421577519247) (lf 94567664648236) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845856923) (lf 76971182751752) (lf 16845856923) (lf 16845856923)) (lf 13429788191944845590572) (lf 3391845)) (node (node (lf 8412526037914533249156) (lf 8264979106917989695528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 738667310071709708) (lf 12819226783) (lf 12819226783)) (lf 1859795) (lf 116557896908867))))) (node (node (node (node (node (lf 548869) (lf 126456924602470) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 8265006128515753967656) (lf 6912598055) (lf 6912598055)) (node (lf 35738222010417) (lf 792710505600253964) (lf 35738222010417) (lf 35738222010417)) (lf 8389599349)) (node (node (lf 918820095555379332) (lf 864783491928686632) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 61026184060943) (lf 98415686582284) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271053890756686) (lf 792718202181648410) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16175079617)) (node (node (lf 10404098780955983101962) (lf 1080971125838446656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1482805) (lf 1062947929356861476) (lf 1482805) (lf 1482805)) (node (lf 64328745918533) (lf 1062946276331094064) (lf 64328745918533) (lf 64328745918533)) (lf 3326257)) (node (node (lf 855771900802187406) (lf 954862086713409588) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738222026781) (lf 78070694395912) (lf 35738222026781) (lf 35738222026781)) (lf 9298240007368016167116) (lf 3424615))) (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 7084360467899201519662) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 8781713105571002810380) (lf 106115288670369) (lf 106115288670369)) (lf 991351)) (node (node (lf 927837191354318991) (lf 878300894926897196) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131403384938639) (lf 98415820718094) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8707601881097975398432) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 2214830107) (lf 1026943873429831776) (lf 2214830107) (lf 2214830107)) (node (lf 516119) (lf 103366106071100) (lf 516119) (lf 516119)) (node (lf 61029808136231) (lf 129749620490310) (lf 61029808136231) (lf 61029808136231)) (lf 3375425)) (node (node (lf 88521357631633) (lf 6641584557038233780252) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899516968988) (lf 90165322481672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 110621361578709332567834702) (lf 3482023))) (node (node (node (lf 11074117765) (lf 954870333855924252) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 98418102239240) (lf 33538393350157) (lf 33538393350157)) (node (lf 12027736546106338197510) (lf 738668408912248846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114816699)) (node (node (lf 14161240211) (lf 878307492130979886) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 1062947928685772826) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510256157) (lf 87966299504672) (lf 6510256157) (lf 6510256157)) (lf 3195157)) (node (node (lf 4093878285) (lf 131954482544752) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 16576544836) (lf 1515577) (lf 1515577)) (lf 7449976939) (lf 3195211)) (node (node (lf 8265006124671490523280) (lf 8855446047466539712540) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103915996946589) (lf 130849266335752) (lf 103915996946589) (lf 103915996946589)) (lf 62129856946225) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 1035935127282958366) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 1112477078286237708) (lf 15906218125) (lf 15906218125)) (node (lf 1925339) (lf 1062927584633339918) (lf 1925339) (lf 1925339)) (lf 2089087)) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 135800424103968) (lf 132504104607889) (lf 132504104607889)) (node (lf 1576329145255313438) (lf 90165322743844) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3391779)) (node (node (lf 17044242358287) (lf 1080950781652107294) (lf 17044242358287) (lf 17044242358287)) (node (lf 864792845361676440) (lf 130853897093200) (lf 864792845361676440) (lf 864792845361676440)) (lf 62129722712109) (lf 3195229)) (node (node (lf 88253503491431971867082756) (lf 6862972514117985091624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 6051252709085342334988) (lf 8523341883) (lf 8523341883)) (lf 958547) (lf 107212988088350)))) (node (node (node (node (lf 548871) (lf 9664659467) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 8265096200508301541416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 846753700457709580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8389566565)) (node (node (lf 1171471) (lf 1008898681950724136) (lf 1171471) (lf 1171471)) (node (lf 12819243183) (lf 1071933684510515212) (lf 12819243183) (lf 12819243183)) (node (lf 184725470445649) (lf 8707709964190497603610) (lf 184725470445649) (lf 184725470445649)) (lf 139654084690112)) (node (node (lf 102815008792731) (lf 1144021520621748288) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 96761721282608) (lf 103916265447589) (lf 103916265447589)) (node (lf 13134604257418382426148) (lf 1062952873400762428) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359031)) (node (node (lf 35736342749213) (lf 1080969473349779520) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 84667093172232) (lf 68723570860085) (lf 68723570860085)) (lf 9298226494919463764140) (lf 3195245))) (node (node (node (lf 873787397950718084) (lf 1080971123154092056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589993) (lf 1035945570093285462) (lf 12416589993) (lf 12416589993)) (node (lf 7121298999747529801888) (lf 693632413309550606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2089207)) (node (node (lf 97317584773263) (lf 1008900880973979692) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941189365801) (lf 135799216144398) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134423) (lf 792721500716531744) (lf 14430134423) (lf 14430134423)) (lf 3195149)) (node (node (lf 33537051025421) (lf 123158389522528) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515687) (lf 135802303152188) (lf 1515687) (lf 1515687)) (lf 16040911015) (lf 3547567)) (node (node (lf 88521223381137) (lf 756690507358601244) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 96762392346632) (lf 139101174472891) (lf 139101174472891)) (lf 132507191861423) (lf 3252619))) (node (node (node (lf 1543626759) (lf 1035935127148740636) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 7986511880) (lf 59927477723173) (lf 59927477723173)) (node (lf 647179) (lf 792711604440793102) (lf 647179) (lf 647179)) (lf 8389615725)) (node (node (lf 5704491033) (lf 107214061633582) (lf 5704491033) (lf 5704491033)) (node (lf 97318524526737) (lf 1112479278651703328) (lf 97318524526737) (lf 97318524526737)) (node (lf 191321466372124) (lf 1071944679627030560) (lf 191321466372124) (lf 191321466372124)) (lf 3227927)) (node (node (lf 103914654638221) (lf 139651063988344) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 135805524607044) (lf 4362543145) (lf 4362543145)) (lf 8255299691) (lf 3342667)) (node (node (lf 1351843) (lf 6641602572536254922782) (lf 1351843) (lf 1351843)) (node (lf 7084401006900703232156) (lf 6493893502061884063756) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1657386792661942320) (lf 3441023))) (node (node (node (lf 122891) (lf 1144021518340046878) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 1112479277309526028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 6493974574551758274586) (lf 1695823) (lf 1695823)) (lf 17114816751)) (node (node (lf 14429708439) (lf 963877535123947578) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320592) (lf 1071944679626792992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510223393) (lf 1062939679261327396) (lf 6510223393) (lf 6510223393)) (lf 3260709)) (node (node (lf 2080563215) (lf 864783497096069160) (lf 2080563215) (lf 2080563215)) (node (lf 11585104750433446281242) (lf 639588113840177160) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 68727060930661) (lf 3342685)) (node (node (lf 99517413531813) (lf 7084360464600666636328) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 720652910891106316) (lf 12953575611) (lf 12953575611)) (lf 2023669) (lf 95667175669771)))) (node (node (node (node (lf 548899) (lf 139651064135806) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 9372080988917983051816) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806208974138999439392) (lf 76971183210508) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 7852433461)) (node (node (lf 81605370723245044522893318) (lf 1080971124227833896) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 806232303759261710) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 1071941381092048922) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227907)) (node (node (lf 981871590655615122) (lf 116561319755860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002857885867424759972) (lf 98418102501424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130307497681061) (lf 1062952873400860732) (lf 130307497681061) (lf 130307497681061)) (lf 3522871)) (node (node (lf 35736342732825) (lf 1144039659342381156) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 846764694902669320) (lf 35738221977629) (lf 35738221977629)) (lf 69826572574827) (lf 3342701))) (node (node (node (lf 2483101701) (lf 878288799225069596) (lf 2483101701) (lf 2483101701)) (node (lf 128654538801314) (lf 98415686025224) (lf 128654538801314) (lf 128654538801314)) (node (lf 680003) (lf 720654010268516366) (lf 680003) (lf 680003)) (lf 1693419988264583224)) (node (node (lf 792721505079378060) (lf 1080958476085461003) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 62126769446959) (lf 720660610760835098) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761433) (lf 846764695573987360) (lf 1761433) (lf 1761433)) (lf 3326221)) (node (node (lf 4093911069) (lf 1080989267981631588) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 1071960077420576828) (lf 1466535) (lf 1466535)) (lf 1974503) (lf 3260741)) (node (node (lf 123708011454621) (lf 7084324429206577840156) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 1062952873400696840) (lf 103916399599773) (lf 103916399599773)) (lf 9372026984762366017742) (lf 3449251))) (node (node (node (lf 4765048839) (lf 1144021518205829148) (lf 4765048839) (lf 4765048839)) (node (lf 12685025453) (lf 16576544776) (lf 12685025453) (lf 12685025453)) (node (lf 1679555) (lf 846754799969337358) (lf 1679555) (lf 1679555)) (lf 14020088513050675347516)) (node (node (lf 10182981046451145162756) (lf 878307492533633076) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783057) (lf 1112492472791433248) (lf 106114751783057) (lf 106114751783057)) (node (lf 8523620439) (lf 792723699068698660) (lf 8523620439) (lf 8523620439)) (lf 3244315)) (node (node (lf 103364831715468) (lf 810733704497758236) (lf 103364831715468) (lf 103364831715468)) (node (lf 8120639529) (lf 16576544838) (lf 8120639529) (lf 8120639529)) (lf 1941739) (lf 3260753)) (node (node (lf 1351717) (lf 8412526032412612132894) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 8707502790911056789516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507192107185) (lf 123158389325835))) (node (node (node (lf 1206988890263601156) (lf 878297596123529256) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884133) (lf 846775145632071692) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 720660608143589402) (lf 5436465167) (lf 5436465167)) (lf 17114833121)) (node (node (lf 1677910025) (lf 1080971125435793466) (lf 1677910025) (lf 1677910025)) (node (lf 434227) (lf 792723702357032996) (lf 434227) (lf 434227)) (node (lf 6778806307) (lf 8707709976285125509168) (lf 6778806307) (lf 6778806307)) (lf 3424553)) (node (node (lf 105014166282395) (lf 810742500590780460) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845873339) (lf 846753699786227720) (lf 16845873339) (lf 16845873339)) (lf 13429788193594314408036) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 9297969753449839362088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 6936714439023520940044) (lf 12819325103) (lf 12819325103)) (lf 2056419) (lf 102264245534731)))) (node (node (node (node (lf 1335429) (lf 878297595049787416) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 8412526040109193527340) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559225) (lf 1062926485121712140) (lf 12953559225) (lf 12953559225)) (lf 16443547861)) (node (node (lf 113811198713999) (lf 1135014319756378152) (lf 113811198713999) (lf 113811198713999)) (node (lf 16040452263) (lf 78069889392654) (lf 16040452263) (lf 16040452263)) (node (lf 7852433477) (lf 6493992592248802672672) (lf 7852433477) (lf 7852433477)) (lf 3547567)) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 1071955129416925232) (lf 516153) (lf 516153)) (node (lf 134706081079461) (lf 130849266253892) (lf 134706081079461) (lf 134706081079461)) (lf 3178813)) (node (node (lf 10625612834976808796184) (lf 6346436649659320827928) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810925) (lf 1062937480237678600) (lf 68723570810925) (lf 68723570810925)) (lf 69826572574767) (lf 3309935))) (node (node (node (lf 4630618117) (lf 878297595318222876) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 98416625664008) (lf 1417261) (lf 1417261)) (node (lf 1459212463387459588) (lf 8781370833098833657870) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389615675)) (node (node (lf 188435) (lf 1135001672419401772) (lf 188435) (lf 188435)) (node (lf 62126769446953) (lf 98416626008090) (lf 62126769446953) (lf 62126769446953)) (node (lf 123159665344664) (lf 87965628399648) (lf 123159665344664) (lf 123159665344664)) (lf 3260687)) (node (node (lf 4093911069) (lf 1080990367493259366) (lf 4093911069) (lf 4093911069)) (node (lf 2023615) (lf 16576462916) (lf 2023615) (lf 2023615)) (lf 1876137) (lf 3211591)) (node (node (lf 8264866511433774596240) (lf 9297933718055750565916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557138589) (lf 130849266237448) (lf 106115557138589) (lf 106115557138589)) (lf 9372026984762097385646) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 954870333990141982) (lf 22541666164743) (lf 22541666164743)) (node (lf 11611185293) (lf 806229005090111500) (lf 11611185293) (lf 11611185293)) (node (lf 1794255) (lf 78070694838286) (lf 1794255) (lf 1794255)) (lf 16980549821)) (node (node (lf 2080579607) (lf 1035935128759353396) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 135800424005664) (lf 132503030833321) (lf 132503030833321)) (node (lf 8523620383) (lf 846766894597242916) (lf 8523620383) (lf 8523620383)) (lf 3178785)) (node (node (lf 2214846491) (lf 1080949682140479516) (lf 2214846491) (lf 2214846491)) (node (lf 12416622745) (lf 129749620490291) (lf 12416622745) (lf 12416622745)) (lf 1925347) (lf 3359063)) (node (node (lf 24741763391493) (lf 7822194198753371848744) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362592287) (lf 693631312992616460) (lf 4362592287) (lf 4362592287)) (lf 16175177905) (lf 85771570872331))) (node (node (node (lf 112710479126669) (lf 837761893560287243) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 76973800456204) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 738675005982015514) (lf 909391) (lf 909391)) (lf 17114603713)) (node (node (lf 10805780631) (lf 954870336271843392) (lf 10805780631) (lf 10805780631)) (node (lf 1482931) (lf 90167939989540) (lf 1482931) (lf 1482931)) (node (lf 1876069) (lf 1071953475719954480) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 105014032031887) (lf 1135001673762045996) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 1062926485121237000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429788193594314358828) (lf 3457381)) (node (node (lf 8412526040113556504708) (lf 837761897721184296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 8707601870102859120652) (lf 17114325167) (lf 17114325167)) (lf 1859763) (lf 116561319952468))))))
set_option maxRecDepth 524288 in
private def p29871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2272bc6d30f7e1cc23b0c7b70ec139560e781fc9ca715842af86029ca3067c36fc6d30f7e1b7a727c2a51c491b9639286e48e431c842398e4d8caa349a725c40b0345392611e80250151391e1b4823c9c8b350c11e4e4386b610ba720c47308fe34a271fc4ff060e07fa71ec0c101a91c863908e3b88e612046324e398942134a71bc02b08d138d61b4823a9c5f075411e4837906e06b44224e2b808e38aa709c43d0c0538462ae8e069c130c2c1d34e0784be365a701c1cf046937a60a48e03010d303e500838313ed0d8e1b1842e8e4311cc6898721181e11cc2378de91c0e05d40958c989c0f047c05580a30046006c09980871932380e22c81169bd31c8460780ab08e638e46f4815902ea11bc227844d1a4e32642bd847f0f1a34a43df86d31c5e04226f4c473181e1c8471c80ab089e11346938e07178215ec200878d0f221e4c3df87af0f3a1b4c364876b09a213a40e181c5029203cc64c80c1006a042c1c180d4981f37a468a8c0f049600ec7014de988e638246938c1d1c262f02695c0251c151c862398d1308e61c8409b8cc68e4311cc6f4872102b234aa707c01d023534ae2058e39089a349c2bd8d2b0f1d1c866f4840b08e61c84703ce39178211bc2268d271c6e15ea6f4c473198d3086233823c983f11bc710472188e6344c71a8e09089e11346f4840b0e420564610857b183e01e469586ae9843102c3c787c10dc230840cf4d2b8f821b8427681a29843113c3ca87770d6a01e407c8b7a8e433824237844d1c0e1f0438182c704fe02a40128d2b1c12113c3c987950f3a1ddc39086b500f22dec23f8e0f184134ae2bd847f1c2234aa70dc047039e386a71cc2491a4d38de3c787930f821e743818721058e0b241d1827f04320da4054802519da097c11a4e35828204dc5f74e338f3a1c82704c249048e307a6f4c44f1c1237a45f74e318e4a1ada717c3691c5b0a942ae823d004a02926e0c44f1b8138ae12f808c9c53176433785bc8dc71e743714df98aba08f46fc82389c4f1f043b34e258aba16f2711c0ab1c430a940534c219a56384c6104e1f8036028a70ec55d08d1386e12f81f69c330a9470bc55d1b2d385609f84d09c2700cc7014e119a2a11bc60f8e070f821c0c163827f015200945e180331aca1ad43bb8723028e383e1d18e0d86d2382e2ae823c9c1311346648cb7049215ea703c6af0f1e11342bd8bc3183e38160198d649c0711346f74e01815e37fe14d80a49bfb00cc0324dfb8246375c0608dba8db31e7436c4df9839e09f26fbc1cf062207f26fac1cf0479196e32d865f0c0537ce12e8df1839e07ea6f7cde31ac937ae32a8dea9bdb17643484deb84a6051c2bd8de99a9201e26f3c57b1ba21db220ec41d08560d126f2c305060600ba6f1cd490af537866ea8d409bbf0a940544ddd854a0292382c7770e09376e3b784ce9b7300fc6dc4dd988d602326ebc06d007604d403a4dd582f205ec1a24d2f840a34ba6e9c03b00f635242bc4dd18eee1e526e7c63d0c52167c3364dcd85fe0d7c18c46b98d721efc351474f8e9e114a6e5c7330ea537266b28dc7891236be35b87250eb51a9e3d786a68f9736bc3e54dc58f821e3a1b6c2f906d91f363e687ca9b8705ac0834dc18182041a6dfcdb71ac936f635d87338f821cca6ddc1071a9a1ab26dcc075087e36de35b87250e7536d63a087af0d7936ce3158d2e8e171edc38547198f9a1c626d8c5130c05124607184910959061e313834d030d35661ff85ba8e1b087c1948d590de51a7e34f870c87830bfc1e0835b0c3a0c626d7c7cd0f6136b61ab8da38c4e368a6d5cda104411be63d386f89b531cac3dac7b70f69369e07e8da58d3a1eea18ec2ff0639368e11086371b431be43d387b88e130bfc1ad8318867b0d5c31382f70c1a07740c3c637061a1c243d9418383060cf40c34d9f825a2f6a3c4c7c10dc11cb634f872c8e1f1e9c3c447098f8e1c22350c6a10e1e0ca237bc7b70ded1e0e3e687828f4b1e9c3d246d18c420c6a34ec69d0da13676180862f0c8e180a18bc2ff062d0c6e17f831a9b3718fc1b5c2f906d51d7e3e6875e9b33155c6cbc1cf046d36566ca80d6841f07341074d958e6e1b2e3ce86ca862b0bfc18a4d93935627bc1c689fa9b230d4c1a689ee9b1f186c3324d8d882a362e1948d590e4d3626214841b0689361e13c846b008e02226c2c7910e6b1ebc39a4d8386521bfc3db87129b0309ac0444d7f807a090c6b28d7d858a1abc3e087029af70a4c2dd46999aca1ac434c8735088135e62688d778d6635d63ce876a9ae710cc28584409ae310cc2858045088135be2a884689adb099c2c54d6b808a10cc22081eb1ad31ce4378c7770de10dce1b981770229359e1438d5e9a8f00f46a38d6580da01da6b1c0451ac3086402680649abf01bc049473d8f7e1cf26aec6eb0f821a926adc5c70af135663e6870e9aaf09fc2e182ec9aab03e40d04d5380a6024a6a8c6ad1a9f1efc35c4d4d8f7e1b4a6a5c6d50f821aea6a4c7950eee1ad26a3c1e90ddb1ac43d786ec86470c8c19384109a8b18c410583449a870fec323837e9a8312140544d3f8776055a69ec3df032a105269dc62f0b66083610685309a731674103828a9a6f13d42874d3585ba01f413e4d33845e089c1a24a2f8c5618b45174d3186920e0c2074d2f89ea14a231ac6270c69) (ReplayFast.packedGroup 6 0x33d2184c1430d6635d418484d30942343274fc01f046d0c2601d8d170d621cd418485690882343272cc16f0e2d124e24e84a90186124a1a3c4011cb20182184cd170ca6193c74f8cf504961ab46a786b51ba238c4039806d16522cb42bc874f0872003c21b80911abe1d743a28281050a1dc421c843316522cb40b786cf068e14440eb830904fa0c544524e9f9cf6050c27986ad1a9e2ed47278d1300961acc6ba86ad0e7a3a7c26884d908893a7e326842d1bd93a7638986ba9d371e7c2d44e979a9a3a5c08346e78dce1f3a74ccd4d02163a5e00a86e89d2b03040854e938096018a2d3c6670b4d39ee68c8e7b1a253a462f6871d06d539ee68b8e7b1d1f050c5da8e8d806601d273dc4350a8e01b435b4e5f851a0d12727cbb50f2b012c048452d8496381228ac23f04a21e5467044fd8a2a14b427e4e49815e0a6c24280a69c53012c6fdc16b0121374e0258d5e9b87118411b4dbb8d5e36e601d8d649a6335940008d5e8397072c1944d2f8a8e0a1c6af800f0dd11f1e1438d528f8b05ac3bb87c1801602423dfc547050e16aa3dbc4331a191ebe2e1823f04a2092c6708cf5085a08ac175827f0522316403a8bb500961ab46a78d5e8f5b0da43d5c4851c911c36019870c8f5301b46dc47a780e237ea3cec06d1ba51a6601f86988f3300ec6dd46e188e21b823bfc47109151df61248e7a830f18340c3467184aa1e72316c4850ce1156e2ad8e28892318b4248477780e2370a336c62b1a5d14ae315852a8a5318ac294443f886610fa221c4330885110621984408c73189c31c46378c4e18da256c62d095918a6314866c889310d4224436f85f20dba086c0710219042e038810a821301c40844447886a111a083c071020d02560378094861b0bdc186409780de025a048c06f0121111621a84448e5f0f6c698407580da01d203cc06d00f101ee036807a8e4b1214727471d8e5e1c7237dc72f0df51b9e3db86e68d371c9434d46dd8e4a1b72366c7250d991b0e39286c28e271f0438940198f820062375c7c10dd5072e3d381ca8ee31e9c3bf475d8f8e1ea234ac7c70d291d363e387c48e971f1c3be47238eee1c8a072c7af01c91a5e3d786968e831ebc3a046e98f7e1ba2349c7bf0d251d263df87988e8f1efc3b845ed8f5a17b23a2c7ab0bd9124e3ae849288a71d2c22947158e92114a389c74708a51c463a684528dd31d1422943298e2a0ca2373c71306511b3e388832883971ba40e546958dce072a072c6cf01c9006634a80188d371a6c00c46978d2e0062349c6930031354e23e806f1aa5373e1f58dce9b230d5c6c846738c5e19ca24bc43b092d0c6617f8318841b18c410645318c6214c227ec43d09f912c631984b0936f12144db4d9984c23662517c627145d1e76057829102ea029c2308d968d6f1adc392874e8eeb1e743ba4dbb80da04a40608dbb00f5393612a8d969c8b1ccc3524e2d84aa07ea6ffc5e30d1d1e7e3bb879e9a8703cc25f4b57847e2d5a60fc25516af0a440e782351b2e11842b0837f014d2756242829b0b75274e2428dfe8127014c03784350d4a1aec39f806300ca0244049844501c20fa4101870c939f191411d41bf80de1a9435d8063012203cc0ac81be8dc301b437049b38a8e16aa4aec50b12b91c366fe806306aa1c3237fc3290e261edc37f828a934711046c285788f2b073c2be46e180661b82355c7250d551b8624587530d5e01d22bec55d052608da26ec65509a108060268dfc80ef01dc100844f88f2344a100c72108e2172c68a40778e4211cc72085c308de1b8403b847916aa08040ba8e2c8403390460f80779c9a1b8439084731c82397c2e182ad08de02ac23c8b55183a01dc04e81a702ea06b46a18c991bea26ca03bc44d08f2349c0558c1d089e2f0401980770d6a1ddc3ca857d09fe1adc392876f0e462d5c5aa846f1c8a051c26884d309b613741008df504fa0a941bd836901520e9400d805b00b20c1c72a899d845a0d12100c9d3134627540d7866f133a1994068861d139d07e6100801f03f139362398e4c936f016c15380a4936704bc4db82b7136539165aa8e448dc311e43704e2d9a8638b23b3c6190cc91b862398e4d198e13b409f84d10ece1f043708e8c82fb05f41a24e8d998e102c5e080f90349393623c8e4c9c8b11bc7224d439a86393a720c4791c813a2e3bb83690e460e8a744c27f05811c5e194872f0e2d1b563e086d49d0f097c70c4e85808e07f2717c361085d157e2af8e2e9d070d1402d829d01513a060d287898f121d9a73fce7f17d6049c5ee4e7f827a04c46384e7b849639ea73ec6a50d5f1f043574e7b847e091470c8bf69cf303e40314e778602350a225c04308961284269843f0ed71dac3ce87369ceb19542bd46718ce20aa42de437f86020fe41bf4e45854a15747224e71827e39c2739c2a51a8139c60a3813317b539be43a88ab0566228a736c64d074539ae180837e8da71b4c06b87bf0d8939a62b086028e4311e43904e6784be39960e7823a8f0f1edc3c34e638aba08e2383c7250e0d397e1248e5e9cc303cc06b4df584fa0a942ae8df48f531ea42f64e49854a15747244e5f847e090470c8cee9c8b02a42de80251c89397601384688e431c842398d129cb7389c3a9478f8f1e1f043a946c78d4a01ae3e086c680d301ac00080689cb303cc0e246c98f5e)) (q (ReplayFast.packedGroup 6 0x3434219808302ea3234038815908a61b64280c0c1025a041a1a3c64906fd03b604181591a2e2ed43ca86bb0e66343401c80ed1ae63382076cd17010605641848c11068e2ed43ca86bb00de343421987130a8e34642a281a716562cbc023825f1c56073c7338d9708ae0fe413f829f0a020d14075c0eb01da00ba1a3c08302b20c246088b57068e2ed22fecd4f01210d1e6868d170bfa08fc12c825f19ea33843ca82190a16268c1a345fd9a1a00e4025808b010a116c00f8047046e338413f850b012e14566de844081ef1b6435f809081070c2460885150106115407b8e2318b103de1848c110a2a2d5c0e58cf51a1a345c02180f70bfa1ebc12f8ce10a16110439d86ab1cc22ed241dc61f094917f607b812d191a2d5c041845902320dec08b80c5005200741848c110a2a116c6868d1716562cbc040823704fe0a7c1a28bb50a03010c0258d5f0d761ccc22084ff0a16338411681fa81ef34341848c1116ae020c07b8bb51a2e15ac250804308b611642198347010220ec4dc8c8d022e0464063837d094a363c30f89bf0ad226f21a3cd1712aa097c670834712b9072e05882591d7a007c04240f7976a3434250804316ae01bc041845b08b210cc68b8b29165a012c2fe8cf51d6a323408b80bd0e261d3c37486bb0d9a1a6c3988d5f01ae1104142828101ee03ec2858501039517f65ab85150612304475e801f0bf92d5e68683091822345c08f8149191a03045ab87770942010c36b8d4d0e6a1d9475bc4411d4b15a4269456b8942010c2b6856b09a61dac2204b57823e0c246088149191a03040378ea516ad256e72b84409077012c75845fd9a1a00e403784331a2e0c2460880b1010a09ac670850b1d7211021a3c4a112b6187c25285fd0a41020e28a830918223adc5da806f0a2a34342198d170612304401c804b068e007c0238ce10942142c22187390e621cdc39d87050de21ba46ba86ab01063af467a821900c203cc75f824510753afe27984d30aca15b4164840103813af612c857c8107012c2ae811f0292020c7588c8c9d7717642dd4347861230441a38087016233d47158ce11a1a345c285803908821cec3558e619ac6344a1a3c04b1a1a00e403785150aba10cc68b83091822047c0a48c8d1d6208fc03e825904be33d4670850b043211041a3873b04fe398275cc6e90e613ade62c84851c453ad603787130e9e1aec7308eb384fe357a758c0c100de3abc13f8d5f0d761b5400c8e95039238d2757c237047207241b486970dae042a747ce671b2e09fc1b48d5f1a96042a1a3c0350096357c36086bd0e0a1a9c27983470581398606086dd0d363a54723c1c91c8d268e01c86bb0dd61ccc0f680d3088520ee06681ec8f6f391422045158612304468b8d190f6e316405585150b8e33d47478d191a2e14542e38cf5085a1edc62c8309182202ac7578d191a2e14542e38cf5085a1edc62c8309182202ac68984350a8e0524646807101821d3c3668d0d09e6010c2508e61038914563db8c59061230440558d13086a345c68c85470a2a1ebc11f8d0d1076000c4d1483b861230443db8c590156145468687af047e344c21a8d171a32151c374878d0af2142c12f8ce08a2b0c246088d13086a345c68c85470a2a3ac46868eb3000620ec4d1c25f19c2142c4d14eb39a2e34642a387b718b20c2460880ab1a2610d428a8eb11a1a1ba43c685790a163384754c0471d513ac61848c111a2610d468b8d190a8e052464680710dd21cc46868ea78086387e250843e8a2b0c2460887b718b202ac68b8d190a8e08fc68685150116021422a8e1e8a2b0c246088149191a01c428a47b79a2e34641848c110f6e171c67a80b11d1e3a9a757c4f303853ab63b284ce9d4f345c03785471a1a10cc02184a10dd21cc43b284410ade134a3dbcd190f6e33d468b85471a1a10cc7538bb49d5715e46c284409d53097c0424ea780de3a742284ea58dba1dda747c2590f5d1ede68b85470612304405887b71a2e01bc2a38d0d08663a3c751c6e90f193a3e1848c110162345c2bc850b19c239ee2168e4f8bc609ac11582f29bf310b40e247b780de0c24608823f1a1a1ebc28ac0430a291ebe08f808b010a116400e8117025a323228ac4331a2e128437487310eca11042ba84d289fb10cc3a744518096359a184c44f06121ab47474309861205646a78e4f18b205d46fc8c8c86130c242e18d1700da14543d78451090a2ed470286ad0e7a1edc3748545054a35042dd80491d49114668b83090a2a11446dc41d183a213f2228cc590f5e345c18486ad0d6638c46a7873d1aea39ec0a185650a96152422884d109a62ed46e98ea31c9d3a967528d129d47012c2c98b29165a344c26c8449040e14a424984a31d431d743c247af8612345c28a8db91a2e3a8c68c4515976a00cc0a187ae8613113c68b830918b21454750815902ea32340988df90d5a01e228ac24b0a2a33d26fcc1311a2e01cc0368d4d1d2e04242a383691a320a9470584851bf200947004ea18612316468b8ea119ea092c6dc8d170612316403686ad0e7a3a8c68c87b70dd215141528d410092344c24285d90b763a9629184469d47151c73dc06d1cf53a860368e491a3214546dc85471cf738c45abcd13086a1d3a28ac0af04a233843388b568613120468b8e7b0a2a0c246dc47d38e3a1f4a28ac24b0a2a) (ReplayFast.packedGroup 6 0x3f6e2ab823a9fb31dac2694fd78dba1dba7eac76b099d3f4e6d7848c9fa300cc0258dd3012237f403183e901be0abc101870c9f9f1d442444fcd88b611641ba8fcb82363f26014823a9f8f00ec0a180749f8b01342224fc39b9610fa7e0c03f00e93ade219803f0942050c03a86ad0d621acc37487351aea3ada2c8c6090c6916262c4845b0b213efe06f819301f93ef61f586289f77006c01281fe9f7315747264e6b87de39aa7dbc63d0c5136966d286369f6b18743228e6b065a0fdc6cc83169f670f842084fb187be10426e6c3cb1b993ebe3058f8c86ff043c1bf4fad87be3eae1a986371f5336a42084fa789e612fa226c44d0eaa122a7d2c5cb0efd3e8e23b848b1ef2357a7d0c5510b193a76037816b1d3a02427cfc0b101153e7601e82511ac93e6e2eb84850b753e6615280b89f2f13ac2444c1f8ce2307a7cacf710efd3dbe09e8f6f1eed3e4e2a2864d0b193e46374878d0af536060238d809dbb176c76e4f8f88ce162a6c4c0591b113e3631b8da9081d39e601a8e789f1736bc7bb4f8980663e1e09e80749f0b3dd42444f83820203fc1a24f818bfa1a8a7bfc42d038d3df621682f29ef717f43a84f798d861d6a7bbc4f109113dd6355875a9ee70134608c03318213dc63a087549edf36bc03a4f6d8eb2122a7b5cdaf1ac934660608d189ea3353c3804515807211f428a87949de318847a84e9b8aba3bc2388ce9b0e2107a622087390e761bc435581e91ed300340324f5d80723d727b3c4ff0c9a163a7b2c6451cd53a8e1228ea29abb35740f449df88d6277a751c5471d463cda7b1cd6903d13d7e05682591ebd3d8635580649ebf0a4404480a508b6009411b4f5d9ac6142c3db4f5b801601827acc7170f793d5e022850b08853d56029847d01213d4e38c836a9ea307d418b4f4f850e02526b3c4651ccd344e2418d669a1b0d3431b4cb989423a9c39b8bb59aea3cb2041cd0d010632e45da8f491a253d3639b873b0d961aac7a5cf4b01ad3d26021804d1e913d2e00580628d3f1a7c1864f499cf23d1e7228ea69e8b1d3432b4f4384e6022278fc16509da3c7a7a0cd7508a51b4e36985009e7f3cb47868f3d8d861dba6e0c035009639e435286a30daa353c6e04f3b82b61e5279cc25901193cde2858d5a9a8f13fc6a34f2789423cb26adc5471ab53ab679384ed1a9a3ab279ac47f0dd13cce77d807a9e631b343b74f2f80ea1ab46a682a981823c9a153c2a705520d12796c4ed099d3cae148823c86531dc41944f298e3a17b2793c15f020d304609a8c109e4b11e4223417f8a62150a0bec17f02f9304660880749e471b7c0d04f2182b603dc0834f1f9e1a068478ec6e30d7d3c6e3568d4f1e1b12047864dc182b637040484f198aae096c2ef858a9e2f014c23e8f0c9e2b014c23e815b02463c4e0488d5100e93c3e78780749c5b073c7164f0f8d5a353c786c1650121338677d807498b31abc6eb4c118d621a9c73c453d846e08ec10483f70555020e29e8c11010611ac62c8c110106099c608808308d62ed46868f0f003e33842ab823704fe3c3435d873308823c4627f8ec89e1f020c29e8c111e1311ac7844f0d9dd22ed2785c46b04f2011c0464f0984ce023262ccc590156099c0454ce181063044235853d006200dc046827919c13c1e23580b104e6022a782c6c90dad3c0e1218d649e030a3411b4eff890205ac04a4efd8c8a0dfa6eec4851bb938062428e009df736dc22045558aaa154c3014ef98c420c7277bc0c102521dda77ac1f703f6147c18c4ef3888e09fc29185ba9de30a9411e4eef89fe1102776c25b0b153bae22886b900c137ee2408dfa9dd312046e94ee78486086467accf5040136d62238db51aa53b967028ee39cfa37f2770c55704b608da3d4c4330f513b7e26086029dbb02bc724829b136e05ec0bc8dd51a66109c1784edb854a366276cc4f5040a14a43098eb18f0a1d2c2874e1f886a1ea2608cd13086a30443d48d0c99eb39f470247a9828612843d44c8d8e661a9c594cb291c09277e13380888a7b32340418bb51c3e11ac0a48eb10156361c670855704ce0224686801f094208dc11d8291054239ac67a85f90be2191410c84a50b1e163429e89de9d632ed470f81490106047c62c82671d613b5e27986909dab1ab403d4ed389e63b46348868f0c8619ca767c3fb0c8e19ca6d8c5191b611d1628787710e893b3622a84610b153b2e38783289d9317742c54ec7814601641a24e238aa2175c2c54c8d9c3e052464680c100e2047c5da8e2319c2343425081db1a253ac668684330106155c01a8c8d009612047584ec59cd61914730c5df0b19076e01a8e61087e076c39b86cb01b5114624184509d870304760c6bb0daa1dda75fc6d908a53ad627f858a9cc310cc026869b0e7610fa711ce1f02923234060823f023e020c6c380ab18b2012c2ab84811d1d268e2a889a29c3f3044686811f007e01d435887351c3d35ce1488d989a331d3c36e81069a2f0d7418c4b578e762cbe7188074965b111421f8b2b8e7a1cc2594c03f040226f60f084409373177c28d858a934717542c5495d84fe36624adc3f71cd51ebe39f86af00e9113e39e86a28613256c28040ed808e09ac0424083889e0c246088d17010603b462c817501561ebc2a285471a32121415280a5004a08f473b87250a6e17023d7c0ed18b2))) (q (q (ReplayFast.packedGroup 6 0x353c35587551abe019415a848a8227044c1a34f639ec61102852c165090213b485250e388ee3dda7b0c48101213ace75982368fa73d8439d45bf87ce19041b587d30c5116e62df84610b7116d60588d868b6316c42da84689f730a4c7dc4e7f8c1e438a738ce711cfd43a6103859d1b65439e30490e586ae18da871c5750c7e0e4432b50e186b240e286fc7191b3543763d285cca1b70d3c7c6c60d1f1943663038636a1af080c10f50d58e5a1042869c61d062d3bfe38c836c8bfb17f474646ed9ef23bfa0f5c6ed03d53eae3038faa9d3f11f474f50d18c461c22867c6610b1943360078d5ea197200c0174de982ea05246f480870046115405150a5a14a1392864c6c30ef1431e09e807880ff01fc5de50c5858a0d3c16350c39a1e091c60c50c1a08e1432781c03d1e0542fe12e81f8a17b086412182c8a16b05d40a58375022901fe03f8c191f8e1abc3a985c3216941be120906ea17709fc70850b788a20a1c859407f9a4201fc63085e319fa170c84187511a9e114485b50b982563b0e7618e29890238a285bc5d91a4942ce7a882c4a157098c045503f808e40fa849c263011940f60b586bb07ab1b5428040bd89e2123203fc07f207a325203fc5e319fa0f5466180bd023e01fc27485c3029a343c07c840b034a1b8c3ab90b4a07b0f5466180bd00fe13a42e190b50eb61b940af90b29377011c13a808887ab02ac8498047207a02f468e8149192a424c08f85c308b63484855877e817b02f466180ab1d52424a05ec07f09d2170c84990b50ea61d6c03586d50dca42dc6aa8047011a11642f18cfd09d2056409c89bb1a1e00d407c81a508021a041eb83d5060e0da406a8e95017a045c64a49bb89d226ea85bc25f212540fe13a808c889f113c73c407fa126097c2e1903f0156330c85a875b0dca3484278807f2126011c2f18cfd011a047c859815f192a053468789bb81f2102c0d24081809a39e203fd03f0156330c69085e319fa01fc04084f1027226ec07c90b9057242da85cccc309e2170c0d286e3217142de01a85c3213e34726aac1391aa940fe84980470b8640fc22a845b1a42097c7038ea9053a0a840e78e67023e0da485b8159021e325408486d921731d5c84150b796962d3c0518059068a08b429d81faa07f40fc84950b5a106348284fc04d213d424e84990b4a13f427c3bf50b5a16a33a21afc35f062942d601b85e319fa08642e18d21091e1d543538065009a3472859c11f1aa9316662c8752a16315742e050af86f608d2856c0cb003142ae3a986d51d2a42a61b48e669cb7396c26850a784b225526e1c2591b850586027816101213e067c08062a14b1de43618090a14705ec699498986162622850c4770096122c84fcf7500c942763bf8f750401426e08e80290469426614390979afa01e284ac6af1f8d424e2758d20a123053c1378084818b03140b98116a11f0d7418a4e8f84be3a3a846c2632117053c042508984ba365a28fc2770aae419228bc51f0a2e180a843cfd31f8d4216239848ca10711cc2454f8f88b23e3a840c6550a8e378a83fc2050a5713d4295507d82ca409283dc4750b8a123283cc375047138de26183791c6d41de1308e649ebf11d424547458a8e153c3a24ef38a3611ac13c89a29d3f014c6a7873d1de6357a6e1c0ad05223a7c044801b003e370c0524e9f8522115422d8e9f1ebd41d61898602a0e7096423585570112007c762c23704760a3c762507188d609ec045506f88160b22836c127020d41ae09f84ed09b941a63c78578a0cf00e421f4ea189ea152c7508db2a0cb073c1ba823aa0c7013422350618496359282fc43f0ed6133282ec51b0b112cbe2688b2f0edd416e3308588a0b3407c0c45057807601d46d7877ea0ab1f143564d43894e350a829c30b048226d27c2cf8500c5414611581f8a09f087c6d086369cab395413e504d83ba33a2825c7570911412616b82369b8f371c03a50478e961eca822c1e103c60e9a71bce370235410e23a85c909153d661ed8f589fc711f47f1504188ee122281fc047207b097c044503b849a01ea81cc60b0c6d40960258f8100c9042e060803b204a042a81bc30b15e940d68118c08a067342c1248cf8a06300e43db902f8072018a816c03f1ac940ae23b8d5ea0532a640258a44a04f0a7c15183448f8b35346a784810f893d4e36c87569b4b17547d040fd9b4a03f26b4cf530f6107b62208d6903d9338601f8ce0a04b1b64359807a99a7094c1288cd2a047408c67b824d19b5408e123824319c540861208bfea03f0ff41fc8e0aa03b05ac62f501b88ee122a80ccdcb091534363068d0ca02f1ed43d147c38e321f0a6dfc03f1b7e10fa80ac6310c5e16da809c04b00c940462338459011a007c11d500f80963e8a34cc4330d3140367228d629b7b36f46a94f6d858e1c843828f6ca01713642445009818204ac76050079a9e354a760cec11dfd2d6e5588d5316b5401600e801b01e1400e2a384750dd140062e5848c9fff159437445fd809617f43564ffd82963f327fdc24b0b8e15ea6bbc1431f8e35dc2674ff99eee3fde3a98ff58e663a9a7f9c4730e253fc602984469fdf3f447024dc1824237027f6c123049601e27f5c03f1f0d3fa66ba84d49bc7378c03d4fe785223f9621082ee9fc7014c2224fe19d2a036c1c784d29fbf19542694fdd84ce) (ReplayFast.packedGroup 6 0x1eac70c825d1bc10c3e5f1846d03a212143d58e1d06fa0dec2608603068a089428e8df6841f470c8cf8c23180e2df4242810717c605d46ef410788f23d8c5fe8039054a01c45458a87086635040ac817b02f206b40d58225041e0d9c183830f01061df4060812b020e1b6c36b86d9039e382c391873508a60da41d28569088116b62d685b30a853f5e8f68fd70a01463e2e2918ea3c701c42a391e2a3df47bc7535101803600740558175029244028f7c7371aea47b6250812d099d47ae3988ea6a11709d484551e9849219542bf51e78ea643fa8f2c01b1bb945fe24c917ea3c73ae46b851df8caa04cc268517f894e03cc7d34de19cee45fa3a2cf83083a07022a6c54d0e89083e1078de087af0f5c11983d2a3ab188418c519fa38647548cf4e3d9c1e321a092c12501f20c2c71e51d5a3aa32e465751d5a3aa32e466691df23b947862a38f34a3bf33342198ea70e721cc46e88e87199e151c2e3847f1cea45dc0418e0f18ed39460af8e51055147767b18ca4a3b746cc22051d988661ba2854c5452151475e2a3847b0dd13da62a3847b0e253d8e01c8d710a16091410c873b1ec61aac7b447ad82b21eb27a6c03901f23a9c25081391e99475665c8b9ca3a7092432a8f90a33f470c8cf51d1844a150a8e7d0631d771214291855d054a3aea8e6c75521fd472e13f85b8a3933a9c25081391fd33fa439b51c782be139a76cc04d08e200e43a987510eaa1ccc39e86a720ce11048318ed900c9471629191c0a3873fdc87f51c18bb2150a8dfce0f18fd453624282a50e4a453405451bd8616079a8ddc45b1c0d46c68d8909ea34701348d151b980e2400a8dbcff721f946d612486550a8e15ea8d9c4ff1be146c61088df1808e097c6f851af8a8a381a70ac6551c2946b67fb9042a357032c3494eb189ea3ac429451a1809a468487e51a9a1ce469e38787b8889b172c22651a58eba1e1433651a38efe46863aa86a71cf142c6242862f0c620a94858519f99722fc28cec3c703f926760ac9168890f26742434d1980e234628cdc50b1ec50fce1f983c3085d463e285918e9d57011428582451d55466617f830303f903d62e4880c81cb368431c40bf817e015407a84ab01c9465e0738344a32b097470c51938cce26ca8c8cecf047911366b880450a16091439a844d1d55463e2a38eaaa31b00a40fb518b8ea242128c4c3ff07e21a3273ac2491ce938365d38f37178d0436706810c9f23151c2e38f90a30f383c04151859a9a0aa2751c4331d4545f60e7917c9c13102c704518380e202f44ced0030ea10896112899ca30302f474b8750a2ff1764392517d86ea097411a420f8a5e083a8bdc6d5055145e625084ce89cb057c272501180e21d3c36e82a89f9b45e41644de7a0d619546f34e0f84c60dd40a68fcd2022383c04651799b8a1c0a793c1391e4d45de03886e8a2eb142c1228578a2e70dd40c24789827e13b483587891c950a5e14b80a707e60bba8b8c1f907820bca8b7c2ff060607fa851c26d0bbe146c115914303f20bfc851516d828e32f27eac4a11faa3a9a6dbc07b1b6e10fa8b5c0af052e05ec05051699d4e395c28050a3815e3b348518295052e3b1c213c427045e0bca851c0af014a029c17680592145441e8838ea6a2cf00fc8b2cf6b09153bb62ab8eeca2c711d42388ccaa2c304f4796512f88aa44ba8afc47b1f8945761548b90a2b711cc37451598bbe41728abc15f021145562ab82910471454e2ab829120f1454618283010235453e20084f3038145360ac866709cd3b7e2618edea29704a403a495b8476256c11b508589de42127e4c5571f91452601481149fa73f4c03a5147804200b40fb51458c420c5a763cdd51d8d450e31885429f37155c7cd8661084616248a0c53505d544fe8778750a27b11046e5cdcb21fd44ee1d2913989fe19342c451379b5e02f27b1c0451ec5420612990809d3b120474e4faf86a63eba790c1271e410c2602183089d3301c474c4e9780e23a5a86dc2bf21b534c623b8d30a0fb120483e513588e23dda085c12902153eb63038fac9d5b049c7564493886a124a3dfc5c70f7d37ae0368deaa267182431b4cd38496334a60fc0af183d3e6e14d8f9a937309b44dc469585f61a52898c0430881061e17b81869bd302ac6f45091816242427f8c47d1fe1419612e90649f6b0ed47da50d1825a3a5283bc3bf21a137362ab90768ab318746e641d18ab20742897c4610b1944b6894848aa2570c640fc51299b961102893c3f1055544962e385a89f930dd47e48114a247167c273512185260bba88fc29320f135666ac85b6a23b05dc20c81c2a23700fc77d8fc6a23317742c651178d5e44563a99082a22711dc219806f05fa0bec025803909161a6c3ad5111809a40ba887c47120c53cde1228f36997304e465c437382960dca1b8c25706e20a3c11a510d86e208e2885c76f1c623f1a884c27f012d441e6db8db8a20b02f46d790c6a20700b411b5101822e117c05140699cfa01a287fc4731f2d43f62398f76a1f7012c7864e138876384a154c1210551376e05689d28d9b13c401c84a101f204e46ed86ab0d9a3d2a834d0690efd43e601b90f78432427a87ad0bb1aa543ce23a85c5091543c62ae85db1af543be21a84790dd143b62678473209735d482550eb8aae08da4ccc0f913310d1e398873b0e6a)) (q (ReplayFast.packedGroup 6 0x2fe20f5c141061607ac03d478f8f1e15e271cce391ae1463e022918ea45b0a44770522b88fe4042914c6cb0ddd445e1489116837b05d40de5227a28a434c2c452258da20f42911c257046d42be14790ae8f83056c3e0906c965309b459451d988e212228b8c0c702352ca62ef822b0a3645c48ac456b88e200fc03687530ea21d5435787330d4e2ca42b58441087e4764309849b0a99488609887c4a43f273c4ad52158bbe485216fc5df05bd487612d858c85bf09c482d42d585be0b5411b521b807e48666b286af0ea61ab439e8d4f240a410290bcd4f0e7a481290ac4ff1dd9484e27f87b6a423056c836520f8cb2180a906c211085a0baa905c2112025355e025901308ee406c6af82111aad48262ef8ecca40f084417551cb8a46472a902cfe309b23d52901ca991aa62c0a8ffc42905d509a613491fea4030bfc18181f6a3ff108c8d54d7b8aba35ea8fec5db05260bb28fdcd5323c709fc8f151f99aa616747f851f7860e0e928facd3305d947ce1498e0a9c4b0a4c712457d8afa00946a051f18e7a1ab28f1c5e323c547be2f18542a3cb04a474651e388460baa777c7331ddd039e0738102837b052c0de51d786020c0c11e51ab8456178c179504f86ae413a700ce01004a0a6c8588edd0602382a174c0af183e108414882e895972b245658344a33f1204374519b8e6e1b2c06e517f9aea134a146c3b50475088e111828d05d145de0a080829f03012c7c0515f8c5e16e288bc25705d1440612a823aa16b13fc71650a98c5e1a3a845c47722c90a26241804b0d5a1ac46a786a70122357c1448062a10313fc88d501985de0a3c7684fff8a8e17142bd45798a8e17142bc4fc39dbe04727b5cfc309153cde0a390808e1b13cc755428981be0fa4144870c9db309541754ed5885a3aae34786911cd3190c1ff86728abf08f42af8e689c73171423a90189c43171423a9164813304a404c8ed480d308640348f029c3b13b42684e1984fe35fa706d1d70d5937de279868e9bd312847ef4de1a356018a6efc47922ed35f62a390ee991b32346eb454f8a9e1ba2646c6b31aea3c9a562cfff09a1289630c8520933b1f2c3144739a22e3c0a388cd7d20c11b6e62c9084861f0c3c24546699ed61dfa2f6c523221d15ae3a98755191a3b622adc175165511be6b2844b8d5e479a20ecf83038101de3d48076861f3fcc3a9420f8492195423f8f9082f3011c845410d9e0a036a083d1011bd1026623f917680ef470c8cf80990156041c0bc8077021a006c02391010146320464384851ae2142c1228c9d0e7237446ad410d80ee041c8cf80990156470c6f48c87083a0c3a03bd19f013202ac0bc8107238610cc03b801b008e028c2378485021a45a48f78ea709b21ce43988dd10e7a45dc70685471f8a34a203bc071233e02640558107238610cc20e820f089642340418077026619541248f9119e235c439b8d751c71112e2198cd91a1234046b891d70e61083e20e810500e2467c04c80ab020e470c8458083026619540e7825f0112116c8b491ef041e08ec4ad84df0ad63b3c3228a24883b467c04c80ab02f212147104179820e467c04c80ab238605d44ce8c8702f2006c0238c811ae21ce46e88f371bba32720bcc175015605e4187cc9d0a8e171c7558c8121160c3a0bcc17515862b140bc817b015612144db8f83054a15746ee908d09e6107401281c7047a156c1bf420f88663a9c0a2844b1d7104362198cd91a1211fc8f14107a33e026405591c3020e006c8808bc51936083c0ac80a3090a0434696420fa386467c04c8107220245a464d4107a386467c04c80ab1bd2326c0838d27041e34b45e2803908f603040968ea7094217b439b8cef0d96036c185908d010517b603884331d4e1cc46a686e90ad342a4868410d821a349a107cde919360a940558d27014e12145e28d2d021b47bc8b48ea709b21b6a083d1c3233e02646f4899d193502668e1919f1846301c04c810704fe04341078c250a8e171c7558bfd16fa17b46ef420f854a041a086c10704fe05d45f1810d184a17b45be410d820e02748f24107803600740868d4101520284612845f020e37da086c15902ea45a45f1410796fa041c612810d1839041e5be8107183902668e18c071846467c5be8099184a15a413f85ed17c6083c01190b5061d083e8e1919f1846301c5be8099184a151c2e38eab17fa37842b4827f0bda2f8c0ba80a308c2083c83280828bdb11fc2e3854700722a14544843300e245dc38a87130e221a8c3988c1d0e821e6c2938525087e1104026915f1366126428384a7095212ac33586690bda3e9c38b80f3043a019a6fbcbe3022e052c1874de1a386308c6038099184a151c2e38eab17fa467c5be8c1d0ad202740868ddf97c60c3c595d06506ea1df60a5846702311b6e595915e8ad3470c6118c07233e307404c8c250a8e171c7558bfd0ad22f8c8be830e8ad304345be430f8106083e2e385471d4e361473a410d88f601342a38039086601c48bb8f690d461cc439f8063087e45fc8af4099854a470c04c919f1846301c5be8ddd004a1214053815902ea2f8c1078bfd1ae2091410c919b0e62004c6a6810c841f026424280a71bba0094013855d1c1608dc12e811308da387204cd1c31846301c5be8a8b150e3d8c5fe8c1d041e009c02c805b01320c3c7b18bfd020a) (ReplayFast.packedGroup 6 0x2ec4c740b792d61b3415682ff016e26144c68a3f00f229ac52e81e31aa63d441604a3f8d6a1ab438287231a9e0b04822920282771b34931840b0606155c180823d04fe29046e682ad066a0cac2178acd12d60bfc5418b03027601e435a8705058e0b042e4821116ba0a9405b898b147e16144c64acd847e2902550c26514830c0c1808fda933f1774348499991c20e0c47b496d88e23fe24b5c96b04c625b24b5c96b12db1b34156899f132125ae3668c21133229041568335065610bc19b8231047e099c599896b04322b3457e8b07081601dc2e58a992052263c7d185d9050e2c224b5c30105fe25ac4b6838315412cce5918b33089a2be2520c2ad066a0cac2178337046217fc2f982ff148229145248241081625e451f898b131a161429049999ace099c3668c21055a02e46b3807d00ee26626f2c39713d9359e36682ad0172267e565899e93330ce41958103066e0ab41188adb15fa293410c8998933f0cac19b86cd055a3084118833900ee2b6c5a58afd149a091410c810301f2267a610c0471ace379492c825f1841496636682ad066a0cac92e842f1b0e49c456d8b4b1646102c1249258a4e3361c36682ad00ee49a612f89909acf0c046b3525d808e0c0c17f827503fe493629f81f6a0db022422d8e6698431b3415683030602308282ac14d03113f762e5909e933304e44cc4991866e0cd41818301046a08ec2ae82aa93170c0417f898513160e3c4c84ebf94b608645844dc194a608645814c21846a026c05c4ad19a9e1d4405e4acb86060c047ee4aa186020bfc4ee8d9300fa25ba51fc96f03c62612366cad124ba498c93486cd156228fc52e8ac5153243f43a987331ae22a82562c26b008e3afa51fc7a915411b363668dd7147e1b340919054957f062408f8f1b00f128fe3668477066e0cd41958339157e2b1c51f91f3159617149264abf8d9a11dc0378189023e375c35686b30d5e353c6ba8753157e3c3400784f1158a02f255fd0fb14b11b3693884770d9a2afc029804b14a52afe6a7830306020c140488d5f02b209fc610811c8d9b370483686cd24e2353c23b8303060228fc0258d5f04fe054c13782348d9b062451f86cd157d49c63a890e2a0db370452f92650312047c278906d0d7e1b8c0d080f9146d41b67aa8a829b83056c23b806f1b82048406084f11e4241b400786d91a9a1d5c229876524e202f2939ce2708ee01bc2788127017a1c4c938c56509a149be23b815b0f2a353c3a886bb1c4e012c03784f1024e3c8405e84d1002a15943894dc19b822962936c75120f547ce181830123e549ae04a918b9a9e462a934d26115a1499e6a78d4d0f8149960b28a5c83130cd419c8301060a062408a5263a3862b6a50fc5630bfe17cc17f81d70616093c2858521143d4986181830104b63f6a92fc27f1c154976568925d24be370c531525f8f522b6a3b0c7cf0ec212b292ecad121fe1d4c3aa86af0d4e375c92e8dc31cf20134541525d9972293292dc29b090a15442eb85ba9b8f00ec6e34ad195a232e458551cd8d4e473292cc25f12f1495e13d8dd8a4ab0304790525380fa055a928ca470b92296a8c0c12723010026004800f2005493e2008ed0a49b44dc7c4524b89fe15da370c6210c051b6e92585c50dc2493436d8b78a49b171484287531c4e3c9a370d24b0b8a11d409486cd0dc23052925c12924910c46188851d03f1492660e87a91a35491e7ff8dd10eb21dfa710c0331c41490e8dc8750a483146c2a981cd83f607340bf50698a8e41a2736c4011cd9466e1288e20a0d31714834515389fe148c7c5c21123dd3afe11592009cfb3afc8ab4c118f6618d2094cdc3025230445be8bf11e92305a608c7a91cfa375c3568c11233604a46904e7d825233020edc03300c639f46dc4129a48204a45bc915317da04a60ed81288dc313c484341db88f63e2c6eb41299732076c60880331986171471082530dc232d4094829122fa31ca608cd7303b730440ed9243194a2e9c7b98bfca4871ea45b991a117cd076e92181daa48b01343a987510eaa1ccc39e86a70882443c03284ff0a4608442a152439822490623d8ea724771cd43aa8f96976b01345da5153809a39e423d9152a33701b46be4c1198222e8c6508f7317f13046917847b182201340ed8f4317da03e403191538d4e1d547bb4f4388963f1a608cbbb17322de46eb86af0ea643f25dac5c51cf23dd47af41db9b86076a4dac46b1e85076e91d89b5176a0134608919b04e23d245f8806d0942050c88381db22a6030463b519b8106466c5f8824d220d466e041804501f204dc18584a123363a9a5dacb9d178a2df409a84a1176a09c4250804522aa454c1b48b910182434408586d70d921cd406d81e522612ed65be8b9d026a020c81d8bb50d6530466668c11184548ee6e18bbb19823dcc60b4e4584e2454a4dac9b51c8a1ea491d4e459c8a1ea46e18bfc9c8b370c920804d1ae2391473c52418a162df41288698a47f0a44706c25720f126d67068cc0933743bc356435f93360d7c4da4e0d9b86339c21a8c1700da094470690c6a47b0d5c10f523b9b862fc2373c61d06390ba612a82e888131024373523988be04728aac25b22a940ee01e903a8ef31b743bc523784b60bb291ac8a703c622ca06ac041026e0c2c06a523383c6061a918c25304a23372917c03b0082)))) (q (q (q (ReplayFast.packedGroup 6 0x36d20dfcbb719ee00e421980b1020e052462d80ed00de11dc0258ce3037e13a42448de18ea61d443aa87330d4e419c220806503b237820dfcbb7020e316c0258477029233dc0588039037e1ccc25090669ddf11dc0258f7b091136d65db80f91b86316c23b81651f0134562de85b704fe148c6da4cf799ee020c03b8c5b1a2a012c01c908b221e3bbc3a987510eaa1ccc6a786a7088210fc81587c71ac6184c1408eb09ddf00e4845910f0a4611dc7e284890efe13642e18795204a1aec1088eef0a85422e02587430e821aac361875500ca40ac15a877e9aa33c346a88f88a10b12040378d4f0dd2003c7864f23855213bc09080f91e4541162a3847f22491f063a987c10ea140be01b821900c9408e133858ea03711047fdc76b09a13fe605680769fdb13c401a80f91ea13f76108873323b53f6e2458f751d253ebe21685e31dad3a1674f91ea852f274c02c829b0bb60a5c8fa49bd80721a9c39a89bd2025357601b8d5d202536262428e84936f274c4db8d889f2b13fc6b64f85a43e163a7b0c2191fb93d462388f848623097c1888602893710d401c843f0882358c24d849f0a9a1d3a7a7c5471ff53c7e7838ebf829241ca74dc3691b993a166ee855d054a00940138469014e044c7054e65839e487a72ec4831e9d385612b911e9bf309747324ded82862a9a6f4c143212d37068ce81fa99a7334c8114d679ace01fa6ddc3f7047535e61fe82aa9aef0f847d74d6784a2092c66a4b57807e2d5c2214d4180fe300c1228bf89a6342cc6af4c5982723c7a610c16b0a02352c7aa4bdd81823ab25b5c1451bd12d7601a8de096b701dc05a4b33815e04a2568c5c915a11f0636a8d4f0f812c9e35d873f0ea62c9a144c6ad1a9e11441444b27a3f2406a58ec14f21552c1e2a385c71ce92c0e1b490d095e3022400f895a95d713c42e580bd0ea6389c70a4ac984f619846d24ac78b9211d42464973936201f44b94ab1806601ea553cd7900f12a5e0c88fb0952b18ac27a91a4951b44bc2de4a49825a2f72247c5c91a263de42474a458c820daa4b8c04b1ec125be4b8896f056e25a2507c0b7168527ce7ca910e930f09fc237c3030602095411a4115807a11ba034c069022a261c5658a7c930f0454566811500d22a5c57e8db90d621a9c5268b3b040208644c349c3890a39746a04987a4c22c2a034c11524c201a22f6c1491e0d01a6180811500d237344c3803906560cdc11885c30bfe17b429889c30a8613fc220873b1c6227cc55349c38bfe0cdc29880390b8617245848b5d1ac6484c2a145ed930e17cc30084a5016e13cc19583370462180419c84b1097e03cc2f68a95094213ac50745ed809a444481886a309fe1cf42f691c0930f02dc3008339148e291492884f3138637b421284b114920c2c2f9860105fe129425f84a10372261a4e1c5f30c020bfc33084a514921ea4250814504820c2c51b8987143601f44e14a838eb23d7a4f9cacd1ac901a60218115060201a46e68acb148227cc11f91650cd211d45ae4a59829e41c2529d0431ef21142034c043022a01a45298acb032a29cc1808a5d1b9a428410c8a6a94a72b2c51b49f3946e29cc54190f714d501a61808dcd007e2b342e9916508e20cac19b823105fe294c5888b03152a27cc6df80d100d1045608a8a58947f3fd435d4115969604543d48a8c822b28fc58e81151b862ac24b5c30105fe09bc4b54115816e28fc58e80b1169611dc02581150e621cec39a8d4f0d561d54048902f0912056407984e91bf104560258477147e2c7405b8ac5160e2d2c01c906708822b240488159022a05ac563411586020c140a481149593012c037803908661af4353902f202607640658696947f2d2c01c830305fe0ab403b8ab108ee012c51f8d5f0d761af439986a70882404c27f821104323a145834a3f84fe0a1c51f4abf8a8a475a553cacb14e52a5e1808dcc952b3704588496b88420f3a366c301060a05d40a58114831313ac6bb40b78d9a0ab405b818900ee2d2c366896b04962a546dd8752952b1b342e5908292d71b3415680b7031201dc4b58a7c832b0c0c1808e9a831325ac36683030602065413f818914ba0a1c7058a90831302dc3668aa7152e2ac41258abf0ea61abc03c8fed023e062454a4abf8d9a02dc5538ab10b96421454b4aa7832a09fc05b86cd06060c041438a3f0b96092c7058af1154e35947f68001157e2b22553c477226d28fe18183011c162daa0cac0b712d61b341568991047e06545468aeb16b61aec35790c6832b1b341568991047e172c51f8195152e298e7d18001211506562778a630d9a0ab44c8823f0b9628fc0ca848d08e22a9a531cc59147d065623b8a631a62025435a86af0e0a1d4c16381950919298e35d86c11a9e1abc382875100f20b1c0cd848c947f1b342e5896b14c6297423b926524d502de55080b6931b19cc344498b890a02ec053413b8072491205bd26312d61b3418183011b9a155c11e827f016e29dc57c8f030d5a1abc6a7875309e204ec24685c9166e0a9454e8d53164d04ee23b8475153a0a9459b40b7a4c604dc366926308160ab419a832b085e25ac05b80bb131502de09d86cd24c6102c1818557060208f413f8a411b9a0ab419a832b085e2b3432685850b0602dc152898d00f21ad438282c70582172475f498d92d61b341568a910b92) (ReplayFast.packedGroup 6 0x21ec44088991b36282a44cc67d148a366c50b48818e361ed46868a090d0628244d78a150d0e1324508487b85fe27bc4d386830d0e27dc26489f08e4f02dc0c6830105fe1c9c4f683db13ea0d4c20888798e561ed431c4727816e063403485c3069221e41ed84110e561c9c3da87191a1a21ec326857b1132226c43fd15b0f1921ee6cd8a1490f302dc0c68301135221e45008301016e132427989fc90f30d2433a89b087cf17642e1830105fe2d9c2ee8b610a8e0f9c200887f110206344d589ad01060f4c33a857b0f1a21e41a4887b1363280c4ff8f4b1f6521ee1a483db08221cac3da8d0d1132226c79a487985fe21e443d8f34935b0c0417f89ad070e37924d6c30105fe269c1c189a893572d842fd85f31356020c3328c0e9357047c0a789ac910321fc1f385d90bba2d9c2e18ae5081626ac44049ad950e00ec6f149ab823e2d842a3857b0f2635d470e48818106100418082ff07a61a042768139135921fe1f385d90bba2d844d5928f060221fc57284f313fa0f6c4d8487f88020c0417f864d251e020c1e9811f16ce151c202840d0c9e194c23f89dd0e360dac4f6888110fe27fc73e8f35030e2b0c3568041029a01ec54349dd88fe020c17f870b0f6a18e444c889b13ea3cd418686ad2022010403d8ac31c1e2a1a4d8c30105fe27f44f88a110c7e35a468649ab87ce100432685d90bf60cd427484db8ce61a321f3c4db07ce020c2f9860106020bfc4d589ef13f6282468687b1202e283433d8a07098a129450249ab884a1a1c572813913560f0c27689e0935713b44d643e781060c0417f89ab084a19f43418ae5142e28044fb89e3142a19041f383c31a1a26c43d881211dfd26ae041830105fe27744f789fb141628241e686751a1a26ac50687b1025a19041f38efe89b717745b085d90caa2d9c4e68887141622143408675140e283426d8f90939b0e0419a832b06020bfc33e86830d0e10bc50b8a0113ee284c1c689b10352137c4e6529186020bfc4f7838f13f5303e18082ff181e4a3e18082ff07120e644f65199808e4662946c44d205340a47d18a98a4bf353c92f902aa517293453e8b43167600cc3345289809611dc6b884410ae21bce2458fa31fb6427c3a8820306aa353c10f80910de64a1e1f480df0d414a160259030a50710ec252528188ae16342904dab9a1e0d5c6d5527f8c1618d2546c5511519367e0a18d9ea4fb04b45ef4d9f8272367a7edc4771fb549ee0b58fd6a4f317742c45277901a1fcc15a87e8a4eb1ed431b5273909a00ba938c59f1f7949b61579250a4d713b42758caea4cb11ac2c3526382ce04fc0998c78a0db011c836525d828a020a92cc83f040620e2524c143028a2922928c203209d380e5fa812917dd095612a8e02a48b368491e4911899613244884ad7a47a181c6d0863494f32b5c533813f14f12b5e09e814715ad0a5602d8295014139ae3228e6aa427483c67f85c519f5483e2e585c71a4548162dd8ece891f13ac24750c3a18609241258c0ca407167475849c58caa051425089c4a247082404e8d789ef704c47bd44cd89d6128475387310e6e1cd48778d750eaa13346e3c56521051dce2388dc6817b059423b84f10d761d4c3b98095224602f28fac1391e7d476e2258e8ca34b020c8e18cf29e37014c78d8dd698b3120462c45958b2a418a8cecff723b13bee01c8efb1c093456029847d1a29462e00f8ebca2ff11dc0ad8f210122005435d8d4f0ea249ca8acc1651cb9402e23b87310e6a353c39e87551eaa402c7f14e638526398a6c6c1ef1b1944de1c08656a0db097c83645138bba144a892c2090555447e31181fe8d370bec17e869a9adf12146b751018c1a34347a2cf450f6515562ab82388a27144c2aa865d0a321622289c58b0b1a1464289920ea1fb00dc03050f79c4e134286cd17f0f253fee7fd8d70a18f17c42fb85208b9f173c31b50b38b26083219dc33b065a08c24b9c65512e53dee238803f1ef6452a855cf551ef247623d7c0330f5e3fc2845d00324d940f60298f22a02f1c645224ef79dee352c7144fc98286371a7c0c0ab14b236223c7c78f20f53d460268f509ef73dec6e34eb780da120475b4f7ba42e1ab23e1c0290239173e80b85ce86db18fc32b87c306d936361ae90d2882718ac1a782051b190c7e20b831f08253db60dd842e8abf0df42af4f4b9b5234324f3c3dd07b6279a791d0fd1ef23c32760d18b1e193abe2e4909e9ac300dc6b04ddf82be3c8a54bc351152d15f6152857c8447095411143f3886a377a0b1c1a907e502fe0b180be9d4309947e447bf89061efa4b5c14f12d529161f38a44959311ac5644e93839e440270ac55d1c2936d613691589a1f0d5c86c4ae5816e2b925b0c06916c1024e23e809299ef158c7b64c8f80e23aba283c5071d41316e01a8f4a82cf059c041449b88f6126a62cc16501f23e02609c0f918b12ede060812d1d812cd62788b318096059478686bf0dc63552568c66f0b6d1b3e81e8e2889ef10b476b416782ce343a0dfc47115a21f1a0b4d1cd00c9059e0b387a91825059e0df8c8f00e22edc01c8433166a2cc42758cbb0ea61d443aa87331a9e33dc353844118b63a4c809804b1dde40ac1aa820302d2059c06086cf003213dc0ec869499ef2edc6e18cf699c71aec39f9204997711cc24441bf976e06fc65d8cf70072)) (q (ReplayFast.packedGroup 6 0xa3c16c83390b1921fe44086af10fd22160a18e8c9103479c63b487f80e6367c746487b9f7231b2439c655165d21c6037919e8e030d4c0c7c18f1f6118061a9819b1f5240e22ffc29100ed17ee1fe919688df06d492943e5821e02740c1433987763d92182c6551ffd0c0e17a830105fe0c0c21083e503022d0c52682f5060625ac53e8143006619343ce430383020c0c2fd85f3164619940c08303169619545a18a4d05ea05141828a7d1d1a094c35a8dd11ffe21fa182c18105ea0bfc38080b113122bf20c0c18110e20bd2181d26105e908d62a384830e9d0606237887308de1804041887b15ca158c17a85ff0be60cd4181833906020bfc380826f0a422c142858305158622046e18235155606040ad896513ae0b4c0ee89ca91030bd41378ae514aa0cac19c810301f22682182c301060a41540a68ff902361164045487b85ea25ac43d460188de0bd43008701160a096450f4701958a0bd2300c87308df0bd43d4860108de02dc17a8ac512d647cc12c8b09143e2cda300c2f5110218046e1888105ea02dc3d481a9110a29ac8c7823f1fce1c02442c2f5079e22062e282f50f52220452e8a37009638e47d1898714d522062e282f506060c045628259046a09fc71c902890ff47cc5a8487b968621ce3d48a8690e349845b0479d89d62cba394c04b1aa11c9e25c86908e17012c609446fa3e62a421e7c29108dd0bd658b80690ac60bd454d807716150bd60478b17148e2c44034870b15ea28cc17a8b0b079e00e490d80930e664a22385c3030602291c58b80690ac61c2c58580771ae22a6c398804b24bd1c2e58b80690e1608fc58f918f16151c2e52087268353178c394870b035208fc393c72716151ca60d4823f14821ca42f181a9047e2d84122899100ee2bf2394c1a9047e29040d4872904962d82394c5410bc606a411f830305fe07dc0238a7d0e4f01dc4c8470b959a06a2380c70104a2094c57c470194d6093c53b43e787ce3ffa300c0ad015e1b6c57243e79ba22a0a1f2c25707a106a62f181a8879f49a4539430d850e120c69841a98a8206a2161cd4f0012344a0d4c5d9061a0b0c0d485c3079e0f9452d8a3d050e01a45318a3724d24a3452643e584320f945848ab308ee2d448b3926915210f9610c80691c4243cc3a987511b8a353c2bc845109fe29748cc8a9887c713d43c2874b0a210f3e2ec830d00d2158c16181a90b8601dc1e78a4d04322bf21e7c0690ac601dc5a883cf233213fc8348b3a879f01a42b1807725150c3616181a90bb20c045b38a5504322c145a1830d1b9a01da186ca551556114435d86af1c0a49a454342c38b8617640d48b1700d2158c16183810bf617cc300830d0cca2c2c25289c4861b170c2ec81a9162e0b0c58f838100d2158c05b85fb0be60bfc32a86651ffe1e343cb8e311b7229cc0a48ab92372239445f825f206d0b0e58f8b1700d2151c05b818d14660bd48d284250586047c0a7814b14e62ae46dc879d0076042c3568de32372183c31f8439086e1d7439487b3063e439c48442c3963e2c5c034830105fe0f3a0d4c5d90b860c0417f81a9163e2c5c05b806905864694212830d079f0f4c1e7864d1ffe1e5c71882631b7229ca186d1a500d2151c05b818d14660bd408f814f029629cc55c8db90f3a00ec08586ad1bc646e4307863f087210dc443875d0e520c7a161c1a9162e01a42b185fb0be60e04332865507c906a62ec85c30bf617cc17f83e7016e01a42b183e3061a0e041618665181e0f94948867d0d0e06a418589f913e2137c4e443e5981e273450542c38702047c03485630bf617cc19b833505862c245a8807705560f9454880470cca25cc90043e5957e1c02161c11f00d2151c38083e50702158c2fd85f30cca303c16187031b8a39d21f2c3810ac617ec2f9832b06060c0413f828723ae08d423083e504be01f43328a99014e303c32a816314151c0603480790d6a3744382857b251e0b221f2ca5d00ee29f2186c11f00d202dc181830107ca0c3413f8701029e1c2c3938871046a09745354871823e01e439cc6af0ea6410a393c2ff15222c243ce84ff217d1c2e05b830d0e02053c1f2870b0e722a42385c0b7029e11d4143870b14ba13ac843470b88ea075c05b814f00d2158c2f9860100ee29f491784a500da3c0c8438def0d5a131444590028e0301a42b18b37050e2a7403b8b22861b047c0348563066e0cd41868b37164601dc1558a9d13b242644b4807d14ed0c3638080690ac602dc0c68337066a0c0417f814f084a0c3415580770e1609745a8887310e20f4423a864d1f211c2e6f48a6a861b0c0417f89e913b2279c4f28349079a10444f5872b0c221c2c18647018e0235fc03480b7166e29dc23a8149157601c47518b228e0335fc1f2811f016e053c0a584251522297c23a8071016e063403482c50e061c046e287131d2e15ec4438fad11350f9603480b706060c042a28547166e053c6fc823d1522386458443e380d217642e1830306020f941f185450a8e2cdc6fc823d04762c2413f82631afe2a421f2c30105fe26b46c989cd07ca0e3c1c989a687cb0c0417f89ed074226a21f1c3010e4e0f8c4fd89a90d061a1c50084c913f90f8e39380690b8621ec440887f11320f8c1f282c30e06371436a857b0c7e14041b7487f8b861934341857b110e221443f48998e4e) (ReplayFast.packedGroup 6 0x22ac1c588d6958b0e141c188a69587115c01080890786021a55fd1a90cd91236278848c9577273c7094ab9857622aa55bc7f507061fe255ac7fb102a0e643fa4285842a087401c83470882014c23b85cb1f4a444c4f98fa30ea218ac33682851a9e1e2c72c87949567004c0f34a9d903a20f406688a68ebf2434473838311f51bfe09580430ebd03ee42288eb0726243206fc04d00723a9c398873b1a9e1cf43558d531eaa3fc4032806307d2037c10280fb0dfd2a6e0968be28f87155c1ba82650f8608ea54cc14b02ea3a82548c37504ca3f2a541cf1d1c9529f601c913c94ef1f1c7bc904294e727143a94a6b89e606e425f4a67a392299a531c4a114b9297e88584d294bb3f6489847118b8e092c186828700021c422fdc3650bf5296e1a69132949b36a45094a478606060456d4a4587e20b5c1b1c1b906c525be20085c3057e25ba51bc145146d28f63228664864f181c7d58637064e369a51bc13902862faa519c2072405269e1df870885a30b444d34a1f857e103a50bd0df0f6121e609384108ecf16143b3448786a618e21fcc475090d043e08783f906711eee1e48d8c8d3b34343dd869d033a0d3417b83df01be21e47df4a1583620d8a16dc36105b610ba509c3dd081d28461ad83bd085d28361a984151b5244ca505c2af21ad282613180b4940f0d648994a059032210406888469043034c0678820909b20e442081e31099280e3158207250d28063da8d0c93ff01147b547c188ee01bc27880bd1fe616642cb80952192139a246c4770f8212324fec5510ba616da376c6ed21051d5e2758473053612143ab84e702b202a4024844713f73dc487f47578eea1d5a2fdc2090bf527e6132858c81df03bc25849f7a0c236bc80049f59a9e34ba4f8c25d1c2d27be21286611dad27b62e5806893d7175c7d049e98cc249e243dc25f039e21ec6f849e787de0fc470549e586b60d840fe49e3876608ea4f0c4a50a3a447a4eec465087a10ec22e851d0a662b4430149d98cb2197470949d7828a3f7a0f4c03903d1273619d8e2e8227099c2ab8485054a43ac11c8025005a02a4089846892cb099c23585570b1e011c7858dcd039e37c41dd89648ec302ac52c475f8182128475387310e6e35343658d751fc117ae2c6858b0c9a13fc80d45e784060ad491e45e5840e16946d944ad895a1ec431b85e50bce1d8431444ad8f9a1d7c31485eb095921e631388790d421ec431c4879842a21e420a49cb88ee02447bc90e293931cd43aa873b0d561cc46a78d56899f128421984cf0eca1da437487350a8a3ad489849c59c4e1c4c7c984d09377337c66e89bb010626f68058ea69377370c62149b189d643b23abc75721fd26be1258d5b0f1a1e5c6a78e311a26000483049ad848a4692443c2450432221a1a3c04b08ee00e41a349ab8ea243fa4d4d21f0b1911a62ab846b08d1269e1b082090461268666180431d4e33341568cc300ee30f423b873b0e6a1aac3aa848b0576404c5cf4991947e11424c4c27f176d261e03b8cc292e7434472b913092bf257c1258cc91c3e330a4b5c6ad1a9a3a522b0c56106ee37e24afc24312be420428d8ca092d31f143b2495f847e49e4123866112d125664af82bd12b125a63d48cb492cb07fc1ae889b8c3a0c6243dcd1703fd126e639887b18de126c4b28c6d048a31e444d824118e211ac2ab823f18ee25a48758555003e3c2475383bb0e6a16343aa85d3208631ea4b4c27f10f631bc24d896518da2e2c4b48c29054a46b463d4969809626f435e902a92cb2e2c44d849b047e21ec63788e518f2259422d8e0718ee31cc13f85cb00ee403c6144965913621ec637849b047e239463c824918e226ec639890980ee02e2472c5571b9a36642358f0b0a360fdc19c858e91372f6c3d48c728f6f00e43db90129133099c875449b893631ca445d0431d62443a24dc89b111631d45c5889917b621ec6378cf5042a00e46b28e310d5a1cf435886a70e6a36fc22086130072110443d8c6f00da013455a8ab709363ac4792489b91322f6c43d8c6f171600e46b286af0ea6226c63a489990f622646148077111631b463a8b8b007221ec637851b1de631ec63b85c9236122664458c6d18ea2e2c01c804d11321af46a786a70ea2019410888e518f2146c6f848e598ea21ec637889b9f4a31da44cc87b18de354c3e3827f1c2231ea445cc7718ea31cc43d8c6f171647346b148878b8e42da39cc7391e0521ee43d8b8a8acb1594877487b90f631ca440d0a11f46122c7ed821304361d446a7809110ff0fa406f86fe90f721fc5ed887b1b8630a214bc485052d21ee4408c7918ee012c4438fa32056171435d8c7b0e6635c443d488798ee220463c887f17b60ab455a8ab7110e13fc2858c6d045637c2443c477009600e422090310e621cec39a8d4f0d561d54048901321e60fa406f820306aa1bfa440c87f17b6221c4408c6c910f21fc5ed827318ee370c614804b111640ac13f90eb110e007c6ec488b90fe2f6c23580390d761ccc90a8440910f155c443887f17b609cc23590eb0aaa07242ef8eed0b1a13fc1dd8d6b061631c2443c87f17b609cc2358c770072155c6e18c29009611dc4408c6d137a1af43aa902b091609fc2e190eb0aaa3bb42c6801f09fe3ce422083390e760fbc355920b05d522062ab827308d6361c7158dcd1b32))) (q (q (ReplayFast.packedGroup 6 0x840fe846508ae161c16589f90416336a503c89f0ade225a4fcc0a30e3b1fa43fa81e31009082e77f881483e31fa440682bf0ff5028e2a088150146082c0f8871c8f931f242b78939030e23723e4c8e1030e251a38ec0a3102a150437041f183e23bfa105c71d05a2082a38ec71d102a028c2b18e5703e51c761058541102a028c11986e1901a15cc3f645fb805a0084013802b24e615bc42840f5887a345a051c54108ca115c05185870b1a17ec07a835d1de103d610584570a821194051858d0466205430880f503e517ee2a0846508ae27e4051436d887a10ec17f86e086a30f6c1b640a386a2150407a82cb08ca115c01680210146022440687fb0fda0af411d83751a0633f46048d07191201dc7bd8c5281470d441c080f50146205410582330ff61fe431f836b0e3a1f2472b865686a30d440b380f50146205410582cb08ae00841ae836504660224074841b91560e644534365943e2b421a8c20b04120b2c051823083e739f43fd40f58416028c16840e982ce334c8109034814720540eb80a303e207cc40887ed0fea0e7c0c340a3902a082c2a0843d014603a407a8d3b0d150c86317868a81eb075c3ee87fb100a201c1a8860f1a6e1d2c3d99133102103a6232854108ae161c1058209059603a4893807719fa349407a8d2081d3082c1f883610146075c40a8541059610f43ee88050c1e0c8469d86891022205c31e8a0709e61ecc217874d226d028e232854108ae161c5b081d7102a082c10482cb087a009c22e8365083617ec0519127202a409c40287e701d220041908d3b09c2205a190c60f0b26201c69b88111d621d2c19087b30c7117ee5b0846508ba17ec318862f202a2db457a880c883711942a084570b0e2d84105802708ba1a2c31785fb0146150440a868b0c5e119422b858716c210f421d82cb04160ffc892866f0c06181469d81d708361fec1198e7c9e3b2e7c65c8bbc9dff20142b7880c9d6b10f40168021087607fc8b79074933b2674686420b8a8220543f9880d1022082c232845d1d69082e303820b100e18d43d8878321d214fc402420b887a082a75ac5390b753a8e21e843b0c66180c25986249d430d6431b46118c22181c4714e8987ee373273fc5a51f790dae31f83db07120daa73ec8110ff20d4c31b83db0712285a6e7c94d226624ea6bcc2091af131ee67d850b1a0d31c61a984150e561ed431b86070c1224ea287ccf90a16340a214c43b01dd106e40a8807102220143fd87ed0c0e0d4c2ba84f50c6e411c28742d5859a230463d88ba859b31c42b9857112750b2e16688151022181c31a87b30e9a1ee43d287b10f060b5440682ad0a7e14e440288070ade43a42e687f30b262bd416587ed1cfe3b3c3fc42d588ca00b416a4325887a0c9410182051cb21fcc4038817041a164c7db42cd902a1fa4156843d0bc620344088d0f0f621ee43e687a5083610a434588171b9e1fcc16687ed0ae617342c9820d15e910a63f485e3101a204468787bd0e5a10f421d867f0ff60bc470c8d3b0ff2150c6ce84bd097218843ee87ff01a21fd220dc8150fd2178c4088607055a00b401080270056432c3488689084610a472c904f03ae106c299880503c61fd418b862315b713143ff441b902a178c34886891022181c15687e91cb2413c56d87f308ba075c20d880d1a1e1ee43d28465100e150c2dd859d0b9a158c863867295b7075c2f187e908ca115c21e82cd1a761fb42c6854303ba2b6c2904e59887a080c10287f31a76201a073c4b71002136407387e69caf10f4302860f0c0e148449c492589b22492728c59d1289392e2cd88ca943f0e641c488d48def0d3c37b872b1c32287c47c82211b42343a70cc34f1c31287e1a78325040a287c717c38911e91bde3da86f71a1e088410289409c330f6c1c48a1e9c2f0f6c1c4840e9a5f075c69741eb808207aa548c55715210f960d383e491cb097c4724df985a6448a585c1811615277e00f89de812700cc049428980660a2204cc03b013137be2e291828a0f151c28341eb849a07aa6f4c03d23351b6e0c686da8a9f11fc2a74125806e0492090c1211ca1379621a8f689bc711940168dd985c208da6d7c7f50fda0f0c06687e2981f303c449887d03ca21d26d4c16b0935369e06989149b1b081c3f941b79b1a06dc0dd87e29b1b00b401080270056212c0d990ca9ad310ec31184a49043208446c80cd104d359e11e82631ced359608f84570042424c6374d57856649426a8c1e311ad35062ba81e311560f1c46b4d31879a00b41dd4d2f887a07740f088e71276345e310852099e720bc48a80d111c12b9601680210c322b9263dc56f116531e622b8021010e0b840464c7788ca440a621c4570042310a63acd671a8131ce52487e298e324dc2ba894898df050c93e4c6d875208ea621c08d03660222614c61b0949303e91a81dd03c223725f5ccf31762086466e4bdb805a008428d81fc8b0b161428c8465087a00b421d8b8b9b3a08ea5a8c06916852cee013845d014a06b40544b378c5e190c7094b1f898a212a58bc94d0736242a588c89703c62382585c303141d2c262e4916495f3353c39e91f88a633a242dd420b841614c257ac8070b36205a572c61d03f90eee1dd823a871b0af415c853f112d03ee475884501f60e346c688d695b718843fa4ad191ae0e3c475438b958a) (ReplayFast.packedGroup 6 0xadc17f861d03e2203440b8af507c20af42078381090e2764301863b0c8a18a43fc87cf070a1ed43f691330ebd121e1998b2121a608ac8d581f50a850af639587b50cbe121c40841f1856e197c05180870d02082c0f842b7810e028c33b881710221804291865f010e028c33b868107c21c7415e82b70c8220343fa8af513391c76408871d0fea1d9c50087ce8ecf197c1f0881106a618042918087014619dc340880d15ea1fe43148d0d1f1a17a43d883950f061fb429482331b191c7632f83e110221fd41a983831f19180630088108dc30bfc30e86028c03180405180870d022032300c8070c62180429c865f010e028c33b843d0876205c3fa87e907c2343486d87b9072a2adc37c87ed0602191411986030fe6186438e85e683e307c43dd82bc8c03021c05186770cbe18c430e843d08760bfc3018645100618ec30087b10f9a205c938862921661fca300c4870cbd03a61ca88a8810f03a4400802d0056008401390cb0416028c85480870fea0bfc1efc61d166e1a3a043c20b0ff6203430080a30042115c0448087079a0adc1c183df010503a637080e88ebf107c40246e1805a00ac01080272196082c15680a30c021fd417f861d166e37fa300c20b0ff620441a980a31a1a1ef43968d3d0e5e1f9c3fc810f0fc6066c1cb831e81d3082c07487fa85eb28f411d40e9841620048548601014603a41e682f5234a020c40683df8b96059c03489d885eb180407488010ebe063417a82b701460f343fc8645021e1d9c3f3880507be283440842b78ff2203411982b70fe50ea611988f685eb082c40090a901460e0c37082f513b20bfc3fa42f58146180407483cd0cca190c1d440e98416200485480a3087a10ec15e82f50cb62764074861d147a1ffa074c8010ebe063430082bd0876082c85480a3087a0bd432d91a5158a276401680210d1e2cdc30c81ff102a03a4459885907be2832074c39501d22384436c57111b92166454810f10b1205647183951179200e1f083db11f92006051867507510af63f682bd10191ffe8d287ed070a1fe23afc6010146055c2328d3087770f341dd46e1814618743fa43a98752200a2c0c43d0876196c2c086028cbf082c3fd46018dc2028c23187e30cc218040d482f522a220345b085cb02862a6a300c02d0056008401390cb0cbe082c3fd87e30702028c59b881710220f8430092830ffd197e32f80a28dc3028c2318c7322a21f8c3af87f50dc2186c06987fe8dc300b40158021004e432c37080a28ebf00b40158021004e432c051861d0dc32cdc1d445e59492211a2cfc333067e10ba2c0c4630056191408d8e708a1f186c59b43258c364a0a17bc211005a00840fb843d181e1864290858111c2077445d41e391c6078c49c420b814600b40108027005619e434282f683e707cc728894a83e7167c2d2893e81cf0d5c1028da28147028c3f4820b01ce205428787f3064a1fec15c87ed0466204430381f2864b039c0168021004e00ac192450f805a0084013802b05661fec192c67d0d0e0bde40b82f721950b2e119836b1105088626f84d710da10a4491420b902a028c3f480e7005a0084013802b0bba20441ab86390f621ee43de87830f9a1be4396832504422b5c10590cb059619f41d4c81705ef137c3f384d708522002165c02d0056008401390cb03ae028c3f4881106ae205416587fb0d1a34f43f38e170ff20ea455a839b05ee1fb21d4d1a5063e284c0cd87f30fc608cc1d987ed03ba1fd217bc4570042191c1d8837f010e09f2105c1d7102a039c2e182cb0d0e19ec3fd881707c2103c55a839b071203d43f687f9100a31ec28782330fe617944f940e7814610f421d80e705ee0ea43f48815101a1fec1a7868b102218e43dc87bd0f4a1cb470c87f91b3a3b3c31085930416173220fc1f501e90efe2fd88548753115c23280e7083e0ef42c683a90056118c1df811b15860bdc1658425102a1b843f18cb11812048c644441f81ce1d7c1ad82f7062a0c6420f81d70c0a1fcc92888108ebf039c1ad82cb07e21d7c21747dd88ca115c2c38ef10b191d7e17b80e7014610f43f4881509e61a244088e591a762b5c2a181d72289107e05187e885ef028c3f4881501ce028c0f8835b0596119422b880d24ee0aec1f887ed14220ef477885871dfe08cc0b387f907261f8c0db907715b5039e07380a303e2118c01587e9101a0aec3f682f7158610941e183ab0fc6046c6cf42f781461fa440880e7102a1fd417b880d05761fb493b82330ff218fc88083ef8b96020a17bc0e701461fa440682bb0fda49dc3fa8815071e08cc3fc40e781460b2c4fc8cdb03ae1fa440a880d10221fd40ee82f70fba039c1c0875f156a0e3c50a83ef0ff1039e4fc8cdb03ae203440880a30fd21fd40ee82f70fba0b2c8d2802d0042009c01584bd0d22432c20f842501cd0bde05187e9102a343c3d887cd064a36ac3de872d0f721e943f68357059614cc17b91a51b5e03e420b87fa85ef201c3fa82f7102a10f421d83810ebe0e3c3fc8a030ac614642e68d9d15e9280e863837f04661f9c50187f299b7028c3f4881510221fd468687b10f9a0c9456b4cd3840a48f25b6c46508c6115c21e843b08ba00ac08d8e3707560c843014ad18b8a302a50fc03f1e651d7e40a87f507421f8a1ccc94911c20e64483436586ca1d7a4fcc0a3005a)) (q (ReplayFast.packedGroup 6 0xf2e2c683c0878b0f0c92943bb905e15bc41543b5805a41221cdc67d03750cd619a891910aa131c498433592222c7c42342f5810e119422b82e705c216320ddc2f5010e06ec19a81f112110e1e16a87cf0a660e1c1cd88cd0ae6228a1cdc3b50ae6230c456881d0c7a0e6c93843b592962454417893f0c7a39fc1cdc7cb21c10e1e44f891911a22304697860b24d90cd617a808701d2119422b86870b1a0b840dd826701750bd6074808705ea06e43f3868885eb03a4344854105ea109421585dd0a760c5c19a8df106290cd604382f503660e2a17ac08701d21a2417387e2836f115c01087e88357241c1c388f6830324141c388f481d30bd407481810d1e06ac232802d077606ac0438465005a177418b839b00fa052490f418183560f1404381b303020ab42cf83b5066a06dc4ec43b5810e06ac0d98181055a24220c0c1ab078a021c0d9818103e2167c4ec89088637238443688a683570bd4074808708ca00b41da868f04160c6c0d583c19212021a1dac31b03560e6e04385e312110cae4258829032e240218dc5dd03560bd4074868f0cc20cd40db89d90c66167c63c8a7910ae212c26b8848836f0cac0c082ad085d06ae0d584b709660bd40748429038210040db83c1104106ae04380e905ea1fcc0d5843b18523e9a18bc0870bc62d6a17ac4f3062e0fbc17a83c90c3a0c7422b8e2b08c600ac18b83ef05ea0f2430e84b906320ccc370864502361eec340831d05fe075c34280870b0202ec2f2885310722004167860b24b2413a18bc3ef05ea021c0da807d062e0ccc1cd86e0862f021c1f782f500fa0f240da87bb0c3a008418b8ef11c5a02ea17ac0e907de0bd41e586810056008425c83c108ae023430e846306360c64199835d0dc2191408d85e51492215c41e880110a6210c1c28d7686370fbc01582f500420c6c22b808d05fe13a43268463087a10ec1da865b02361c0427f84f31b3e33845334701810e00b401081fb09e608ac05d431b8c3a0bfc21e843b063a0c6c199865a87970fbc17a84bd09720f044128845019e23fa17ac68107de18741e58465005a0bd417f846508ae27642c583330a3645122f5c90b057222721f7c08707de17ac237c3cd08dd17ae342868107de021c0da84e908ca115c01685eb0a7e162c3af89088c5f0adc78e84890ea604ec7138f27199117ae08f864d087a451c31786190a4219645208e130e02011423284570bd51c068e48ace8c5f021c2328457087a150c2c589090bcf0bac149820c87df12f425c838b9042281219bc84110a2214c41c884d107e34346d085e6856f33347a68bc481d319d415b83370c5e190c370808708ae00b401087010a7e07fc406838b055a01dc5ad80b9067602340a481af18860ce46c78cf301d20fbc0b3438b901a008415b862f0c861b8401687010a7e07fc043833708ae0e2c03b91a516b602e419d808d0292310c19c80e88717021c232802d0ebd03a61c588eb01d22352406c2b7066e18bc21e843b101a0ab40c0865a901b021c22b802100ee2d6c05c814f01191c0615b862f0c861b8419b91470d3a19d4232843d005a1d9c2a1469d887a28922c2c8d710fa0acc46244d5810e00841e6807d1ca90ade19b862f0c861b84326808708ca00b4013845d0cf2161415b811f1b1e01f45ad82dd059e08f408780a9016606bc75387371aea128426a88d9104e245c47f885f0d3a223215bc5850cf219dc19b862f0c861b8440a86050c36186404382b70b06242405682ad05ba0b3c51b884d107220fc92888528b07021c2c180b8872f0e5c420838711a90e5e1cb838310850ade015808708c603bc25b81ab022e39dc40f82b7101a238a15bd27f0f7a1cb441b82b71082235c42d83870e010ade15b8810906f217447884d911dd207e46c891711da0adc47f40ef887612fc07781c0902b0cdc32186648b0b0cdc317843d0876196c0c082ad00ee0ab450480868b070964059433788ae0cdc15685df0302121c77643378c5e119422b85830a7e15042c589d9047e08442b1832b066e01a45aa8a55046209e467a8a868b0718bc32186e117b6158c40a862f0c861b8421e8585181e160c2a18d3b13b211948eb472b915a1cac4534817962224da40ac9d900d22c120dbc087106e06dc26f88568f6b0d040c5441b88ca00b45c542bf9292243415f889e8737021c232802d0c8a02ec167823c872b0e5448687b511ad0e561cd88e7072a23021cdc39b08351fa61d587e89023034c422480d81a6214a403c90d1216222446b88ab03ba1ed40c34805857e2ae2400c839108a0afc4284335867e0cd44ec47ff8d161a241b08f6c8ff70ad415f88c68ff313cc05c47cf8f9e25323f3c5e30fcd1fd64a7893d11d248cc45047f389c224cc492886e89c3138443184d710c1138626f84e112351fb640f88c5019a20fa3f4c3ad01191f9e04387e3817602e42ee8ff88dc310f421d86e08f9f251c2b988bc8f6b0c1c1cf841a8ecf34ec11b475f85a608da397ca450e57034440e471d8c0e0d4c7a286368cbf181c1a98a4d0c6d190621d883a8c033d5c6c291748ba3177486344878c322cda15ec4c910a50ade68687bd0e5a0e0c3978167010611340c341f183e2021a105c2d71bb107c616b8de3010d028e2b982bb0ba1021e043820b0146119421e843b08ba1a0433b865f0c02148c2db881106a6) (ReplayFast.packedGroup 6 0x166c5a989cf06d9039611f81bb0422028c8a381d7040a0d5c072823f0a76017c10f8a0b055a0e3415d90c3119a241c62183f11c85028e11f853b0376081402f808708ca10f4016869d0a4203d419b860501ce43943dc86f901460e5411b82d703be09041248ce883bf017c91e824f19f9028e07380a30721039e11f805f0f9e413447140a38576084411f805f010e0cf41ab90e501ce239c46c87b90f7a15cc3d2872d1a3a33a40b38cfd01461734262804d03be108c599880718c23d4454b89cb082d0e464a3833d11c10dfe21e80210be6480429041bb847e119421e8021037615bc29d837f0be64a0429f920086ff14fc0dd856f087a225c44f889d0ae60dfc0b383910a4203d430f887d111a440406880d30c7e206c41c8883097a0eb43484391912e15bc44f857306fe059c02f8b4f047e106c8a3437f80be225c2b7889f0ae62d3c21e843b073e0e4443e88830c4203d46ce89dd06fe22822b7c23f0a46017c232802d0042117429d869d0c3214fc9008897090e16dc450859b16a62aea0ddc53b0a7e119422b823f0b1a2b3444b852300be119422e848713b216dc0dd88a08a6b017c3308b23164a2762263c05f168e06a42328ae51c26191473344b388620fe438e442ba3462e32214c2b31215106e2b0836c87f701bc3e386c304690fbe02f85d9192d0f9602f85d919fd0f5e707849a8697017c23284570876330465585cb0b92330c66289d90b0e0d2c6d843bf8ff60efc48343d180660f0609e8f0e877706dc11e439d83e623340f98e4b11a50dfe2cd8d2486cb0f14348435991c20334428434b88ca117433785350b6d0d2602983179d8205943e042f986920d2c44442b783fa205c6724203877620ca0ddc59b16a503a602f8b43141e27b4181405f862e03a40dd869100be14e422b846505f203a418b85870376021c22e84e91dae0d6416e82d305aa16ec720862e832313ac855405f862e0be407481bb087a1a443458543097a34ec02f8903127624e4415889311920f7415986070cbe080c6388dad07020e741c48191056e0dfc479836510c9017e21e831701d206ec34582f90a8634ec02f860f0782281c285856f120e23346ab894687830c5c17c85430a4603a40dd86910d16199c274845708ca161c04382b707820f448ec83cb0ea6014c3578ed706b22e7c5c48feb0eae2ccc7fc8b8087a30c5c074845708ca0be42c38bc4879711c48ec8f71088d0f0618b80e908ae119417c858717850ade18b80e903760be422b84650b0e3b5c15b8d27236e332215bc31701d206ec3488ed709d2115c23282f90b0e0adc15fc4710276122202fc43d062e03a40dd868b05f2150c69d85230d2212d425e845708ca161c21887db121a227c4a682bf1066248c468834f0c4e44cc30480e107ba080c3d8904f1b5a1a84022850b00be2d6434d87431e490efe15988cc86ff0c5c17c80e9077d06660cc819d10890d96323837e862f178c2ee831706b313cc1e0431781d206ec2ec83650bc6177403b868d07820c5c1ac80e9010e06bc19a436581d206ec2f185dd00ee176425d83c109721a3418b8359810e1194231802d00563b3c11d823d00fa0ffc15581c102361ed217cc53b05f203a40dd872685f303a40dd8321087a10ec29f85330d221a2c25e84b5145e0d64310836d1b3a18ec1b283cb07a2242c44e89471062248447c8941069e038417c8e1907b608146c543d1883e158c29f81bb07a2222444183890e390f46303841f0ac607d431090e50f661d3432b838106390f2e51780e90376243448c8833113e2534491894311f60d4c3058ea101c2081417c8f588737225c669893e86cb10f407481bb0d1610ec1ac862108350d6607481bb0d221a2c25e85330a7e0d9c1ac83cb073608cc1ca836501050f2e232845d24090e6e1fd864701d212d40dd8321010e119422e86730b760e6c1f283d687370c0425e8027005603c4813435981d206ec348808708ca00b41ac836501060f441e9807d036a02ec167922286cb03a40dd869109d213fc65d87530e6644c21acc1bb01d20d92110c1dd11bd07c602990a4837706ec11080870cfa0b9c0f885dd09660f040d687f2844307c40dd80e9010e119422b802d0d120fd411081b320ee0e6c2c3835920920f021cdc1bb010e088483b81b301d20cdc170807d072702ec04343378c3e119421e802d004249349404221837619040f880e908ae06ec25982210d1211942c3839b066e109421183c0866f059c1c983371cee210c1c78d6910810cde1fa808708c610f421d802b0236045c6ce81ad0c4621041cf883d04660b6c19b439382ce118c21e843b00560e841c9811b1b3a188c26488da8727059c1c980871cee498c47788f1035a136442e439b837607c42598221010e0e6c0d683cb0ade24b448f84d910d10f2e2fd84c9124d0e6e04380e905aa0b8422b84650b0e0f021acc0870366008417083c300fa0b6c72a422181d2253407481f112620d6433e822112a10d660dd80e9097620cc1ac863901d206ec3dc839b1ad2239a1cdc6f901d206ec25d883306b2021c066885503660e6c1e280e9113e021c23284570b1a23046978a0b07820b5c468439b810e03a40f881bb097620cc066885503661a241fa846508ae0b941b0842f07860f2a0f8c4b9037706ec33f80e9066a07c4074839b010e06cc2328457078a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c38c8217113e21d41658876842f19b449d88c911660dac11988f283c7148c0dd81d7015203f42f183e5036e15041c080a308c600ac49c889d121622f4336821703c61e2c1e383b10e5a214c08d88f907de0f6c43c4197832e10a444e4197832e06664818abf1111065e10382b306a6224c89991a71b6503f60db85230376075c05485410702028c07e827f032e22f445588c11cde197a0cbc27f032e37a413185c30b2606143a8805f08ca10c4016823d06ea46e45ef419784fe150402f8465005a098c11e8375182e0ec41db8c930262213207ec5230376075c05482e70a8e06dc2e180a3032e199c33d80fd0b5612ec15e819885cf017c23a847b1a350af602f879b0f3e1abc3ac8f9d21e6098c60b4199918222c426288ac81fb19ec2a081d70702158c07e8875117a22ac46088b1103a0d5c166819d0f7a0c9c3968219063d03f633d8541010e0b8c07e83b1076e08cc3f640fd8702021c232802d03320f1c03e823d057a03f4449889d113e222416585091b2249d438d40fd8702158c0f180fd121a350448142bd831a0e4a0ccc2e706460af4195819903362062191c89f1072132444842e7921a21142648900857b158c07e892f057a253207ec34f03ae0b343de872d08220c7c19183db043223ec4118e5701f90b366e78e570c6d065e0db85230376075c05485410702028c34684bd059a230c45087f5121e253c49e8835069e0f1c1d8880321ce215c3de819721a90b3627481b70a4606ec0eb80a90a82170c051846508ae00b401082e7059a0e7c1318c0f13c602321cfc05f0b86305c6bf834184322eea166c4e90b260e04051805f030a37a43a987591b8a1c147ff82c5059a08641318b7885cf0be46f482e685f3017c2f18cfa85cf164c2e1838100be021c0c287531b8a3ffc16682e304c6300a166c63d117a22ac3ea84b2836f148c0dd81d70152150404385c30146017c232802d05ce19f42ec82f9059a0f9467d8de9036e300a166c40100be0d0469181850ea61d6435787051f3a0b3416343418802017c232802d0b4a0b1c38187050d5e1d647ce90f3182e06de13181b704750be61c088c3077a1fd2166c27f00be119401683bb1835061602f90f3091611c468f40a985aa10f421d80a9030a0eac348868b1b3a12e4312418585aa02a4043854305ba1194016818505a208f20c2c0870d220f4c03e81b5017502a6043854305ba0cec231802708ba00ac1de835d078e0ec4118811b0682082476b80b9030a02a20ddc3810a46021c232802d03760b5417c854305ba0b341ae83b10462082411e42f983760b541c085230a8607bc166c7c9129a061c47341bb8bc615042e183810146017c232802d03760b346728ce719aa1764238848b19d61d4c2928dc50af23ffc11b823d0c1e0eac1d885110b0a1e0417c869e859b15040108df2837715040518463005a0084015827f037607ec0fe8dc104ea0c4c1d8811b059a17642e1805f1a3e306c69183958286415a166c5c30a8e0e5423a82cd1ebd0e5602f8431182e026464942cd8352170c02f846508c61d4c3ac86af0f3e26cc333864b18de384c03c8a808377170c315805f19ca2bec6738cd50bb211c4675848b0a4a149c3a987590ea23714382879f0e7a15e47ff82c7218a26cc30783e10a221dec350805509561112051c52300be021c2328457086200b4010823f0146039c0dd82b9059a15040fd823704760b6463a808d0722053c0a683b3181e17646728ce7194231f467584711bdd0e4602f82f719aa0dde1248cdc85ef093c4d642b9847e017c03f8b4b169e150c15c8ce905ee059c0438465005a08dc11d82d104120b4c1bb82311c260d7439386248573017c0438bbd169e01fc11f846508ae00b4010822b045a33f411b823b07ee0ae40b387ff218639dc0468149085e330c348840b01f212f441242b98ac23ad20ddc0a3047e039c291805f08ca10f40168021087606ec2a182b916962d3c1c6c65b02ce0bdc674833d03fd0bde11f805f010e119401682410ebe33f215cc23f08ca00b415c838d05ee0c0411d42f7810e08fc232802d0ebe0bda1c6c2b9047e017c232802d004207fc1158b0d067b273c37042b9847e00b40108249048a0a340ff822d0c3a077c18c428d80be10f421d8afd19ba2c0432d41bb814608fc073805f005a00840d4854100fe19d434185e303f606ec17b85eb05720a3448142f780be10f421d8b0d19aa196c12791a4851b017c30481e103bb439c27a90470a2106ee051805f1126227445088890c1213d41a983e10c6e1ee43de87710e5a14441278245081d039e23284571d91028e05181bb01ce146c02f86610cb214ec11f8465087611745668db1090e0ccc80a8b531602434c0ee82f70b3623a2073c23f08ca115c072c53b0b19028e0dd8211047e14ec051914701ce03940ef841b047e11940168c6d0641077e11f8465005a0a32073c0e7047e06ec10880a30a3a0dfc29d852300be119421e843b08ba251c15d81df090e16dc4a7859b16a6196c68841df928e017c21e843b0f9e25340b38cfd08461a44345890b097a13cc6ce8831198603e437b40e7814608fc0dd821106fe14ec02f8087070203944a382bb01ce2c5c3e78b4f19fa277416b8d250b3a233a073c23f0a760e04072894703760844051914706fe148c02f8465005a117424385b7129e) (ReplayFast.packedGroup 6 0xf140a88381076e20940828351104500ae05480a3010e0c9401584bd08de1caa015c0a9064a03a4330865d0cb202740518087005601f445388ad01a2034c40e402b810e118c21e843b0056055c0aa81b3034e1a3c6ce811c81d302a408f809d0a46017c043807f169603a42a180ef00fa306407d8187090e1a3c0d983c4830f021c03e869105c2040e0d9839281f7017c68e84e90ee63482077c523013a017c03f80e90a86028c8a388a70d3a0cdc46088ad01a2131440e84bd116103a604e805f1a3a02a408f80a3010e084429f8bbd006a013403286a50d5e2ac460c807d117a22cc45384f50c12430452d40a9813a017c22b843d004210ec0678b4b169e347407480f3097a2ef401a804d00c61a943578fc71832023425d83350cb6059c054825f19d103a604e805f019e347403f80a30a46021c232843b08ba2a741c58325094a1c9c30f8d21177a10041708543006a013467e821100ca427c35485c90e0a14c469240cf88761774067838b094a119422b861b0c3e161a067c5dd0876033c32c865d094a034e04384bd00be2d4459b8e13096e1a3c1a1833314d6040a067c087097a177423284570b1a1a4434482f503720fd405d827b06c502a6185814510810276054853b0152158c0518087087a027445d841f11c2033c34e85210c3e245406880d3105e214425e81af06c9033e2918563015202744a380a31176107c29f8897040a238468687b90df21ec43e6878309fe075c0c3839b055a033c326857f0f2e1c1c0748907077e0e0c1d440e98a46100433c82c7129607cc73f85e90a51033e470808712920e641d08851036601f405d409d815214fc054852300be119422e809d019e03bc074848681df16dc90940cf8152158c04e869d03ae028c04382ad019e0b5c16788bd10ea0dfc1028487247a1a3c37d84b9097a1ef445690e11039033e0548563013a1a742328e4c813b02740438465005a033c1058690819f027415680a90ac6028c2918087097a12e406782cf117a230443a881d115a081456b81d701a203d445340cf897212f42b1846508ba16ec06783870cfe0baa067c08708ca00b417091910d15027605485630146148c02f8465087a1174067852101ea17bc2f9861f242616dc2dd80ef097a19fc25a8367013a1fe4043409d810e009c01582a7013a03c2077c05f010e03bc66a8bab19f611cc01b833509d63724458807d180503be02f85cb1776339c10c889f1122131444640cf8152017c232845d01d2484c80a89dc8153148c05480ef019e170c2a180fb0b860b5404382dd00be119422e92130b760a941688ed7017103ee2e182d5010e0b7402f8465004e117401581ef01d2484c80a85b71ab219bc8e88e131d46189439384bb05b606b407840cf80be03ec4a389370c1213d40678511030b1d2c60840cf81f6148c2a180fb010e03bc16a80a90ac6075c0c282ad04fa01f4428894906761ffc06784c91259033e25e867f04061c9c0678914830b03bc07d89490152063c32a91a481f703bc05480a300be15040c785d901f6065c0c2819919f20be492383e48333017c44f8219177e0f9c5dd419781f617640c7854101de02a40518199030b195402f8087234a020c6888bb1030a38843a88c0d01560b0c62a40fb810e063c2a080ef0152028c05d80fb1be2065a0ccc05f129a24ec44f860903b9065e2b1872100be065c66e8ce715d632820cbc0870176017c0cb808317622fac01b909f1a15065e02f80870caa230444f807d0432215409f8b9881f7017c67c82f91756468c65540ef81de03ec0c7c0a30a46021c2f181bb117503ee07780a90a46017c232845d031e03ec68885d90b6e19dc49684eb010503ee0c780ef0c9a02a42b180a30a46066407d85410cea1a0c1f281970e4233dc245840708061d4c3ac8dc50e0a15ec2bf82c50a9619b43c1870f0f621f448998629129d03ee051805f010e251c49b88bb09ea182431a87b10f721e0c3b8866d1b66144444b820703ae1eec4668d3505a208cc07d419980be119422e8b471a4617642db866f0b7622ec33c82330dc22664483418f81de193405485630146017c0c785410d060f9c17c80830356339c0cc834110e906ae02f85410a8e37ac2638c168333020c02f808704fa01f43738ce7033208cc185858483330e5c4818d511b25063e07780a90ac6028c2918947126e22ec27a85430c12164c02f808708ca1eec470834d1a1a1ee43de87710e5a14440eb8d3510a2063c1ce91d70a1e369a0c7c08705a208cc6fc81ab120e063c43440ef80be170c07785930b3a484c2918087033206ee16e85428333028c291808711460b4c2a140ef8a46170c051805f010e150c077921305ba0b4c45e88b3114616448d390e881df170c29180a901d2150c04381e30ac611940168021087611742db866f0b76356433b850f0cf21b8410482d303320d2c7c184bf01de12c4198823103fe08cc03e8df501690666043818d1f3103ee1cb80fa815310f421d80a901fa06640dd81e301d2196a0f1c05f08ca117480a8b52837710f421d85c70b8a06dc585865a836f017c5a3419980be028c231802b11760f341dc88510236359207ec05f087a10c421d85c303521a0432d8b470bb22d4c27587d707f102a629181bb03ae02a42a081b701fa178c1f2819703c606642a081d70ac6028c1a982cd0f62)) (q (ReplayFast.packedGroup 6 0x1ecc3a6802d06da18ec3238e2f0cad00b601584bd105a237c06884b91225009e0108001005614d40138905005a0bfc18088df070623d2016c02b004e00b449480010cba276459b8633128a135c48e402d8056009c3ec800100be158c27486810cee24fc5a8894513b22cfc0f181b708f6165c8778fce804f00042b1802c804300042b18021004e00b6318802c804f008433c80010d06158c043802705ae0e7407281e313b1009e01086790056251400086610d0a158c013802d81ca2762013c0870c66167c0d684e0804300042328457004e19f42c380210002158c015843d087614642998d9d1282250c46f88f50c7e0e3c88040278002158c23284570bba1634344802101a6033a010c35b08ca115c2c683bd0fb90006000853700be000404385c30056009c45a82e3004233e467d89f31755008601580551286000404e868712520084264884e804319f44a286871252021c01388b505c600b4010807d078609f426f886702c614ec4f2409d8056250402a89430c0e000401388b50a82225448282b3119608cc47a838907b6285c8724055810e00040158027116a0b8c4a08541112a0d5c3ec805f00fe170c218864d0a7619d43418681126a251448289290c12439c07e83e10f621ee43de87cd0ee21cb402a884f00fa13542ac827d105a075c0ce8511082a17a43908f910c51015648283e103363ecc20a8181056608cc46540278a82225402f807f0352021c232843d005a008421d823f0a7607ec49a81e10aea08dc580894305b2196c1c840018056017c232843d005a008421d8001004e14fc29c893f116a24d42b88b4b169e0e3415c4027800200ac02f808708ca1174013853306fe24fc44a88b500aa15cc4a184870b6e31dc04e82d724250276000802706fe00ac29988b5127e225402a8573128600b4010869d03ee077c24389450c320aec4a0890501ce12e44898d77070a28f447a40558a6624fc45a82bb00be021c232802d169e347467e805513ba349423d8b3318c2014c7f887430d863aca02ac05f01ea088467440278002017c232843d08ba150c01382d51a3a015463b820d1a2a0a94630405588ca10f40168766804f0004010802d03f6450c02f8465004e33a419e8c0e804f00048a1802d08ca0cf40009143004200b40fd805f08ca303c57e8abb0002008401681fb181e0a341c0831b0a8610f430d80270bce000404384650769009e02f808719aa0e4445d8875115a0ad4402872f1145000611f802b00be021c0138055000234745de910f009a1cfc3a186af0d561b0c7028c1900fa00d473c806500c6330c05880ab06b233f463082b51aa5000602a809d00e608fc01580a309d60002051c23f00be2ee42258e04813b0154013802b00be021c0518c150152172c04e8cf88153017c0168021127e14e429982b681470154013802b00be021c016802101461d4439e910f1fe22de45c280ad1756172c49f85390a6607f440b8ba2814701542388f96813b02c4056858280ab00ac02f809d1982346c5dd804d089e017c02a8d1a813b017c68d823f010e027460b80b101562eec67d8c5f009a3fc43a186ab0151027602f809d1775009e013805f1a3608fc0158bbb009a027460b80a320c61d0c35580e901ce13cc73c8cc081d3021c03e805f1a36013463c8cfb015340bc12f8ce68147017c23c8d1a813b017c68d8e050d5a1cf402ac47920c5009e11f802b00be021c02a802705c2039c2748001182a11cc051400180be11c424487510e7a443c2238b7900023722013c055083e021c21e8027016a02ec27980e7084a06b459d827d053a07bc739817e80ab027420f802b00be01540548cf90b9624fc29c88971772086412f8ce48153017c04380b1015a2ee465f8b3518b90156015805f010e11c402a80a905c202b407384e909121d4439e910f1fe22e12073c2ff07be1a42054c05f1756015e4fd910e80ab11c4015805f010e0ab42e58947126e24fc4f9848b0c4e164429c8a4b0ea21ec444b873d06ae3fc42238b8500ae015405586a117320f642028a11120d028e274803b1b91027602f8d2100be347411f802b177a443c39f87430d5e1aac7028c1904be33a404e861d07920c7204ec05f1a3a2ef4026902f19fa13dc73c8cc28057017c043846508ba148c04e802b015201fc68e8d210146107c2a182dd06ba07bc5de8cfd19d208c4026902f04121a9c2dd875520863492051c0a301ce230445e86070152017c04e802b1a4203a445984f5030a1432074c05f00fe22ec5a782ff01ea14fc0eb89dd10ea349410290e50b924912054c0e708ca115c05485dd0056115c23280e70b0e07d477c802b08ae1194073858703ea03a41b6863b0c420bfc02f802107020ef41e3925716da31bc073809d10a6211438e885481d3115c232858706661b42073c02b05fe148c074866113b20ccc86985dd0a3603bc07340e980560bfc30e8b37013a028c291805f08ca117403f85b71a4a03a420f80ef8f76150a074c8bb0b36230a072c05f16a102a607280e6805703a42ee80e901520274043846508ae00ac2c6807d01a61a4417a810281a712e404381b501a6239c308808700fa494c1e2815107020edc46b810506a22352069c087036a01f406989171232183492983c502a20e041db88ff020a0d4447640d3897a185c0688833010e06d425e807d24a6) (ReplayFast.packedGroup 6 0x353c39e8d53221e168c37440e5987a038e87f80d980de00dc0268471086a1d4c3a887551a9e1cf43538d531eaa443c7e28065040e0fa4071821b0e2e1e2c29484f91fe5027604880550196047404e90ff0ea61ccc0ce409d813a170c01b80b704e611ac6d28e230aa213fc0d380e521fe000402687510eaa3a7c06c86a708be16c407d8064834f00dc238923b0881039656f80e5186d04760488055019602742e18037009a11c421a811d198633440948c3d00de2be4351873100ca110410884ff0a86148c887873f0e861c4c36185991aa504762e180cb006e0154048846b1b863bb427f90ff0ea61d443998d4f0e7a110466291f9186d027601b89f30efe427c3a987510e6604742ed8d4f0422148c7538cc304e611ac92d8da5186e354c06c827f01390476238877f0ea2353c3a9873313e610d46e1811d033a11ac2ef8eed09fe44b461b806f1aa6168c7f9419d9d4e330a0ccc46b242904767538cc481fb370c02a40f589d63f2206cc04d1a9e1cf481591cb221d034e3a88d4f2056081c3aa86a700ca018c69c83551b05032e02a80cb19420364661811d0196034c5f68ca115b22b7407a8055012211c43bf86690ea21d546a786a71fa23ee461b80cf1989036606980cb00aa02445f68ca115b22b7406c8cc5025202cc61b828904d23a340a38cb481b309b428d92090456177c2a880a3016630dc0ce82ec8197034c07a8055055a0244238819901fa04a43d48bcb17e601bc2e28f6b1fb6032c06c40fd81a603f402a87a91f722fd20ccc0fd01a6015404881a7033204a40598b28834f09b428d92090bbe08ac2a880a301661ea41768bcb033b16b468a40a3814636d20ccc7a917e903f606987a917cd036602684350efe27cc84f8fdb0ea608141aa8019043e13ec34a86f481a7036402a809101fa034c0cc8cc3023b171408e41998122015406c818f01a711c407e84350456034c6618fb9198a04a42a38c3700de0c3a069c4710072034a07ecca101fa063e2e1816881fb11c401c89f3213e454c89640d981b211ac02a80ef01f9061e87f84eb14e503f665080390b8603f477640d980aa024407780d8823b3ee466240ef808e11ac13985df137208ac779924081b3040c65040558122015406c818f01de3e943a986af0e6614b47538bec81df01342388bf3134200cc77291651c0a0ad43568d4f2056261c61e40d980aa024406c80ef195632c403b8d71201630ca077c03708e2358410c86a30d4e427c3aa85cb0912330c03b9217187903660778cab01b2170c0c340d98072327c23880d9213d03be077804d023a00e46618ca10b96066208ec11d0b96330c03b8c3d03370d1c753411d8b26013484f877f0ea61ccc08e8ea703333a1c7088c3702c709fc7d1411d9942329c03b8285186103be01a80ef0b96172466840ef886a427c3bf82110ea61d446e287331a9e03bc6f884ff0882330c66291b9236a126c7078cb481df328465480770f8e30c202ac0ef012201540cb818e80ab03bc0c780ef00aa024487f811d01ea01343a987510eaa1abc39e86a7221e01942918211057638145f3851b2381047607a811d17da257c334405581de03d4048805502c6066407787a917d1066677382191d5e2fd202ac0f50ac601540c7cbe90f5232aa07ac03300722fb202ac04d08e203d408e85c917ea2bbc579805512be3bec2b586ad1dca36fc309873d042a222a07accc501ea2fb2077c0ef0122063c8e18caa831f063c0cbd1cd1ac1063e77985d3194205a627582be81df0244077816902c700dc66281631955060657c873082d3024407781690b8606042e48187a4d60afa0c2d169093506060488cb302ff3d1c6b1416988e212844ff416384323aba081c039023903be077803902c503be048810304f23284077811c8207058c048846b009a11c4081811d0b86162c2a980ef008e0734108816882c70344650411d88e212847b5410389fe146c89680ef9952172464f40e78caa1e7206ec14709b9024665f80e7012232fa054c04b08ee00dc440409182063324054859301de0ab406e8ca315c62b842858d710e62353c6e18c3908ee012c3db92850122357c109821b10fd02a608e80a917dd047666580dd1946040c6648e39197d040e2358cbf01de037465180371e3203f627f913c81f719e490340ef81ba328c65680ef19923d8c65f40ef81ba328c656821901de03ec5f780bb12be3b94024804b1bba30e207dc0ef195a32fc2e9846b0aa203746518219159232dc1208f9503d103be06e8ca3195a00dc8b18ccb01ea03bc5f740f592be2c22077cccb01ba328c2e4855722c600dc2358267197e03a6788912c81bb32fc06e80e78f522fba06eccbf0072034406e822b1992011c07391631996171485a912c81cf03447dc80dc81cb02b414b40dd999232fc01c8cad00ee172c61c90a108ee036610880d3a36644b2068c51b12c9033e2c98dc31c0604a4054c7a9197d028e24285d30aa20a6c136822b0b7a027633c82ea810f0bec17e869280bf05ac24081311e2501564af902c800b037400280d8805b014c23e8f21000a3c52015c13509de3f4a013c2e5139900861ba814b229208f2000c46508ae00040138021005614cc2c3402b8bba0002010c027004200044cf80010bba00ac4a08021120a0d4c01389430c0e00042b1846508ae161c190868b0c6e))) (q (q (ReplayFast.packedGroup 6 0x1c242f18ed8851b468c5d542178276014c4b68fed177d04ee09d84f120f61d54353896d01022e1209dc96d18c503be04e822101de015409d896d183104ee04e822101de015409d84f101660a340df8b2916ea085c601428d9836085c5c0413b97a204ec5b740ef886a0154077828d12da0d24630428992da2ef2077cd8701de02e2110c055013a0884144896d16f109a613b89e884430154110856309e211c421a91a1056a37bc83d82690ea6389c835829d853a2e3215acdc30ac601dc5df4221851203441108bbc8513468402a4285806e3d82134c12900ed08861428076843f172410c906e842f00e410f420d8b962b42105c25706ea426a04ec09d040740f402a409d80aa13c41058203013a2dbc1108bcc813b0154106820b0406027410b42138092453204ec213013a2dcc1448b78813b121404e9134842f13c410b8129170208846004217842e2dd45da8c0a842f02ec2388aeb04d213c423890010ea63714713875115d6172c21a82b5048a085c51a8a39170237bc2a3878f1ffe2dc428185090c9e0dd409c8f351e5a1fdc24e8f2906dd0ad68d18b72842701dc109420d8416080c02a8bd717fe3064278820d16fe04a461385db057d0a262858288852f383c62a428d92da349213ec96d18c1080e02a8203051a09f45de805500a645fc5c68e0f17623c5c79e906a851b015410191a1052e0a32153c24f06090a5e238843500aa2e1414b8bbf025237bc5d58b8d15d60a767078bb0852f015427884711b862eac80087530daa11c45758bb10aba0a947078263171a2c0c11c428d80aa080c8d08bbc850b04a45e4420da26a1d4c39980771ae240f45c4821718a5082e105828500aa080c1068b79009a44d43a8873d221e148c92d8f2317a108365bc85df009a44d43a887551a9e1a9c106803700ca084460d812901662f446a9827f246d0a2689a804522510a16235827300aa13c423884350bbe370c4b691a1170a01bc09c8f17138a1aea056c273015909f60268f2284db13fc119426996ee469410b8bf6846711ac2ab8d6c84630a9411b4221806e087e07c8f50842f44d47ba8d608417080c02a820b042744d43aa86a7042602045ba42138eaa1a9c1068d6116f108360408b728417015489a80550bba1d4c713846b0aae099c2c6864d02723872104c6511529080e4b68054827744d42ee813a83fb17744bd409b80e21c4a02ac09b00aa2e6a0fac06d0f3a371c87741f392c21b9c4ab40eb8a8e17140378471086a0c3a000c00101d507be0008d6e805f000401741e987aa1d4a0f1c4eb13ed026e02a8b990f52026a0f0c27703bf146c4f441dd84ee417204dc09b17da13ac8ce41cd89fe09944f441b98aae3b120d9d24321e506b62e581ab9fee1dfa07bc4a101ed0606877878c813701545cd809b173226f45c140f79ed6060421f40e9850e2eda072c4a10866389c399871309a644c42a28f6681971d446a790f4816f19540a2847109161d4c3a88e27242e1342054c0f70211026e6e1809a813f05144d8409b813601545cc80771592044a04dc09b0ac601dc02a8b988137026c8b18055173e2e646c3809e813701545ca8ba11736026c5cf84350b92420c2a385c90ea61d446e291b91cea126c7078b96813701548b1809b1732027e2ab8267172611ac5ca8ba10b920114074409b948602dc048c001008e36646e681cf12ca027c04d8469005e192424a851680af0a6c24280a713a6009480f80590bb634cc4db82f080ab032c02a80910152039402b409d813a1d4208ecd4f0e7a04747aa40e581ca06ac037859301fb036487f40e5809a1214878852309d60f2a04ec73d0139015e05480cb00ae06b46f48e3917d902a602a80a900ae032c04880fd01c9036601b804d086a1d44043875101b21cf4315910e81cb06e413781cd0b2603940d941b98b2606e475e81c9039a06cc127850b061635aa0e6cc370377372c6b841b98b2630d456a8ad301c506be318915e815b376c00d8485015a176c14b808908b640520d3d00b1ae102a602b80cb006e015404880fd0152069c83484ff0b8a27cc2918f8b213d069e5778af301c630fa072cd710a161edc39882111a9e47ea054c435049e02a4879875101ca46e41eb40e581f630d2054c24f047e00dc156804d08e210d45778af3187e32f403780a90ace1c4c35286bb00ca354c10891e2813b443c29190f080af027406580550122015c5f98aed15d2069c66880e517e600dc0db823f035d06de23884eb1b9106be242829b17e609342ae90f102ce41e4291849b221e47c48f241a7825230f484a8b2680af015404e80cb0122069c2c981af047e015c0d584eb006e11c46e4904114ca298406c41af8b2600dc02b80b3035627240d784ff088206ce56e8ad901c506be2a885df006e01349048e9f1a2a1a8c03282110b5a0bb202bd25b0a46015a0d3c09d0196015404881a7016606ac0d6825b0bbe00dc4e481af09fe11045f68b270d5e22120d7c037009a16240d78af90d46019410882ed05e609fc33c902b0d7a1d04887859b130207844cb41af806e427c4bd81e1132906b65fa87a9198906ae5e587a9186d069e04e80cb00aa0ab4048804d019e380c5778af3198a15ac3bf81a70b9a13fc16f87a322da32f43c38e8d049a1ab4772873d0cda443a0cec0371bc1047626c8fc481f701bc23884350ea2) (ReplayFast.packedGroup 6 0x116c73383f7005e44941558e1b1be20cbc8ea402f829238ac22d8e6706fa116406280ef039e041c0c38047053e017401780c7238603bc715845b1cce0fdc9348aa5044a07441889026830f05242388053030e357c6a789aa830f09fc07740fda11e255a07bc2f706ed032e32a80c989d6396c841409f81ee032404f8073010206e40a48f070162041c07e8c6117123a9c39d87350d561d5488891d901e6032a07ec1bb0372041c0588149052e093c0a290a681ef027c0dc80730102041c6e58ea71889032606481b900e60204083809f01ee07f46308f4704f903de07b91c3189903de2b1844d05a903260dc80730102041c04f8471188a310425080431ed6172c1618c4a813f01cc040809f01fa03240dc81491e0e03dc4de8bbc81ef11c40c3803901ee0a220c3c2bf1a4903f6064809f01fa061c0d381b9020a2efc87987531b8a0a9c14e4187813e032407e80eb175103f607e80370372014c2388149016209647cf808508b2116c00e801f022e08dc0ac827f204a3e8c10882cc81fb01bc26680eb19d503260dc81490396027e04f818701920b5c2c9806f01fa07a2064c187013e3e943a885cb13e6014c7d182810eaa1a9c3a98285091e01bc21a8ff30a9214a43c28695006a2d747ed8019019226c20c3c09f030e06e423884eb09121d4c70791a50caa051487b42d781d626f467f41e980de133466a418788e2027c2e5848b0ea61ccc0dc8e0f030e3a9c05b8cdc830f027c22681b91c1e2ec405bc5cb016d027e04f81fd03d1027e04f8053030e123c4de8d24813f027c16b81fd0b26066c5a68b4901c633a216bc09f0b2607f41448cfc83d326f467e409f837205240f480431c1e027c2e9828c813f059c250809e851b3c24119801f09fe2264220827f1b7907a60fe8bbc837301cc04081b903d2470c1468c9505ae31f416d8b8c85b30b6464542db9b8630ac55e8ac101d6038a146c1e90372470c14682d78162360422d817904d6011c0e7895b0be221ec1158e1b063214ec213428d825a030421a828d009a00d412c8dc3042e0b5c63181b318c10b5e21a80c1025a085c05882d72122053c00f8f9f08b6323c11d827f06d2354c6a590d085af0b5c0d98d1119d60b661278655061625dc373897e85af01fc6748167084e0c2c18a8977085a37dc4c28e77070a260a146c12d01820ab4585843517462ef4528804103662efc76e8b8500a6096410bc2930aba323a0dcc1e904e611ac0398081016226d452c801f037107a60f491c300e6020410b88e5190603040968471086a33f40d98cff17560134743855d1d1e313210bc21705ae11c464a85cb09161d4c6e282d91856014c14642d981563a1c0bc8c97236a322a146c5cb091e3e8c13f828c85af361c0558b8d18563bcc026848f192d085e4728471086a085c3a9848b0b96308416b42178daa085a16bcc6101563a1c8368d2506d2410c7a990d085a313c402a41e9a38601cc04082d103fa10d467e8c83036633fc6108c4d0156121415280a721fe05640f442d3829e495a168d1c305a20b4c0398081238607f409680c1086a0b5c5d18ce9188a013401a85cb036602ac4f98ceb0a4615742428ddd054a17040128d67191d0b5e87f82d5086a1d4c3aa86d50d4e14048688d6102b20da45de87ab03662efa16acb85050a3182169d1c318420b460fe8c95171a0a1463e42cd8b863df20fec07301020b0c05581070ec20b340fe804d05a6158c034846b05aa2c3416842d5a0861d4c3aa86d50d4e40bc63e8cdd04ce155c4ef81331c6a3a52169c76105a6065c0898cfe85a7044c67541fd8ec202ac5d58ba3176209041698bbf0b92099c0fe42d38ec2044a166c073059a0202168c2670aae2bc42fc8512859b11c416642cf84ce155c4ef8f84859b02ac083876108d612840218f6b0b860b2e133855713be26a2161c18723862e14626819718890ae62e48102830f099c4de82b9030e0afe07d90fe830f061c15f8cdd159233aa15fc06f08e2036424582bf234a2b2467f42bf8b8608cc27f8d6104321a8c6a78d5304fe0ac444c81c91ab9061e133806f08d611c421a82bd19d6174c0a28186857b01bc07e42b997560ae453b8bbe857301bc2358471086a174c27590ff18421d4c14e814513890a2614490fe856f09141208166856b0a4c7318e770b710a367088c96851300e403787530ea203643998d4f0e7a040c83384411aa63fc424f8a3284fb314c5c48d611895034e0698202844344fc87f42038072013423886f2827733ac077d1bb1c55032e2748f7e814713fc18390508103080c02a84711eee015404e80ef01961d54353813b013a03bc7dc8055013a03bc06580a308e202045ba8aeb232a2dda040c7550d4e020402a409b8a8a026a051c7550d4e027407780cb00aa028c09dc08116dd028e3aa86a700aa027407780cb0276028c0408b7e8277027407780cb027606fe03b8c188277027476d80ee8197015409d80cb226904ee7dc8055027611c47bb896d037e3a1c62641bf8ea61b54238843515d606fc10bc569013506fe7438c5518561574832413b9de6015409d80531fda0a2209dce8700aa3bcc13e40ef813a015411080ef027606fc10b84350691085e4b68c1a837f25b45e8413b80aa04ec02984f122fe085c0df907b0ea2353c6a9827f12da1714146822b085637c470d8e0f0a3a)) (q (ReplayFast.packedGroup 6 0x33ec7a68cae8137094c12591a4812710840e7829106e20ba4111922304521184763402f9e8600ba040c147234900be017818d0101018e13b8092805f00bc0318fb9013500be01780e301ea018c0eb80b714e229d4601818f040502de01780e301ea014c04d806301d6172c0d68fa304fe157484480b7181903ae04d8593005e03ac1448c1881eb038c01780f516ea026c2ae85cb00a6018c0178471147228d45bc8fa3091609fc14087530ea242246e2873d16ee3f8c7f88e7523d212a428340f581c600bc07589bd183103ae04d855d00c6146c2e982611d9a3a7c4d540e3805e03ac0718bcf035a2f42071c0e303fa026a075c0e3013600bc0758bd70ba605a45e840eb8136018c0178edb03ea3062071c02f16de026c031802f1db601dc5bc409b805e03ac0718055183600bc21a847100c62e0404d8bd9055a2a4c54780de8137026c8f340e3805e03ac0718c27041a06ac60d409b8ce20a445f2809b1c9903ae02a80e301ea04540b790f30ea61ccc01780eb023105be0178bd7005e0afc5bf411580c608ac17440f581c6015401780f5022a05bc0758bce82df43cc3a88d4f0ea61ccc01787c702333a9c5e84115805e2f5c0298c09091e2f5a07ac02f01ea083403b8063086a43cc3a98dc5180606cc8da8bdf0ab63032081c14b06f2046207ac02f037d038e07a80e3005e2f64081816f1701040e07a80e3005e2f646058c1b03362e0207ac0e301ea040c08a816f8bbe018c115851b08e2366413f8d530a861af4291874120c5045608180630456038c07a851b005e11c45e891ef0a460454831410381c603d4026802f0206123c0aad1c31805040e0178bd105722f3a07ac02f16f22dbc0318d9904fe28fc6a940e3805e03d40718103183504567fa873e81eb018c02a90a301c6470c07a4103831e040a07ac063005e300c2e489f31b9a3b3c27585dd09e624ac51885a10441038e02a802f170200bc03190a316ea410c3a987331d4e2de206cc4f300a9034e2ab826520f102762798f7e8127175482d4063805e024c0318a6914da036402680f5055a038c01c809d179a43fc2758191079605c40b780d2813b00bc031809301b2038c01c8a6f01ea0ab404e830308e210d40578edd180206e42758bff211617147b5909f0bfe127c3f79251101d038e017806301262fe2043c0c10256036a031c0d900c6038c0378037009a11c421a900b088204546a7873d010e04746a98f5520c647640b8816f0c56081c3a987550e261a9c2d180651b66086c7654115806e402c220906700de013421a86a30ea2444403291d903b242b467140e380c6036404982bf005e29fc53d80e280c7470c049809d01ea018c0db802f022a177c0dd41158b2600bc05785df085a13cc27b8df7022a27bc7678e6922d605ec01181c3014e48e40aa4063812600bc60c80f50126027403185e3036e00bc0ddc42d055a0c0c27990a91dba306a0dbc02f17a1018e06c8037009a024c04e818d01ea0ab40178471086a171487989f3213e1d643a8875504221e7c39e86a71f8a018c07085e3085a2f44057880905e2263c043827f08260f844d940d9812600bc5b980d90126027407a802f036e2dfc0dc89bd16dd06e62ef80a584b602920dbc02f14760ab41818d711c72402c5c08edd16dd03660dc80938f5203640498f731745024e06c80f5055a2bec57f81b701262e8a0dbc055174631140dd8033036d06ee11f81bb19d2177c05241bb847e02bc14b92308203195455340fb8c9a13da06cc101037643fc03680fb01b106ee07a8101007a06ec158823f049a0aec0298435176238545c681310182085a15dc053086a2efc5d882bb062e015215dc5df13dd0ac601e9218837706ec5de429788420a4488b82ef0422170c84e4115885a3b4a084d0b11db9040607a81151ee604041568b0b007a0a5c5c28bbf027a3e1c27886ad0d663534371925b0a5e0a6c52885df04b645542be836902b204240d18b8d080205f411782ea852f06340948b8482033dcc01e8bbd1f3a1ab435787530201045607a8055052e0454126823f0bbe0ac4052c0af22aa48b4148802505de02940508421225e05d477e42b18bbe27bc62a4297822a08fc128824d18c201fc0b38291015e3f920cbc435032d03d68e180f483eb01dc5eb41e99fe64452080c13d03e903d608080f4832f1ba439e859481eb11c401780f5180504060f482970e72065a07fc10101fe3a0a0cbc19703d20a5c7738bbe852f07a40cb8ceb0b920e520f4c1e9032e00bc60d85c921f22de213ece2713ad07a60178bf8834f042c3d68798832f069c0cb81e9175607f462641e984fa07a4142c44b1e0507a65d1804d21fe07a475d89f284fb2e147738c44837701b40dd42258066078a0cbc02f17f2300c0cb8b7883fb11c487f87510e7a473a0ddc4eb08e200ec0a18fc7210e2cbc2b286ac834f3d0c0d381b9805e2de20d3c1a70b2606e487f803300a601bc23884350ea61d443aa80d90d5e353c04386a715ee3fba0dcc03300a611c40dd81b883d31d4c3aa86af0d4e381415d8dfc837743fc27587511b92353c1588d5e837300cc238909d0efe45943a882af200d069e0178593057a2fe2049cfc70d5e024a0c3d18b1e71027e806843e80bb02c40a480ec805f00bc04f8073010202c473d402f80e6020404f81b90292041c7158e0f01de) (ReplayFast.packedGroup 6 0x51404f41198096120480986b91abd044e01e8ac9023200f400c8551174a337c0898c47009611dc87f87511a9e01946af90fb18fe09fc02a8267046e05240f74119807a2b2408c417d9c1e324208cc11900322ee400c803d1766174c275823309fe05140c34119823200640be81b70ba6006401e846b037613ac0c882670482268c6d285190c9a06bc18e8055028a0c2c8298977036a28720c8c19119f106ee62e826d14f906de0db803d08d609cc4f5864d003204640be81af0bda01520d7c473027e13c48258e1c82fb315c0c88d0a8233044c01e40fb828a3f5201ec03d0032492201ec03d00322fec01e80190f523392032c1330f8900f60be87a902fa03ec0d78485003215442e9901509d611cc01e856300d237240ec8f6f0232019402a41af8aa212142eb829b0b7a199c156803d0ac601a400c859308e613ac0dd80551f0e04f435686b31fa61d1c6ba84e709c6458424890dd0ec505f607d817d00322dec602847309d612243a887550ba61d1c3538213205d05f600c8551090a175c14d85bd0cce158c034847309d606ec02a84890ea21d1c273815f02fa2f8207dc01901f60a140d740fb803206bc07d87a9003200f40ecd0ff0ea61abc8a58c9081f71ea400c8cf908e6006401e80fb00aa31745dc81bf80960f0207dc5d7003213ac0df80fb1bd906fe1268e151a1506be5e98b7b032230520cec16b09d63bba0c8c433009601bc0ce90fe831f0cbc2174187a2621dac8bc41198232335c1238cde8233093412191a481c70a6420c82ee81bf05ac28040ad854a1c946ee8e771a55022e250830b1566036a032c2651ffa0192029c46b04ce00b40a4808a805b11ac1654019805a00641568b0b015a00bc0298c5f01be32e461d40df803200b41568b0b015a00bc5c3804d01be317a029c02d1592014c01780e302de0064016846b0232047c0c34119805a11ac00c8273013d038e01680191e0e05240db40df803200b4058846b04e6175c71184ff01c608447be402d80323ee4017801901be00b408c818f17a90466016802f02322fc400c80df04e206440938e1517c50646276816508fa014c78686bf0eea139c33386bb00de00642eb84350aa2271422a8d14805b006406f8e1501be00b400c802f0322063e2eb829b04e23e6a016c119005a00f40c786ad1a9e06b47aa41198032175c4f780df805e06fc08c8bfd005e00641568b0b01be05f45ea40df805e020c60b80df17e201142c9805308fa00bc09f8a8502ca3c340f88f3f0d761af4254849f16fa389c3a08515204a3874104844681bf00bc60b802f0aa200642eb82ad161606ec5ea8b7d005e2a145448019055a164c06f4119805e04640df8019055a2c2c0c8817d8bae0a4c12d8ee1035e00940e98e7302fa08bc8ff41919c3e317a08cc02f0232014c23e8019011e020c15685d70b260a4c12d80b323fa0bbc1b0922703b209340c841d992f625dc4be860d069a173a08cc02f0106050401781190f52339a08cc019005e020c2eb8551049a40ec356811908aa3a7a08cc25b0526175c2a8920d023106fe0db801882b711f4029815a8377121480a8edc836f175c149825b056a398c73b8e25151a482473591408367073c130921f0b1106b60b28da8835715441308d990b5e162a05bc64d1dad006601780b719f606ac00c80b71f8e1ac435381ad00a600bc8178bba835b3f1c3568d4f1aa609fc0178d9919cd06ae01781ab016e33ea0d5c0b7005e317c00c81ab1f8e1ac4353802f1ac22eea0d5c02f1db6339a05bc7a90033006401781ab016e33ec05b802f035a308464941ad816e3bcc02985d3005e06cc0b7814904ce08cc707851901060c740a29052816f164c01780b716322c5406f8bae816f11ac77985d3005e06ec0d6817f172204b405b41ad835a00bc0db81bf029e020a0d6c05308fa00bc0d6817f172249545ce41bb8aa200bc0dd814903b21aec6a981f584fe22640f7c01f1e110766250846b1c4e1ccc89884ff24ca162c326827b24ba134a0dfc043051906ee2508053005e06b40bf91f5173906ae0178c07005e2df460b803508fa174c2a8802f094205fc5fe8ea71d0a146c39884550b0e0474326905e816f099c04fc4a10ba63e844d184ff0c9a2972032c26500ca268c26084c31b6101960a58a90803300bc032809f035602dc62f846b005e10d40d980411776324c67d804d00e2030410c80190d4a018407c8f81198100660208551003207241338230816f00bc05b8c51189205fc5c340b788d63e0405b41b78dfe320205bc02f035a06dc0bf80b6836f12845c88bdd173906b60178ca51e922e9a0d5c0650355027e032802f035606b40838c5118922e1c0208c5f0942027a0d6c02f035a30ec5c38f4918bd06b623585d30aa200bc24281ef202a130426181ad168636c411941b3805e339a0d6c02f035a32bc5ce817f194906b6235802f02723d245d78a55174e36c479392650b161db4326823f04f61c8c7048082835700bc6038bfd16fa05fc60b4065805e3bcc5be802f1de6305c01a804d0a363a9c398873b0e7a1aac032821108f247142234191974e0f44652418fa2963e1c24d402d805e32940168c80815305ac054416f9776304c6604169829e3c1a0adc15b0151046611b858b0392351a08ac307074d03d62fc85f1094903ae782850081c700e43e98440816f)))) (q (q (q (ReplayFast.packedGroup 6 0x383c5c74117976602b612484f31441022603b806701b2045c04480ac822f019c03b80d909d6172c01790830ea6371439980ad029e045c5d28c47033a46fa08bc5cb048a142c7ab857f09e6132c4e340ad8b96420c3a98e27005e11345b58cde8113015401785cb04c6383c0c18089188e30b4122815f13a1022601785cb091a059463f824513a1019e06c8067011202b408b8cc11d0e348c907811d086a346a08ec54708fe05bc124811c82df151c23f816e822f02ac0bc80830492041c64980711d0e097c691920f1172083a056c08900ce036467380ad1982346c122843508f2045c691920f0a8e05be6f3811d8106383c8088c92822f13b42ae82a50e4a199c08b808304c6383c11c8c9306d2049c8e3877922ad045e32a878920d604fc20581590eda3a2c3d540ad820e324c03882450036348c68d843508f206dc7c8401b8156041c0568ddd00364232044c0671776317c025816f01b2019c0448bbb18be012c2408b43168e346c21a83fb1a46384413f82a3053e357c35d86bd1c4e1d040db8f831f8a129c7d3849909a607bc0a291868113317c5dd8ce7006e0864044907d1981022668d8c5f1776012c6738481036e30846498e0f0106051481786a50d46389c08e84d080cf01dc06c8067121202245c38117008e30ec276825f039e3aa408f82030ed2128407c81870d9238fc002411780ee2e1c7b18c488113019c48480d9022e011c12f808908b6381c13f8119008e097c044845b1c0e09fc2408b9d03da059404180951c1e1aec36a915c822f242403b8433022e4774240806f21f607b40b286bb01061c4c1318e0f0306259c2b38962822f2e9c5ce824503da059404182631c1e060c4b1406781b2019c08b807718ca11e412f822318d608a4041814f084a1c3407742298b8e10cc12488b723a5088e27981cf155e2aac0238e1105460a7c7c181ff010610947078001029e07020ffcb6b0ed63a9a08bc06700ee0364934811703fe081621981af835e11420ffc04b0866046413f8e0701de38442a281491d3a327208cc04b0072120408c4117890201bc52b81cf008e13cc0db81ff0106053c2128e0f01de37dc76b83ff022e39a20ffc1cf04be011c219824923a62f1c2ae8e6706d22dac08781450eda13fc39191f703fd04666af81191fba1aea08bc29f00021072033c077040a2e1c6248219048a01dc624850b170e00e46328479009a35c408b87310e761cf43558fc500ce129c07981b71f4e12640668a5c840b036410280831c1e088c5d38c81147e38a2111ce0f0a1608a47ae8223193108a62858b91044705ac18442058caa088c1028cec844719542408221174e00e48f5811d0942417a110c655040b142c08741f988b614f20f1cbb70935037634883f50d11036606e80d9037611cc01782251771036606e85cb00ee2d6c01781e316f62f4c275804b1e4603644c941bb805e3052087c14514c5037606e807716b607e45be8bd5183a08148f58f5d17fa12040378a851a9e1cf40dd90ef1aa63f8c8318c2504fe0a0425489f1021e49740c3420596fa30745ea8481023a47aa0fcc0dd00ee10cc036824b205a1ab43598e311aea08148778e3b0e9d03762368c171776346c036824b1c0a1ab46be8d2301ba02ec0fc81b31b11037660b806d0496381435690ef0e7a35f469185450d6635d46a784790442317c6a98f55244209fc0ac8c930042020c08e80dc8443121415285bb0437148c8314217917222dc84541e388e600fc0f142058286446c2508ea484073c9c61d41f9982e2eec62f8729198106fe0258219056e0c32003c033037d000e001800703d107c619782aa824303e40904101828e04020f6c1650f11074612e81568377171c2a3880b1e6906de32686551dae109404141b38aba3774152862d004a01644c591731c15013e12585c70a8e0a1c24189af0e22344c3df87c71cba43142d4820520fe013c1f68eca8363036c79884d2835f1b0c06341ab89063cea089cfc30052044a0b9c02f19f1027e27f913080d3318c5df8e29192d018e0a59170807b3a248924019835e00f400c809f00c6158c03481d10ba6146c2a8820303e2073c6e681b3035609844f38645202a3e3c33c865d13fa180c0db822d1a8a10bc0b980c5134e06c40ff84af200906de130870903f1056e093815a8367155c0d940f7855a03da048cacb0121015e8588056822717e4089405394b2014a0d5c4550355062e2ee89ee831301bc4fa4117808a07b2089c5f50abd043e315850681e3011c43d40c780de08d2031c03d1b9a080c031803d1de6027c05a80c7045a226c2b1801900d200f41168d990ba6154428d82611d9a405481381d10cba19643018f8f039e487c77981171f7600742578497093212ec0c480f1021e05cc51b81ba818f080c32c865d00c600f40e8851b1de6174c2b1801900d2450c2a18603036e3ed406381cf04c2366489585b3066237dc69f905902250006000818a80c700f428d806280d301a45aa421380aa331a040c081180908360a38c148413051468541899a02062460242038ba600f4130905c83fb06b461b815f185507c61d78dcc83df324c5db8c5e83b300748c641bb92b225520dbc26103f106d61308588835f3b6c01e4191807e36da08bc1cf04c207fa089cedf022d027e7dc803d807a2b240898019007a11ac04182671a36) (ReplayFast.packedGroup 6 0x4cc32a81631746093c153878d2372178c45c40858a8e001c00e8259170a01bc23a9091029e007c7cf845b04760da486886d908a610d45dc401d84b202c45c6829d00ba05245d18f071f3e02145de8459003a1954153824f02361e4c1b48145061638cc1d240079b862e642788475170a09640038127091a170c2e28bbd08d6155c2c6864d09a2499c3b2400784b213c45258a4f053a04fc05e8e27000e13445de864d08d6155c730407f815203bc585810f1b8602c403f80ad019605fc0b2811f02663c1c0b34165816201fc0bf8ec302c905fe8398c9482cb41cc630416384b202c46c081cf20da116c1b4895b1d3217c43c6924b01e1032e056807f0162032c08f80ed04b205fc09682d8819701fc0b1816504b202c40658ec305b1032e2e280cb13750596025806f0b8a151c0588475008e09ac6c0845b039e39344ad827f0bf217c481589e101e21aec6a784ff1b8a1d442bb907b0e2613143fe41638b8a032c62a40ad80fe02c40b4909104de053c00f8f9f08b602b42e2816502de012c0b1823682cb17142a3816482ff04b463e416f825a30aa03fc0b102923c1c707816f00fe2d3c12c8f9f010a109c22c845b003e031411b90af1cbd05be2e28547029202c4017820902cb1f7c3f081e882c3151c23a907b21161d4c3a88439086e389c74c84d11b36194c0b0410f821e03ba0b0c64f1e51043e6e18160815304040778dc301520594058810f02de34940bec1691e3d05be631816f0d9e325a0b7c0b10292383c688865502fa3442087c019015a03bc0b280b1015200bc2ed816f021e342c32a824f04b2398c0e580e3067225fa0bec1d7061605140f9416581de370c0b2817d005e006468e416580aa03bc6e18165005e49bc648802f16722cf40038e0f1a1505960178c5c815302a4077410f829e072a054cdc3021e02a40b0c05505a200bc5988c5c8153059402e80a902c105960bf801919d201746308165192a42e40b3417f99d616d4692417d998a2cd4631416f8292072a054c2591f72398c0e58c4518fa0da408f8477009602a20b2c0b102f231143678c7c82c302c46758c6302f203b402e84eb02de047c4b48c9682b7082c233802082ab10b47d78df71cd23b3c08ec25b0aa9043e0178ce4820300bc5dc40ef837600bc5dc814323b5034e74c86ac80532a84132855701a60dd411d802903a607541559127067e0cb41fe87c31f86116433192250b1d039e0608043024e061c89883090326365206ec46b0aae099c119858d09fe19347f484428193176400140b79fb23d5a04dc13f09da05945419158812b11dc84181890ea1013e35a804f0d5902062ab82650a79019633081dc80bf03744c640038036000c028cd07005e340a01fc15f05521b7c6aa4007890213b483580510eca151c8424003803600fc001807702e5000e003803f0006006c02a84eb08e600bc5878b1319f2313c219806f02ca422c02891a51c1e3f5c642405182ca41ac09f87650ede353c3a390850dca3c340b0809509ce152c0d180511f7a0fac204403f800e000c00d8caf19f6340403b8c5102ca01bc23c84ed1eaa1aec35f8e271bca1dd483584e7010616fc707815b190d001e00d8003000e05cc8e18007800e33ec03b8c51175e012c8f58d4f1bf638f2003ccfb00ee31448d28baf009619542408b6b021e1d942858d4f00ca33646af8c8704fe052407740038036017c040800317d22dd46018077166a2f3a001c08100be00fc00d802f175a015405d8473000e000c62785c503663412001c13d09de11cc8828fd3019215b4001408180be006c0aa805f007e006c212802f175a00cc0a180b70f39017e02f801b007e02ec5d78caf180e3e243568d4f21f631446808c0700da35f40d98d0880bf006c01f8c07175e00cc67d807716b6314402584f30902109402f8c870296070c0ac81431e2500fe00d803f180633ec8d2809b09d6040201fc01b023a00bc8d28081180a00fc073411da34a301c0a3803f013601ec3598d7516d5046608e8c90809f1c143cf8d4f009d0386829908f1349019e2a386008037006c03380d99a4202b60178d1c811311447bc8ac680cf019c03b801b005e319c017819b1785019e03b801b18d2019c04480ad02322f12056d0bb050e34b2044ccef178a05fc693406780361ea4611401b8112019c06c80ad0036172c07080b91d0e00bc2e5847300aa347c57585471a16383c648815f2301045e0be8d0a803702b4033808901b2172c841875108e6353c01785cb1772006c02581891abe42ec68f40e19016045a056c0670112036405685cb21061d64382802f08e62ee402a8ce515d6091410c8d0b0592103420290830eb61b943a88747005e13ac2398e0f04c63244511821702be049c27291c7095a03840d0416f992e477c68840ad80ce02242e580d921061d4405685cb003700bc62e81070156006c648880b023b46e468f40ad80ce172c84187550d4e1d446a787590e0a00bc044847301b22ee4672804b1c521e54122821921fa32440ac82c901e605248a7408980ce172c044843301b202b44848117901207a412f8ea912f6047c2b680c8815b019c06c80890b96420c3a98e27005e13ac03b811704be02b470791ed185902b62e580ad18ad045e21985cb21061d4443885450b96420c3a88d4f005e13ac12f8e0704fe40ac376804b022e)) (q (ReplayFast.packedGroup 6 0x4a40dd40cf819e0a6a07bc08301ee04fc06c82170492045207bc08301b208d407b81a3042e08640b8418581b22c1c10b417f85362c1c1324115960e195420581710f26084471981151c3505c62e38b0708163f3207dc2571cc50276279809d223a3e0a062c70b0519015600c80d8805f006401780d9018a075401780350096164c03782330462120402a813b1f8e050c35686b31c6217f46a7873d1aea05c477481271f5e0ab4326822d165e134c877849309b2128c2a4854b08921d7410386fd0515015602a8126818b0754017870b045100be01780c50f520a72062c1d5005e05fc093826d1d4e061439881fd1a9e1cf406289711fc6020c26c80fa82ff00e462c8264805f1ea401740558bb602c402a402f82fe03242ed827d03fe020c2108185051202c4017418582d645a20bfc1d502fe0b9c0d6803918b20612173c03918b2083413ec1ff05bd075611a82770f520a4c0ea84a1184207c47078083044209f40ce86bb21e907b670781ed01050b96041822102c1038e85c81e8818b052415683030162176c137842101c60bcc7cf845508b2116c06290151a650b8e4af820c85c33ee40d142df9c2a020a01ecdcd1b32073c01e8192831f25e40c7897485bb09fc0ac820a85b7383c04142d9a4f607c20c9c55704c237346cc81cf0a7a0fdc0c942cb88660b3406386c305950b5e7078208809f036409d82310466013c11a42d585920a4a168c55704ce277c4ad42cf960e195486c41958dfe07f2045c1450115008e366802281270f3c0494057832a015a0e9c1d31e010596235816480c71304031408b8086022a069c13101a6452a081c4c30205082e706846704150b36219848300de151c75c8f5685970684228819c8313120c0c442c98f5208d2129c25300f5063e89383f1031d0b0e01b804b04323baa15fc7370e761b2c3558c5a857b08640c140678b8e019a003c00715350aee003925c8573001c8bb42b7800e457215ac00720390ac60038b62855f001c69642a9800e295a153c00716c9020e00380828547001c543429f800e309214ec00718450a6e0038cce8533001c5b34297800e2ab214ac00716bd0a4e0038b7c851b001c5f84289800e2f8a142c00716d10a060038ae684ef001c5e24271800e33ba136c0071a4d09960038ccc84c7001c67d4245800e342211cc007163508d60038bba8467001c5a04231800e2d12116c0071a3508a60038cc0844b001c62f4223800e2d0a10fc007168d085e0038d22841f001c5e3420d800e32ba104c0071925080e0038c2e83fb001c64d41f9800e32720f9c007190107c60038b9083df001c64c41e9800e321a0eec0071a5107560038bc0837b001c67641bb800e30720dbc007173906ce0038bae8347001c67341a1800e33620cec007174d060e0038ca482df001c5fe4161800e33c209dc007182d04660038c06822f001c5454101800e31aa073c007187503460038c48819b001c554409f800e2e1a04ac00717a901fe0038c6880d3001c628403d876600f40fb4055885a00be12c91208057027c6f840178942039a003d1c3000e0402004c61d1479001e02a91c3000e00ac2b1817f2386001c0048017005e012c0eb802b0b963b0404a802b2386001c2e59083198a1d446a780692056052413f813a805f073c12f91c318c611cc01580070b960ab427590830ea61d446e28b0718aa383c61591b9005e01fc066814f09e638ac0fc888e819b02e40fe81830fc901fe8e18c2b00e200ac00385cb21061d4c6e28b070eb21e7c2758547153e2a8c15785ab02de19ac0b0402f915e1fe43f540178012470c017807f1d0e347a004d1c3005e33948e1800700560ab42b180c90056470c00382450432172c84187590e0a0b1416483dd0eaa1a9c3a986eb1b8a1d442758037005e2cf459c8d1f00122c1c87e8d0b1c1e324408c807102c2005c06681e680ff11d48e18007005e0ab4015807f0156041c0bc8c911a1640cc03891d304be1faa03fc4750056151c8e18007005e2cf459c85cb04260b445758d0b1c1e3244038807e81130f8c2954055a386001c017802b00aa347c2b1817e80ab00ac23a91c3000e00bc1128c14809f013c296402b805e00ac8e18bb88057470c0178d1d238600bc00c8d1f00aa03440154055a386001c01585c9005e3394275908301121d6462e8705033a015410f8ddf022d0676133855708d602ac3b0810715e2014c2e88166805700648e18007005e347c60a84750b9200cc0158055033a33940d084eb1fa608340988d0b0ab632420d0c02f0032347c5298c5c833b006401787391a3d066e91481e6832707c477a417f855a032200dc2ad0b86006a0b9c287201103762ee80dc8053147c014416788d60b3a0b2c5572045058e2ef84ce810b1934042415d9f821acc6ba8b572272134a0aac461014d04ce0b48ebe812302446c3412780320322049c0af0126307a087c00f1bf502162f0808481df177c0aa40cb8bc637da03fc12700fd001e0038172817b170c001401d815e05d400e40ad86d2094408540a9828a04e45cb40858aae487203fd18102ba0582011c421015e05d40de82951f0645ac0118372804b0284053802324710076148922d004a0282003c0ef1b8603bc054807f000e02c400e8105010a2ef40b49072810b03bc054807f000e0074082825908ea151c2e280851762) (ReplayFast.packedGroup 6 0x54004848300de00aa00ac0010012005404180c71c1e1b7406f8208802b005400080090a8e006c02880b1005e01bc32a82590346093c18581451e6a1e3438f87650af60e9c26885c3080213a480c40158012151c00d80510162120c0bc805d010619546c0845b057609ac0238e93039e0da44ad85f101e213fc11581f70e120bcc2e185770f1a1e4474c87350325000600d80510162023c2198015008e05e4135805d1b02020c104845b0caa0ad47498e65039e365c1fb800110d5005621980090906006c0288015001e023c035826f029e42447cf801f08b6383c104812d056a1ddc36c86bf221208da035c01b0866068c041824f0caa0c2c12c88bf0dce2292028c051035a0024241806b0936140436c86bf0f2a06da035c70b09da014416c870b04690146707808300a201ac0428009090601bc0158234810b1c2c028406b827e1c2c00d82590012120c037823504ee13b4235816280a308a47078083028a006c004848300de1284015826508d6014404284d280a31da439a8199226100ae219854701d1006e015801b041a1c2c0d9402b8056006c0598083005e023c028811b0012026c0c1405180120a1c015801b0166020c017808f048202e4028840b04ce063a028c241001206dc22882190d7601ac375808b045100ae0598083003600ac02880090a8e083483590850ec900ae015878d0f26353c6ba808d02a20992046c74900120a1c2a386550f7e05146a7848300de025a015c009005e026c0bf401b8166020c004802f011e036c071828701ca09dc228801b0d7640246e2873303fa05240df8271008e00ac11f808d030a116c0e791310a7a46ca015c00908a21aec3998dc5005e42dc108802b0309039600480e3050e02cc04180e50096051480481f102923c2c0ce81139e1611ac133855720a6043e3738ef90b1d039607180b30106099c08782bb0012344c35d846b090601bc08980e50411044e0b98008821f052478580e308d602cc041802f011e099c2ab8f09003e22646dd82ab065e0c540048d130d76120c037814520a603940d140e381b602cc0418009090601bc0d98051028a012c23580e3029207d46af86bb04ce039413140db8166020c004854701da036c3b28b6b04c5036e004806f01b63cd2076c009160e06243c640979e6a134400784df012d03a67a08b6a81b710cc13140b3801202cc14380e91c1e078c70780db001202cc143818b176e07f2074ce0f031a002405981ad1cba1aec36a870b056d036e0598e0f0012036c0f882050411036e07480088167002406d80b3029a053c0f4820d0182484436c86bf035606ca059c1a10012120c0378f0b00a2098c2a384330366012c27e8e9d0d8602cc6af40db836603b406d814f0e160832076c1d70012014413184a10595036e0479071031602e2004c02f00760a7c06d81f91c1e00bc004816101da0abc01d829f0106043c14d80db03f205247838245041e08640a2826701c30904070410f805e044a076c02f0012036c0fc803b053e383c17282e88013070c01780db03f200ec14f800901da017409c829a81db00bc06d81f9050a0a640478245038e0a6c02782ba8013070c0878009005e036c0fc803b053e03b40a6821703fe020a087c1c3005e00ec14f80090162043a004c563005e036c0fc8285053200ec14f808f048a071c14d8149009e097c0e78e2b0106116c32a82491cce14f44df80091c35071e01780db03f200ec0f6829e838700bc01d829f01b607e41578f0b0292043e089829a81b7262401780c1025a1ddc36c86bf090200ec14f80db00de46bc087845281b700bc0b08041025a03043bb86d71a9a1b2439a8765042e12846b88f2701b60abc14d830b05d9064e898820882bb00ec08c8991053d056e25082cc829704b406080b1029e10840e181c702b203cc369411b808e064a03cc0791a923d3a031c3691d9e1a3c7368688809f052c595917d06ea09748328d7900c6119c729811b0626076201dc15b0076013c0db415b991a3c6c11640b383d209fc8be81a0809f02cc0ad86ad1a9e00ec02790fb0419013e025815b0d5a353c017803b1a26013a0adc0b3007638146eb82e2816702cc01d8729045102ce01d80b30e5209942ef825b028612840ae40b3805e00ec394829b0906151c059843300de0ae435b8fc082a300bc8ac82ae82271c2c10740b3811e00ec0398fc70d5a353c71880b30906050c0ad81510225056e0db85fd05ba374a08ec28f2219044e3f080c6809f43ec14d403b85d60b24089803b009e3f1c3568d4f08a23adc028404f9f5e1934250827c80770bac03981130592013c13180d9090600ec0a18fc70bfa1ab40ac8d4f1ba609fc08e820902b6020c79b859d0f5e08b208ec2eb0592120c0a185fd011e0ad2089c2eb09060b240a18fc70bfa1ad435681590e46353c6a684511ba609fc089826312ba177c770825b023a068c0e4836921a208240ad8083049a0c2c89d81ea82270b2417584831f8e1ab46a78dd304fe06342288a470d6635d40a185fd02b200bc2508ef709a645e432684e9040e07a411c85dd0226017a176c18b01050bae3d482e9805e085a089c5f10bee0df408942e781824344723869685170b042e1924e80430dd43be802084fb050c52f42078bbe096c0ae41d5855e04a41364195832a03620b8c28d053a1b6c14f4115853e))) (q (q (ReplayFast.packedGroup 6 0x4b4041809b0096061a01fc0a904420b6a011c01d01350046054803b00cd0026020821901f23d6c0044005825a298a000c04301f204e40008095086613b479381870eca1da470786c901060024002830b0022030c30a854d1e69007665c800a80270904045400d9f121acc6ba9160801708a400e8235027600d407c803f0106008c131804900aa068c10c830b0016079c006801300c21b1c06a400b81f21bbc37886cb0d52035400590fc80ab007409d8263043e02a4743809101ed0126131821f0152092412080d90122068a01fc229003a04ec11a82d709da00fa011c0a9003a370c09d40218276007600e8263046a008c06c852d0d6a3744356824b006601b41188233004208240a18049024e085c23f85471e9e356c74b86e901a6183c327816d087210dc748404984c6036429686b51ba2049c0c24021803a098c01180bd046a012401081350451008603980a902ea0504041855b0042068c13f821900d5012600e8263046a008c06c852d0d6a37440188229015205d406c826300e6087c111846d09e6012410b81851e9e020c3268021020610948c484da809313cc0ba82a50aba39cc3d589c300b2016c1bd81110e89008e00e8263046a00cc0548019004608a402a82091532020c123814100f61ad439180490432068c2798dcd0bba018a024c01d04c602a4011822904122a640418247046a00cc03d86b10d4e012202ac023045200642ab801d04c608d4019813100ea1ad438286f100aa020c12384f300ca0da46e681a3043202cc11e81c9237902ce054827f05420a2c84b4065826208d4019896b00e90156011818b0451008e00e8263027a00c200ec0730152015400e82290db601bc06c401d80aa008c06c801d041208d4019806d229602143564023837202a200ec055046a02a401180d900ca00741144065846a015401180d900de02a2011c07301521b6c2a38229043e02a4116803300da008c04181411336094a02ac21700ca015412882e080cb085c11a80a900ca03e41148e4902b205d43cc820880cb08d40ed804d045900c6018823f0486092c12381a301b2077c0414031846a2ac435886a700620126100822c806300c406c823515621ad4382821903460124032895d058d019601880d9046a08640d180490a362ac435a87230b8601940da80830c9a3a6c1d140498a36102c1348082806308d455886b10d4e063403982ad017600cc07c8049045a01340308211016625bc1598030816702a411680730d661b8c356806d031a067c0ac898b1afa085a024c23501f22ac435886a7031a01cc15680bb006609fc05a8061009202ca05ac27f0ac60ab405e8031846a086410a821d15621ad4382879f1ba21ac41638405055a08c41198127042e00c46ad90450c1e13d40448511017e0ca2059c0a9212e3774907400180020a5a054c0010449027e0008202813b0004080409b8002039a04bc00101a1025600080cc811f000404f408d8002025203fc00100fd01a60008068810b35f4116407d89da0a3203cc25703a604741a2406f8086370c0c68d7304b603e409c807900de39140418157037606f4185824d06bd01be6e1807900de06ec3d381ee80f30064021818d02523d2410b406f803206340af81f9025207ba035cd7f027501462b18dc302e23ee46b8816e809f478414d40438002027c11a804300ee370c16a404b89d2052a021c23500861ea4149404380020aa404f8091000208d402184a1013e013c0008235033a012c0d982670aae11ac250809f020a030475681b701561d845788083002a059c2fc830b048220ec50d404f83e2041c70781b7015213b406e404b8002370c04f4009806a0022022c00117ba080a01dc00109420892018c24b00f100be09b830b138201f450c4029821e276a00acef90dce0592004c0f901ad000601d8001001205ac28086d90d7e38a414940098076000400480c505250026000803b051200bc00a816f001200ac01d800100520a7408b82a3005e023c08c80ed009e020a015c4f30bc63b52014c02f001200a46da8e69003500a601d8001005e0a4c0ae813a801300ec000802f1b320a74004811904aa3b3c00d400980760004004808f055a0a1c05a82930fe206ba00ac0010076002400a8287023200ac000803b00120a740ad813a802b000401d8289001200542a3829d005600ec017808f023202d401482930106012c228821905860904360830d01e61c142e182c1080213cc768817703890056000803b0012120c03780150056046414984510d8613f409d402b805e03ba00ac03b000213cc0eb818d001200bc14e802b055a10b400a85c31f5e006c7558ed10c860f640bb820b0dce020c332830b0c3228ac5138a0d14510056004800100760a740158483002a464c00d402b807604644438292803710b4065401580de1e6c3d087130d864332000c00100360144058817c8003005401580450002014400d84a1006201ac0fe814b09d249ea035ce0f0063000401584a1054e0054022801b00a202c41568b0b01060c2c12c803103fa05247cf845b03a60272018c16b01d6021a015c01b00a202c40be800101b1005600d805100020054041802b0b6a01740ca402b80360144000801501623c7c1384015816205a40bc82708003006c028800900de151c00080150056020c84880311e6a1284398843e8057) (ReplayFast.packedGroup 6 0x1c00b80430802004c002818b0bba0aec76b864d008a04ea009c03f080200e409d800189e600e410b847f005e08240968071003a151c10f8023000606a40088015045a00043c6843508aa00dc68c8013010605640a7803b0381005e0038017003a001c00b84f3007e004402180030b8600e4200800f842e14b435a879f0e0a3744356824b00da11fc8f080271afa151c7a78d5b001e193432980290d1a02242d340178802010c01980730316177427982bb0d2201d432686b31aea134c2508020800f001c00583810072005c023802b039a1a62003c011010600940208145000a00ac016815712aa09840c18007061603f44a9402580360094023c00505190096005895f220d006e01c823480270094009801a808b128400f40418072002a014c029002100de01c8184805700dc008c02b007200143d48010807f006401e403792be0a3200ec03901b1001e003803680030074000403d800e0322001c007000500ee07f8000807300040038076805f041c000402d800e02ea015c00704c500961508000804702ac000401b814e0002009c17b0001004608c80078002004470080010022006c0528001000e008c00980108037000400380230022177c009c2a7012609c2003c0010046004400381b9055d001e00080230022006c00381b903f9001e00080071c82008c0128435008600ac041824d025e01b40098295056203640c882912076287c35686130a0a1cf41f9854f032e418c7e285a309521d743d985e30c6a28b2015c001002206e40008011084202bc1568b0b054e0a4488b8227045e375405380a108c2016403c40258002008c00881b904d9008e0118435000e1ea411640238046000400880070f52068c10f80928047001c00d8251004607bc0ee85470131008e003825100da36e435691e10002001c00d8db90d621ab4021804d006601b40fc80c102160fcc34b83690a8a07247954013800206e4008c0010022004c1328019019d004e0008011019e0004003801b0022126c7dc818304a2069a008c0130036001c00881ee8027010c003812300663cba003c0011b8600040128013000e05c2009c5db0026008c003c1bb0002010c01a80af08f2013421a8025053a006c1488057053e151c000828900e2001c22987151a321b64173815902a9008e0008023090a06ec23c80431af6148c831801b051a0a248bd873e804b00040dc8001000a01bc1464023822a000200dc0230032006c01640238002006c01585e30046084c23c8043009a004c1468033090a009470a8d7b0106148c0a382530d5a1cf4223402b80460094017801b005600043b4873500a2002a017c025004600bc021402ba0d60b7a012c0010046178c00d801300860a74132826d00da3e2421a84790d5a1cf4374854504362752011c0010026006c0b880230002006c00980250db6033a012c01b0536000409e8043006613b443980831f121ab403681dd21de151491f401b80020ab458580af02ea006c084802b1d9e0092017c13d09da00cc43982de805b000403780ce8047075400040139b86000601c8023011a004c000801900fe38547dc80fb013e02b404b402380260004011814f039600e2009c0a900020064064802d0136004c08f8001003201fc0418655085a1ea404680b1005e393c04b402d8002020c01c801900fe004c08f865509da3fec0164039824e0002009c013013613b40548001003201fc0418013013619548e440138002006406480010026072c046402f8002006403f80a9007602da016cfb9012d00a629682191dc5009e14182150589000605480010f520232000c0010139007e01c8fd9087d00760838dc3163a01dc04182170412151c0388263030a060411640078286001a00ac085042d004e3d480a88023387c00540058026005c1c0800504ce370c4728015003a004400f802d02ce1744168401f8816010c00f812103e5007e2058043043209040c68381061600bc01389da8023010c0d081e90022049200ec0050026005c1c0801d0156014c29d8166803b005c1c080051b86004c106849b030604ac0a981128027005c00281070016007c014864d003a083414084a1028a134c3b687690de21b240488043007a004c0c1401d800a041c00e402984ce00a201ec01d006f0af4106402988d6155c88c401f9b86001200bc557010609ec23589e90a76433a008d1850d89002609c84a11e4e1da435386c9001100160008019013900060118005000201fc2c98011012e011c785827900790046000807f04ce0014034808f0432075c008809f0292383c041814501c10046000807f000a01a40478219006e164c008808305a6053c00f80a9007604b40608557010208ec4d2836912e643440f2810c8023000403f800500d2023c10c803703ae11ac2c9838104820c2c2ab8029007614f404381c903350016000807f08d609cc01180b102663e7a000c547000201a40548433007600140418e0f013e00440a7922b013500460088097000201a4054803b000a020c707809f04ea011c2c9903f08b6073c29e8e6703f60da427f8972800b051416740018022025c002805d013602a401d8000800b004404b8047000a424404d803b0089001604f812d0182004404b826b011e00d40418655015200ec00280a3036100460478037002201a401f809f0152142c01d8221002e)) (q (ReplayFast.packedGroup 3 0x62c15d84f3053e11fc2ee813b0942010c01a805f01ea06ec026843f165a350c15f4003800200143d4802080030074001803d001200e4008804100160004011802f042e0824212868308fe01c404186551026474a005c0390275002600185d9000e006c7e386b30dc6050c00480f909da0692004c0070022000c2e1801b1f8e1ad438290bd0d5a050c039806d0012007427980110d6a374401c800b01061094007400b806e0042004c02d0056099402781830fd607443f04007802a001400680070022102c0418043031a07840b78009001500360038043001a001c0088013094200c200ac007031a0102009c139000f) (ReplayFast.packedGroup 1 0x38001000a000c09d84a100860024023807d01f204e47408f2c80130004002800302761284021818b05760024326801e8013000400280190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29871 : (runProg 6 (evenMask 217) (s29871,get4 s29871 0) p29871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h74 h85 h100 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4020 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,Z5361,Z935,Z935⟩,⟨Z1606,Z6957,Z1606,Z1606⟩,(R u121 Z2944 121)⟩,⟨⟨Z289,Z4267,Z289,Z289⟩,⟨Z1154,(R Z6064 u98 98),Z1154,Z1154⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z7312 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u108 Z610 108),Z4528,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6364 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2547,(R (R Z7652 u99 99) u104 104),Z2547,Z2547⟩,Z3545⟩,⟨⟨Z771,(R Z4812 u8 8),Z771,Z771⟩,⟨Z1500,(R Z6729 u68 68),Z1500,Z1500⟩,Z2790,Z3783⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),Z5490,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1646,(R Z7007 u99 99),Z1646,Z1646⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z347 u69 69),Z4312,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1188 85),(R Z6130 u98 98),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u46 (R u10 Z2135 10) 46),(R Z7401 u98 98),(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,Z3341⟩,⟨⟨(R u10 Z672 10),(R Z4640 u124 124),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1364 27),Z6488,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2592 u98 98),(R (R Z7745 u98 98) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3602⟩,⟨⟨(R Z799 u8 8),Z4960,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1519,(R Z6791 u68 68),Z1519,Z1519⟩,Z2817,Z3825⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4140,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1106,(R Z5970 u68 68),Z1106,Z1106⟩,⟨(R (R Z1735 u36 36) u38 38),Z7083,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4364,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1222 u8 8),(R Z6255 u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2320 101),(R (R Z7445 u98 98) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3388⟩,⟨⟨(R u10 Z688 10),(R Z4700 u124 124),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1390 91),(R (R Z6537 u98 98) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 (R u100 Z2692 100) 116),Z3645⟩,⟨⟨Z826,Z5116,Z826,Z826⟩,⟨Z1539,(R (R (R Z6848 u68 68) u99 99) u104 104),Z1539,Z1539⟩,Z2858,Z3868⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4224,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1128 85),Z6041,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1896 101),(R Z7134 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u27 Z522 27),Z4456,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1241,(R Z6313 u99 99),Z1241,Z1241⟩,⟨(R u47 Z2401 47),(R Z7514 u104 104),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3470⟩,⟨⟨Z729,(R Z4766 u8 8),Z729,Z729⟩,⟨(R u91 Z1425 91),(R Z6618 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3719⟩,⟨⟨Z896,Z5320,Z896,Z896⟩,⟨(R u27 Z1560 27),(R Z6923 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u128 Z2900 128),(R Z3979 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4033 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R Z5370 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z6979,Z1618,Z1618⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z296 u69 69),Z4272,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1167,(R Z6071 u104 104),Z1167,Z1167⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7340,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z642 u45 45),(R Z4543 u124 124),(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u10 Z1321 10),Z6394,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2559,(R Z7665 u104 104),Z2559,Z2559⟩,Z3564⟩,⟨⟨(R Z775 u111 111),(R Z4836 u8 8),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1504,(R Z6745 u68 68),Z1504,Z1504⟩,Z2801,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,Z5515,Z1026,Z1026⟩,⟨(R u128 Z1650 128),Z7053,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z352 u69 69),Z4324,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1194,(R Z6137 u104 104),Z1194,Z1194⟩,⟨(R u47 Z2181 47),Z7409,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3357⟩,⟨⟨(R u10 Z676 10),Z4656,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1377 27),(R Z6501 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2616 u52 52),(R (R Z7774 u99 99) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3615⟩,⟨⟨Z806,Z5076,Z806,Z806⟩,⟨Z1527,(R Z6804 u68 68),Z1527,Z1527⟩,Z2829,Z3835⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,⟨Z1110,(R Z5986 u68 68),Z1110,Z1110⟩,⟨Z1791,(R Z7087 u104 104),Z1791,Z1791⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z460 10),Z4400,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1227 u8 8),Z6286,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 Z2345 46),(R Z7458 u99 99),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3415⟩,⟨⟨Z699,Z4716,Z699,Z699⟩,⟨(R u27 Z1395 27),(R Z6557 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2706 37),Z3665⟩,⟨⟨Z830,Z5195,Z830,Z830⟩,⟨Z1544,(R Z6881 u68 68),Z1544,Z1544⟩,Z2869,Z3879⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4240,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1132,Z6045,Z1132,Z1132⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7149 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u91 Z548 91),Z4468,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1248,Z6337,Z1248,Z1248⟩,⟨Z2435,(R Z7528 u98 98),Z2435,Z2435⟩,Z3483⟩,⟨⟨Z738,(R Z4785 u8 8),Z738,Z738⟩,⟨Z1447,(R Z6624 u104 104),Z1447,Z1447⟩,Z2758,Z3745⟩,⟨⟨Z906,Z5329,Z906,Z906⟩,⟨(R u27 Z1570 27),Z6934,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2923 57),(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4040 u8 8) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R Z5400 u124 124),Z989,Z989⟩,⟨(R Z1629 u64 64),(R Z6984 u104 104),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z322 u8 8),Z4288,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1177 85),Z6094,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),(R (R Z7353 u98 98) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z654,Z4596,Z654,Z654⟩,⟨Z1348,(R Z6458 u99 99),Z1348,Z1348⟩,⟨(R Z2565 u52 52),(R Z7695 u98 98),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3574⟩,⟨⟨Z783,(R Z4857 u8 8),Z783,Z783⟩,⟨Z1509,(R (R Z6771 u68 68) u104 104),Z1509,Z1509⟩,Z2805,Z3813⟩⟩,⟨⟨⟨Z35,(R Z4112 u124 124),Z35,Z35⟩,⟨(R Z1036 u68 68),Z5849,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1659,Z7068,Z1659,Z1659⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z393,Z4344,Z393,Z393⟩,⟨Z1205,Z6158,Z1205,Z1205⟩,⟨(R (R Z2222 u99 99) u111 111),Z7431,(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3375⟩,⟨⟨(R u46 Z680 46),Z4668,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1381 91),Z6521,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2646 u99 99),Z3632⟩,⟨⟨Z815,Z5086,Z815,Z815⟩,⟨Z1531,(R (R Z6829 u68 68) u98 98),Z1531,Z1531⟩,Z2847,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4176,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R (R Z5992 u68 68) u98 98),Z1114,Z1114⟩,⟨(R u37 Z1883 37),(R Z7110 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u46 Z3168 46)⟩,⟨⟨(R u10 Z475 10),Z4416,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1232,Z6302,Z1232,Z1232⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7486,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3437⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4732,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u27 Z1400 27),(R Z6562 u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2729 101),Z3689⟩,⟨⟨(R u65 Z866 65),Z5218,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,(R Z6891 u98 98),Z1548,Z1548⟩,(R (R Z2885 u52 52) u64 64),Z3884⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4253,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1136,Z6053,Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z7296,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z3246 128)⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨Z1252,Z6342,Z1252,Z1252⟩,⟨(R u46 Z2450 46),(R Z7544 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3495⟩,⟨⟨(R u47 Z744 47),(R Z4795 u8 8),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u85 Z1475 85),(R Z6715 u68 68),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2766,Z3750⟩,⟨⟨Z922,Z5345,Z922,Z922⟩,⟨(R u91 Z1584 91),(R Z6938 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2931 121),(R Z3995 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z5432,Z1001,Z1001⟩,⟨Z1640,(R Z6998 u98 98),Z1640,Z1640⟩,(R u121 Z2977 121)⟩,⟨⟨Z331,(R Z4301 u124 124),Z331,Z331⟩,⟨Z1183,Z6114,Z1183,Z1183⟩,⟨Z2117,(R (R Z7362 u99 99) u104 104),Z2117,Z2117⟩,Z3322⟩,⟨⟨(R Z668 u69 69),Z4616,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1356 u74 74),(R Z6463 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u116 Z2578 116),(R Z7710 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3589⟩,⟨⟨Z790,Z4905,Z790,Z790⟩,⟨Z1513,(R (R Z6783 u68 68) u98 98),Z1513,Z1513⟩,Z2810,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5955 u68 68),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7073 u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z4355,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1212,Z6246,Z1212,Z1212⟩,⟨(R u108 (R u100 Z2260 100) 108),(R Z7436 u104 104),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3382⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R Z4684 u124 124),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1385 91),(R (R Z6533 u98 98) u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 (R u100 Z2683 100) 116),Z3639⟩,⟨⟨Z820,Z5093,Z820,Z820⟩,⟨Z1535,(R (R (R Z6839 u68 68) u98 98) u99 99),Z1535,Z1535⟩,Z2854,Z3862⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1124 85),(R Z6018 u68 68),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1891 101),(R Z7120 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u10 Z482 10),Z4436,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1237,(R Z6309 u98 98),Z1237,Z1237⟩,⟨(R u47 Z2389 47),(R Z7504 u104 104),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3446⟩,⟨⟨Z724,(R Z4757 u8 8),Z724,Z724⟩,⟨(R u27 Z1404 27),(R Z6589 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2738 101),Z3694⟩,⟨⟨Z887,Z5313,Z887,Z887⟩,⟨Z1553,Z6899,Z1553,Z1553⟩,(R u128 (R u116 Z2890 116) 128),Z3954⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4261,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1140,Z6060,Z1140,Z1140⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7304,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u10 Z576 10),(R Z4504 u124 124),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6358,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2499 57),(R (R Z7643 u98 98) u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3512⟩,⟨⟨Z755,(R Z4802 u8 8),Z755,Z755⟩,⟨Z1483,(R (R Z6721 u68 68) u98 98),Z1483,Z1483⟩,(R Z2776 u38 38),Z3757⟩,⟨⟨Z931,Z5351,Z931,Z931⟩,⟨(R u91 Z1591 91),(R Z6949 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2940 121),(R Z4004 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4024 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z941 27),Z5362,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1608,(R Z6972 u98 98),Z1608,Z1608⟩,(R u121 Z2945 121)⟩,⟨⟨Z290,Z4268,Z290,Z290⟩,⟨Z1155,(R Z6066 u99 99),Z1155,Z1155⟩,⟨(R u37 Z1974 37),(R Z7333 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4532,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6366 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2548,(R Z7657 u99 99),Z2548,Z2548⟩,Z3546⟩,⟨⟨(R Z772 u111 111),(R Z4826 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1501,(R Z6733 u68 68),Z1501,Z1501⟩,Z2794,Z3784⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z5503 u124 124),Z1016,Z1016⟩,⟨(R u128 Z1647 128),(R Z7013 u104 104),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z348 u69 69),Z4316,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1189 85),(R Z6131 u98 98),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u46 (R u10 Z2136 10) 46),(R Z7402 u99 99),(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,Z3351⟩,⟨⟨Z673,Z4644,Z673,Z673⟩,⟨(R u27 Z1365 27),(R Z6494 u98 98),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2594,(R (R Z7746 u98 98) u104 104),Z2594,Z2594⟩,Z3603⟩,⟨⟨(R Z801 u8 8),Z5058,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1524,(R (R Z6796 u68 68) u98 98),Z1524,Z1524⟩,Z2819,Z3828⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4144,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1107,(R Z5972 u68 68),Z1107,Z1107⟩,⟨(R Z1737 u38 38),Z7084,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4368,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1223,(R Z6262 u104 104),Z1223,Z1223⟩,⟨(R u101 Z2322 101),(R Z7450 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3390⟩,⟨⟨(R u46 (R u10 Z689 10) 46),Z4704,(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u91 Z1392 91),(R (R Z6538 u98 98) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R u116 Z2695 116) u124 124),Z3651⟩,⟨⟨Z827,Z5118,Z827,Z827⟩,⟨Z1540,(R (R Z6853 u68 68) u99 99),Z1540,Z1540⟩,Z2859,Z3873⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4228,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1129 85),Z6042,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1898 101),(R Z7135 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3202⟩,⟨⟨(R u27 Z531 27),(R Z4460 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1243,(R Z6315 u99 99),Z1243,Z1243⟩,⟨(R u47 (R Z2403 u45 45) 47),Z7519,(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3472⟩,⟨⟨(R u47 Z731 47),(R Z4769 u8 8),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1426 91),(R Z6619 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2753,Z3721⟩,⟨⟨Z898,Z5325,Z898,Z898⟩,⟨(R u27 Z1564 27),(R Z6924 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u128 (R u116 Z2903 116) 128),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4035 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z5371,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z6980,Z1620,Z1620⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z297 u69 69),Z4279,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1170 u21 21),(R Z6072 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z7343 u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z643 u45 45),(R Z4544 u124 124),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u10 Z1324 10),(R Z6454 u98 98),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2560,(R (R Z7688 u98 98) u99 99),Z2560,Z2560⟩,Z3566⟩,⟨⟨(R Z776 u111 111),(R Z4838 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1505,(R Z6764 u68 68),Z1505,Z1505⟩,Z2802,Z3792⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),(R Z5518 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1651 128),(R Z7058 u98 98),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z381,Z4328,Z381,Z381⟩,⟨Z1199,(R Z6138 u104 104),Z1199,Z1199⟩,⟨(R u47 Z2188 47),(R Z7424 u98 98),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3359⟩,⟨⟨(R u10 Z677 10),Z4657,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1378 91),(R Z6502 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2618 u52 52),(R Z7794 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3616⟩,⟨⟨Z808,Z5077,Z808,Z808⟩,⟨Z1528,(R (R Z6819 u68 68) u98 98),Z1528,Z1528⟩,Z2830,Z3839⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4164,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R (R Z5989 u68 68) u98 98),Z1111,Z1111⟩,⟨(R u37 Z1878 37),Z7092,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z3155⟩,⟨⟨(R u10 Z463 10),Z4404,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1228,Z6288,Z1228,Z1228⟩,⟨(R u46 Z2348 46),(R Z7459 u99 99),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3417⟩,⟨⟨Z700,Z4720,Z700,Z700⟩,⟨(R u27 Z1396 27),(R Z6558 u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 Z2708 37),Z3666⟩,⟨⟨(R Z852 u21 21),Z5202,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1545,Z6886,Z1545,Z1545⟩,Z2875,Z3880⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4247,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1133,Z6046,Z1133,Z1133⟩,⟨(R u101 Z1941 101),(R Z7150 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u47 Z3231 47)⟩,⟨⟨(R u91 Z550 91),Z4472,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1249,Z6338,Z1249,Z1249⟩,⟨(R u47 (R u46 Z2437 46) 47),(R Z7529 u98 98),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3489⟩,⟨⟨(R u47 Z739 47),(R Z4786 u8 8),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1469 u21 21),Z6702,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2760,Z3746⟩,⟨⟨Z908,Z5338,Z908,Z908⟩,⟨(R u27 Z1571 27),Z6935,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2924 57),(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4043 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,Z5401,Z992,Z992⟩,⟨(R Z1630 u64 64),Z6989,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z323 u8 8),Z4292,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1178 85),Z6095,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2086 u45 45),(R (R Z7354 u98 98) u104 104),(R Z2086 u45 45),(R Z2086 u45 45)⟩,Z3317⟩,⟨⟨Z660,Z4604,Z660,Z660⟩,⟨Z1351,(R Z6459 u99 99),Z1351,Z1351⟩,⟨(R u116 Z2568 116),(R (R Z7697 u99 99) u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3575⟩,⟨⟨Z784,(R Z4885 u8 8),Z784,Z784⟩,⟨Z1510,(R Z6779 u68 68),Z1510,Z1510⟩,Z2806,Z3814⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1070 85),Z5907,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7070,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4348,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1206,Z6162,Z1206,Z1206⟩,⟨(R u108 (R u100 Z2251 100) 108),Z7432,(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3376⟩,⟨⟨(R u46 Z681 46),Z4672,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1382 91),Z6522,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u116 (R u100 Z2676 100) 116),Z3633⟩,⟨⟨Z817,Z5088,Z817,Z817⟩,⟨Z1532,(R (R Z6830 u68 68) u99 99),Z1532,Z1532⟩,Z2850,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4180 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,(R (R Z5994 u68 68) u99 99),Z1115,Z1115⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z7115,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u10 Z478 10),Z4420,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1233,Z6305,Z1233,Z1233⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7501,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3441⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4752 u8 8),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u27 Z1401 27),(R Z6564 u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2732 101),Z3690⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5220,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1549,(R Z6892 u99 99),Z1549,Z1549⟩,(R u116 Z2886 116),Z3886⟩⟩,⟨⟨⟨Z247,Z4255,Z247,Z247⟩,⟨Z1137,Z6054,Z1137,Z1137⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z7297 u98 98),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R Z3263 u111 111)⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨Z1253,Z6343,Z1253,Z1253⟩,⟨(R u128 (R u108 Z2480 108) 128),(R Z7633 u98 98),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3508⟩,⟨⟨Z751,(R Z4797 u8 8),Z751,Z751⟩,⟨Z1476,(R Z6717 u68 68),Z1476,Z1476⟩,Z2768,Z3752⟩,⟨⟨Z924,Z5348,Z924,Z924⟩,⟨(R u91 Z1585 91),Z6943,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2934 121),(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z5434,Z1003,Z1003⟩,⟨(R u128 Z1641 128),(R Z6999 u98 98),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2978 121)⟩,⟨⟨Z332,(R Z4303 u124 124),Z332,Z332⟩,⟨Z1184,Z6122,Z1184,Z1184⟩,⟨(R u46 Z2122 46),(R Z7374 u104 104),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3327⟩,⟨⟨(R Z669 u69 69),Z4624,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1357 u74 74),(R Z6464 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u116 Z2580 116),(R (R (R Z7733 u98 98) u99 99) u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3593⟩,⟨⟨Z793,Z4906,Z793,Z793⟩,⟨Z1515,(R (R Z6784 u68 68) u99 99),Z1515,Z1515⟩,Z2811,Z3820⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4129,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5956 u68 68),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7074 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z3105⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z4356,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1214,Z6250,Z1214,Z1214⟩,⟨(R u108 (R u100 Z2264 100) 108),Z7441,(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3384⟩,⟨⟨Z685,Z4688,Z685,Z685⟩,⟨(R u91 Z1387 91),(R (R Z6534 u98 98) u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 (R u100 Z2685 100) 116),Z3641⟩,⟨⟨Z823,Z5095,Z823,Z823⟩,⟨Z1536,(R (R (R Z6840 u68 68) u98 98) u104 104),Z1536,Z1536⟩,Z2855,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1125 85),(R Z6022 u68 68),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1892 101),Z7125,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u10 Z484 10),Z4444,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1238,(R Z6310 u98 98),Z1238,Z1238⟩,⟨(R u47 Z2390 47),Z7509,(R u47 Z2390 47),(R u47 Z2390 47)⟩,Z3447⟩,⟨⟨Z726,(R Z4759 u8 8),Z726,Z726⟩,⟨(R u91 Z1421 91),(R Z6590 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2740 101),Z3696⟩,⟨⟨Z888,Z5314,Z888,Z888⟩,⟨(R u27 Z1554 27),Z6917,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2892 116),Z3966⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4263,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1141,(R Z6061 u98 98),Z1141,Z1141⟩,⟨(R u37 Z1970 37),Z7305,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u10 Z579 10),Z4508,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6361 u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2503 57),(R (R Z7644 u98 98) u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3515⟩,⟨⟨Z758,(R Z4809 u8 8),Z758,Z758⟩,⟨(R u85 Z1487 85),(R (R Z6722 u68 68) u99 99),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2777 u38 38),Z3775⟩,⟨⟨Z932,Z5352,Z932,Z932⟩,⟨(R u91 Z1592 91),(R Z6950 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2941 121),(R Z4008 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5364,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,(R Z6973 u99 99),Z1614,Z1614⟩,Z2946⟩,⟨⟨(R Z294 u69 69),Z4269,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1156,(R Z6069 u104 104),Z1156,Z1156⟩,⟨(R u101 Z2000 101),(R Z7334 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6370 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2551,(R Z7658 u99 99),Z2551,Z2551⟩,Z3550⟩,⟨⟨(R Z773 u111 111),(R Z4827 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1502,(R (R Z6738 u68 68) u98 98),Z1502,Z1502⟩,Z2797,Z3786⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),Z5508,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1648 128),(R Z7014 u104 104),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z349 u69 69),Z4319,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1190 85),(R Z6132 u98 98),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2168 u74 74) u98 98) u110 110),(R Z7403 u104 104),(R (R (R Z2168 u74 74) u98 98) u110 110),(R (R (R Z2168 u74 74) u98 98) u110 110)⟩,Z3352⟩,⟨⟨Z674,Z4648,Z674,Z674⟩,⟨(R u27 Z1371 27),(R Z6496 u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2606,(R Z7766 u98 98),Z2606,Z2606⟩,Z3613⟩,⟨⟨(R Z803 u8 8),Z5073,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,(R (R Z6797 u68 68) u99 99),Z1525,Z1525⟩,Z2824,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5974 u68 68),Z1108,Z1108⟩,⟨(R Z1787 u36 36),(R Z7085 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4372,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1224 u8 8),(R Z6264 u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 Z2341 46),(R Z7451 u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3412⟩,⟨⟨(R u46 (R u10 Z690 10) 46),Z4708,(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1393 91),(R (R Z6539 u98 98) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2700,Z3661⟩,⟨⟨Z828,Z5163,Z828,Z828⟩,⟨Z1542,(R (R Z6860 u68 68) u104 104),Z1542,Z1542⟩,Z2862,Z3874⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4232,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1130 85),Z6043,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1899 101),(R (R Z7137 u99 99) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z3209 u110 110)⟩,⟨⟨Z534,Z4463,Z534,Z534⟩,⟨Z1244,(R Z6318 u104 104),Z1244,Z1244⟩,⟨(R u47 (R Z2404 u45 45) 47),(R (R Z7522 u98 98) u99 99),(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3475⟩,⟨⟨(R u47 Z733 47),(R Z4778 u8 8),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1428 91),(R Z6620 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2755,Z3742⟩,⟨⟨Z901,Z5327,Z901,Z901⟩,⟨(R u27 Z1565 27),Z6930,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2915 57),(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4036 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z5372,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1623,(R Z6982 u98 98),Z1623,Z1623⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z298 u69 69),Z4280,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1175 85),Z6090,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7345 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z644 u45 45),Z4548,(R Z644 u45 45),(R Z644 u45 45)⟩,⟨Z1329,(R Z6456 u98 98),Z1329,Z1329⟩,⟨(R Z2562 u52 52),(R (R Z7689 u98 98) u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3570⟩,⟨⟨Z777,(R Z4853 u8 8),Z777,Z777⟩,⟨Z1506,(R (R Z6769 u68 68) u98 98),Z1506,Z1506⟩,Z2803,Z3810⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1030 116),(R Z5581 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1652 128),(R Z7059 u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z382,Z4336,Z382,Z382⟩,⟨Z1201,(R Z6139 u104 104),Z1201,Z1201⟩,⟨(R Z2194 u44 44),(R Z7425 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3372⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z4660,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u91 Z1379 91),(R Z6503 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u116 Z2621 116),(R Z7815 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3619⟩,⟨⟨Z811,Z5081,Z811,Z811⟩,⟨Z1529,(R (R Z6820 u68 68) u99 99),Z1529,Z1529⟩,Z2841,Z3841⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,(R (R Z5990 u68 68) u98 98),Z1112,Z1112⟩,⟨(R u37 Z1880 37),(R Z7108 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3158⟩,⟨⟨(R u10 Z471 10),Z4408,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1229,Z6294,Z1229,Z1229⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z7465 u104 104),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3420⟩,⟨⟨Z705,(R Z4724 u124 124),Z705,Z705⟩,⟨(R u27 Z1398 27),(R Z6559 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2712 37),Z3668⟩,⟨⟨(R u65 Z859 65),Z5206,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1546,Z6887,Z1546,Z1546⟩,(R (R Z2881 u52 52) u64 64),Z3881⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4248,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1134,Z6047,Z1134,Z1134⟩,⟨(R (R (R Z1957 u98 98) u104 104) u110 110),Z7293,(R (R (R Z1957 u98 98) u104 104) u110 110),(R (R (R Z1957 u98 98) u104 104) u110 110)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u91 Z555 91),Z4480,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1250,Z6339,Z1250,Z1250⟩,⟨(R u47 (R u46 Z2439 46) 47),(R (R Z7531 u99 99) u104 104),(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3491⟩,⟨⟨(R u47 Z740 47),(R Z4787 u8 8),(R u47 Z740 47),(R u47 Z740 47)⟩,⟨Z1470,Z6704,Z1470,Z1470⟩,Z2762,Z3747⟩,⟨⟨Z909,Z5340,Z909,Z909⟩,⟨(R u27 Z1572 27),(R Z6936 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2929 57),(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4044 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,(R Z5415 u124 124),Z995,Z995⟩,⟨(R Z1631 u64 64),(R (R Z6992 u98 98) u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z324 u8 8),Z4296,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1180,Z6106,Z1180,Z1180⟩,⟨(R u121 Z2109 121),(R Z7359 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3319⟩,⟨⟨(R Z665 u69 69),Z4608,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1354 u74 74),(R Z6461 u104 104),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u116 Z2571 116),(R Z7702 u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3577⟩,⟨⟨Z787,(R Z4890 u8 8),Z787,Z787⟩,⟨Z1511,(R Z6781 u68 68),Z1511,Z1511⟩,Z2807,Z3816⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4120,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5953 u68 68),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7071,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z4352,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1208,Z6233,Z1208,Z1208⟩,⟨(R u108 (R u100 Z2254 100) 108),(R Z7434 u98 98),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,Z3378⟩,⟨⟨(R u10 Z682 10),Z4676,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1383 91),Z6523,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u116 Z2677 116),Z3635⟩,⟨⟨Z818,Z5089,Z818,Z818⟩,⟨Z1533,(R (R Z6831 u68 68) u104 104),Z1533,Z1533⟩,Z2852,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4184,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1122 85),(R (R Z5998 u68 68) u104 104),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1889 101),(R Z7118 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u10 Z480 10),Z4424,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1234,Z6307,Z1234,Z1234⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z7502 u98 98),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3443⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4753 u8 8),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1402 27),(R (R Z6570 u99 99) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2734 101),Z3691⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5221,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1550,(R Z6893 u104 104),Z1550,Z1550⟩,(R u128 Z2887 128),Z3914⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4256,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1138,Z6055,Z1138,Z1138⟩,⟨(R u37 Z1961 37),(R Z7298 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u10 Z566 10),Z4496,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1254,Z6354,Z1254,Z1254⟩,⟨(R u57 Z2490 57),(R Z7635 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3509⟩,⟨⟨Z752,(R Z4799 u8 8),Z752,Z752⟩,⟨(R u85 Z1481 85),(R Z6719 u68 68),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2771,Z3754⟩,⟨⟨Z927,(R Z5349 u124 124),Z927,Z927⟩,⟨(R u91 Z1586 91),Z6944,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2935 121),(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z5436,Z1006,Z1006⟩,⟨(R u128 Z1642 128),(R (R Z7001 u99 99) u104 104),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u121 Z2979 121)⟩,⟨⟨Z334,(R Z4304 u124 124),Z334,Z334⟩,⟨(R u85 Z1186 85),Z6126,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u46 (R u10 Z2124 10) 46),(R Z7375 u104 104),(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,Z3337⟩,⟨⟨(R Z670 u69 69),Z4632,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1358 u74 74),Z6482,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u116 Z2582 116),(R (R Z7738 u98 98) u99 99),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3596⟩,⟨⟨Z796,Z4922,Z796,Z796⟩,⟨Z1516,(R (R Z6785 u68 68) u104 104),Z1516,Z1516⟩,Z2813,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5958 u68 68),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7079,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z406,(R Z4360 u124 124),Z406,Z406⟩,⟨Z1216,(R Z6253 u98 98),Z1216,Z1216⟩,⟨(R u108 (R u100 Z2267 100) 108),Z7442,(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,Z3385⟩,⟨⟨(R u46 Z686 46),Z4692,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1388 91),(R (R Z6535 u98 98) u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2686 116),Z3642⟩,⟨⟨Z824,Z5096,Z824,Z824⟩,⟨Z1537,(R (R Z6845 u68 68) u98 98),Z1537,Z1537⟩,Z2856,Z3864⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4208,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u85 Z1126 85),Z6030,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1894 101),(R (R Z7128 u98 98) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u10 Z485 10),Z4448,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1239,(R Z6311 u98 98),Z1239,Z1239⟩,⟨(R u47 Z2391 47),(R Z7512 u98 98),(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3449⟩,⟨⟨Z727,(R Z4762 u8 8),Z727,Z727⟩,⟨(R u91 Z1422 91),(R Z6594 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3706⟩,⟨⟨Z894,Z5316,Z894,Z894⟩,⟨(R u27 Z1558 27),Z6921,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u128 (R u116 Z2896 116) 128),(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z287,Z4264,Z287,Z287⟩,⟨Z1147,(R Z6062 u98 98),Z1147,Z1147⟩,⟨(R u37 Z1971 37),(R Z7310 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z590 u44 44),Z4512,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6362 u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2537,(R Z7649 u98 98),Z2537,Z2537⟩,Z3538⟩,⟨⟨Z761,(R (R Z4810 u8 8) u124 124),Z761,Z761⟩,⟨(R u85 Z1493 85),(R (R Z6723 u68 68) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2778 u38 38),Z3776⟩,⟨⟨Z933,Z5356,Z933,Z933⟩,⟨(R u91 Z1596 91),(R Z6951 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2942 121),(R Z4015 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4032 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),Z5366,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1617,(R Z6974 u104 104),Z1617,Z1617⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z295 u69 69),Z4271,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1158,(R Z6070 u104 104),Z1158,Z1158⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z7335 u104 104),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z640 u45 45),Z4540,(R Z640 u45 45),(R Z640 u45 45)⟩,⟨Z1307,Z6390,Z1307,Z1307⟩,⟨Z2558,(R Z7664 u104 104),Z2558,Z2558⟩,Z3551⟩,⟨⟨(R Z774 u111 111),(R Z4829 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1503,(R (R Z6740 u68 68) u104 104),Z1503,Z1503⟩,Z2800,Z3787⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1022 116),Z5510,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1649,Z7034,Z1649,Z1649⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z350 u69 69),Z4320,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1193,(R Z6134 u99 99),Z1193,Z1193⟩,⟨Z2170,Z7408,Z2170,Z2170⟩,Z3353⟩,⟨⟨(R u46 Z675 46),Z4652,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1372 27),(R Z6498 u99 99),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2613,(R (R Z7773 u99 99) u104 104),Z2613,Z2613⟩,Z3614⟩,⟨⟨Z805,Z5075,Z805,Z805⟩,⟨Z1526,(R (R Z6798 u68 68) u104 104),Z1526,Z1526⟩,Z2827,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R Z5982 u68 68),Z1109,Z1109⟩,⟨(R Z1788 u36 36),(R Z7086 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z450 65),Z4380,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),Z6282,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2342 46),(R (R Z7453 u99 99) u104 104),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3413⟩,⟨⟨(R u46 Z691 46),(R Z4712 u124 124),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1394,(R (R Z6540 u98 98) u104 104),Z1394,Z1394⟩,(R u37 Z2703 37),Z3663⟩,⟨⟨Z829,Z5174,Z829,Z829⟩,⟨Z1543,(R (R Z6861 u68 68) u104 104),Z1543,Z1543⟩,Z2863,Z3875⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4236,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1131 85),Z6044,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1901 101),(R Z7142 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3211⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1247,(R Z6320 u104 104),Z1247,Z1247⟩,⟨(R u47 (R Z2406 u45 45) 47),(R (R Z7523 u98 98) u104 104),(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3479⟩,⟨⟨Z735,(R Z4780 u8 8),Z735,Z735⟩,⟨(R Z1446 u124 124),(R Z6622 u104 104),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2757,Z3743⟩,⟨⟨Z904,Z5328,Z904,Z904⟩,⟨(R u27 Z1566 27),Z6932,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2917 57),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4037 u8 8) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,Z5383,Z985,Z985⟩,⟨(R Z1628 u64 64),(R Z6983 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2951 57)⟩,⟨⟨Z300,Z4287,Z300,Z300⟩,⟨(R u85 Z1176 85),Z6093,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7350,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z647,Z4552,Z647,Z647⟩,⟨Z1344,(R Z6457 u99 99),Z1344,Z1344⟩,⟨(R Z2563 u52 52),(R Z7694 u98 98),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3572⟩,⟨⟨Z780,(R Z4855 u8 8),Z780,Z780⟩,⟨Z1507,(R (R Z6770 u68 68) u99 99),Z1507,Z1507⟩,Z2804,Z3811⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1033 116),(R Z5829 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1653,(R Z7060 u104 104),Z1653,Z1653⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z387,Z4343,Z387,Z387⟩,⟨Z1202,(R Z6140 u104 104),Z1202,Z1202⟩,⟨(R u108 Z2200 108),(R Z7426 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3373⟩,⟨⟨Z679,(R Z4664 u124 124),Z679,Z679⟩,⟨(R u91 Z1380 91),(R Z6504 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u116 Z2627 116),Z3620⟩,⟨⟨Z814,(R Z5085 u124 124),Z814,Z814⟩,⟨Z1530,(R (R Z6821 u68 68) u104 104),Z1530,Z1530⟩,Z2842,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,(R (R Z5991 u68 68) u98 98),Z1113,Z1113⟩,⟨(R u37 Z1881 37),(R Z7109 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u10 Z472 10),(R Z4412 u124 124),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1230,Z6296,Z1230,Z1230⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R Z7466 u104 104),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3425⟩,⟨⟨Z711,(R Z4728 u124 124),Z711,Z711⟩,⟨(R u27 Z1399 27),(R Z6560 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u37 Z2714 37),Z3670⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5209,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1547,Z6889,Z1547,Z1547⟩,(R (R Z2884 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4252,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,Z6048,Z1135,Z1135⟩,⟨Z1958,Z7295,Z1958,Z1958⟩,(R u128 Z3239 128)⟩,⟨⟨(R u91 Z557 91),Z4484,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1251,Z6341,Z1251,Z1251⟩,⟨(R u47 Z2444 47),(R Z7543 u104 104),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3493⟩,⟨⟨(R u47 Z742 47),(R Z4788 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R Z1472 u21 21),(R Z6713 u68 68),(R Z1472 u21 21),(R Z1472 u21 21)⟩,Z2764,Z3749⟩,⟨⟨Z920,Z5341,Z920,Z920⟩,⟨(R u91 Z1580 91),(R Z6937 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2930 121),(R Z3993 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4048 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1000,Z5417,Z1000,Z1000⟩,⟨(R Z1632 u64 64),(R (R Z6993 u98 98) u104 104),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u57 Z2956 57)⟩,⟨⟨Z326,Z4300,Z326,Z326⟩,⟨Z1182,Z6110,Z1182,Z1182⟩,⟨Z2112,(R Z7360 u98 98),Z2112,Z2112⟩,Z3321⟩,⟨⟨(R Z666 u69 69),(R Z4612 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1355,(R Z6462 u104 104),Z1355,Z1355⟩,⟨Z2574,(R Z7709 u104 104),Z2574,Z2574⟩,Z3579⟩,⟨⟨Z789,(R Z4893 u8 8),Z789,Z789⟩,⟨Z1512,(R Z6782 u68 68),Z1512,Z1512⟩,Z2808,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5954 u68 68),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7072 u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z403 u104 104),Z4353,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1210,Z6235,Z1210,Z1210⟩,⟨(R u108 (R u100 Z2258 100) 108),(R Z7435 u99 99),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3380⟩,⟨⟨(R u10 Z683 10),Z4680,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1384 91),Z6526,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u116 (R u100 Z2679 100) 116),Z3637⟩,⟨⟨Z819,Z5091,Z819,Z819⟩,⟨Z1534,(R Z6836 u68 68),Z1534,Z1534⟩,Z2853,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1123 85),(R (R Z6000 u68 68) u104 104),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1890 101),(R Z7119 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u10 Z481 10),Z4428,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1235,Z6308,Z1235,Z1235⟩,⟨(R u47 Z2388 47),(R Z7503 u99 99),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3445⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4755 u8 8),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u27 Z1403 27),(R (R Z6572 u99 99) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3692⟩,⟨⟨Z883,Z5241,Z883,Z883⟩,⟨Z1552,Z6898,Z1552,Z1552⟩,Z2889,Z3946⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4260,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1139,Z6058,Z1139,Z1139⟩,⟨(R u37 Z1962 37),(R Z7299 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u10 Z567 10),Z4500,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6355,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2497 57),Z7640,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3510⟩,⟨⟨Z753,(R Z4800 u8 8),Z753,Z753⟩,⟨(R u85 Z1482 85),(R Z6720 u68 68),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2774 u38 38),Z3756⟩,⟨⟨Z930,Z5350,Z930,Z930⟩,⟨(R u91 Z1590 91),Z6948,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2939 121),(R Z4001 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1011 u52 52),Z5437,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1645 128),(R Z7006 u99 99),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2980 121)⟩,⟨⟨Z336,Z4308,Z336,Z336⟩,⟨(R u85 Z1187 85),(R Z6129 u98 98),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u46 Z2134 46),Z7399,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3339⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨(R u27 Z1363 27),Z6486,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2585,(R (R Z7739 u98 98) u99 99),Z2585,Z2585⟩,Z3598⟩,⟨⟨(R Z798 u8 8),Z4937,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1518,(R Z6790 u68 68),Z1518,Z1518⟩,Z2815,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4136,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R Z5966 u68 68),Z1095,Z1095⟩,⟨(R (R Z1734 u36 36) u38 38),Z7080,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4363,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1219,(R Z6254 u98 98),Z1219,Z1219⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z7444 u98 98) u99 99),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3386⟩,⟨⟨(R u46 Z687 46),Z4696,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1389 91),(R (R Z6536 u98 98) u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 (R u100 Z2689 100) 116),Z3644⟩,⟨⟨Z825,Z5100,Z825,Z825⟩,⟨Z1538,(R (R Z6846 u68 68) u98 98),Z1538,Z1538⟩,Z2857,Z3866⟩⟩,⟨⟨⟨Z149,Z4220,Z149,Z149⟩,⟨(R u85 Z1127 85),Z6038,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1895 101),(R (R Z7129 u98 98) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u27 Z518 27),Z4452,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1240,(R Z6312 u98 98),Z1240,Z1240⟩,⟨(R u47 Z2392 47),(R Z7513 u99 99),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3469⟩,⟨⟨(R u47 Z728 47),(R Z4764 u8 8),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1423 91),(R Z6617 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3716⟩,⟨⟨Z895,Z5318,Z895,Z895⟩,⟨(R u27 Z1559 27),(R Z6922 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2898 116),(R Z3977 u8 8)⟩⟩,⟨⟨⟨Z288,Z4265,Z288,Z288⟩,⟨Z1148,(R Z6063 u98 98),Z1148,Z1148⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z7311 u99 99),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u108 Z598 108),Z4520,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6363 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2541,(R Z7650 u98 98),Z2541,Z2541⟩,Z3539⟩,⟨⟨Z764,(R Z4811 u8 8),Z764,Z764⟩,⟨Z1496,(R Z6728 u68 68),Z1496,Z1496⟩,(R Z2779 u38 38),Z3780⟩,⟨⟨Z934,(R Z5360 u124 124),Z934,Z934⟩,⟨(R u91 Z1597 91),Z6956,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2943 121),(R Z4016 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29871 ok29871)
