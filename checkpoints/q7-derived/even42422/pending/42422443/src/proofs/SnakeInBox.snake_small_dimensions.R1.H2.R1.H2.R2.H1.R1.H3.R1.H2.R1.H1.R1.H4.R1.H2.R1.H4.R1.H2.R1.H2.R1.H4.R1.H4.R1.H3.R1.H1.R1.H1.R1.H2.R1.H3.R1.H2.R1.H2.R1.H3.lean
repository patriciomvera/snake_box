import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s14958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129749619998734) (lf 57349) (lf 57349)) (lf 4362477615) (lf 991273) (lf 105565196386356)) (node (node (lf 94568470126724) (lf 107759522054164) (lf 94568470126724) (lf 94568470126724)) (lf 68723839311931) (lf 17114833147) (lf 9150611967044938924060)) (node (node (lf 103914654638235) (lf 8707745996286051516448) (lf 103914654638235) (lf 103914654638235)) (lf 1892553) (lf 3260685) (lf 901171)) (node (node (lf 125905424130181) (lf 8117450194722365145136) (lf 125905424130181) (lf 125905424130181)) (lf 12839492374438441811996) (lf 3318163) (lf 76973196034060))) (node (node (node (lf 872488965) (lf 882808885621522446) (lf 872488965) (lf 872488965)) (lf 33538661720085) (lf 909393) (lf 117661166649416)) (node (node (lf 83418980732527781374738436) (lf 87971265249306) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139101174472885) (lf 9445872513900345000124) (lf 7822320299542938452008)) (node (node (lf 52229017165839) (lf 8117360116132747804708) (lf 52229017165839) (lf 52229017165839)) (lf 5839167571) (lf 3195163) (lf 630578720930889736)) (node (node (lf 15503581351) (lf 1153029265336959044) (lf 15503581351) (lf 15503581351)) (lf 70925010329693) (lf 1135006070465912884) (lf 693631313797922828))) (node (node (node (lf 1105927) (lf 846761396367736852) (lf 1105927) (lf 1105927)) (lf 1564839) (lf 2056437) (lf 136354475212896)) (node (node (lf 828750302635278472) (lf 8707655920994969059354) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738221944865) (lf 8658083937) (lf 9372062976718496792620)) (node (node (lf 53328528777241) (lf 9445795905419894161444) (lf 53328528777241) (lf 53328528777241)) (lf 14430150857) (lf 3408183) (lf 720650712538939400)) (node (node (lf 1417261) (lf 1153042459476607068) (lf 1417261) (lf 1417261)) (lf 7315693637) (lf 109961766567966) (lf 103363488743436))) (node (node (node (lf 900803497552822404) (lf 90167335747604) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416524441) (lf 16980549861) (lf 6641602571436743295004)) (node (node (lf 33537051025429) (lf 7231862355198526914592) (lf 33537051025429) (lf 33537051025429)) (lf 9445602264933595545760) (lf 141303956119745) (lf 9371954905720602493000)) (node (node (lf 1008911880453062808) (lf 129755526299716) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1117015867253227720) (lf 3244363) (lf 8117450172732132589576)) (node (lf 130304812884133) (lf 8121016421) (lf 138549740404776) (lf 882782500161093644)))) (node (node (node (node (lf 286727) (lf 1062934181702746126) (lf 286727) (lf 286727)) (lf 864788446912544936) (lf 1941613) (lf 105565599039546)) (node (node (lf 9961448981879698046982) (lf 129749620490260) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 33539064438813) (lf 70926889361469) (lf 7822176178857304195102)) (node (node (lf 121508719730843) (lf 1062937480238071840) (lf 121508719730843) (lf 121508719730843)) (lf 5436416069) (lf 3211535) (lf 107764152664132)) (node (node (lf 6641602578041397330052) (lf 1062946276331094064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 138553499295956) (lf 3408249) (lf 792710503452540940))) (node (node (node (lf 1409392645) (lf 120952453726222) (lf 1409392645) (lf 1409392645)) (lf 846777897163571364) (lf 7449747505) (lf 138551887888456)) (node (node (lf 5838725143) (lf 90170288537626) (lf 5838725143) (lf 5838725143)) (lf 4228341791) (lf 115457138711704186634616894) (lf 9150485872852442087464)) (node (node (lf 86441664369572614550798358) (lf 882795692287361060) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1744981) (lf 3408159) (lf 74774172778504)) (node (node (lf 31338833158153) (lf 107759522267204) (lf 31338833158153) (lf 31338833158153)) (lf 70925010329633) (lf 102265050841116) (lf 6493974566855176880140))) (node (node (node (lf 1122439) (lf 1062934181702746132) (lf 1122439) (lf 1122439)) (lf 9076653869361316282518) (lf 2023651) (lf 136354743648356)) (node (node (lf 102815008792731) (lf 8117450182627737239578) (lf 102815008792731) (lf 102815008792731)) (lf 96716463925156082222497824) (lf 70926889590881) (lf 8412616116499787612212)) (node (node (lf 106113677910173) (lf 11811815472) (lf 106113677910173) (lf 106113677910173)) (lf 16711950551) (lf 3440955) (lf 738665113061720072)) (node (node (lf 59926672416781) (lf 140746079191134) (lf 59926672416781) (lf 59926672416781)) (lf 130307497681093) (lf 138549069316126) (lf 129751768203276))) (node (node (node (lf 900812294652502148) (lf 15838576660) (lf 900812294652502148) (lf 900812294652502148)) (lf 94905178124558541550665754) (lf 991351) (lf 9150359765465805717532)) (node (node (lf 51131384569883) (lf 10738073632) (lf 51131384569883) (lf 51131384569883)) (lf 565315) (lf 3162371) (lf 9372063005305799114848)) (node (node (lf 1351717) (lf 15838576720) (lf 1351717) (lf 1351717)) (lf 6376104027) (lf 3211601) (lf 990866690986868744)) (node (lf 1062952877965025444) (lf 843849) (lf 102266124582956) (lf 76973196574732)))) (node (node (node (node (lf 1106053) (lf 87968312459278) (lf 1106053) (lf 1106053)) (lf 434227) (lf 16913375460) (lf 125356808634426)) (node (node (lf 14161240211) (lf 120953661784084) (lf 14161240211) (lf 14161240211)) (lf 68723839311925) (lf 114852565098911132447113276) (lf 6641602578033813061672)) (node (node (lf 121508719730829) (lf 87968312967200) (lf 121508719730829) (lf 121508719730829)) (lf 1646789) (lf 3391763) (lf 135804450750556)) (node (node (lf 8412526040113757855876) (lf 96764405989424) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 138553297895580) (lf 3219847) (lf 990868890009632780))) (node (node (node (lf 4630683653) (lf 120953661784078) (lf 4630683653) (lf 4630683653)) (lf 1098981675319574692) (lf 7315529777) (lf 136353669906516)) (node (node (lf 31337759285257) (lf 103364428267546) (lf 31337759285257) (lf 31337759285257)) (lf 12953575599) (lf 140204511772862) (lf 8486529186987256873000)) (node (node (lf 87971601793174) (lf 1062939679261327396) (lf 87971601793174) (lf 87971601793174)) (lf 12544308438262509879316) (lf 3277089) (lf 882780298318872584)) (node (node (lf 92919941079177) (lf 120952588042320) (lf 92919941079177) (lf 92919941079177)) (lf 15101304993) (lf 123155772080156) (lf 8117288045344570212364))) (node (node (node (lf 9740205152082650513412) (lf 846764694902669332) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8120639529) (lf 2007157) (lf 139654620758136)) (node (node (lf 102265051635858) (lf 84668704227354) (lf 102265051635858) (lf 102265051635858)) (lf 106115691323553) (lf 8658034785) (lf 9150593972437638709312)) (node (node (lf 106113677893785) (lf 140749300564016) (lf 106113677893785) (lf 106113677893785)) (lf 16711950549) (lf 3547567) (lf 9127575560)) (node (lf 11068532865974057410596) (lf 130307497435301) (lf 102265856147496) (lf 8117360102938608271372))) (node (node (node (lf 1155085) (lf 1062946276330831892) (lf 1155085) (lf 1155085)) (lf 855787295844221082) (lf 2089207) (lf 9371810766343270563868)) (node (node (lf 33537319477261) (lf 10738319392) (lf 33537319477261) (lf 33537319477261)) (lf 11953940559313576148996) (lf 3383707) (lf 1112510063635562508)) (node (node (lf 88255274414891845003001860) (lf 129757136912476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 68725987057749) (lf 3424597) (lf 1152996279988125704)) (node (lf 61027123585039) (lf 6912811049) (lf 117659287601196) (lf 9445723834631716569100)))) (node (node (node (node (lf 1335431) (lf 15838576654) (lf 1335431) (lf 1335431)) (lf 1532083) (lf 8523735087) (lf 123158187999296)) (node (node (lf 29139004497941) (lf 140746079059988) (lf 29139004497941) (lf 29139004497941)) (lf 139101174472891) (lf 141304224653501) (lf 8264916056523206393896)) (node (node (lf 990895282853224588) (lf 11006509092) (lf 990895282853224588) (lf 990895282853224588)) (lf 745539) (lf 3326229) (lf 76974940848136)) (node (node (lf 11342766243) (lf 990895279497248828) (lf 11342766243) (lf 11342766243)) (lf 69825364418591) (lf 3441021) (lf 5903651734897633214476))) (node (node (node (lf 13221568645) (lf 129749754937358) (lf 13221568645) (lf 13221568645)) (lf 1564857) (lf 8657707057) (lf 136353804124246)) (node (node (lf 10268893321) (lf 129752707727386) (lf 10268893321) (lf 10268893321)) (lf 17114325179) (lf 70927023841345) (lf 7084360466799689891884)) (node (node (lf 1318945) (lf 1062939679261442084) (lf 1318945) (lf 1318945)) (lf 16443482325) (lf 3309861) (lf 74774172827656)) (node (node (lf 101716168319113) (lf 129749620605008) (lf 101716168319113) (lf 101716168319113)) (lf 15504023779) (lf 139648446742556) (lf 8117306059743079727116))) (node (node (node (lf 92919001325701) (lf 87968312459284) (lf 92919001325701) (lf 92919001325701)) (lf 16711622837) (lf 8389566549) (lf 7379454319987958022172)) (node (node (lf 18143888236557) (lf 8707854079378573721626) (lf 18143888236557) (lf 18143888236557)) (lf 106115288670369) (lf 141304359002361) (lf 8265096218100487585864)) (node (node (lf 1008894837821505688) (lf 140750105870396) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 16711852185) (lf 3260741) (lf 792708306576998408)) (node (lf 103915728511117) (lf 1099004218327990436) (lf 123156577386536) (lf 882782498147827724))) (node (node (node (lf 94568470126724) (lf 1062952873400696852) (lf 94568470126724) (lf 94568470126724)) (lf 1548349) (lf 1153058410315284664) (lf 8412670146501176623132)) (node (node (lf 51129237020685) (lf 792721502729797664) (lf 51129237020685) (lf 51129237020685)) (lf 125357748953220) (lf 3326217) (lf 98417297195044)) (node (node (lf 99517413531813) (lf 901214) (lf 99517413531813) (lf 99517413531813)) (lf 12839492374438441861204) (lf 3244381) (lf 1062924286232985608)) (node (lf 12752117926) (lf 8121000009) (lf 138550008840236) (lf 1062926485256241164))))) (node (node (node (node (node (lf 286725) (lf 7382138894) (lf 286725) (lf 286725)) (lf 3288703017) (lf 598057) (lf 109963242962996)) (node (node (lf 1215988393071165446) (lf 1153029265336860692) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 33539064504365) (lf 16980598971) (lf 9298185919634883772444)) (node (node (lf 121506840682651) (lf 882793495277371424) (lf 121506840682651) (lf 121506840682651)) (lf 1892567) (lf 3293453) (lf 1466478)) (node (node (lf 99517413499013) (lf 882802290296651824) (lf 99517413499013) (lf 99517413499013)) (lf 139103322218709) (lf 3285391) (lf 1152998479010840588))) (node (node (node (lf 1409359877) (lf 103361475477518) (lf 1409359877) (lf 1409359877)) (lf 93091568025198314593337380) (lf 909361) (lf 123158724870216)) (node (node (lf 83418980840616371454885892) (lf 720660608143589402) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100905971869) (lf 9335178535360133824700) (lf 8265042157312772997160)) (node (node (lf 52228882915343) (lf 8707655926492527198244) (lf 52228882915343) (lf 52228882915343)) (lf 14430150867) (lf 3244315) (lf 630578722004631560)) (node (node (lf 15503515783) (lf 8707854102468317904964) (lf 15503515783) (lf 15503515783)) (lf 53332690051105) (lf 92369446043676) (lf 8117261023746805940236))) (node (node (node (lf 1006706695) (lf 882790193923571732) (lf 1006706695) (lf 1006706695)) (lf 1564823) (lf 2007267) (lf 138553498501216)) (node (node (lf 32437673631771) (lf 8117414153830718210074) (lf 32437673631771) (lf 32437673631771)) (lf 70922862567473) (lf 8658083905) (lf 7084387492795500675124)) (node (node (lf 10625756950164884652056) (lf 1153011673151160356) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 16711868629) (lf 3424567) (lf 8707583853505326350344)) (node (node (lf 26941055082509) (lf 1062970465721352284) (lf 26941055082509) (lf 26941055082509)) (lf 7315693605) (lf 117658348077086) (lf 9395896332))) (node (node (node (lf 900812293645844612) (lf 11811553300) (lf 900812293645844612) (lf 900812293645844612)) (lf 16711622825) (lf 16980549813) (lf 6862963500321660567580)) (node (node (lf 51129237069845) (lf 738678306127511584) (lf 51129237069845) (lf 51129237069845)) (lf 9445602264933595480224) (lf 1157564759124213952) (lf 8486529204579442917448)) (node (node (lf 10699552943005363372067) (lf 13154238532) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 1008923978503880856) (lf 3260747) (lf 882780300064096264)) (node (lf 130303739076749) (lf 6913040457) (lf 139649252048936) (lf 9445615748240659480588)))) (node (node (node (node (lf 286739) (lf 1153006175592333326) (lf 286739) (lf 286739)) (lf 97318457409704) (lf 8389500973) (lf 109963645616186)) (node (node (lf 1812111379) (lf 7382630420) (lf 1812111379) (lf 1812111379)) (lf 68723570860061) (lf 68726792364093) (lf 8265006123018195828766)) (node (node (lf 103914654638221) (lf 1153009474127659040) (lf 103914654638221) (lf 103914654638221)) (lf 44535120437257) (lf 3244303) (lf 135802840023108)) (node (node (lf 8412526040113757855906) (lf 96764405874736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 123160135106716) (lf 3424633) (lf 846753699786293260))) (node (node (node (lf 2483134469) (lf 129749620490254) (lf 2483134469) (lf 2483134469)) (lf 9002857885867424759972) (lf 1056877) (lf 139651399532616)) (node (node (lf 14429708439) (lf 738675006653104154) (lf 14429708439) (lf 14429708439)) (lf 8523341883) (lf 140754603163894) (lf 9150548923247225389096)) (node (node (lf 88521357615255) (lf 882795694300626980) (lf 88521357615255) (lf 88521357615255)) (lf 51132995625029) (lf 3440927) (lf 1152996279987585032)) (node (node (lf 2751766537) (lf 1153029265337073732) (lf 2751766537) (lf 2751766537)) (lf 53332555735073) (lf 105563585773596) (lf 6936696424625011425292))) (node (node (node (lf 1122313) (lf 84669777526804) (lf 1122313) (lf 1122313)) (lf 4362543157) (lf 2056419) (lf 138553766936676)) (node (node (lf 837756402579759250) (lf 8707745992987516633114) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691421873) (lf 70926889590849) (lf 8412670162993851039802)) (node (node (lf 123705863954589) (lf 120958090969136) (lf 123705863954589) (lf 123705863954589)) (lf 15101255833) (lf 3522875) (lf 107761266884616)) (node (node (lf 33538124849165) (lf 1153051255569760364) (lf 33538124849165) (lf 33538124849165)) (lf 130307497681061) (lf 139648580960286) (lf 9396142092))) (node (node (node (lf 106507) (lf 901140) (lf 106507) (lf 106507)) (lf 11585104750433446281242) (lf 1040503) (lf 6862999529118679597084)) (node (node (lf 18143888187405) (lf 120957017227296) (lf 18143888187405) (lf 18143888187405)) (lf 1613893) (lf 3195139) (lf 9150621013826612281444)) (node (node (lf 55528088969251) (lf 901200) (lf 55528088969251) (lf 55528088969251)) (lf 6241869851) (lf 3244369) (lf 74773099577352)) (node (lf 1433647) (lf 843817) (lf 105564659515436) (lf 1152998479011381260)))) (node (node (node (node (lf 1204357) (lf 882795691481792526) (lf 1204357) (lf 1204357)) (lf 483379) (lf 138554371768492) (lf 136351925076026)) (node (node (lf 945853788618670227) (lf 1153042459476590612) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738221912093) (lf 141304224768237) (lf 6862963506918730334248)) (node (node (lf 846764701413228684) (lf 1062937480372518944) (lf 846764701413228684) (lf 846764701413228684)) (lf 13490495625) (lf 3195157) (lf 1112518865097424988)) (node (node (lf 1368103) (lf 8117450201319434911804) (lf 1368103) (lf 1368103)) (lf 69825498701911) (lf 3375485) (lf 1062926485121302540))) (node (node (node (lf 4630814725) (lf 129749620604942) (lf 4630814725) (lf 4630814725)) (lf 516153) (lf 1056849) (lf 138552693194836)) (node (node (lf 10330428900450345598996) (lf 10335420442) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953575583) (lf 2105473) (lf 9150611973642008690728)) (node (node (lf 104464343359642) (lf 1153011673150914596) (lf 104464343359642) (lf 104464343359642)) (lf 14832804051) (lf 3326241) (lf 990866690986377224)) (node (node (lf 97318121824393) (lf 1062970465587003472) (lf 97318121824393) (lf 97318121824393)) (lf 141302345474209) (lf 125354795368476) (lf 8707583855704349605900))) (node (node (node (lf 9740205152083657170950) (lf 882793492458504212) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12953526453) (lf 8389599349) (lf 139654889193596)) (node (node (lf 102265185853586) (lf 1062934181703188506) (lf 102265185853586) (lf 102265185853586)) (lf 106115557105825) (lf 8658034753) (lf 9298167925027583557696)) (node (node (lf 123708011454621) (lf 12617121852) (lf 123708011454621) (lf 123708011454621)) (lf 15101239449) (lf 3178821) (lf 129751499767816)) (node (lf 103915728511141) (lf 1099008066820260036) (lf 105564391079976) (lf 792710507613519884))) (node (node (node (lf 1206980094170578948) (lf 96764405612564) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1126004373065261234) (lf 2023655) (lf 7822320292945868685340)) (node (node (lf 51129505521677) (lf 7231916398394055458848) (lf 51129505521677) (lf 51129505521677)) (lf 11953940565910645915652) (lf 3178761) (lf 12013142036)) (node (node (lf 88255274414894044227608580) (lf 14764851292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 53332555767837) (lf 3424599) (lf 8707854069482969071624)) (node (lf 11812593830) (lf 991333) (lf 123156845821996) (lf 1062926485121908748)))) (node (node (node (node (lf 1335443) (lf 901134) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 909421) (lf 136352327729216)) (node (node (lf 46731190542357) (lf 129749754937364) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021045) (lf 141304224522429) (lf 7895990182247599030312)) (node (node (lf 1302559) (lf 120957285662756) (lf 1302559) (lf 1302559)) (lf 1486246157188874250) (lf 3375385) (lf 7231754255613330292744)) (node (node (lf 11342766215) (lf 990899676335702084) (lf 11342766215) (lf 11342766215)) (lf 12913288357932669026334) (lf 3539325) (lf 84671790792716))) (node (node (node (lf 11074117765) (lf 1153051255569743886) (lf 11074117765) (lf 11074117765)) (lf 1515687) (lf 1007699) (lf 138552827412566)) (node (node (lf 101715631349897) (lf 7231916395095520575514) (lf 101715631349897) (lf 101715631349897)) (lf 12819226783) (lf 8658083961) (lf 7084387488397454164012)) (node (node (lf 18144022470681) (lf 90167336222756) (lf 18144022470681) (lf 18144022470681)) (lf 1098999269653364932) (lf 3375405) (lf 6936669400828223897608)) (node (node (lf 101716705222793) (lf 129749754937424) (lf 101716705222793) (lf 101716705222793)) (lf 15504007331) (lf 92369580261406) (lf 8707601870102859120652))) (node (node (node (lf 110511187370117) (lf 90165322481684) (lf 110511187370117) (lf 110511187370117)) (lf 12953526441) (lf 8389566517) (lf 8412471988117571960860)) (node (node (lf 33537319477275) (lf 1062934181703303194) (lf 33537319477275) (lf 33537319477275)) (lf 141300197630113) (lf 141304224751841) (lf 9150539933640156676168)) (node (node (lf 8265006124671624773784) (lf 13153992772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16711950537) (lf 3293509) (lf 7231970428395444469768)) (node (lf 130304812916909) (lf 1099008066820014244) (lf 125355600674856) (lf 8117450174931155845132))) (node (node (node (lf 10470137988) (lf 103361475477524) (lf 10470137988) (lf 10470137988)) (lf 35738222026805) (lf 8523849851) (lf 9150539909450900865052)) (node (node (lf 51131384569877) (lf 8117414157129253093408) (lf 51131384569877) (lf 51131384569877)) (lf 1026937276696404100) (lf 3178765) (lf 655411)) (node (node (lf 125905692598437) (lf 15838593132) (lf 125905692598437) (lf 125905692598437)) (lf 12839366271999406669852) (lf 3277149) (lf 9445795890026731372552)) (node (lf 1450033) (lf 8120999977) (lf 139649520484396) (lf 9445795892225754628108))))) (node (node (node (node (node (lf 548869) (lf 738675003700232206) (lf 548869) (lf 548869)) (lf 4362477609) (lf 8120770601) (lf 123157382692916)) (node (node (lf 1215997189164187654) (lf 120952453726228) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 33539064504349) (lf 17114816699) (lf 9150620974244193681436)) (node (node (lf 103914386186381) (lf 990879885126402080) (lf 103914386186381) (lf 103914386186381)) (lf 126458200129670) (lf 3326221) (lf 17181892736)) (node (node (lf 125906229502117) (lf 882802291370393648) (lf 125906229502117) (lf 125906229502117)) (lf 139103322218653) (lf 3359091) (lf 693631310173995020))) (node (node (node (lf 2483101701) (lf 1062957271447273486) (lf 2483101701) (lf 2483101701)) (lf 103916265447589) (lf 8657952849) (lf 126457259802696)) (node (node (lf 83418980840616371656237060) (lf 8117288053041151606810) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 7084401006900703232156) (lf 2089087) (lf 8412616109902717845544)) (node (node (lf 52228882882575) (lf 792723701753053220) (lf 52228882882575) (lf 52228882882575)) (lf 14295916691) (lf 3277083) (lf 9445363544462503018504)) (node (node (lf 1384489) (lf 990899677543759940) (lf 1384489) (lf 1384489)) (lf 70925010329681) (lf 94568469331996) (lf 8707556834106585333772))) (node (node (node (lf 10134560903) (lf 84667764260884) (lf 10134560903) (lf 10134560903)) (lf 2023615) (lf 2007251) (lf 139653010145376)) (node (node (lf 85232590831888008332066826) (lf 846761399723458586) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 70922862567457) (lf 70927023611969) (lf 9371810779537410097204)) (node (node (lf 10625756967207516225564) (lf 103365904662576) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14430150809) (lf 3359035) (lf 720650714552205320)) (node (node (lf 59926672416805) (lf 1153042459476738140) (lf 59926672416805) (lf 59926672416805)) (lf 6778560549) (lf 123155906297886) (lf 120955675049996))) (node (node (node (lf 7379454317793297612932) (lf 655380) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16711622809) (lf 16443547829) (lf 7084324429206577840156)) (node (node (lf 33537051025421) (lf 8707601881097975398432) (lf 33537051025421) (lf 33537051025421)) (lf 9445602264933327044768) (lf 1157564758855778496) (lf 9150611991234194735176)) (node (node (lf 11208532131) (lf 14764703824) (lf 11208532131) (lf 11208532131)) (lf 1117015867253227672) (lf 3342667) (lf 882780301137838088)) (node (lf 130304812884109) (lf 6913040425) (lf 95669054717996) (lf 990868890010124300)))) (node (node (node (node (lf 548883) (lf 10737680398) (lf 548883) (lf 548883)) (lf 105564995961004) (lf 68726792429613) (lf 117660227125306)) (node (node (lf 82814444134824463330082835) (lf 140746078945300) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738221977645) (lf 114852675792889672658419772) (lf 9150539910550412492830)) (node (node (lf 121506840682637) (lf 8707854082677108604960) (lf 121506840682637) (lf 121506840682637)) (lf 4899512329) (lf 3260687) (lf 135802840268868)) (node (node (lf 8412490009117514285188) (lf 990888682427482160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1135030266232471708) (lf 3449251) (lf 882782497342128140))) (node (node (node (lf 4630618117) (lf 7382630414) (lf 4630618117) (lf 4630618117)) (lf 1098981675520925874) (lf 893009) (lf 123159530176596)) (node (node (lf 1253401) (lf 738675007592628250) (lf 1253401) (lf 1253401)) (lf 4228243487) (lf 1153061709118619838) (lf 9150593959243499175976)) (node (node (lf 105014166282395) (lf 990882084149657636) (lf 105014166282395) (lf 105014166282395)) (lf 51132995510293) (lf 3178785) (lf 693629111150739464)) (node (node (lf 3288670217) (lf 1062957271581818948) (lf 3288670217) (lf 3288670217)) (lf 70925010214945) (lf 109961632350236) (lf 7231844329804901122060))) (node (node (node (lf 9740061028098481635332) (lf 10737680404) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 3825639449) (lf 2056403) (lf 136354877866086)) (node (node (lf 86871888846994) (lf 882790196742488090) (lf 86871888846994) (lf 86871888846994)) (lf 106115691421857) (lf 8658067553) (lf 9150539925943575281722)) (node (node (lf 106113677910169) (lf 129754184122416) (lf 106113677910169) (lf 106113677910169)) (lf 16711868617) (lf 3350935) (lf 9127460872)) (node (lf 59926403915789) (lf 134706081079493) (lf 94569274638376) (lf 140746884644876))) (node (node (node (lf 122891) (lf 882802288551657492) (lf 122891) (lf 122891)) (lf 105016045559963) (lf 974935) (lf 7084360458003596869660)) (node (node (lf 33537319477269) (lf 10738188320) (lf 33537319477269) (lf 33537319477269)) (lf 55531042054213) (lf 3252619) (lf 9372081032898448162936)) (node (node (lf 88253503491431971867082756) (lf 17180917840) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6376087579) (lf 3260753) (lf 1062924286098538504)) (node (lf 61026184060943) (lf 8121016393) (lf 109962706092076) (lf 8707854071681992327180)))) (node (node (node (node (lf 1335429) (lf 1062939679260966926) (lf 1335429) (lf 1335429)) (lf 417827) (lf 15906668716) (lf 138550948364346)) (node (node (lf 46730922074131) (lf 129749620604948) (lf 46730922074131) (lf 46730922074131)) (lf 33538661785629) (lf 139105067180253) (lf 7084324435803647606824)) (node (node (lf 990895282853224602) (lf 1153009474127904800) (lf 990895282853224602) (lf 990895282853224602)) (lf 1646729) (lf 3227925) (lf 129750358933612)) (node (node (lf 3154452519) (lf 882808888440160316) (lf 3154452519) (lf 3154452519)) (lf 53332690001951) (lf 3391869) (lf 76973196083212))) (node (node (node (lf 9463472261) (lf 7382745102) (lf 9463472261) (lf 9463472261)) (lf 93696104730989123072213014) (lf 1056817) (lf 123159664394326)) (node (node (lf 10330428900450345598984) (lf 120956614574106) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 17114341567) (lf 70927023841401) (lf 9150620980841263448104)) (node (node (lf 104464343359638) (lf 8707854084876131860516) (lf 104464343359638) (lf 104464343359638)) (lf 14295916741) (lf 3359011) (lf 74773099085832)) (node (node (lf 101716705222821) (lf 120953661784144) (lf 101716705222821) (lf 101716705222821)) (lf 17248821409) (lf 136349911810076) (lf 720652913575460876))) (node (node (node (lf 9740205152083657170948) (lf 990879885126008852) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416622761) (lf 8121131093) (lf 8265042148516679974936)) (node (node (lf 1286173) (lf 1153006175592775706) (lf 1286173) (lf 1286173)) (lf 141300197728433) (lf 70926620958785) (lf 9371954901322555981888)) (node (node (lf 123708011454617) (lf 12617236540) (lf 123708011454617) (lf 123708011454617)) (lf 16711852233) (lf 3195205) (lf 9127706632)) (node (lf 97318390243469) (lf 1099008066820260004) (lf 109962437656616) (lf 7231970430594467725324))) (node (node (node (lf 1206988890263601156) (lf 882808885621522452) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 9224227824150620029082) (lf 2023639) (lf 8412616103305648078876)) (node (node (lf 51131384602653) (lf 792721500716531744) (lf 51131384602653) (lf 51131384602653)) (lf 125358554284229) (lf 3211529) (lf 129749620252692)) (node (node (lf 99517145063587) (lf 140752253354076) (lf 99517145063587) (lf 99517145063587)) (lf 68725987057693) (lf 3178845) (lf 990866692194926600)) (node (lf 12752126127) (lf 827465) (lf 125355869110316) (lf 76973196689420)))) (node (node (node (node (lf 89070240841860) (lf 882802288551657486) (lf 89070240841860) (lf 89070240841860)) (lf 1466515) (lf 7449976913) (lf 138551351017536)) (node (node (lf 46732801187861) (lf 1153051255569743892) (lf 46732801187861) (lf 46732801187861)) (lf 106115557138605) (lf 139104664527069) (lf 8264925063722461151272)) (node (node (lf 18144022454287) (lf 11006623780) (lf 18144022454287) (lf 18144022454287)) (lf 6510223433) (lf 3424537) (lf 630578719991365640)) (node (node (lf 15503532199) (lf 107758448410692) (lf 15503532199) (lf 15503532199)) (lf 1843297) (lf 3359103) (lf 6936669403027247153164))) (node (node (node (lf 13221601413) (lf 140746079191054) (lf 13221601413) (lf 13221601413)) (lf 1515671) (lf 111830139851395718072385586) (lf 139652339056726)) (node (node (lf 10805780617) (lf 792718202181648410) (lf 10805780617) (lf 10805780617)) (lf 17114325151) (lf 70927023808609) (lf 9371810775139363586092)) (node (node (lf 53328528793629) (lf 1153011673151029284) (lf 53328528793629) (lf 53328528793629)) (lf 12618104422856248672278) (lf 3522869) (lf 693629114774667272)) (node (node (lf 828759099802173604) (lf 1062970465587019868) (lf 828759099802173604) (lf 828759099802173604)) (lf 1876069) (lf 95668115193886) (lf 738667312084975628))) (node (node (node (lf 110512261243017) (lf 90166262005780) (lf 110512261243017) (lf 110512261243017)) (lf 12953526425) (lf 16980582645) (lf 8486258964412544385052)) (node (node (lf 51129505521691) (lf 1153006175592890394) (lf 51129505521691) (lf 51129505521691)) (lf 7121298999747529801888) (lf 141304224751809) (lf 9371900862525073948744)) (node (node (lf 1008911880453079196) (lf 120959433146436) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15101141145) (lf 3342661) (lf 8707709954294892953608)) (node (lf 130304007577741) (lf 135255434215590) (lf 126455112319016) (lf 882782499087351820))) (node (node (node (lf 11543879812) (lf 107757508788244) (lf 11543879812) (lf 11543879812)) (lf 35738222026797) (lf 8389615675) (lf 9150593952646429409308)) (node (node (lf 51131384569869) (lf 8707709967489032486944) (lf 51131384569869) (lf 51131384569869)) (lf 125358554259588) (lf 3195149) (lf 1466448)) (node (node (lf 99517145063557) (lf 17180917870) (lf 99517145063557) (lf 99517145063557)) (lf 12839492374438441861148) (lf 3342685) (lf 1152996279988371464)) (node (lf 3288719405) (lf 6778593321) (lf 105564793733166) (lf 1152998479011627020))))) (node (node (node (node (node (lf 155655) (lf 846761396367736846) (lf 155655) (lf 155655)) (lf 864788446912544936) (lf 7449976939) (lf 138550545711156)) (node (node (lf 1215997190170861578) (lf 6308888596) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 68723570860085) (lf 2072701) (lf 9298275991627431346204)) (node (node (lf 121506572230797) (lf 87967239110688) (lf 121506572230797) (lf 121506572230797)) (lf 1646665) (lf 3162383) (lf 1112518862949941308)) (node (node (lf 125906229436549) (lf 990888681219424304) (lf 125906229436549) (lf 125906229436549)) (lf 139103053717661) (lf 3252619) (lf 720652908340871180))) (node (node (node (lf 4630585349) (lf 107759522054158) (lf 4630585349) (lf 4630585349)) (lf 134702859460773) (lf 8657952817) (lf 136352864600136)) (node (node (lf 2080579607) (lf 8707583863400931000346) (lf 2080579607) (lf 2080579607)) (lf 9298023808194401632412) (lf 70927023726687) (lf 8486403086197690269736)) (node (node (lf 52231030431759) (lf 8707709969688055742500) (lf 52231030431759) (lf 52231030431759)) (lf 117661972979858) (lf 3326235) (lf 1062924286097997832)) (node (node (lf 22542605918217) (lf 9445723865418042146884) (lf 22542605918217) (lf 22542605918217)) (lf 53332689952801) (lf 98966515908636) (lf 87970325725196))) (node (node (node (lf 11208302727) (lf 990876586591076372) (lf 11208302727) (lf 11208302727)) (lf 2023591) (lf 2056439) (lf 126459138850916)) (node (node (lf 85232590957988797898440714) (lf 882790194729222170) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 70922862469153) (lf 8658067577) (lf 8265042163909842763828)) (node (node (lf 10625756967207516209176) (lf 107763951239216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15101255881) (lf 3391803) (lf 9445453616455050592264)) (node (node (lf 33538393350157) (lf 129749754937438) (lf 33538393350157) (lf 33538393350157)) (lf 59930162274341) (lf 136350046027806) (lf 9396011020))) (node (node (node (lf 900812294652502150) (lf 770068) (lf 900812294652502150) (lf 900812294652502150)) (lf 11585104751533025091634) (lf 16443416757) (lf 8264916049926136627228)) (node (node (lf 51129237069837) (lf 103364830920736) (lf 51129237069837) (lf 51129237069837)) (lf 9445602263833815416992) (lf 1157563659344150720) (lf 9150620998433449492552)) (node (node (lf 15235063971) (lf 770128) (lf 15235063971) (lf 15235063971)) (lf 1117015867253129368) (lf 3178833) (lf 9445615746041636225032)) (node (lf 846773498580074636) (lf 991335) (lf 98967589650476) (lf 76972122832908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1062937480237678606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105564995944616) (lf 139104127590573) (lf 123157785346106)) (node (node (lf 10403111059) (lf 1062970465587003412) (lf 10403111059) (lf 10403111059)) (lf 35738221977629) (lf 114852675792889672658288700) (lf 9371954882630858309662)) (node (node (lf 121508719763613) (lf 1062937480238186528) (lf 121508719763613) (lf 121508719763613)) (lf 5436416009) (lf 3326223) (lf 135805524607056)) (node (node (lf 8412526037914533249156) (lf 1062946276331208752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 138553499295900) (lf 3187075) (lf 76971182817292))) (node (node (node (lf 2483200005) (lf 1062970465587003406) (lf 2483200005) (lf 2483200005)) (lf 1098979476296319140) (lf 892977) (lf 125358553464916)) (node (node (lf 18143619751945) (lf 8707601877799440515098) (lf 18143619751945) (lf 18143619751945)) (lf 12953575611) (lf 140754603131070) (lf 9371954888128416448552)) (node (node (lf 855771900802187414) (lf 90166262366244) (lf 855771900802187414) (lf 855771900802187414)) (lf 12544308438262509879364) (lf 3211553) (lf 846751500763037704)) (node (node (lf 97318121824421) (lf 1153029265337204804) (lf 97318121824421) (lf 97318121824421)) (lf 17248821469) (lf 116558702215196) (lf 720652911562194956))) (node (node (node (lf 9740205143286557491204) (lf 792721498568917012) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 3825541145) (lf 9224480056518695862450) (lf 138555109113976)) (node (node (lf 102265185861787) (lf 990876586591518746) (lf 102265185861787) (lf 102265185861787)) (lf 141300197744829) (lf 8658067521) (lf 8265042170506912530496)) (node (node (lf 123708011454623) (lf 11812061232) (lf 123708011454623) (lf 123708011454623)) (lf 14430052505) (lf 3375425) (lf 120955406614536)) (node (lf 59927477723149) (lf 134706081079461) (lf 95668786282536) (lf 7231916387398939181068))) (node (node (node (lf 221195) (lf 96762392346644) (lf 221195) (lf 221195)) (lf 138001394393243) (lf 2040055) (lf 7084387479601361141788)) (node (node (lf 51129505521685) (lf 129753110380576) (lf 51129505521685) (lf 51129505521685)) (lf 11953868501719538221060) (lf 3547567) (lf 98415686582284)) (node (node (lf 88255274414894044227608610) (lf 14764720220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1810525) (lf 3342673) (lf 74774173319176)) (node (lf 61026049777679) (lf 8121016361) (lf 116559775957036) (lf 990868891218182156)))) (node (node (node (node (lf 1204359) (lf 655374) (lf 1204359) (lf 1204359)) (lf 1482931) (lf 16913375404) (lf 109964048269376)) (node (node (lf 46731190509587) (lf 7382745108) (lf 46731190509587) (lf 46731190509587)) (lf 106115557187765) (lf 141304224653533) (lf 7895981175048344272936)) (node (node (lf 990895282651873420) (lf 103365099356196) (lf 990895282651873420) (lf 990895282651873420)) (lf 13490495625) (lf 3277077) (lf 630578715964833800)) (node (node (lf 3154436131) (lf 8707854098070271393852) (lf 3154436131) (lf 3154436131)) (lf 69825498701855) (lf 3416479) (lf 1152998479010889740))) (node (node (node (lf 11074084997) (lf 140746079059982) (lf 11074084997) (lf 11074084997)) (lf 1515699) (lf 663601) (lf 125358687682646)) (node (node (lf 88520954929289) (lf 10335535130) (lf 88520954929289) (lf 88520954929289)) (lf 12819325087) (lf 70927023841377) (lf 6862999537914772619308)) (node (node (lf 104464276209814) (lf 990882085357715492) (lf 104464276209814) (lf 104464276209814)) (lf 14832804037) (lf 3227941) (lf 1062924286098046984)) (node (node (lf 97318121808009) (lf 1153042459476590672) (lf 97318121808009) (lf 97318121808009)) (lf 140752589652128) (lf 138548935098396) (lf 9445453618654073847820))) (node (node (node (lf 92919001325703) (lf 1062937480237678612) (lf 92919001325703) (lf 92919001325703)) (lf 12416622745) (lf 8389566565) (lf 9371657643955939688476)) (node (node (lf 18143888236565) (lf 990876586725834778) (lf 18143888236565) (lf 18143888236565)) (lf 141300197728417) (lf 8657838145) (lf 9372062987713613070400)) (node (node (lf 864779649745649816) (lf 129754989428796) (lf 864779649745649816) (lf 864779649745649816)) (lf 14295834777) (lf 3227973) (lf 140746616209416)) (node (lf 130304007577765) (lf 1062975421309026468) (lf 117659019165736) (lf 8117414146134136815628))) (node (node (node (lf 9887652997285959254020) (lf 990895278289027092) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1126003273486450842) (lf 13872528070710259515448) (lf 9150485866255372320796)) (node (node (lf 33537050976269) (lf 8707655924293503942688) (lf 33537050976269) (lf 33537050976269)) (lf 116561655931012) (lf 3227913) (lf 129750358917140)) (node (node (lf 99517413499043) (lf 15838576734) (lf 99517413499043) (lf 99517413499043)) (lf 68725718556701) (lf 3195229) (lf 74774173433864)) (node (lf 104465417232550) (lf 827433) (lf 136350985551916) (lf 1152998479011495948)))) (node (node (node (node (lf 1089541) (lf 1062946276330831886) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 1056879) (lf 139650862661696)) (node (node (lf 83417800140907063963435012) (lf 140746079191060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115557138589) (lf 139104127525053) (lf 7822257249148155150376)) (node (node (lf 52229017165851) (lf 129753378816036) (lf 52229017165851) (lf 52229017165851)) (lf 184724396580936) (lf 3162395) (lf 8117197971152999383048)) (node (node (lf 15503515811) (lf 107759522152516) (lf 15503515811) (lf 15503515811)) (lf 53332690051153) (lf 3383707) (lf 7231817308207136849932))) (node (node (node (lf 13221798021) (lf 720660604922314772) (lf 13221798021) (lf 13221798021)) (lf 2023609) (lf 2023669) (lf 125359358771296)) (node (node (lf 12416393353) (lf 8117360110635189665818) (lf 12416393353) (lf 12416393353)) (lf 1581121) (lf 70927023808577) (lf 8265042159511796252716)) (node (node (lf 53328528793625) (lf 1062939679395774500) (lf 53328528793625) (lf 53328528793625)) (lf 1761491) (lf 3359031) (lf 8707556831907562078216)) (node (node (lf 828759099802173576) (lf 120953661800540) (lf 828759099802173576) (lf 828759099802173576)) (lf 6778806341) (lf 102265185058846) (lf 96766418878476))) (node (node (node (lf 756688309476966532) (lf 1062939679260966932) (lf 756688309476966532) (lf 756688309476966532)) (lf 16711688377) (lf 16712114357) (lf 9150341751067296202780)) (node (node (lf 15944730714125) (lf 1062934181837635610) (lf 15944730714125) (lf 15944730714125)) (lf 9445602264933595545776) (lf 141304224555201) (lf 9150593976835685220424)) (node (node (lf 1008911880453079192) (lf 13154107460) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 16711753881) (lf 3162443) (lf 882780299124572168)) (node (lf 103915460010125) (lf 843877) (lf 136350717116456) (lf 8707745985290935238668))) (node (node (node (lf 11544002701) (lf 990899676335603732) (lf 11544002701) (lf 11544002701)) (lf 35738222026781) (lf 8523833403) (lf 9298167905236374257692)) (node (node (lf 88521223397517) (lf 882793493264105504) (lf 88521223397517) (lf 88521223397517)) (lf 1761481) (lf 3244301) (lf 974928)) (node (node (lf 125906229469349) (lf 882802289357127728) (lf 125906229469349) (lf 125906229469349)) (lf 12839492372788973043740) (lf 3211615) (lf 1062926485121253388)) (node (lf 3288719401) (lf 991305) (lf 102266661453876) (lf 163854))))))
set_option maxRecDepth 524288 in
private def p14958 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf241e6844e8637278418d4aad93aa2a6c287857c953b008c0218a9309e6275c54e453d823a164205fc3370a7902e605f80b904912aae27e8a1a8aeb274c2ba4aa9950601da28cc5190af927561d189d4954f13d427e8594954b047c1b680c48a5b0ebc1c441438a5a050a551c12102852a8654d81430a62143254fc03700c12a7608e8082953704840414a99856e153254bc043009d2a565418072952702bc02741e383c62a4601d8080951f077403f4a8d90a61eba545c3d70a01148e28a852289db048c2764a898246021a0bac17500392a1e05e859e950b0f1403a8a8390a60bc2540c465046129fe04580df08ed29f61fc865e94f70cfc1934a79861a290a53bc01b0319160e1e8858294eb28a451e8a24948700840d58a5b14862892539c3cf07960e3c1c5849513f129c607c832d0abd295601c8a5494df0c4c1e882f894db0f141784a6b865a0bba242c1dd13d10ae615c8485096129a61dc83dc94cf149418d4a65877a1052531c0bd00bd29861b685650a4e03124eac36906f502ee05d89d494bf157452ec50500e5296e1e2830d05e1296618a8062949b29345294a578076075403c4a55862601240304a538116038c0624a5193ae020a527c12d01a215345034a4d8a3e1eba00bc01700c1292e52182f0949302f403345758aea0dea518c04500bd277602189dc94470b6c0ab4a0185b6057a4fec3f507ee01424fdc0f9005201da3d7c32d05e5031e1b5808b018d167e01b81b700bd165e16887ae8b2b008403945918086020a2c7c0430109163624282b904e515c609184770ac7001c0414561836606ec124455f80d627ea2a8c06f144513b601489fc89530ba4276447780de2802221c0df08850bbe17482ee85e70ba417942f185d20bc219ec46d067911ae234847684d711ac2544223842609aa063c06f018d031603780c4810f01b404342118422088a044c06d0111020e036808280e701ac039407780d601da2a6c2191461152e2a8854a846b163411a45478b1a15c2293c54d0a4d14662a685188a1f1534287400f8b22003a046c5970119150e2cb85948a83165c2a341638b3e058a288c58f0a2113a62c784e88637158c18d45358ac20c6a288c55f063508d62a1823489d7150411a41638a6a058a046c5110119003e275800e89d313a400742f980720be24f2c30d13c912ae23884aa896311c425844af88e212ba049c21d012508b610b822c939b11cc4e643dd88e60f72523c329071527f603580df011627f403b4a45862a0182521c55509e928b61d88a2c948306ec0d9812d0256092251fc039066e228e18b82f68f5f0b64022415980da13d4284804f010602b408d8158808b0114023824889f304340c8c03500f501a62a684f880cf019c00880688317064400a818a8b0f1ebc07885868f5f1ebc07288a28a4316442904a3d89ea13f62c884fc8b0700fc17c457b8af6160c2ac44bd8c3e186425e861a84eb086413a4a3b817a057a51cc0190319161e06d87a08a27036c076884489db00b41e084ec80ab1644289405380aa000402945158b0e145228fc51f0b1e154a2b9c58d0ae509ce10c82728a5b147c2c7852c946f0ebc1c745338a9a14ca51ac039062e0be2519c08b013d28c62418272945f0e841be45058a9a1412516c337071514c62c185308aef16442bb4a2b821a01ea514c02100e9289e0878160944b00840284a2381b2286c04589fc8a4b160c2924a2183a6081a50fc21d043600724fdc02d13f528760098080943701ac01480eb00e5286601f82fa895b11c415c84ac942f00e418b82fa942b085c12b822c84e308641384507809e141c2c784f2942708f411c81368acb159418d4a118aaa15a2507c02d141b01d4505c31f141314142a6856e940f0ec41c74271856e09c227bc58709ed09a610980c304d128161098268940708f411c812e8b3b167c2ce4a0186da048c06249ff90a601d22aac5910aa927f606289d309f527ee03982ef10a714142a6855c8a8b167c2a2484390a61e3406c884293e711bc4f949f98666113a131c46f04c627ca23cc46f04c611e24fbc46f08f127d607d87a28a7b0c4417b44ef89de14f24edc471090212aa420c2170542094c231822c8b1716342c5424388c21282118c217046104ce10b8253045904c6098824302651e6607187988b0b050c297c4fd0b2214ba29fc84101ce21da28ec58d0a3913c6237845f04b211e221ec4f10b0a10f2256c4850959146e278853f046902ce059823513b6146a4f9c45d08f120fe079883e8a2f1194117444381ce036442a422b842e08aa117c217045d099e23e81f58426099a0f9c1f3048207d21edc0a10ab20f5e2c185168453085c11442778432120c13b43d588c2128c22583d487770864138419f88e6067c1dd83dc85cf0f5c22183da85c70b9c11c82e293e30434130c03d00f506fe13081be93df078c01d807c8aaf161c2ab425b84b606fc4f6c24105bd27ae01e82f893d300f403e49e783aa01f24f2c2e90782009c17844ed80ea13fc276855705e1278e28089e18b0615ea4efc2e9078e00cc1784581804a06ac02845398b0214e24eec1ed010901d60358074810b01b404249db8b3e14fa4ecc1b700c5275e2c7850693ab02dc12449d38b1e147a4e8c5210b22142229bc4ff0b0e14da0cec473033a09224e7c3df07ee1ad24e6c19d07b9) (q (ReplayFast.packedGroup 6 0x33a14cc32d06d22b8a04ac2af05321532027c095009d2cbe2178b2e9703043c1c6425384a609225bfc4ff0aae2de2525c36b1495077e01d81de965f296c4b44adf965e2b7c5294b2f86d60cb4071837a83bf077c5974b7d94a20a8c1c44a3394a208b4231838c86cf11bc1b3490b81b602bc1108a3285870b0c4854aed856a12ba52dc42d14b52986535832d01de2bb42ac4a5b886e2532274c4f50aaa296a04ac09509d101be0378a6096f70d741ab838896f300cc53641b9837206c412447c9885a1f225bbc30d0e992dd6083839094cf01bc1b68a6715492756077832d13a92dce15982dc914b0b140a2483f888620fc07580f9114920fe221883f108d29de0098a768c8f191c1f3864891f7072c48c487793c601da42ac0eb10ed214642a80fd01f2214242ac8fb01ee215256ec32d15ba29aa396c0e501ee1cb25b2c07710a60bba28fca6b0a3e294a5abc1db16c91d1e5ab8a6a8e8b1d142128746922b24541d2891096e303cc4ea4b6f96c22d1a5b6c30d0ed52dae003809e844b06d41124b6986d60da44684b45843a08640684b2d8a9a0342538c3a5063d112e2328a14844b08940c5422b88ca08aa1ecc44108960f62055c47501560922526c2f1142328445a94a4b80622932144c9db168909fe144827e8d530c2c52544ed86da13b21f4c3e90d5108561748a7082c708540b147af80621eba155c037165909ae155826a96030ecc58040c781c6031a5b3c03d05ed2bfe12b8afe8547118c1514b65893e104a5b1c49f0ca7076c20b44cb8ca2187c26586528b2f165c0b04b6194220bc25afc103071d2d6e24f8b5a8b1300dc2c44b5d825a0b440ae49cd87722732590c3b1017a289a546c02d151a1b8a523cb21148e0fba57acaf515892d6e084839096b315f428286e293b300dc4ec4b5790a627ea2b6cb470ada2a925aac1eb0b1d0566021815896a70e7c18f4b5187ee2a9a247c043153510f621e8593091d2d3e0e484a895770c340d68abb13c92a9606b8aa4957b07ac55e4b4d877a0bd25a5c10314592d261b4837e914700e445140538132014a5a3c3a7063d2aee55d855c8a230da42884b45895e12b415a82a6968711f42474a5188ce2852235c58b08d516260db818c8a8729442ca42358a8616220c9c193046911fe24d838e84d711fc1354aa78042010c553805096830954232817f045d2cfe1de8a9485c30acc170425984b208b259ec499082d2cee24f84168a6b155c29a4b3987f2190259bc037044a06e40c44b3582222cd2040c10701012cd601d81df010108a612b822889e713cc0274a39802228e2599c641080a1762513c2d3144d064608581d900f104ae0838190811f023c09580cc966309541144b2f821601e2596c1b102ca0622595c1b7041d2ca61e783cb089d198e0908662844f035454a4167831a062c0b38227089d2c9e0f2807e964b0dac06e80c49647009c18582ee964300b41774a43861a010c5214a4781aa291a58fc2ef0af60de252ec37d14ba15f258ec49908252c6e0108acc9633041c1c54b1781ee03ac47e4b078616010c27d84ff13ae13dc042808300a22c1c05382ad032a093c05942fd807a0bf2566c043159a013a198c3210661282e5058072962b03641f74b138b6a2c462d983fb0b452c3e18882f4961b0c2c18f4a5b8066296a00dc01b031d2c2e13e8600904b048c2c84813839601da373c5ad0b5e0bb42d946c38c4618b4176863e8d73043403f466188aa11aa149c29310260f0440a4293878a0f0c412428f82220202144c293052a0a243614285851e09fc330827b0cc909fe147827f050a1ae235bc1cf16151aa637386a907ce1a9a331c04309e60142147c6630d6e0a3c35d4b0b8396247a525c02714962c1a584c2f114220c7a583c30b004e013a582c02d00e9141e021850701092c0e20085da9603043c24d838c8ae3274c4eb85708adb14942b64a95805a2a5257fc467045d1a96021808887eb0fd435244ef89de166a57ec5450b251b9e20083eb0dcd0fa61f483ff08061ad257dc02d13fe0bba57cc04300a1157e17480f70abd1b964e8847687eb0ffc20183f50d651a9635283f708021b92352c6a907e61a92528c04314a213ea030c03500c12bde07c86e313c60dea57ac5690aaa29aa579c2db017a0582578c4ff09fa155c2b482ef063e0ca41ce838c95b713f44eb8adb00e52bbe0168ace95db27841c04aeb806a2ac2574c11103b201fa573c2d304192b9606380a3050e0dfa571c48b06fd294e1b58a5295c315ec1bf4adf8a4e15f256ec57b06f5293e52780cc95b7000404146e3805203e403943ef805a01ca1f2c1a107b902d6053813f01690a8e1518a1487c30f9435486a707c21a921f2c3e507f60fbc37143e58dce0f943724a2f86d228ba55fc06d02460db455f808295b312541c44ad7857a12c256ac3af15852b4e243841693cf00ec4f34ad182060e2a549c02315252b3e0798072959b13ac18f4acb821a2a3a279ca5109e52b2616d820e958f29442b3450f8a1e15ba562c3ab063d13ae034856e811b003c04684ea9587125c1c44a6181162982560c5090aaa0bba55fc50f0ac92ade2328ab6957b06941054abb80d2014255cc033078e0bca55bc18504552ad60f680869533034454c80cc9567041c03d4aa581162a92535c03114d52ac60ee807c954304841d18aa0955f) (ReplayFast.packedGroup 6 0x74c523807701d602ac484406b816601ac029c009005a291c0478afb001e04f45c68053013606ea047c0090166003c523802d00ea13fc27b855705e2023c04b8772811f291c57d81d3005a01d427f855705e20ef4112832905a6043c58083b10df227cc0478b510cca199c33484d50ef5023e523813d15f600b404d81bb011d04f651e8736801f291c400813d001e203a09eca47001220ac57d832910021d1c4178b01086620ea059c009016600b4523813c828300b409eca85005a24c4472807509fa15a45c540b3801202ca09dc9350e8e217a059ca47005a01d457d84ff09fa0ca42ab856916f224c42198941160224d45a989388013291c0168009016601cc27e856912ee25a203bca4716ee085403b89b3010f10844e14077805a01cc27e856909f6274c54a83bd148e04ec043890900ee26e4084813c80ef06dc01b821b13a6291c3878077137204f655288d2810f2a541de8a47005a01cc27d84fd0ad204ec0db818b043e089427f851513ae0c7c21083f707e6244c09e829f041207ac0438085027e2daa09ecaf10cbe126c4f9413b878a23945c58930825b2c5c42b80f110f102ce5bb80eb027902ae5238421122501de0db8037097a16241128a7702ca034413782b702ce02ac034c333064d002600481c1148e01a454a83bd078a02cc10a8077017a2e241e286b680ef0ef4523842b00ed02ce0e0842b10bd01a6543800901aa2ddc07b806912a6002454380d516ee03dc0348215148e26cc590800880d308540e08a4700d200dc0db821b00d6265c38383b1017a165c2cf40698382291c4ab8215148e0b4c0348b7900ef2c8449a40698aa6155c4eb856b00d101ae0db807680d305740f5820c801f20ac50d84fd0ad22d1c4194009950e2e3c0048a8700d2291c007888901d623ba007ca4700122a1c034805302d20704016806b03f604ec42b80f715de003a034c069171d025e02189fc80d3291c034808f8eda291c210877880d301a40478b7701ee254a047c169148e21a406a8a47005a01ac0fd80f7001e056c16d808388662562007c2e905e20bbc1df800e80d3291c04b8069010608544d94083948e2222034c0d503820b4c523802d1112037c4698069077a1a9417840698086023c03482d304321c3c1d8812d031629dc25e80d102360a6c5c0808306522b0204bc2d304f2035409c8169148e00b4174806b03f6056c17882ef077e003c37a86f702e2223c0a08373063e2c6c2b580b309ee2be2007c043012e026c2838a9709ea003c0cb81d102c614ea0b8c02d05a6056c17783291602291c219889c825b06d40d7824880d304b41368ae28013291c48f800880a71cdc0758742801300b417588010e4e205414981ab16f229e454a855b0aba002429c806900a605c24bbca4711de2d1c4bb4563823a158c59248fd91fa03c407e890c91fb23f40798996971f291c5c6c02d152a01cc27f84f707ee2be43a94b8b968e24e209dc13b16a32d4454a46b7948e1adc493491f948e1d4c5238a43123d1a962a9855d13ae01a43524b89836e28e42cf4b8585e20ef420948fb91f6254a0cac20904760652596c413165a0e3a51ec6f511121bdc51e47738e6e08543b94b77948e21a20adc0430aa615742ab89d700d215ac0ad424f81360bba0cac23903f102ce12780430b1e020c0ca80b2967f091c0fc4b1d83b6105243bc02d01fa21dc517c489145d2c1e0ed8b1c947b28a40168a3d160d02ce05382ad01652cb606a8b3e828314244eb85550ace0bbc1b9831e827b291c477413b805a04ec586813d028213ca577c5530aba275c0348abc82b72a5c18f8083015a0e740ad415d863e021c1ce815c957b010c57c8abd01092a1e52388188437085c10d8188948f291c01683c105e215742828a1b085a2192523c045085a23a2504cac514122bba129c21704a528f603a84fd0ad213ec4eb81bb098b164409f831e897f108447844bd83a6042453b80cc827715a42b3856b09fa275c27b85950b2204ec54b44a5894a12f425f84c50c8127ee07e80e5119d08960e9822490a727ec42987ae8ee30c343b84a2780922a1a512c049060910ae0db8a39150d0116022842d085625b2352c043152e289405681a50d4a055a279c04309e51be61d88b80854b0e7418f4219842e086415244a981ee03f444941cf80262cb20ddca29147a2a5a03bc2d3148d011620482eb05b62ddc2548077038207340e783c10612254c1da80bd02c228040228a270202046c42d892d149622aa03bc4a916ee2e1418382db005a2e241e08309076a02f40b08a0101aa01dc28184ff0a72155c05e802d05e60ca41b18067037606cc0d286f902e621943d7822112a6289c4b246f98df224bc42d80ab09da04b44554b89860e2cde0db8a48889311bc23884e4808b06dc16d8207006e167c00c8a3903122cdc10b8465076a0f4c500844905760112254cb8909520734216891897132ddc16d802d165607040e9842d12a60f04178855d0a0a01dc07b886496ab2d541044b77885a2ddc2168b85078200b4178855d00d2154c4eb82db095207043a6802d00862e1e02881a5041207ac04246a58d4a08225c2c42d102d057608d815c948f074c10746a5823607ac352415b8236056a4fcc4fd0aaa291a19cc33913f12d960168389071e0ca406a8b64970704241c74b2f94b62cbc4a44ae38206))) (q (ReplayFast.packedGroup 6 0x16402b8174803b036c00e807b01b2112c58941138b5e11542da407d8b3a09aa03dc1510225007606d809300f605440b28229006e012400e817700f90896128866081cb039411283fd14f9089634084050cb501ee03d822883d317b42fb83f90be906be325864f07f218a206dca5101b605441518165045200dc0f48389023206bc01b804914b107a60c180db02ca05441148a1508ca00dc22f82e306ba0ebc08c83f5035f05e403e40e587c219d206dc273035e0acc06740d9835e0acc13980d5019e095c0c1822502aa0b8c26f80d901b6039455b8411075e0e5a06dc22502aa036406d80e581aa2a4411440db8306036c12b8ab7030608940aa82e309c205e41ae83f481b710240f440d981b2111406d80e50f4d11163cd80f1114103663e088b101b2239a1cbc39712ae03d407488a6872f255c48680db11b1089606a81af056609cc06780d5044a08a409e807b807601ea0cdc0d50ef6066a15ac95301f603a442242b1856a0ac42e583930b850ac61ca83970c7906be12b86b304a5007612b801d045200dc060409384ae024a097c14d025d063626382b082cb095c0d7415d82ca063209ec44508e204f407c815c88e3111430043e793261f5407c88748733161c4a942b58c8a18d41cc85c485631a1c268867e8307095c0c1824988be08b20d0c1a108020f9c32e41a18cbe0fac342412f856604ba0cec471056a094a0c1c1a1045206741058183030a2c0c12441a18492067429d82b108e60684129464d87d61932097c0d1025d191e232822c8493060c50a84650c9106be0a880c0833b08a40db83f1045205fc0c18257042e0b440ce8646830708a412b8183035e1ac416882490d6710fc11646b1830608a40db83f184ae03021f1ca170181060e0c1825707c60c5406043e387e20f8a222c4450d621e1407487908d6303844fa444581ee04f21f8c3fd07f2177a1f1c62707f617521f0c65907f619da0d1c3e307c1060e0a8814d05a20ef4114827304ae1cdc2398253034205940d1820b030600740678093845a111404943ed87821f6a1f1c3ed07c60ff41fc86b487db1ac41f683f10d651ac635884050dd51cde39b89cf0e761baa3bdc37706ea18b2157c309141109ce12b82af045a11041394371833616c41b885ae833716dc31983730c8506660cd81988ef3012405e8a448aeb0da41cf817288ef0dac23b839f0ae9018605e8049062a01823b9c3090535000600086f48edb0484279475d804e2a0c514474782422ad20ccc199003905ce1968af682df125c1c6400382e6000c0b7474391b60484404472f85d61cba39dc3eb0d651cde20083e707e61ac2397c72f11ca0f14480472f87820f0c470472d8bc21014314470f804e2aea13fc27f158915c606c857109f62c52383ca7f13a2209205cc0f90535019e5bf8196808f019c0318047017113a62748af88e072bf45024249842e095412446f98566053c09a42678552099a26cc4d913b51bde0248313007229540318345139a289237acb470a1e2a6a376c0af152d019601c8313009201920a1c0f310a9047e08f8142839f2ba40e7452f8a5e0fba374c30f16a51b5e0218ac71619050e55283a701ae02bc0a1427f8ad209fc2b346d185e215ec1be46b78622160a1c0c32d07010b1e1638958802f004c00b46a78bd608142e646a585da17ba337c407157d070e0e181c912690aee15882bb02bd19ae26984cf0dd919a60168a5f05e5199e1e083c50f7519960778aa08c332aac284457d96e203cc556857d00021414567456381d6161450d4521892e28da14cc0fb0531051e1628146809f008c027428583ca0a3a13fc52113ae158a13ec28504fe1864335827d0cd9186614682830cdd181630286190da2130c37446198982135c36b460589a6134425d86d48c031f5c3c580e30f39073e08383b114560e3c5ae81ce8ba7174c10085ce8bbb0ca405140c58a4203122cbc4210e05156e5b08b0c8a7f042c593453b87ce10042ee450b808613561878580850f180430482870c3912f6184800887bf15a456d8566822b27a413081d902290e6e01e80be866701d427f8557056f0c245bc429b8052282a0fac23303e909be307860504f61862136c33f00d30244034422584ae28ca10dc56b063d086624b8410841b0cdc56a41d3892e104a0b8c11f154a0db40b841d1823e0e6a0ddc463046106d601c8a1e832f00ac409409f805e03b4110809e831f10843e541718a4215fc1cd416788661ff20b1c22900cd057606f88c282b702f41da8a0082830b6c1d98160827b14fc07280fd108d04ee2538644825b00b42aa8b8481670ebc24b84e28157108449f4097884210cc4a1408f893e2e0a03bc5ab098616e2029c72d0e76037c397400f8a12142c2aa84f713fa0bc2004c053001e0024523802d00e201d427f855716f201dc09d8a2711fa046418a85ac80ef291c004800f150e014c03b808f028206dc0968049062a16b454f89bb062a00dc016807509fe155c17883bd09fa15a418f83f707be0e743538b7d033e063a047ca27005a01d427f855716f2291c493885f01ee0c5449c85ad09da040c4574077884225a2029ca87001e0024029406b80862a4a029ca47027a00b403a84ff0aae0bc402980f7005a01d427f855705e2291c1fb8aa70ea5014e03a84ff09ee025c3ae400f8166003c029806b16ee) (q (ReplayFast.packedGroup 6 0x7414f85a30b6a10141ae85ac808f015c1af801d04ae145c02c80470181017641f80cb0f461e4406b87b0808f061c5a0846f042e039c0234059845a007202bc05906b2016457f801d053a095c02b82d30596030403e81b706ae06fa02bc05915fe0ca403d801d053a0a7c14b82a104f2095c0568a9100ba015c060835306ae0d1409c814d05ae018a03fc0a9072a024a031c21f00c601fc32186150b9218ec06cc39501860aa40548093825214ac29485730a820cf421d817680ff0dd431f8b390c45018e2d985a50b6e16d42d8840d0992227404987fa80af007414e805915fe119c0de835700c6015c19282f9067501f601b81b080bb06f403d805d00fa09ac4a5407d803a0a7402c835703d1017600e829f053a016457f8a91037a1f1202dc4c90be5016602c81bd003a0a7414f825700fa01fc06083e300f203643ed83c100b6039400e829f053a095c03f80c100f206f402c80d90f221ec403e829705420174205868280bb035c06787a280b7039400e829f053a095c03f80c100f206f402c80d90de2016c03d82170566036c3e8805d0385039603f81bd003a0a7c14e82570182016406c83e300fa17d403c83ec81b3007414f829d0542036407240db803a0a7c14b825701b6004c09740d980b6095c03f80c1003a0a7c14e807907c601f402c82a1081608a406c85b68197032c3cc8786819703bc06e878480ff007414f82a102aa060c00e82d300fa01640de807f0f8a077c065407f803a016402d81bd053a0a7c03f815d05ea1f6a0aec5ed0d4a17d203ec1bd00f6007403e8155053e0a840c1897080fb016402d81bd00f6007414e829f04ae03041f1807d02ba01e601a807882bb1ecc3f687df0f260cb40778679035e19ca065c94b038a246a049c0290125016612b80cb02aa030400e82a1053e0a740dc80e5019605540ae805b00f601640e685ad0b660fe42da41cd81e603e442781c910ad03962fc85a506ee17ba02cc155003a06f414f829704ae036c009805901a220fc07240db853a085c16580db045e10fc2b080468373032c0aa815d037a007414f8297054209e40dc85b30c9218bc308864b08a611f41a584430c6e088c2a48547066203ac47541b9803a0a8414e805b02ba07a40de807b037208cc32741b9803a0a7402d815d03d20fe400e82a10c52103412440cb82ba016c00e829d03d2007414f82a10306032a0d7c3f90cf5036e0db80628197016c0de81f501960bec4ae40cb803a0a5c03d81bd00b607d44b881cd0392036c0ae829f0542095c00980cb035e06e446482d502ca05d44d341af94320f8c169892081b707d40ae805b037a01ec00e829f052e0a8413c8257029a036c1f189a281b706bc06d85b2835f10340d740db8c7e1924317861101b6192a0fac15d00b6007414f8297054209e436186e70452092420686490c5e184406dc4c908a611f406d85990b26162c2a281f50cc109260de807b12e108ce206897082bb007412b815d018208b616b84f08373268c0e4898082bb016c03e40e7859e13c203ec25708be08bc237801d053a085c03184f1059e06e202ec1b900c5016e1af805b062a007416983f080b70d3c1ae81bd003a0a7c150818302ba067402d814d059a0ac4388825280b7007413c82a1052e0a741ae834f053e060c0ae819d00fa09240de807b04ae016c03c81c30182017453b822d04a60acc16782b10196039c46b422d8e260724378407d8be217e42f485f3046608b42fd8593072601f20aec01d05420a7c1ae818304920d3c0de807b053a0a5c13c8257048209a402d82e500f212cc0ae81c30bea17c42fc85e90bde08b4236832108ae084c23e8599087a151c1df832e82bb016c00e829d04ae057402e80c084d707244b84269803a0a7c14e81bd06ba0d3c12482a1029a0b5c0c1826905120ac2134c9b108722702124c35d037a007414f82a10306252a02dc25700b60302119c4c9096e1b020e1c1c30fda07143dc422d8bf217a42fb8453168508a6319864b05da18a20dec01d037a0d4c150829f072106fe1298473034506c60d8815c837b007414f82a1071d066e0918ade80c700dc51c8062833305d40b2418383360dc2073c16502ea2c440c180e701c61e5a0c1c7f101be224a0bac17502fa030c2d884c90b6d05f630a84c90c1d05d62e284c90b9105962da86130186171a06cc7ad01de1e32052c93d12761094497409381f21b8c54580a480f70074150829d0825007600e807b045205f406c809303310366139818304ae007412082dd029a0544067407b9082095c124807b04e6184c13984010ba101ee06c82570306007412082dd00f60b7c259814d02ca0ddc22c828b08fa036c2cc85930b1615140bb81750306095c00e824105ba05342e34177855209a20bac2250cc208cc50280c30b7505962f08257045a119432583fb0c9d0366528863304ae060c00e824105ba0554528862d00f6095c0c1801d04820b7c25982dd029a09cc528837501b21a3436682a901860a2c23e8a050a96166c116845101b5036603d837504ae060c00e824105be12cc16e814d04e6294422980d904a20fec0b280db08d616620b2ca5104ae191c36540db85162d0a06cc6890d3e0aa4061828b08fa1c0c5a1407b84ae092422582570306007412082dd02a22c4a00ec2570492036c0498183003a095c0de81bf00af) (ReplayFast.packedGroup 6 0x2662049c093013301a44b2409390ca00ec1e88093133a0ef454687e6812705dc23083d1012606f40c381810076007c20783bd06d20ca42438099074205d424c895301f605f43ec8b5906fd05f657087ae82eb26843f587af01f22b8204cc6a30d8e1b8420086df06b206c432a86cf02ea0264261895302fa12644d0417788c20f4403480930676113419181bd006e060400883cb081e0c141f281e903ee100c1ff86990d5a1abc0bb869c83ef100c1ff85e307261aac34b869b02ef06c420c81fd02ee262a0f4cb6d1339024e0de8037030200ec24383bd03d20cb43d7855913c207dc02e86d90dba024c260846f00760ef40fa8b2909262a343f541f7865a0c3438e876b01f22d220f4c03b003e0f44384870b0fb203e44ce81f51652124c0f441f5802629ea0f4c3690fb2121c4d080d787422972049c6a108021b6a034c06901ae06040f483e908e600ec0fa8a730126165c37786f3168a014a0fac38706060d820f4c0d700d2125424b83cb08de27cc11b826516520ce419f8362839318941f585d481af125424b80130706035c23789f3069208dc1938b2881af06040348385093e00ec00983d101260ec40e4839901ae0c242ea84010c4d077e1c28a9883930e1424f8a98838711bc1b041bf92b2071c4a84069879601a4009805d092a07a41228b3e80d30f44034840f0302082c01d849f128a0ef418387bf128e218c07b8a9480d3004c207803b006e01740ef8497093e06f40c081fb038601a454c838502060b8c30281bf12b101a60e48037038607ec009840f007601740ef8307092a125c24f81bd0302007c1e581f7048e08ec594833905be01a41a38ad10c0a25640fa87b70e4a1fdc3c181ad0cc507d60e386a68393070c02e8495048a09b459441bf839206fc39241c3802601740ef84950796070c12281e996520ce453d41df892a11bc0e6c35516520d3419341c3893e125413a81fb00ba125c1e581c305c60b7c11f825d16520ec419c833f06c907260e381c58b9a07fc2f241c3893e103c01d8037030e125c0de81810386256421c8952838709f41c281c3038e108c3e541c38c0a1d5c0e181ad0d2209ec34a41c38d26081435d41bd83020f2c0de41bf835a174a0dec4810076004c26c89db15ae12c415c8499092e034c0de8117027a06820bbca2102ee128a0dec24107b906e615f82050ba5050e42880750f0e03ec3d840758372050c03a87d6837321443d541b189ba039a06bc84300a61eb406b879e835f280c5b9419d87a210520ccc3d915ad01d607780f50f1500ae01581cb00e9064e24b818d83ae105a097c0370ef1037e23a836680a7063406f812f00a606bc07588a101aa067439e842d0e7d05061d9847e825f037c0978141117a064c21788d2832704bc06f80d501d622840d780f7033a254a0a0c0f7025e254c0d780eb01be2c84450412f825e03ac06f88a1035e03dc06a8b210282020a097c199032604bc06f81b11171064e0cc81b1035e037c51f8192833306c406f81988363035407b80df01d622840d7819d116106360c680df116506be07c80df1169063606f818d01f222d20c6c0df01ee063421088c4831b03ac06f88a101aa28b407580df114203540c6819d893e281a0c6c18d14b5066621688c0832710c4465418d81be2d8c187818d148e108446f418d919610744664135847a08e409a418381160dac1968a6b0aa615644e983d713c22b920bec417082a121c1de86d082ef075c10441758d7e1b1c14686ce828302f40a04165865a0dec2bc855714ca1eba0aec57715a60df20aac329169905363728824818b2094091836d01160314284412f86122d3a094c049062a2762089c5a3040a16aa073c25f13ed039622d82910421036e22f825881b3032413840cb93b6105a061c111093e0e3a060c111164d02a62038564814f0da41cf8a5c80ff03e4553405d8b2e1bf202dc10b04c10166303827b0c29015e15680a70a35011e02186a8803b015c00e8257008e077c28b4047803a05340de8059008e015c02e8345069e0b5c14f8297054201fc0cc82a1053a0a5c14f82d305ae2d0403f805b03061f140c182790152033c45f40a9839202a4396864e815302a426485d9080a188a054c6130c6211f4111845915fa124202dc5f900b617da03fc18312e9017602b8b41003a0b5c0a68139037a0164023829f052e0a8413c807f030601744ba80a90c86193c31d86150b9205d406540a9818219042ec860f0b8a18d42348251096a05d410982a908fa02a43228a05033a064c2a440c18992184c31c81650196171a02ec05d018101fe02b8b41003a0b5c0a68139037a0164023829f052e0a8413c835701b201fc2da84050b4501fe03f860f0c26185430685bf02fa0dd41ca89c080ff01fc2dd84050b8d01fe06182a901b601fc59940db8bae101431c40d98c16188431185c101b216b2065c2a900fd03060c185af0b4616dc08985b50b522d0c11a82248127024c32f84030ced024e20083ff0cb101f601689ff05e501ee15887c680bb01740c6867c80bb1344266868680b3015c5a0801d053a01ec59d8257003a0a740aa829f018201e402c829700ba1be4067407b84ae007414f829d02aa030403c805900f6017437c801d053e0a5c067407b84ae055402b80c108ca28fc1e9805706ba011c1dc83e880c712d42f14059808e)))) (q (q (ReplayFast.packedGroup 6 0x1f92142c30f06121d6a13ec4a90f2e03ec3f8427584ea2a544d589a70172220a13dc30f06121d9a13ac7f70fc61fc43928027149908ae1e281cc8353046440b404f815e010c3324025809e00920d3c5e70bd209ec2f5400f804e003a0b5c12101e20952093c04300420c2c115412580860c2c3ae83f714e902362638640809f048c1cf86d6804b0c2c1748025008601b41cf8b530dae15a42b5804f024a049c2aa84f716460bc457c832b0352069c0b5808c837b135418781bc84e700cc1848a1103d109c6076866c800300045b7426d8242158a0e6c7af0af60732135c03304d30f141848b6114e1098619981cb0105002e11080f70015097e01c8317066a0bda03ac07504ad09761d0836915b909660918a5284af040c5274197878a065a005c00b014502264eb808884ab0ea445240e981d21e82129c23108ce12741c8411982420462085c10b151d09462918a528497100432641f792a607dc16188f48493176c1f985de848f10cc4e5424181e20902079c0f301d62242120c0eb10f508fe21087ee8037004c00d423b884210dc3e94237876a2bca0b7c3af02dd08d6106872a8467022c07080a2845f076c573422d81fa28ba0f3c2d703cd08ae5a9839f0ace28344eb81fd010908a607f8a56844b03fc13042238842253a10fc863159621a210ec88f15d61cca10bc4d5126d084e0138b6e83ef07dc4a882c5128908461d683a71391082e24f81e5050a007c5c2420583b2041403c41fb815e1db20fbc2c1058d07a61848a6c837716dc0dd85a682c72cc40b141cd865a0dea0e3c50f16a501460ec828e809f00942b485670ad6155427b82f105de01440b5804e818b03840624093804a024a05cc39f0171070e1b982ee837b13ac5a941b1892e2cb40e08b64835b0dac2a8417f84aa05fc11540e5852203920d0c4750385039622d80e509de12320cbc02d1551060e4a481ed102d050608781408303076c59e417d898619aa0bbc45d0361003e187800e82db0094485411982462282089c23b13d9039612580e4814f0084283400b801605b204ec569063d026607080310305024e0d5830d09d1024607b819680f70cdc5874075843a02445944069881e0f440348093060e027402e80a7092612640de81810076004c243807b041e02641ce83b500ea046408987cf0f121f4453087a88133139422481cc80f702740538499012601a40de803b09be026408c814905fe01ea0bac4210fe9026604980a7060213740348499030200ec0098099034102760bb809d014e1264049830700d2060401d801f07a2103c0d68075023205d42d1820f080213742da417580ea01cc27f84f702fa05d440e886d0dda23ca0d6c177013a029c24c8093060e01a40c0803b07a2103c564817d02ea251a0bec3e7104225140d68aa682ef02740bb80370076007c1e8848703f61d7a0bbc06907a202744ae4175835a071c2e6409d81260c1c1de8a9500d2029c24c803b0026027206bc36901ad029e034803b003e0f4424380a702ea26844d381f70fc505d61e8803b00d2007c2438433133a1f644cd83a102ed029e049830700d200ec00f848702ea029c21987e70fca1e3c1b483a1065a2c7a053c7f70fd61e5c05387f082eb024c18383bd003e01a4178855d0a0a154c4eb840f006e06040ba81e9040a26dc54a817d02850816371888d0742221a0f4c30705e2155c2b581c9151a10cc5a988988393108421989c482eb024c18383bd152a05d407c818790ca1084435417581260c1c1de8a95003e01a417885570ad6154c4eb840f006e06040ba831f02fb22143b480f701d6254c48282d316aa20a20bac06901ea26dc0a1c435130d03d621b843312a1027606a8099953204f203ac14300ea03c407a80ed0f21024e0be8099013a024c1ce8069006e00ec00f83d1090e0ef40f4818702ee0c340ba8768830f1c7418687d881330274049839d00d200ec00f83d1090e02640c387d90fca1f9c1968369163d061e01d878e82fb02744324099813a024c1ce8069003e0f44243809902ef266c43e8177133902660be809d013105f61de801f05e215742828b05081e02740c08a8d039217541088203041621ba04ec093006e060401d801f07a2103c23083bd02fa02740c3830f040908461e583e483ef26ac0fb8882840b175421984370802189c26d81b1041e25420c3c39d090e07ec18482f10ab2155c4f0856b16a61cd407c8380813b05f4049839d006e00ec00f83d1090e027439087170e360da41968309163d02760be8093073a061c01d83d1090e0c3c10287dd0f1a0da45a985690aee0de41be809d0c050816187817d0076007c1de82f10aae15ac21086e90fe905f6049839d00d200dc01d801f07a20ef40be87db0e3e0c242ad417d81260e740348037003e0f441de817d0ec20c24584417d81260e7403483d1061e05f443f829b01ee264c24c8433134d05f61878093073a007c1de855a82ef0da407c8a5c82eb03e4196836902f9029e1968369073e2c7a049c09302ea00ec00f83d1090e0ef40bb830f0842029c17885570ad62d4c3fa830f16a62a3444b40a78fc2220407c80a7135107ee38d87310ec607de07c80a682ef024c0ba803700760f441de84210e461d94546873882eb024c034803700760f441de817508421dd20bac30f0866108444889a50fde271454a849901ee) (q (ReplayFast.packedGroup 6 0x107c05240c98196195c1c28416817706a409880bb15da1a2a05dc1a902621a3a052c7e900ee20b2034c099075210cc03184b3076e01a44a982c5014a0b8c0a184890da6276c36a84a712d5029604c843300c612cc1db80bb03ba12cc06583a9027625aa034c433013201a406480a5084e2522052c3a9136a0da406780a50fd1033e1b481e5111603bc0b240c992fe109c4cf406983b602641d48433016e02ec06484a7164e03540828069019e22140b888ce819f05940ae88450afe0742064c9b511160da407781cd077a2c7205dc0b7013210cc20f83a9136a1fa41b480a582e6222a04cc063086623a204ac121091e0954076873880ef05ac078852e80d32da41b688ce803b12cc00e406380ee109c0318069129101de4b5806980c601a42128439132101a603184b30b2e006c034842504d610e4492406980c6109421c898480c7018c5658a8f03ba0354034895b12ce21944b2836907420592034c06309662a3c07f8aeb02162b2c02e801b00d201dc04a89550ea20c2c04c40959562007c1344077884a258a034c4b3012a029406a8425126e1d24430830b04b9018e031843300d1018e031843300ee254c05b80bb083e072c4168a430ede03240cb80f7111503261e281cb060e292444581a5012308840488537000502ee259805d003610cc48c40b78866256a04ac425125501de24f810e80eb0c3c506406380c601d4034c41f0fd1018e03a84b300ba006c034892f136226741e2806312a6072c429888680d301d403b806312a62594016806880ef01d4259805d0036266c494806300ee254a03ac4b300ba006c03a8175084a1f843de808d84e61fba03ac4b300ba006c0318075084a26a449d802d04c101d621284b3011a00b403a8261126d01d61d2836902e6218403a887a811b2694495899500ef00ac4f1822c80c712cc0314075839621da034c0fd0912035a031c06313b60b4c14082d303b60324031c6530039006e4f7812f0035007607a80768037018c03a801d03e6276c034840f051e276c04a849f0502098c4f984f1003608f411c82650762095c05d4069893e01a44a881bf038a179412d82010bd501a624e849f00d207f4140884104b6062a034c49f00d20254140826309e2080c0d3894480eb0074031807503c2103c35b81f313b602dc046817704b60922046c28108ba098c250808d090603444a24075833a00745328074816f254405b896c80eb03d403b828a803b075c20a8063003a01d424a80cf02ee1c1459483cb07620ce4539833f02a20d92067c063003a01a424f807512b2075c09b817f034d01d6031807502ee00744ed8212812b05dc109407580c600740eb80c913b60ec43024069893e125413b80750a99007635b80d9012a075c03180d3003a10ac067401d83ae01a4121844701ca0b4416c801c81a7075c06940e584f60ef407d40d9812a075c16980d39656033e13d896d08421ff44e489c50172227a04ac06301a605dc169809513b610cc1078153029e033c07485b5097616e2069c1d700c6276c14080c984c606544f940b788521ff44e4883d138a26bc093877c811b174c0dc80d280c7018c046810d03c5023604683d10821023613780b7031a044c576806301ce04bc12d808d04922bb41de8a6907d20ec4064838f06520d0406a814881930e240a98390811b0ec404640b7816e09bc0648063025e25640b4827b082e03640c28179049103662048059095a03941d88b5f07762dec06c838e81930a4405bc15f00c609bc20b80b7082213c40b48409079e27dc1d88b5f019101d61228074803b06dc00e8a3080ef107c21a898a80c727bc097826f00ee039c20b81d704b6092420b81d700ee09bc12d811301ce2bb41de83d114d2018c09e414982920ac414140638496018a073c0e7079e104203bc12f00ed02de208803702f602da03bc41700ee05ec208407780ee10420afc4af095608e422089f680ef105c0eb81f304de05a420483d1030a01dc143829100b2254413d84ad0ba60394180824a80ef105c0c283cf07a20ef40eb826f02d210244fb8265047212bc03b813d84f603ee13e8274819308e41328a130776057c02c835b050a039203bc13d051a032407d8076851b057c1ad80e5086a03d41464283935619a43fb410f821e281a137c1e1082d084e1d8820f8506191425d864083ff0c2c109414b84222452054c06d0151034e0ff85fc81a3036c00d813d01a2034c0a5826f09ae130430f413d827a045c03b413783ae083a072c6290c0618ac30b847b0972039205dc13702bd02de0248a62803b02dc00e82ab01750a4614884cf09a6193a148c61b098e1872147c0f512d907f62788479031507160fe81c48407174c10181c4811b0a0c046428d8eb20c344bf428389a2130432841fd840607f42e7408d811a190a04cc8b712de219c04c895e84eb09d414542818502134c261865084fb09f44ac40c98192016414341a78506069a07dc28701ea03ea143c28712b10a16142895284f709ec3b889a0850f254c21c894480c7178403185de81b3057c06c82bd050d06fe0df87cc850f01644ac84a509950a0e143828316150a1e2ff828d0c110a0630d84bb0c3d0926124840107ee192202cc28700b20a0414885fe81d303a44a9428b8fd626dc4468a8d134103ee14587e501f61e3a145c0fd01ee2212074c9fb01d2) (ReplayFast.packedGroup 6 0x7042b483df025a03c424f8944801f003c1114021892e105a00dc12d09fa127c12083ee802713f42aa83ef05e203c41de8b5712b1004621087b4801f003c008830b0036004c01081dd004a00ac01d8b3514ae020406a87ff015e00fc0ff8b47074e047c1de856f100e074c2998147101500fe41a8193084a20da015c02503ba009c185802b168e15a42b580550aaa13dc177820b065200fc057811f1526001c0238107071628740ef8b84808f201404f8806807f1084401402595962032010c013085a2062009c01b001e004418580430042009437a886700860c2c37a81dd004e02bc54e8acd008e0e741d683bd0186074c00988dc804b077456580250076295c04080d5114202e4426402583ba2b2c185884d004a004c105808f0aae0e7410d402595962d8c450809311c6031448b40218086006c00780110616008437a802503aa10b40498938804b010c18586f5004a00ec040803f153a10b446d403f80860c2c37a842d11290096021830b0dea009c01280af00d62a7456684f5073a155417783291632236c01f88ac804b010c18586f5112a00fc42e40218036003c008807503aa01ec0ea81d9004e0c2c0868025039e0ec41778329071a121c010807f12ae020c45780c51271020e4ab82210376038445c407f83aa07644ef89171152031448e4075801e006c35c807500fe00ec52b808101aa2284045814d085a243a03fc011001e006c35c807b885a024c4724075885a215a009c1070102004c0668a9902360e3c1ce86d6804310b410f401b801e0044185805d00ea002400d8021005610844088b47074e15a450784fd03820fbc09680f1093e208a015c42110690086013830b008604940e08aef05de0bc41de81d300421bd4210814b10b200ac58d40218842008200dc30b0012032c076830b0012032c049807b0762108400d894314e227e42b4407b884225e203ac0e9001e00443e4842100ea064c072407581261ef201fc30b078e277c02385530aae275c2b584c4804b009c18585570aaa15ac15280b6801f003c210881a801f00fc007801106160094210807512222d4c2b4855514d6216203ac04306162bd437a8896804b009c185842d00f61084380802503ba2a3c57780ff00e9009638a89c7004a24fa03dc027061607544f7822915de29ac44a80d1109101d6535889701a2212a01fc011001e10b44b889ef01ce024c48d402396a6008621989c8803f0aec0fc400f80221084011897310360c2c50488f1086625f41858043001e163c0f581250382009c16d80210412007c0d2855503862a9a01ec21510c100ae04d829a80471084216801106161fbc3c087f901261ef401187b515ea1e52011c1d7004e1e04021830b001e10cc04287fd03d60b6c10481a515f213dc2b58b530fe9007e02184f50a122e1a008c22300461d2c011807f002200f405f874e802301fc011874f0022007c39484250469007e394841b0e4d004602e802300fe1d3c015803f0e320c4405f833700f6004400f81f501561d4c1068aaf092a0e4406a807309f614043a289d70a622d8c04184210eee02543be403f807e1d4a015c02308361d52011c02b00fe01d405d80d70842209c4d688811596008c4818087015e032206bc07512b902ee03a841d12c501d603a803d017e02ea03ac03d017e01d205dc48512e1028608e8742810f04844d4402b8056028203ac41d12e500ae03f805d085a00aa01fc337017e0c4403d83b103ea0362015c02b007e2d8c19b8075010d02ae23a80ba810f10841234075893614b201fc03f010d0086010831e807f06040e4402b81ae0cdc05f831100f6007c01f81f500ea255c07a802b09fe13dc077850b015503d621087f880eb03641ce83af0106039404b81cb00e900ae2ca802b01ee217a077c421107100862b584f70ace275c0108abc81db1084219883c81d310843c040e58842059a06bc9710622160c3e280e701ae010c0728a2909fe13dc210821681cf108441840e5847e072c210893681bb0ae41448499054d036619b81a115b22aba06bc421133103460e3882480ff088c03f80cf88421d52063c11d035901fe210807e8173022c0a688ec816b2c1c08b40a387aa0bf203fc0a1014602d4216807f0ff21adc02187bd037a1fd203fc07f0d6e0c3c4e380b9113501fe187807f127602e4430407f861e010c0de81ab00fe225a05ac0a101461e0418788350172200a051c485085a25ea050c42112c5019621689608063022c018836b01ba07343d78a4b027e0f6a00ec01d00c901f61b5808b14a6031c1bf80a10146099c12685490a3a02d2032c061165e01f41478317017a0ed406f803905ee28d41e683c904be29bc0328049139a0c141a181b5089e124c20b81e709cd01f614780cf04762cbc1da80d101ae125c10c8b5f077a2b0c1948417038201f44c1886d103a13b445d40d7819e035c210898481af033c2108873132215d44c640d3937e225c1848a6a81a310dc067c949084625aa065c3b50361032618784f2817711cc18240b786160562052c0ad074e09b204cc0a30a320dfa034ca350dee228a031c0630866259a031c01d00d202641d4843300c612cc5b18953058a02944b584a703ba032c4a980b7020e295c50e8253019a04d417086710d7a0a5436240b792a6144c0d48131019202ea052c0690866026405b8b6312a6))) (q (ReplayFast.packedGroup 6 0x7b40528009005202dc059801713ca0f0418683b10aaa089c0ac40158012007c00a8058803f00242c7850909fa1b8c0148073012a014a00cc2e90151005e18682151295005618680290b1e029c28484fd0aaa093c1f7400980ea01a400480588027106c05f400980ea007400483151491002600a8053001201140148071034a004c00b806101a60cb413c83c504561ebc2a9855913a60f5c4f0807d0115005e04880c8802706dc17580c300260b6c031801e8027004c04380bd0046066c091839d0742292c0b0801f077a02d200ac0bd002a0b4c080815700ba0c540248a490156290200ac0090192017418a80490252292405581a51482056c06680910026008c43b801e8013005c1838b21019203dc03380bd00fe002400c801500bd00265908017060e002406480f700ce01fc1d880bd005203140eb80370b3e16240c48041077a0f3c09982f11476081c2a9811b03d60222062c0c901ee019c00d407f836e006a00bcb2101920ec405e8a49166e005c06f81a500fe02440118087019a13b203fc05d00fd02461e281cb0121029606d800e812b2d2c030408381060252013c027014902360e78ae9011a031406440a5861a07ea041c0a5154a020a050c0d5014103a6023804b01d6286c09083a90b0900961e083c30049039e27c807481af0b0406b40d5823a0352071ca810462119c17e407d81c601f2005c1cb0052002a072c2e900da101c29a8ab88143046405040db817e011402c40d98462118c2338b7481af09e409c811d0b7a06bc2fe40d582420212000c00103ed034e0008b6881a300040c140cf80020ad2066c00111f5032e00089ba819300044a940c3800224c205fc00112d102ee00089b88173000448440b780022622059c00112fd02be000898a814b00044d840a18002241a04fc0010ed50276000899c8137000447f40978002222a04ac0011109024e000899e811b0004463408b800222ca043c0011155021600088d08107000446740818002235203dc0010e7901e600088bc80eb00043a6406b80021bea032c00112910186000896480b300044ad40518002259a025c00112d9011e00088e8807b000440b4031800225aa016c0010dfd00ae0008740804b00044944023800224ba00fc0011265006e00089188027000449640118002216a007c7c30003108440d843700021084008800f0026012418a8a9f015a008c00d801f01e60fbc27f85010aae14c455180d28037004c0118001084200ac00d89910612009200dc02b0026008c008842103ae0084108830900360272011c0010842020400840138842003c02483150046004c007402380222764007401b8002108400d802a8027007447c4001886e004401589ef084200440158047001e1f4c3f081d70612004c3da83150fea1e540008af5077a1fbc0e9802b03ae003c0db85890316067c27881a28027003c0978011886e00b40098421002224940188990802700440118013055e00b2009c421002200b40098937137e00c618480308027011c0158063005a008c2108011007a0c24009403d80560e7418e81b1042100b6210804712c5004e016802b141a0c7c0e08569025a125c0094023801e00ac5758421008e1f843de87f5011a003c0158aeb0842011c03187fd0fea1f840088219077a021200fc3ab074e26fa008c4bf0022012c00f803d084200b4007801d061210cc1e281e9152a155c06a856b046e008c4e2403d8612108401e401f8096011c00784210e1a10cc18a801f135d012e007801d00a200b402c8b210095016601580970612032a028c02b008e003c00e8421086626bc16d84970766139c0a084e3132a163406d8058807b00f449b401f803e2922025c05104c10046030802b001e0044575842100950186007802b003a2bac0c7401f801e00740d980bd00562bac2cb83b502b608dc00f8a41045e045a028c047001e0074015821905b6056c0cc80b2809710dc47c4035844208ca015c437085a253403d806100ca10b4015803510e2263c07583a70ee500d601584bd00c900ae0328309085a00ac491806100ca207c4c78031878a0002015c061001e01942168047005600d43bf806b100208141968809052600c201ac02b085a003c025808300f200d40288205043a212403a827e810b0c240004083805601940078079006a0144102830900ca10b457a88d90ada26f2015c02b00eb0c24032402b8056020c56285690aaa01d2015c08300560192041c08300ca10b403a88950aae0e9c184821a810710b440c806500f20c24007842d12ae020c49a8221062a058c3014083801e00d409c842d15660c5409880a10b8101e60328309085a01943f98667000101ae3bf806b105d01d6032842d056e217a030c065010612f4041807b0106003c032842d00c201d401a805103b20814042890d00f2228442b880f01aa022c1968477121d01d60078065085a1ecc59087ed061210cc3fd815b046e046c08087930a3e1e92030c00f0f920184216895700ca011c00788e5062a0b9c397816310ae0c2403a4085806a0642041c42d001e007447b4065808e0192040c00f0092011c18a89a9153e0294440407f82062904066407b8252003a03ac2210d9101ae01a8050808f01a4007403f862627ac37b8b66801f003c067403b85c609c2007c437001d00ae1848af4804b04841d38a0f168e) (q (ReplayFast.packedGroup 5 0x2c004816902720304064800d01b2000405780970a420b04110803a800304e406081f301a2148417180010bf9003600480c1001a0322005c00b022203240838009001b07cc01880d100ca035c045400b821a011a004cacb008e061c5478aeb0222041c064800b0a120154004400b80ea14f4045400980ea05b404540078036002405f4005800601440028007002614fc0068a8f01fe03240058033030e0cb4110808b02460944119400d800e00142428058800b001405f400b800a006c4f780be800b00c40368407000a003400c82eb0016008c00885110aa600943d7400b80160064018801701c900660098019044a016200cc0050062034c02880a90a4e022c12c8186801b279c0034005800e004c00282e900b1001602d822513ce033c071801b030e03242458319001a0014204836f044202642d083290145004e0c380130142034c00e88a114a61494293850d0032164401540198026001c018836f15d6045405c80190135007600980a101a6001c018836f003a021452985250a4e143429e809f15d6045405d801901390076009800706de0e8c08a808b03360162009c047003a061c0038aeb003e0324018806d00a202fc009803f00b1004e1b482e9080e004a00fc047000e081400ec18700ea013c0284017865a061a00ac1ed13ba2ad4544807b003a0462009c31b0531003e211803080170da4028400993de000a003c03108460192001c00f030e000c0238031000e286c27d89d70e8e0142003c0310012004c00a8a1b0a02278400b800700c2275402840078192286c27f851509f6275c075802900ca002c028822100ee2a6c02580070bba2b5200bc015143613ec4e98013002e007c032808303b600840288571083e020200fca1b0a02278406389d50109005e50d85010a62004c075801700ca014403081db0242023c010849f02122d6c1ce804b05120d440be8144802f005419680168017002c03a8a1b0a022784024831500a22754001801b00c22a7c0c980ad01d1005602c8003008e002c00a800b00ea0c5c01c82f70652018400bc57d00a1005651f80748017000c02386190006011c24780508013011c001c031027200540f681ef03e2005c004804300520194035802d0016106c00d80bf03560144383808b1696018407c86e30a8613fc001811b09ee032402681db05a6040405680b100ae0374511854f00960b2425386708017005c35b8012800713fc28a84f70a0614e40d581cb044216040058003060e055200bc059002e0024186821500c20ec400f8ad1011e0ca42af80c8803f0024045870700a1005e00a80090086005c0658093008a1c3c057401780e2) (ReplayFast.packedGroup 3 0x3d0006106c000400392f2002400280470062061c001800b0002001c174840714ce04ac045400b80ea00140238187004e001e001839b00b100160018187001e00240738005000e27c40464007873602ca002c003001e00240738043000a00041748007015e19bc03c400780060024002818715d20324045800105d2048c070806f080e00c2002c003000210245978005039e0182000c003000e000405f4009800a0182000c00500c20004004853f01910026018800900ca000427c800b00120034213804a801b0ec424b816f16be0ca400885090019004602a8187011600bc01a400d93ba005404f4001808e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14958 : (runProg 6 (evenMask 217) (s14958,get4 s14958 0) p14958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h99 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u99 Z1985 99) 101) 103)
  have u111 := (R u103 (R u101 (R u99 Z1995 99) 101) 103)
  have u119 := (R u103 (R u101 (R u99 Z1996 99) 101) 103)
  have u71 := (R u103 (R u101 (R u99 Z1997 99) 101) 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7050 u71 71) u74 74),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u56 Z1210 56),(R u56 (R u52 Z2665 52) 56),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z7255 u74 74) u119 119),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1504,(R u121 Z3132 121),Z5180⟩,⟨⟨Z700,Z7450,Z700,Z700⟩,(R u103 (R u99 Z1797 99) 103),Z3376,(R (R (R Z6441 u21 21) u85 85) u119 119)⟩,⟨⟨Z925,Z7646,Z925,Z925⟩,(R Z2355 u38 38),Z3756,(R (R Z6899 u71 71) u119 119)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7118 u71 71),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1324,(R u56 (R u52 Z2865 52) 56),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨Z481,(R (R Z7294 u21 21) u85 85),Z481,Z481⟩,Z1539,Z3207,Z5373⟩,⟨⟨Z733,Z7506,Z733,Z733⟩,(R u57 Z2067 57),Z3443,(R Z6726 u111 111)⟩,⟨⟨(R u91 Z980 91),(R Z7747 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2438,Z4463,(R Z6924 u104 104)⟩⟩,⟨⟨⟨Z88,(R Z7177 u74 74),Z88,Z88⟩,(R u91 Z1387 91),(R u121 Z2931 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R Z612 u74 74),Z7340,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1620,(R u56 Z3272 56),Z5507⟩,⟨⟨Z790,Z7565,Z790,Z790⟩,(R u108 Z2251 108),Z3574,(R Z6785 u104 104)⟩,⟨⟨Z1095,(R Z7836 u111 111),Z1095,Z1095⟩,(R u52 Z2553 52),(R (R Z4774 u8 8) u72 72),(R (R Z6960 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7213 u74 74) u119 119),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1428 91),(R u121 Z2977 121),Z5089⟩,⟨⟨Z677,Z7401,Z677,Z677⟩,Z1655,Z3309,Z5773⟩,⟨⟨(R Z829 u72 72),(R (R Z7594 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u108 Z2270 108),Z3665,Z6842⟩,⟨Z1139,(R u52 Z2649 52),(R (R Z4797 u8 8) u72 72),(R Z6999 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7065 u71 71),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1249 u120 120),Z2753,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R Z326 u39 39),(R (R Z7269 u74 74) u104 104),(R Z326 u39 39),(R Z326 u39 39)⟩,Z1508,Z3174,Z5199⟩,⟨⟨Z707,(R Z7465 u104 104),Z707,Z707⟩,(R u52 Z1830 52),Z3384,(R Z6538 u104 104)⟩,⟨⟨Z930,(R Z7664 u104 104),Z930,Z930⟩,(R (R Z2376 u102 102) u109 109),Z3859,(R Z6905 u74 74)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7146 u71 71) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1354 u74 74),(R u56 Z2869 56),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R u27 Z531 27),(R (R Z7307 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1565 27),Z3234,Z5379⟩,⟨⟨Z747,(R Z7523 u104 104),Z747,Z747⟩,Z2117,Z3462,(R (R Z6746 u71 71) u119 119)⟩,⟨⟨Z1003,(R (R Z7761 u111 111) u119 119),Z1003,Z1003⟩,Z2445,(R (R Z4756 u8 8) u72 72),Z6934⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z7185 u74 74),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u91 Z1393 91),(R u121 Z2936 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z647,Z7356,Z647,Z647⟩,Z1627,Z3276,Z5611⟩,⟨⟨Z806,(R (R (R Z7570 u21 21) u85 85) u104 104),Z806,Z806⟩,(R u108 Z2255 108),Z3593,(R Z6804 u119 119)⟩,⟨⟨Z1111,(R (R Z7848 u111 111) u119 119),Z1111,Z1111⟩,Z2573,(R (R Z4782 u8 8) u72 72),(R (R Z6968 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z7224 u21 21) u74 74) u85 85),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1470,(R u57 (R u27 Z3003 27) 57),Z5099⟩,⟨⟨Z681,(R (R (R Z7415 u21 21) u85 85) u104 104),Z681,Z681⟩,(R u37 (R u1 Z1666 1) 37),Z3317,Z5851⟩,⟨⟨Z883,(R (R (R Z7609 u21 21) u85 85) u104 104),Z883,Z883⟩,(R u37 Z2278 37),Z3690,(R Z6857 u104 104)⟩,⟨(R Z1143 u85 85),(R u56 (R u52 Z2653 52) 56),(R (R Z4801 u8 8) u72 72),(R (R Z7014 u104 104) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7080 u71 71) u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 (R u27 Z1258 27) 57),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R (R Z7281 u74 74) u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1513,Z3183,Z5314⟩,⟨⟨Z717,(R (R Z7481 u111 111) u119 119),Z717,Z717⟩,(R u108 (R u99 Z1846 99) 108),Z3403,(R Z6656 u111 111)⟩,⟨⟨Z935,(R (R Z7680 u111 111) u119 119),Z935,Z935⟩,(R (R Z2380 u102 102) u109 109),Z3868,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7161 u71 71) u119 119),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1358 u74 74),(R u56 Z2875 56),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z579,(R (R Z7321 u21 21) u85 85),Z579,Z579⟩,(R u91 Z1584 91),(R (R Z3263 u111 111) u119 119),Z5403⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R Z7543 u104 104),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R Z2140 u44 44),Z3472,(R Z6754 u74 74)⟩,⟨⟨Z1018,(R (R Z7803 u104 104) u111 111),Z1018,Z1018⟩,(R u108 Z2474 108),(R (R Z4761 u8 8) u72 72),Z6940⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7191 u74 74),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1403 27),Z2946,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7372 u104 104) u111 111),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1640,(R u56 Z3281 56),Z5735⟩,⟨⟨Z815,(R (R Z7577 u21 21) u85 85),Z815,Z815⟩,(R u108 Z2261 108),Z3620,(R (R (R Z6813 u21 21) u85 85) u111 111)⟩,⟨(R Z1117 u21 21),Z2586,(R (R Z4787 u8 8) u72 72),Z6976⟩⟩,⟨⟨⟨Z247,(R Z7235 u74 74),Z247,Z247⟩,(R Z1494 u85 85),(R u121 (R u91 Z3038 91) 121),Z5147⟩,⟨⟨Z685,(R (R (R Z7421 u21 21) u85 85) u119 119),Z685,Z685⟩,(R Z1735 u38 38),Z3341,Z6080⟩,⟨⟨Z907,(R (R Z7620 u21 21) u85 85),Z907,Z907⟩,Z2341,Z3710,(R Z6862 u104 104)⟩,⟨Z1168,(R u52 Z2657 52),(R (R Z4805 u8 8) u72 72),Z7026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 (R u91 Z1293 91) 121),(R u56 Z2815 56),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z471,(R (R Z7286 u74 74) u111 111),Z471,Z471⟩,Z1530,Z3199,Z5320⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7493 u21 21) u85 85) u104 104),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u37 Z1882 37),Z3420,(R (R Z6718 u21 21) u85 85)⟩,⟨⟨(R u91 Z964 91),(R Z7721 u119 119),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2401,Z3876,Z6917⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7170 u71 71) u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1379 91),(R u56 Z2879 56),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨(R u108 Z600 108),(R (R Z7329 u21 21) u85 85),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u91 Z1592 91),Z3268,Z5432⟩,⟨⟨Z777,(R Z7558 u111 111),Z777,Z777⟩,(R u108 Z2155 108),Z3495,(R (R Z6762 u74 74) u119 119)⟩,⟨⟨Z1029,(R (R Z7809 u104 104) u111 111),Z1029,Z1029⟩,(R u121 Z2516 121),(R (R Z4767 u8 8) u72 72),Z6953⟩⟩,⟨⟨⟨Z181,(R (R Z7200 u74 74) u119 119),Z181,Z181⟩,(R u91 Z1424 91),(R u57 Z2952 57),Z5078⟩,⟨⟨Z673,Z7385,Z673,Z673⟩,Z1649,Z3291,Z5754⟩,⟨⟨(R Z825 u72 72),(R (R Z7587 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u108 Z2265 108),Z3637,(R Z6821 u104 104)⟩,⟨Z1135,(R Z2591 u116 116),(R (R Z4792 u8 8) u72 72),(R Z6993 u104 104)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z7245 u74 74),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1500,(R Z3100 u116 116),Z5159⟩,⟨⟨Z689,(R Z7432 u119 119),Z689,Z689⟩,(R (R Z1761 u97 97) u102 102),Z3359,(R Z6370 u104 104)⟩,⟨⟨Z920,(R (R (R (R Z7625 u21 21) u85 85) u111 111) u119 119),Z920,Z920⟩,(R Z2350 u38 38),Z3745,(R Z6881 u119 119)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R u52 Z2661 52),(R (R Z4811 u8 8) u72 72),(R Z7034 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7051 u71 71) u74 74) u119 119),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u56 Z1214 56),(R u56 (R u52 Z2666 52) 56),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z7256 u74 74),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,Z1505,(R u121 Z3138 121),Z5181⟩,⟨⟨Z701,(R Z7451 u119 119),Z701,Z701⟩,(R u103 (R u99 Z1808 99) 103),Z3378,(R (R (R Z6442 u21 21) u85 85) u119 119)⟩,⟨⟨Z926,(R Z7647 u111 111),Z926,Z926⟩,Z2367,Z3823,(R Z6900 u71 71)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7126 u71 71) u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1329,(R u56 (R u52 Z2866 52) 56),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z484,(R Z7299 u104 104),Z484,Z484⟩,Z1545,Z3209,Z5375⟩,⟨⟨Z739,Z7509,Z739,Z739⟩,(R u121 Z2093 121),Z3445,(R Z6729 u119 119)⟩,⟨⟨(R u91 Z982 91),Z7756,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2439,(R (R Z4752 u8 8) u72 72),Z6926⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7178 u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1388 91),(R u121 Z2932 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z621,Z7347,Z621,Z621⟩,Z1621,(R u56 Z3273 56),Z5587⟩,⟨⟨(R Z799 u8 8),(R Z7566 u119 119),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u108 Z2252 108),Z3575,Z6790⟩,⟨⟨Z1107,(R Z7840 u119 119),Z1107,Z1107⟩,(R u52 Z2554 52),(R (R Z4776 u8 8) u72 72),(R (R (R Z6963 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1429 91),(R u121 Z2979 121),Z5090⟩,⟨⟨Z678,(R Z7406 u111 111),Z678,Z678⟩,Z1656,(R Z3314 u120 120),Z5774⟩,⟨⟨(R Z852 u21 21),(R (R (R Z7595 u21 21) u85 85) u119 119),(R Z852 u21 21),(R Z852 u21 21)⟩,(R u108 Z2271 108),Z3666,(R Z6843 u111 111)⟩,⟨Z1140,(R u52 Z2650 52),(R (R Z4798 u8 8) u72 72),Z7000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7067 u71 71),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1250 u72 72) u120 120),(R u56 Z2768 56),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z7270 u74 74) u104 104) u119 119),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1510,Z3178,Z5261⟩,⟨⟨Z711,(R Z7467 u104 104),Z711,Z711⟩,Z1831,Z3385,(R Z6540 u104 104)⟩,⟨⟨Z931,(R (R Z7665 u104 104) u119 119),Z931,Z931⟩,(R (R Z2377 u102 102) u109 109),Z3860,(R Z6906 u74 74)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7149 u71 71) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1355,(R u56 (R u52 Z2870 52) 56),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R Z7312 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1566 27),(R (R Z3258 u111 111) u119 119),Z5394⟩,⟨⟨Z751,(R Z7529 u119 119),Z751,Z751⟩,Z2122,Z3463,(R Z6747 u71 71)⟩,⟨⟨(R u52 Z1005 52),(R Z7762 u111 111),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2450,(R (R Z4757 u8 8) u72 72),Z6935⟩⟩,⟨⟨⟨Z141,(R (R Z7186 u74 74) u119 119),Z141,Z141⟩,(R u27 Z1395 27),(R u121 Z2939 121),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),Z7359,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1634,Z3277,Z5674⟩,⟨⟨Z807,(R (R Z7572 u21 21) u85 85),Z807,Z807⟩,(R u108 Z2256 108),Z3596,(R (R Z6808 u21 21) u85 85)⟩,⟨⟨Z1112,(R Z7852 u119 119),Z1112,Z1112⟩,Z2574,(R (R Z4783 u8 8) u72 72),(R (R (R Z6969 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R (R Z7225 u21 21) u74 74) u85 85) u119 119),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1472 u21 21),(R u57 (R u27 Z3012 27) 57),Z5115⟩,⟨⟨Z682,(R (R Z7417 u21 21) u85 85),Z682,Z682⟩,Z1712,Z3319,Z5854⟩,⟨⟨Z887,(R (R (R (R Z7610 u21 21) u85 85) u104 104) u119 119),Z887,Z887⟩,(R u37 Z2285 37),Z3691,(R (R Z6858 u104 104) u111 111)⟩,⟨Z1148,(R u56 (R u52 Z2654 52) 56),(R (R Z4802 u8 8) u72 72),(R Z7015 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7085 u71 71),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u27 Z1267 27) 57),(R (R Z2801 u117 117) u120 120),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R Z455 u74 74),(R Z7282 u74 74),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1514,Z3186,Z5315⟩,⟨⟨(R Z718 u74 74),(R Z7486 u119 119),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u99 Z1848 99),Z3413,Z6664⟩,⟨⟨Z936,Z7691,Z936,Z936⟩,Z2388,Z3873,(R Z6914 u74 74)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7164 u71 71) u111 111),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1363 27),(R u56 (R u52 Z2876 52) 56),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1585 91),Z3264,Z5405⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R Z7545 u104 104),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,(R u108 Z2144 108),Z3475,(R Z6758 u74 74)⟩,⟨⟨Z1021,(R Z7805 u104 104),Z1021,Z1021⟩,Z2477,(R (R Z4762 u8 8) u72 72),Z6943⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z7192 u74 74),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1421 91),(R u57 Z2947 57),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z7374 u104 104),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1646,(R u56 Z3282 56),Z5736⟩,⟨⟨Z819,(R (R (R Z7580 u21 21) u85 85) u104 104),Z819,Z819⟩,(R u108 Z2262 108),Z3632,(R (R Z6815 u21 21) u85 85)⟩,⟨Z1132,(R Z2588 u116 116),(R (R Z4788 u8 8) u72 72),(R Z6980 u119 119)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7236 u74 74) u119 119),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R Z1495 u85 85),(R u121 (R u91 Z3040 91) 121),Z5148⟩,⟨⟨Z686,Z7424,Z686,Z686⟩,(R Z1737 u38 38),Z3351,(R (R Z6202 u74 74) u104 104)⟩,⟨⟨Z909,(R (R (R Z7621 u21 21) u85 85) u119 119),Z909,Z909⟩,Z2342,Z3719,Z6871⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R u56 (R u52 Z2658 52) 56),(R (R Z4806 u8 8) u72 72),(R Z7028 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z7105 u21 21) u71 71) u85 85) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u56 (R u52 Z2860 52) 56),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z472,(R (R Z7290 u74 74) u119 119),Z472,Z472⟩,Z1533,Z3200,Z5332⟩,⟨⟨Z724,(R (R Z7495 u21 21) u85 85),Z724,Z724⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3432,Z6721⟩,⟨⟨(R u91 Z970 91),(R Z7742 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2406 u39 39),Z3879,(R (R Z6919 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7171 u71 71),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1380 91),(R u57 Z2924 57),(R (R Z4881 u8 8) u72 72)⟩,⟨⟨Z608,Z7333,Z608,Z608⟩,(R u91 Z1596 91),(R u56 Z3269 56),Z5443⟩,⟨⟨Z778,(R (R Z7559 u111 111) u119 119),Z778,Z778⟩,(R Z2168 u74 74),Z3527,Z6768⟩,⟨⟨Z1032,(R (R Z7815 u104 104) u119 119),Z1032,Z1032⟩,(R u121 Z2529 121),(R (R Z4768 u8 8) u72 72),Z6956⟩⟩,⟨⟨⟨Z182,(R (R Z7207 u74 74) u104 104),Z182,Z182⟩,(R u91 Z1425 91),(R u57 Z2953 57),Z5082⟩,⟨⟨Z674,(R Z7389 u111 111),Z674,Z674⟩,Z1652,Z3302,Z5758⟩,⟨⟨Z826,(R (R (R Z7589 u21 21) u85 85) u104 104),Z826,Z826⟩,(R u108 Z2266 108),Z3639,Z6829⟩,⟨Z1136,(R Z2593 u116 116),(R (R Z4793 u8 8) u72 72),Z6995⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z7246 u74 74) u119 119),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1501,(R u57 Z3106 57),Z5162⟩,⟨⟨Z690,Z7438,Z690,Z690⟩,(R Z1762 u97 97),Z3372,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩,⟨⟨Z922,(R (R (R Z7630 u21 21) u85 85) u119 119),Z922,Z922⟩,(R Z2351 u38 38),Z3746,Z6882⟩,⟨Z1201,(R u52 Z2662 52),(R (R Z4812 u8 8) u72 72),Z7035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7054 u71 71),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u56 Z1219 56),(R u52 Z2667 52),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z7266 u74 74) u104 104),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1506,(R u121 Z3144 121),Z5184⟩,⟨⟨Z705,(R Z7462 u104 104),Z705,Z705⟩,(R u99 (R Z1815 u97 97) 99),Z3380,(R (R Z6448 u21 21) u85 85)⟩,⟨⟨Z927,(R Z7650 u119 119),Z927,Z927⟩,Z2371,Z3833,(R Z6901 u74 74)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7134 u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1344,(R u56 Z2867 56),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z485,Z7301,Z485,Z485⟩,Z1547,Z3211,Z5376⟩,⟨⟨Z742,(R Z7510 u119 119),Z742,Z742⟩,(R u121 Z2100 121),Z3446,Z6730⟩,⟨⟨Z989,(R Z7757 u119 119),Z989,Z989⟩,Z2443,(R (R Z4753 u8 8) u72 72),Z6929⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7180 u74 74) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1389 91),(R u121 Z2933 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z640,(R Z7351 u119 119),Z640,Z640⟩,Z1622,Z3274,Z5607⟩,⟨⟨(R Z801 u8 8),(R (R Z7567 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 Z2253 108),Z3589,(R Z6791 u119 119)⟩,⟨⟨Z1108,(R Z7842 u119 119),Z1108,Z1108⟩,(R u52 Z2557 52),(R (R Z4777 u8 8) u72 72),(R (R Z6965 u21 21) u85 85)⟩⟩,⟨⟨⟨Z191,(R (R (R (R Z7219 u21 21) u74 74) u85 85) u104 104),Z191,Z191⟩,(R u91 Z1430 91),(R u121 Z2981 121),Z5091⟩,⟨⟨Z679,Z7408,Z679,Z679⟩,Z1657,(R Z3315 u120 120),Z5776⟩,⟨⟨(R u65 Z859 65),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u108 Z2272 108),Z3670,(R Z6846 u119 119)⟩,⟨Z1141,(R u52 Z2651 52),(R (R Z4799 u8 8) u72 72),(R Z7010 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7069 u21 21) u71 71) u85 85),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1251 u72 72) u120 120),Z2771,(R (R Z4841 u8 8) u72 72)⟩,⟨⟨Z429,(R (R Z7271 u74 74) u104 104),Z429,Z429⟩,Z1511,Z3180,Z5282⟩,⟨⟨Z712,Z7476,Z712,Z712⟩,(R u52 Z1834 52),Z3386,(R Z6564 u119 119)⟩,⟨⟨Z932,(R Z7676 u119 119),Z932,Z932⟩,(R Z2378 u109 109),Z3861,(R Z6907 u74 74)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z7150 u71 71) u104 104) u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1356 u74 74),(R u56 (R u52 Z2871 52) 56),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z565,(R Z7315 u111 111),Z565,Z565⟩,(R u27 Z1570 27),(R Z3260 u111 111),Z5400⟩,⟨⟨Z753,(R Z7540 u104 104),Z753,Z753⟩,Z2135,Z3469,(R Z6748 u74 74)⟩,⟨⟨(R u52 Z1008 52),(R Z7766 u119 119),(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2455,(R (R Z4758 u8 8) u72 72),Z6936⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z7189 u21 21) u74 74) u85 85),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1397 27),(R u121 Z2940 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7360 u119 119),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1635,(R u56 Z3278 56),Z5677⟩,⟨⟨Z809,(R (R Z7575 u21 21) u85 85),Z809,Z809⟩,(R u108 Z2257 108),Z3613,(R (R (R Z6810 u21 21) u85 85) u104 104)⟩,⟨Z1114,Z2584,(R (R Z4784 u8 8) u72 72),(R (R Z6970 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7228 u74 74),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1476,(R u57 (R u27 Z3015 27) 57),Z5116⟩,⟨⟨Z683,(R (R (R Z7418 u21 21) u85 85) u111 111),Z683,Z683⟩,Z1726,Z3322,Z5872⟩,⟨⟨Z904,(R (R (R Z7611 u21 21) u85 85) u104 104),Z904,Z904⟩,(R u37 Z2291 37),Z3692,(R Z6860 u104 104)⟩,⟨Z1158,(R u52 Z2655 52),(R (R Z4803 u8 8) u72 72),Z7024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7092 u71 71),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1269 27) 57),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z463,(R (R Z7284 u74 74) u111 111),Z463,Z463⟩,Z1517,Z3192,Z5316⟩,⟨⟨(R Z720 u74 74),(R Z7488 u119 119),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u108 (R u99 Z1853 99) 108),Z3415,(R Z6703 u119 119)⟩,⟨⟨(R u27 Z941 27),(R Z7695 u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2389,Z3874,(R (R Z6915 u74 74) u119 119)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7165 u71 71) u111 111) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1377 27),(R u56 (R u52 Z2877 52) 56),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R Z590 u44 44),(R (R Z7326 u21 21) u85 85),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1586 91),Z3265,Z5409⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z7554,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,(R u108 Z2145 108),Z3477,(R (R Z6759 u74 74) u111 111)⟩,⟨⟨Z1026,(R (R Z7806 u104 104) u119 119),Z1026,Z1026⟩,(R u108 Z2480 108),(R (R Z4765 u8 8) u72 72),(R Z6944 u119 119)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z7196 u74 74),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1422 91),(R u57 Z2949 57),Z5014⟩,⟨⟨Z671,(R Z7376 u104 104),Z671,Z671⟩,Z1647,Z3283,Z5737⟩,⟨⟨Z822,(R (R (R Z7583 u21 21) u85 85) u111 111),Z822,Z822⟩,(R u108 Z2263 108),Z3633,(R (R (R Z6816 u21 21) u85 85) u119 119)⟩,⟨Z1133,(R Z2589 u116 116),(R (R Z4789 u8 8) u72 72),Z6982⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z7238 u74 74),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1496,(R u121 (R u91 Z3041 91) 121),Z5151⟩,⟨⟨Z687,(R Z7426 u104 104),Z687,Z687⟩,(R (R Z1759 u97 97) u102 102),Z3352,(R Z6221 u74 74)⟩,⟨⟨Z911,(R (R Z7622 u21 21) u85 85),Z911,Z911⟩,Z2345,Z3742,(R Z6872 u119 119)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R u56 (R u52 Z2659 52) 56),(R (R Z4807 u8 8) u72 72),(R (R Z7029 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7108 u71 71),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u121 (R u91 Z1296 91) 121),(R u56 Z2862 56),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z478,(R Z7291 u74 74),Z478,Z478⟩,Z1537,Z3201,Z5333⟩,⟨⟨Z726,(R (R (R Z7496 u21 21) u85 85) u111 111),Z726,Z726⟩,(R u56 Z2028 56),Z3434,(R Z6723 u104 104)⟩,⟨⟨(R u91 Z971 91),(R (R Z7743 u104 104) u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2435,Z3880,Z6921⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7172 u71 71) u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1381 91),(R u57 Z2929 57),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R u108 Z609 108),(R Z7335 u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u91 Z1598 91),Z3270,Z5463⟩,⟨⟨Z781,(R Z7560 u111 111),Z781,Z781⟩,(R Z2193 u44 44),Z3570,(R Z6771 u104 104)⟩,⟨⟨(R Z1037 u116 116),(R Z7834 u111 111),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2541,(R (R Z4770 u8 8) u72 72),(R Z6957 u119 119)⟩⟩,⟨⟨⟨Z187,(R (R Z7210 u74 74) u111 111),Z187,Z187⟩,(R u91 Z1426 91),(R u121 Z2973 121),Z5083⟩,⟨⟨Z675,(R Z7391 u111 111),Z675,Z675⟩,Z1653,Z3303,Z5760⟩,⟨⟨(R Z827 u72 72),(R (R Z7591 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u108 Z2267 108),Z3641,Z6836⟩,⟨Z1137,(R (R Z2642 u116 116) u119 119),(R (R Z4794 u8 8) u72 72),(R Z6996 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7249 u74 74) u104 104),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1502,(R u57 Z3112 57),Z5175⟩,⟨⟨Z691,Z7441,Z691,Z691⟩,(R (R Z1763 u97 97) u102 102),Z3373,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩,⟨⟨Z923,(R (R (R Z7632 u21 21) u85 85) u119 119),Z923,Z923⟩,(R Z2353 u38 38),Z3749,(R Z6883 u119 119)⟩,⟨(R u56 Z1205 56),(R u52 Z2663 52),(R (R Z4815 u8 8) u72 72),(R Z7036 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7057 u71 71),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1248 u72 72),(R u37 Z2703 37),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z7267 u74 74) u104 104) u111 111),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,Z1507,Z3158,Z5190⟩,⟨⟨Z706,(R (R Z7463 u104 104) u111 111),Z706,Z706⟩,Z1818,Z3382,Z6524⟩,⟨⟨Z929,(R Z7661 u104 104),Z929,Z929⟩,Z2374,Z3854,(R Z6902 u74 74)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7135 u71 71) u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1351,(R u56 Z2868 56),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),Z7304,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1550,Z3219,Z5377⟩,⟨⟨Z744,Z7519,Z744,Z744⟩,(R (R Z2112 u97 97) u109 109),Z3449,(R Z6745 u71 71)⟩,⟨⟨Z992,Z7758,Z992,Z992⟩,Z2444,(R (R Z4755 u8 8) u72 72),(R (R Z6933 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7182 u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1391 91),(R u121 Z2935 121),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z643,(R Z7354 u104 104),Z643,Z643⟩,Z1626,(R u56 Z3275 56),Z5610⟩,⟨⟨(R Z803 u8 8),(R (R Z7568 u21 21) u85 85),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u108 Z2254 108),Z3591,Z6792⟩,⟨⟨Z1109,(R (R Z7846 u111 111) u119 119),Z1109,Z1109⟩,Z2560,(R (R Z4781 u8 8) u72 72),(R (R (R Z6966 u21 21) u85 85) u111 111)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R (R Z7222 u21 21) u74 74) u85 85) u111 111),(R Z192 u72 72),(R Z192 u72 72)⟩,(R Z1469 u21 21),(R u121 Z2982 121),Z5095⟩,⟨⟨Z680,(R (R Z7412 u21 21) u85 85),Z680,Z680⟩,Z1658,(R Z3316 u120 120),Z5780⟩,⟨⟨(R u65 Z866 65),(R (R (R (R Z7607 u21 21) u85 85) u104 104) u111 111),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z2274 108),Z3689,Z6847⟩,⟨(R Z1142 u85 85),(R u56 (R u52 Z2652 52) 56),(R (R Z4800 u8 8) u72 72),(R (R Z7011 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7079 u71 71),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1253 u72 72) u120 120),Z2797,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R Z7280 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1512,Z3181,Z5297⟩,⟨⟨Z713,(R Z7480 u111 111),Z713,Z713⟩,(R u52 Z1837 52),Z3390,(R Z6620 u104 104)⟩,⟨⟨Z933,(R Z7679 u111 111),Z933,Z933⟩,(R (R Z2379 u102 102) u109 109),Z3866,(R (R Z6909 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7160 u71 71),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1357 u74 74),(R u56 (R u52 Z2872 52) 56),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z576,Z7317,Z576,Z576⟩,(R u91 Z1580 91),(R (R Z3262 u111 111) u119 119),Z5402⟩,⟨⟨(R Z771 u71 71),(R (R Z7541 u104 104) u111 111),(R Z771 u71 71),(R Z771 u71 71)⟩,(R Z2138 u44 44),Z3470,(R Z6753 u74 74)⟩,⟨⟨Z1016,(R Z7768 u119 119),Z1016,Z1016⟩,(R u108 Z2473 108),(R (R Z4759 u8 8) u72 72),(R Z6938 u104 104)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z7190 u74 74),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u27 Z1402 27),(R u121 Z2945 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z7371 u104 104),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1636,(R u56 Z3279 56),Z5710⟩,⟨⟨Z813,(R (R (R Z7576 u21 21) u85 85) u119 119),Z813,Z813⟩,(R u108 Z2258 108),Z3614,(R (R Z6812 u21 21) u85 85)⟩,⟨Z1115,Z2585,(R (R Z4785 u8 8) u72 72),Z6972⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7230 u74 74) u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1483,(R u121 (R u91 Z3029 91) 121),Z5127⟩,⟨⟨Z684,(R (R Z7420 u21 21) u85 85),Z684,Z684⟩,(R Z1734 u38 38),Z3339,(R Z6070 u104 104)⟩,⟨⟨Z905,(R (R (R Z7618 u21 21) u85 85) u111 111),Z905,Z905⟩,Z2329,Z3696,(R (R Z6861 u104 104) u119 119)⟩,⟨Z1167,(R u52 Z2656 52),(R (R Z4804 u8 8) u72 72),(R Z7025 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u91 Z1284 91) 121),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z466,(R (R (R Z7285 u74 74) u111 111) u119 119),Z466,Z466⟩,Z1527,Z3198,Z5319⟩,⟨⟨(R Z722 u74 74),(R (R Z7490 u21 21) u85 85),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u108 Z1859 108),Z3417,(R Z6714 u74 74)⟩,⟨⟨(R u27 Z947 27),Z7720,(R u27 Z947 27),(R u27 Z947 27)⟩,Z2392,Z3875,(R Z6916 u74 74)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7166 u71 71) u111 111),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1378 91),(R u56 (R u52 Z2878 52) 56),(R (R Z4877 u8 8) u72 72)⟩,⟨⟨Z596,(R (R (R Z7327 u21 21) u85 85) u111 111),Z596,Z596⟩,(R u91 Z1591 91),Z3267,Z5431⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7555 u119 119),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,(R u108 Z2154 108),Z3491,(R Z6761 u74 74)⟩,⟨⟨Z1027,(R Z7807 u104 104),Z1027,Z1027⟩,(R (R Z2485 u104 104) u111 111),(R (R Z4766 u8 8) u72 72),Z6945⟩⟩,⟨⟨⟨Z175,(R Z7199 u74 74),Z175,Z175⟩,(R u91 Z1423 91),(R u57 Z2951 57),Z5072⟩,⟨⟨Z672,(R Z7383 u111 111),Z672,Z672⟩,Z1648,(R u56 Z3284 56),Z5751⟩,⟨⟨(R Z824 u72 72),(R (R Z7585 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u108 Z2264 108),Z3635,(R (R Z6817 u21 21) u85 85)⟩,⟨Z1134,(R Z2590 u116 116),(R (R Z4791 u8 8) u72 72),Z6986⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7242 u74 74),(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z1498 u85 85),(R Z3075 u44 44),Z5154⟩,⟨⟨Z688,Z7431,Z688,Z688⟩,(R (R Z1760 u97 97) u102 102),Z3353,(R Z6223 u74 74)⟩,⟨⟨Z914,(R (R (R Z7624 u21 21) u85 85) u111 111),Z914,Z914⟩,Z2348,Z3743,(R (R Z6876 u111 111) u119 119)⟩,⟨(R (R Z1199 u71 71) u119 119),(R u56 (R u52 Z2660 52) 56),(R (R Z4810 u8 8) u72 72),(R Z7030 u111 111)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7115 u71 71),Z35,Z35⟩,Z1307,(R u56 (R u52 Z2864 52) 56),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z480,(R (R Z7292 u74 74) u119 119),Z480,Z480⟩,Z1538,Z3204,Z5354⟩,⟨⟨Z728,(R (R Z7498 u21 21) u85 85),Z728,Z728⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),Z3441,Z6725⟩,⟨⟨(R u91 Z977 91),(R (R Z7746 u104 104) u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2437,Z3881,Z6922⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7173 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1382 91),(R u121 Z2930 121),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u108 Z611 108),Z7337,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1606,Z3271,Z5466⟩,⟨⟨Z784,(R Z7564 u119 119),Z784,Z784⟩,(R u108 (R u99 Z2198 99) 108),Z3572,Z6776⟩,⟨⟨(R Z1040 u116 116),(R (R Z7835 u111 111) u119 119),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u52 Z2544 52),(R (R Z4772 u8 8) u72 72),(R (R Z6959 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7212 u74 74),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1427 91),(R u121 Z2976 121),Z5085⟩,⟨⟨Z676,(R Z7395 u119 119),Z676,Z676⟩,Z1654,Z3306,Z5771⟩,⟨⟨(R Z828 u72 72),(R (R (R Z7592 u21 21) u85 85) u111 111),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u108 Z2269 108),Z3661,(R Z6840 u104 104)⟩,⟨Z1138,(R u56 (R u52 Z2648 52) 56),(R (R Z4796 u8 8) u72 72),Z6998⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z7251 u74 74),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1503,(R u57 Z3118 57),Z5176⟩,⟨⟨Z699,(R Z7445 u104 104),Z699,Z699⟩,(R u103 (R u99 Z1796 99) 103),Z3375,(R (R (R Z6419 u21 21) u85 85) u104 104)⟩,⟨⟨Z924,(R Z7644 u104 104),Z924,Z924⟩,(R Z2354 u38 38),Z3752,(R Z6898 u71 71)⟩,⟨(R u56 Z1208 56),(R u56 (R u52 Z2664 52) 56),(R (R Z4826 u8 8) u72 72),(R (R (R (R Z7040 u21 21) u71 71) u74 74) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14958 ok14958)
