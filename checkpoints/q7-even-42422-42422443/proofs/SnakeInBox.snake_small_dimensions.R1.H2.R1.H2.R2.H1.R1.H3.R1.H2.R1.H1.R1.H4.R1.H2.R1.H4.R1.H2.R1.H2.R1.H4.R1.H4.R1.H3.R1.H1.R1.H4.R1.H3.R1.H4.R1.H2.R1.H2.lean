import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s18436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144039662764933220) (lf 57349) (lf 57349)) (node (lf 3825639449) (lf 8191345242015231868948) (lf 3825639449) (lf 3825639449)) (lf 70925010329633) (lf 3514795)) (node (node (lf 1220629) (lf 9150611991234194735176) (lf 1220629) (lf 1220629)) (node (lf 11806492703664302850080) (lf 122053039210544) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 8121098313) (lf 3391829)) (node (node (lf 10537361557) (lf 107764152664132) (lf 10537361557) (lf 10537361557)) (lf 7315496973) (lf 679987) (lf 1008913529116033048)) (node (node (lf 10773348927599102173188) (lf 120952453726220) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 14295834777) (lf 17249050875) (lf 1026927929504596020))) (node (node (node (lf 2483200005) (lf 9371846792941266337816) (lf 2483200005) (lf 2483200005)) (node (lf 16711622809) (lf 891800691847594016) (lf 16711622809) (lf 16711622809)) (lf 15504023779) (lf 3490073)) (node (node (lf 10671546515) (lf 9298240000213807661152) (lf 10671546515) (lf 10671546515)) (node (lf 97926090784102505085681668) (lf 1071977664975962192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68727060930661) (lf 3514795)) (node (node (lf 122606352326811) (lf 1152999578522468364) (lf 122606352326811) (lf 122606352326811)) (lf 16040845519) (lf 8389566565) (lf 1026927927893983260)) (node (node (lf 1433763) (lf 8117234003248553295886) (lf 1433763) (lf 1433763)) (lf 8255135771) (lf 9445881521099733975230) (lf 1144021520219095098))) (node (node (node (lf 13423149190) (lf 8486403086197690269736) (lf 13423149190) (lf 13423149190)) (node (lf 1581237) (lf 999887084515360800) (lf 1581237) (lf 1581237)) (lf 15369781444) (lf 3424567)) (node (node (lf 1253525) (lf 107764152565772) (lf 1253525) (lf 1253525)) (lf 1646665) (lf 140203907735727) (lf 3391859)) (node (node (lf 53328528793625) (lf 87963346403340) (lf 53328528793625) (lf 53328528793625)) (lf 14295916741) (lf 991351) (lf 1116999920575774750)) (node (node (lf 11216124835161333678120) (lf 78072573722638) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 105181121531399715726917660) (lf 70926889590849) (lf 1080973874818842696))) (node (node (node (lf 5435940877) (lf 8855464078357723643962) (lf 5435940877) (lf 5435940877)) (node (lf 4228243487) (lf 140746078945316) (lf 4228243487) (lf 4228243487)) (lf 7584145509) (lf 3227973)) (node (node (lf 18143888236565) (lf 98417028497440) (lf 18143888236565) (lf 18143888236565)) (lf 1695939) (lf 7584194609) (lf 3441021)) (node (node (lf 123708011454623) (lf 5369102348) (lf 123708011454623) (lf 123708011454623)) (lf 14430036119) (lf 8389615723) (lf 878307492130979886)) (node (node (lf 516119) (lf 720657307461222420) (lf 516119) (lf 516119)) (lf 69825364418591) (lf 141304224751857) (lf 1035945575126450262)))) (node (node (node (node (lf 548883) (lf 1135033563021803622) (lf 548883) (lf 548883)) (node (lf 8120705081) (lf 720660608143589402) (lf 8120705081) (lf 8120705081)) (lf 70925010214945) (lf 3244301)) (node (node (lf 46732801187861) (lf 9371981927318366765128) (lf 46732801187861) (lf 46732801187861)) (node (lf 17248559265) (lf 891820483728162884) (lf 17248559265) (lf 17248559265)) (lf 13282196226605658701896) (lf 3408215)) (node (node (lf 121506840682645) (lf 12013371472) (lf 121506840682645) (lf 121506840682645)) (lf 6376005711) (lf 2007219) (lf 1116999920173121560)) (node (node (lf 6912598055) (lf 140746078945292) (lf 6912598055) (lf 6912598055)) (lf 16711950489) (lf 16980549853) (lf 1135014320561684532))) (node (node (node (lf 1171591) (lf 9298239960631389061144) (lf 1171591) (lf 1171591)) (node (lf 1564859) (lf 87968178372640) (lf 1564859) (lf 1564859)) (lf 1876069) (lf 3326235)) (node (node (lf 7895918115861830975622) (lf 9150621013826612281444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 954875284611965122) (lf 1153052355081388112) (lf 954875284611965122) (lf 954875284611965122)) (lf 13429788193594314408012) (lf 3178861)) (node (node (lf 122606352326799) (lf 882786895388639244) (lf 122606352326799) (lf 122606352326799)) (lf 6510223433) (lf 7852433461) (lf 1135014318951071772)) (node (node (lf 61026184060943) (lf 720654008926339086) (lf 61026184060943) (lf 61026184060943)) (lf 16846151899) (lf 70927023841401) (lf 1008913531800387648))) (node (node (node (lf 122891) (lf 8855464068462118993960) (lf 122891) (lf 122891)) (node (lf 2072769) (lf 8191345248612301635616) (lf 2072769) (lf 2072769)) (lf 1892455) (lf 3391803)) (node (node (lf 1269787) (lf 16576544780) (lf 1269787) (lf 1269787)) (lf 5436416069) (lf 9372026984762365821102) (lf 3252619)) (node (node (lf 2214830105) (lf 87966299193356) (lf 2214830105) (lf 2214830105)) (lf 14832803989) (lf 2040055) (lf 878307491728326696)) (node (node (lf 1532083) (lf 8117450176030667472910) (lf 1532083) (lf 1532083)) (lf 139103322218653) (lf 70926621089889) (lf 1144024264971190339))) (node (node (node (lf 3288604685) (lf 9150593972437638709312) (lf 3288604685) (lf 3288604685)) (node (lf 12953575583) (lf 999906875724562480) (lf 12953575583) (lf 12953575583)) (lf 8121098343) (lf 3162439)) (node (node (lf 51129237069845) (lf 98417028759584) (lf 51129237069845) (lf 51129237069845)) (lf 1925315) (lf 8657969233) (lf 3383707)) (node (node (lf 123708011454617) (lf 130849266073612) (lf 123708011454617) (lf 123708011454617)) (lf 16711868629) (lf 16980599019) (lf 1026927929101942830)) (node (node (lf 1515687) (lf 8117288049742616723476) (lf 1515687) (lf 1515687)) (lf 140202833862815) (lf 141303956250849) (lf 1144031966183538774)))) (node (node (node (node (lf 1597575) (lf 1144046259834699888) (lf 1597575) (lf 1597575)) (node (lf 12416622761) (lf 990876586591256602) (lf 12416622761) (lf 12416622761)) (lf 141302345490593) (lf 3162383)) (node (node (lf 954862087250813074) (lf 9372081006510169096264) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 565315) (lf 1071964470836330564) (lf 565315) (lf 565315)) (lf 7449976939) (lf 3244381)) (node (node (lf 1302559) (lf 78067741605900) (lf 1302559) (lf 1302559)) (lf 7449731143) (lf 2056371) (lf 878297595318222876)) (node (node (lf 15503532199) (lf 1071978764487606284) (lf 15503532199) (lf 15503532199)) (lf 1117010369560772760) (lf 115457138711704186634747966) (lf 954870335869190202))) (node (node (node (lf 10134610055) (lf 9371846795140289593372) (lf 10134610055) (lf 10134610055)) (node (lf 16845856923) (lf 882793493264105504) (lf 16845856923) (lf 16845856923)) (lf 59930162520101) (lf 3309873)) (node (node (lf 1261038683667218452) (lf 9150666050922397696102) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 56630687899719) (lf 62129856897071) (lf 3309933)) (node (node (lf 8191210140627843104918) (lf 81371108376588) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5839167571) (lf 16712114357) (lf 878304192522305566)) (node (node (lf 16040452239) (lf 78068547092494) (lf 16040452239) (lf 16040452239)) (lf 1810525) (lf 70927023808625) (lf 1116999922857476160))) (node (node (node (lf 3154370575) (lf 9371846805035894243374) (lf 3154370575) (lf 3154370575)) (node (lf 1135012671697354908) (lf 5369102372) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 6912794663) (lf 3350935)) (node (node (lf 102815008792731) (lf 135799215882254) (lf 102815008792731) (lf 102815008792731)) (lf 1646789) (lf 62129856946257) (lf 3449251)) (node (node (lf 4362346521) (lf 3221520396) (lf 4362346521) (lf 4362346521)) (lf 9003002017000365523092) (lf 2039929) (lf 1008913530189774888)) (node (node (lf 11363716797751741530148) (lf 78072573984782) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9298167940976811278492) (lf 141304359002353) (lf 1026937276360065108))) (node (node (node (lf 1225005489071439884) (lf 9372026958916594040896) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 12819226783) (lf 108857020432432) (lf 12819226783) (lf 12819226783)) (lf 8121016361) (lf 3195211)) (node (node (lf 51129505521677) (lf 1112511164489383968) (lf 51129505521677) (lf 51129505521677)) (lf 6241787981) (lf 1974510) (lf 878287699444989976)) (node (node (lf 1008911880453079196) (lf 990899676335603724) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15101255833) (lf 17114816699) (lf 1135014320159031342)) (node (node (lf 1466535) (lf 81369229557780) (lf 1466535) (lf 1466535)) (lf 8265145767599913156766) (lf 9482770506747171700960) (lf 1117015865977405536)))) (node (node (node (node (lf 106663500726406) (lf 7084252369413516525592) (lf 106663500726406) (lf 106663500726406)) (node (lf 12953526425) (lf 990876586591518746) (lf 12953526425) (lf 12953526425)) (lf 17248821409) (lf 3277077)) (node (node (lf 2080579607) (lf 9150621006130030886998) (lf 2080579607) (lf 2080579607)) (node (lf 1728707) (lf 108858899562566) (lf 1728707) (lf 1728707)) (lf 1958123) (lf 3162463)) (node (node (lf 86441664369572614550765582) (lf 78070694395916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7449731087) (lf 2007157) (lf 900827138327379996)) (node (node (lf 15503515783) (lf 5682263785514463297550) (lf 15503515783) (lf 15503515783)) (lf 6241869851) (lf 141304358887647) (lf 1035935129162006586))) (node (node (node (lf 13356032135) (lf 8855337962174994251806) (lf 13356032135) (lf 13356032135)) (node (lf 12953542813) (lf 891800692518862880) (lf 12953542813) (lf 12953542813)) (lf 59930162274341) (lf 3506485)) (node (node (lf 10268893333) (lf 98417028366348) (lf 10268893333) (lf 10268893333)) (lf 7896134315035445444742) (lf 110620845065368920025317422) (lf 3244399)) (node (node (lf 1318945) (lf 882790193923571724) (lf 1318945) (lf 1318945)) (lf 12544308438262509879364) (lf 16443547861) (lf 1008913529518686238)) (node (node (lf 7583703087) (lf 891790796242944014) (lf 7583703087) (lf 7583703087)) (lf 68725718556749) (lf 70927023743041) (lf 963880284506996808))) (node (node (node (lf 113261375774854) (lf 9371846808334429126708) (lf 113261375774854) (lf 113261375774854)) (node (lf 8523358271) (lf 999906875724562468) (lf 8523358271) (lf 8523358271)) (lf 1108016365720846502) (lf 3522881)) (node (node (lf 981886983952629915) (lf 1112496870032703508) (lf 981886983952629915) (lf 981886983952629915)) (lf 1695949) (lf 70926084202577) (lf 3219847)) (node (node (lf 88521357631641) (lf 7248052236) (lf 88521357631641) (lf 88521357631641)) (lf 12618104422856248573974) (lf 17249018041) (lf 1116999921246863400)) (node (node (lf 16443154581) (lf 7231817312605183361044) (lf 16443154581) (lf 16443154581)) (lf 69825498701915) (lf 141304358969537) (lf 1135023667417153620))) (node (node (node (lf 10403094675) (lf 8855446071655795523656) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238511067168) (lf 122052099571760) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 7584129065) (lf 3178833)) (node (node (lf 10478164982626875817996) (lf 135802974158896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 7315497029) (lf 1007733) (lf 878307490654584856)) (node (node (lf 1368227) (lf 1153029265336860684) (lf 1368227) (lf 1368227)) (lf 15101239497) (lf 70926889492573) (lf 900827139937992756)) (node (node (lf 2023591) (lf 882786898073387028) (lf 2023591) (lf 2023591)) (lf 70925010329693) (lf 9482770504547611443392) (lf 1080989262411497483))))) (node (node (node (node (node (lf 90117) (lf 1080990361923141643) (lf 90117) (lf 90117)) (node (lf 8120639541) (lf 990873289130475540) (lf 8120639541) (lf 8120639541)) (lf 70925010313297) (lf 3547567)) (node (node (lf 29139004497941) (lf 9371972920119112007752) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575585) (lf 1071978764487606320) (lf 12953575585) (lf 12953575585)) (lf 8121098281) (lf 3490133)) (node (node (lf 121506572230805) (lf 135802840252484) (lf 121506572230805) (lf 121506572230805)) (lf 14832738501) (lf 111830139851395718072385586) (lf 1026927927625547800)) (node (node (lf 1368103) (lf 122052099571724) (lf 1368103) (lf 1368103)) (lf 16711852185) (lf 16980599005) (lf 1035935128759353396))) (node (node (node (lf 4630683653) (lf 8855446045267516456984) (lf 4630683653) (lf 4630683653)) (node (lf 1414164371814629402) (lf 87966299324448) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15369789603) (lf 3522841)) (node (node (lf 14429642899) (lf 9372026976508780085344) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 1153042459476590672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110016824881924623630630988) (lf 3211625)) (node (node (lf 88521357582479) (lf 693635708220506124) (lf 88521357582479) (lf 88521357582479)) (lf 14966972559) (lf 8389566549) (lf 1035935127148740636)) (node (node (lf 1532079) (lf 693632411162066958) (lf 1532079) (lf 1532079)) (lf 14967087323) (lf 9445881518900173848766) (lf 900827140743299136))) (node (node (node (lf 109962438312070) (lf 8855337967672552390696) (lf 109962438312070) (lf 109962438312070)) (node (lf 12953493661) (lf 87968178634784) (lf 12953493661) (lf 12953493661)) (lf 134155788370116) (lf 3506487)) (node (node (lf 12416458905) (lf 5369126924) (lf 12416458905) (lf 12416458905)) (lf 44535120453701) (lf 140203773452463) (lf 3424627)) (node (node (lf 4362346527) (lf 87964151709708) (lf 4362346527) (lf 4362346527)) (lf 121510330785941) (lf 1040503) (lf 1135014319085289502)) (node (node (lf 434227) (lf 1071934784022118414) (lf 434227) (lf 434227)) (lf 105181121517887267174711324) (lf 70926889525345) (lf 1117002671837872200))) (node (node (node (lf 3288604687) (lf 8855337980866691924032) (lf 3288604687) (lf 3288604687)) (node (lf 8523341871) (lf 891820483057057840) (lf 8523341871) (lf 8523341871)) (lf 8121016421) (lf 3260741)) (node (node (lf 18143888236557) (lf 135800423841824) (lf 18143888236557) (lf 18143888236557)) (lf 1794255) (lf 70926084186193) (lf 3506557)) (node (node (lf 106113677893785) (lf 120952453464076) (lf 106113677893785) (lf 106113677893785)) (lf 9076798001593970114710) (lf 8389615675) (lf 900827139535339566)) (node (node (lf 93696104730989123072213014) (lf 7231844334202947633172) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 105785658228184424664121374) (lf 141304224751841) (lf 1080981571400237142)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144040762276560998) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8120639529) (lf 8117288053041151606810) (lf 8120639529) (lf 8120639529)) (lf 12987084341976450695200) (lf 3260685)) (node (node (lf 83418980732527781374738436) (lf 9150666034429723279432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 141300197695649) (lf 990899676335702084) (lf 141300197695649) (lf 141300197695649)) (lf 13282160192310947151912) (lf 3490135)) (node (node (lf 14832378013) (lf 666610811518697484) (lf 14832378013) (lf 14832378013)) (lf 7449747535) (lf 2056439) (lf 1135014318682636312)) (node (node (lf 11342766243) (lf 999920069864292364) (lf 11342766243) (lf 11342766243)) (lf 16711753881) (lf 1153060609606975708) (lf 1144021519816441908))) (node (node (node (lf 1237127) (lf 7084360458003596869660) (lf 1237127) (lf 1237127)) (node (lf 12819325083) (lf 1071944679626768416) (lf 12819325083) (lf 12819325083)) (lf 7315693667) (lf 3490077)) (node (node (lf 1253401) (lf 9150666049822886068324) (lf 1253401) (lf 1253401)) (node (lf 1026932878649893058) (lf 9445732885811436437596) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13429788193594314358860) (lf 3195245)) (node (node (lf 122608365609119) (lf 891794094777597964) (lf 122608365609119) (lf 122608365609119)) (lf 7583965257) (lf 16980582645) (lf 1144021518205829148)) (node (node (lf 11745419407) (lf 720654011073822734) (lf 11745419407) (lf 11745419407)) (lf 14967070875) (lf 70927023841393) (lf 1026927930309902400))) (node (node (node (lf 221195) (lf 8855473075661373751336) (lf 221195) (lf 221195)) (node (lf 1482909) (lf 9445723845626832846880) (lf 1482909) (lf 1482909)) (lf 6913024071) (lf 3440955)) (node (node (lf 32437673631771) (lf 12013371404) (lf 32437673631771) (lf 32437673631771)) (lf 13490512069) (lf 9372022478413690945710) (lf 3375481)) (node (node (lf 35736342732825) (lf 990879885126008844) (lf 35736342732825) (lf 35736342732825)) (lf 16443416773) (lf 2089207) (lf 900827139132686376)) (node (node (lf 1466531) (lf 891790796914212878) (lf 1466531) (lf 1466531)) (lf 9298167940976811344076) (lf 70926621089857) (lf 1144024269602144328))) (node (node (node (lf 5436088333) (lf 9371954901322555981888) (lf 5436088333) (lf 5436088333)) (node (lf 17114341567) (lf 107759387836464) (lf 17114341567) (lf 17114341567)) (lf 7584145481) (lf 3227975)) (node (node (lf 51129237069837) (lf 135800424103968) (lf 51129237069837) (lf 51129237069837)) (lf 1925339) (lf 8657969201) (lf 3506559)) (node (node (lf 864779649745649816) (lf 140746078683148) (lf 864779649745649816) (lf 864779649745649816)) (lf 14430150809) (lf 16980598971) (lf 1035935128356700206)) (node (node (lf 1515671) (lf 882786895388770324) (lf 1515671) (lf 1515671)) (lf 140202699612319) (lf 141303956250817) (lf 1026943873429831776)))) (node (node (node (node (lf 1335443) (lf 1135043458626453624) (lf 1335443) (lf 1335443)) (node (lf 12416622745) (lf 882790194729222170) (lf 12416622745) (lf 12416622745)) (lf 17248821469) (lf 3211535)) (node (node (lf 954862087519248530) (lf 8855464092651374805076) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 581699) (lf 1153029265336959044) (lf 581699) (lf 581699)) (lf 7449960547) (lf 3277149)) (node (node (lf 52229017165851) (lf 78068546912268) (lf 52229017165851) (lf 52229017165851)) (lf 5302181903) (lf 1859795) (lf 878300893853155356)) (node (node (lf 11745419427) (lf 130849266565132) (lf 11745419427) (lf 11745419427)) (lf 1117015867253129368) (lf 115457138711704186634616894) (lf 963877535123947578))) (node (node (node (lf 11208351879) (lf 8855446047466539712540) (lf 11208351879) (lf 11208351879)) (node (lf 16845856923) (lf 8117450185926272122912) (lf 16845856923) (lf 16845856923)) (lf 7315693637) (lf 3375413)) (node (node (lf 1261038684137005078) (lf 9372063014101892137072) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 98531217821735768226848834) (lf 69826572574767) (lf 3342701)) (node (node (lf 8191210140627843104910) (lf 1071938082556772364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14430134419) (lf 16980549861) (lf 878307491057238046)) (node (node (lf 131403384938639) (lf 882783596853886990) (lf 131403384938639) (lf 131403384938639)) (lf 68725987057749) (lf 70927023808609) (lf 1135014321366990912))) (node (node (node (lf 81605370723245044522893318) (lf 8855464071760653877294) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362592315) (lf 7248150564) (lf 4362592315) (lf 4362592315)) (lf 131407143526599) (lf 3375425)) (node (node (lf 102815008776339) (lf 98415820800014) (lf 102815008776339) (lf 102815008776339)) (lf 876621) (lf 62129856946225) (lf 3506553)) (node (node (lf 6509830169) (lf 107756703219724) (lf 6509830169) (lf 6509830169)) (lf 1761367) (lf 13872528070710259515448) (lf 1026927928699289640)) (node (node (lf 11363716797751741530132) (lf 1071934784022380558) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9298154428528259072156) (lf 141304359002337) (lf 1035944475614822484))) (node (node (node (lf 1812111379) (lf 9372062987713613070400) (lf 1812111379) (lf 1812111379)) (node (lf 17114325167) (lf 999907975236206640) (lf 17114325167) (lf 17114325167)) (lf 6912811049) (lf 3244363)) (node (node (lf 51129237020685) (lf 107760126033956) (lf 51129237020685) (lf 51129237020685)) (lf 7315529805) (lf 17181843694) (lf 878297595049787416)) (node (node (lf 1008911880453079192) (lf 999906875724562444) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 16711868617) (lf 9372081034554964132026) (lf 1144021519413788718)) (node (node (lf 1564839) (lf 990873288056373268) (lf 1564839) (lf 1564839)) (lf 9371954918371161129118) (lf 9482770506747171700928) (lf 1135030264486920288)))) (node (node (node (node (lf 1409392645) (lf 7084360455804573614104) (lf 1409392645) (lf 1409392645)) (node (lf 16711688377) (lf 999883785980477466) (lf 16711688377) (lf 16711688377)) (lf 1153045214564941984) (lf 3375385)) (node (node (lf 5838675991) (lf 8855464099248444571744) (lf 5838675991) (lf 5838675991)) (node (lf 1859779) (lf 1071965570347958342) (lf 1859779) (lf 1859779)) (lf 1925347) (lf 3211615)) (node (node (lf 88521357615255) (lf 990869989521211404) (lf 88521357615255) (lf 88521357615255)) (lf 14966972615) (lf 8389599349) (lf 954870333855924252)) (node (node (lf 1384489) (lf 666610813397794830) (lf 1384489) (lf 1384489)) (lf 8255168603) (lf 141304358887615) (lf 1080971125435793466))) (node (node (node (lf 13490266265) (lf 9371846796239801221150) (lf 13490266265) (lf 13490266265)) (node (lf 16980123835) (lf 8117459193125526880288) (lf 16980123835) (lf 16980123835)) (lf 64328208785445) (lf 3522869)) (node (node (lf 1253527) (lf 135800423710732) (lf 1253527) (lf 1253527)) (lf 8486430125394151096454) (lf 110621361578709332567638062) (lf 3285391)) (node (node (lf 18144022470681) (lf 84667764260876) (lf 18144022470681) (lf 18144022470681)) (lf 12544308438262509879316) (lf 16443547829) (lf 1026927928028200990)) (node (node (lf 4362477609) (lf 78070694674446) (lf 4362477609) (lf 4362477609)) (lf 68725718556701) (lf 70927023611969) (lf 1008916280780783688))) (node (node (node (lf 927837191354310790) (lf 8855464075059188760628) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4228341807) (lf 107759387836452) (lf 4228341807) (lf 4228341807)) (lf 1108012517094375590) (lf 3547567)) (node (node (lf 981886983818403986) (lf 990873288056397844) (lf 981886983818403986) (lf 981886983818403986)) (lf 1679555) (lf 70926084202545) (lf 3375485)) (node (node (lf 123705863954589) (lf 140746078584844) (lf 123705863954589) (lf 123705863954589)) (lf 14430134471) (lf 1153058410315284664) (lf 1135014319756378152)) (node (node (lf 1098979476296319124) (lf 7305604288900155785236) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 69825498701911) (lf 141304358904033) (lf 1144030866671910996))) (node (node (node (lf 14161191059) (lf 9371954905720602493000) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705568800) (lf 7248412720) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8121000009) (lf 3211601)) (node (node (lf 88521223397525) (lf 12013142064) (lf 88521223397525) (lf 88521223397525)) (lf 5167947789) (lf 958547) (lf 900827138058944536)) (node (node (lf 1859747) (lf 108857020432396) (lf 1859747) (lf 1859747)) (lf 16711950549) (lf 14020102025499227619420) (lf 954870335466537012)) (node (node (lf 9076653869361316282518) (lf 891794095449096212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332690051105) (lf 9482761497348356702400) (lf 1080989267981631588))))) (node (node (node (node (node (lf 155653) (lf 1080990367493259366) (lf 155653) (lf 155653)) (node (lf 4362543145) (lf 720660605996105754) (lf 4362543145) (lf 4362543145)) (lf 53332555735073) (lf 3383707)) (node (node (lf 46731190542357) (lf 8855473093253559795784) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197744801) (lf 130849266565168) (lf 141300197744801) (lf 141300197744801)) (lf 7583899689) (lf 3539285)) (node (node (lf 14832345243) (lf 108863664291910) (lf 14832345243) (lf 14832345243)) (lf 14765629636) (lf 2056437) (lf 1035935126880305176)) (node (node (lf 3154452519) (lf 7248412684) (lf 3154452519) (lf 3154452519)) (lf 16711950537) (lf 17249050869) (lf 1080971125033140276))) (node (node (node (lf 4630814725) (lf 8855464059666025971736) (lf 4630814725) (lf 4630814725)) (node (lf 1414197357364863026) (lf 990879885126139936) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 15504007331) (lf 3162395)) (node (node (lf 14429708439) (lf 9372063005305799114848) (lf 14429708439) (lf 14429708439)) (node (lf 97926681115943859833552900) (lf 1153043558988234832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13429788193594314408036) (lf 3228009)) (node (node (lf 122606352326807) (lf 720657306387382284) (lf 122606352326807) (lf 122606352326807)) (lf 16040714383) (lf 8389566517) (lf 1080971123422527516)) (node (node (lf 128655344124066) (lf 7231817309306648477710) (lf 128655344124066) (lf 128655344124066)) (lf 14832853147) (lf 9408965512754617893054) (lf 954870336271843392))) (node (node (node (lf 13423149208) (lf 9371846801737359360040) (lf 13423149208) (lf 13423149208)) (node (lf 16980123829) (lf 1071944679627030560) (lf 16980123829) (lf 16980123829)) (lf 134155788370116) (lf 3522871)) (node (node (lf 1319065) (lf 12013142028) (lf 1319065) (lf 1319065)) (lf 4899528773) (lf 9372026984762366017742) (lf 3506547)) (node (node (lf 6509830175) (lf 882793492458504204) (lf 6509830175) (lf 6509830175)) (lf 14832804037) (lf 974951) (lf 1144021518340046878)) (node (node (lf 483379) (lf 1152999578522746894) (lf 483379) (lf 483379)) (lf 139103322218709) (lf 70926889525313) (lf 1135017070347386952))) (node (node (node (lf 5436088335) (lf 9371846814931498893376) (lf 5436088335) (lf 5436088335)) (node (lf 8523341855) (lf 107757508788272) (lf 8523341855) (lf 8523341855)) (lf 6913040457) (lf 3293509)) (node (node (lf 51129505521691) (lf 891811143248035872) (lf 51129505521691) (lf 51129505521691)) (lf 1925327) (lf 70926084186161) (lf 3539325)) (node (node (lf 123705863938201) (lf 122052099309580) (lf 123705863938201) (lf 123705863938201)) (lf 15101255893) (lf 8523833403) (lf 954870335063883822)) (node (node (lf 1515699) (lf 7305631310497920057364) (lf 1515699) (lf 1515699)) (lf 140202833862871) (lf 141304224751809) (lf 1117010368419266646)))) (node (node (node (node (lf 1204359) (lf 1117024662070427760) (lf 1204359) (lf 1204359)) (node (lf 8120639513) (lf 882790193923751962) (lf 8120639513) (lf 8120639513)) (lf 17248821471) (lf 3293453)) (node (node (lf 810733705035423890) (lf 9298239987019668127816) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1153027620231119008) (lf 999906875724660804) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13282196226605524254760) (lf 3539287)) (node (node (lf 14832345237) (lf 693632409685573644) (lf 14832345237) (lf 14832345237)) (lf 5436465167) (lf 2056419) (lf 1144021517937393688)) (node (node (lf 11745435815) (lf 120953527566348) (lf 11745435815) (lf 11745435815)) (lf 1008923978503880856) (lf 2089087) (lf 878307492936286266))) (node (node (node (lf 1368199) (lf 7822284264148849655836) (lf 1368199) (lf 1368199)) (node (lf 1532059) (lf 1153009474127396896) (lf 1532059) (lf 1532059)) (lf 6778806341) (lf 3490079)) (node (node (lf 1261025489527685140) (lf 9298240002412830916708) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1026937276696404162) (lf 1957999) (lf 3244397)) (node (node (lf 122606218076303) (lf 81369229328396) (lf 122606218076303) (lf 122606218076303)) (lf 7584096337) (lf 16712114405) (lf 878297595452440606)) (node (node (lf 16040452263) (lf 8117288046444081840142) (lf 16040452263) (lf 16040452263)) (lf 16846119067) (lf 70927023841377) (lf 1035935129564659776))) (node (node (node (lf 9887797112474035109892) (lf 9150422825756193669166) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 2072757) (lf 9445732852826087604256) (lf 2072757) (lf 2072757)) (lf 6913024039) (lf 3506491)) (node (node (lf 85232590831888008332066826) (lf 16576774156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13490512069) (lf 1974385) (lf 3408249)) (node (node (lf 4362346525) (lf 87968178241548) (lf 4362346525) (lf 4362346525)) (lf 14295802005) (lf 2023655) (lf 954870334661230632)) (node (node (lf 1466515) (lf 990869989521752078) (lf 1466515) (lf 1466515)) (lf 8265136760400524181660) (lf 70926620958785) (lf 963886881576763476))) (node (node (node (lf 5436219405) (lf 8855464081656258527296) (lf 5436219405) (lf 5436219405)) (node (lf 12819325087) (lf 1071964470836232240) (lf 12819325087) (lf 12819325087)) (lf 7584145449) (lf 3293511)) (node (node (lf 18143888187405) (lf 990879885126164512) (lf 18143888187405) (lf 18143888187405)) (lf 1053962173398220994) (lf 7583965233) (lf 3539327)) (node (node (lf 1008894837821505688) (lf 891820483057057804) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 15101255881) (lf 17114816747) (lf 1080971124630487086)) (node (node (lf 2023609) (lf 81369229459476) (lf 2023609) (lf 2023609)) (lf 140202699579551) (lf 141303956119745) (lf 1035951072684589152)))) (node (node (node (node (lf 1597587) (lf 1144050657881211000) (lf 1597587) (lf 1597587)) (node (lf 16711622837) (lf 8117450182627737239578) (lf 16711622837) (lf 16711622837)) (lf 15101304993) (lf 3440913)) (node (node (lf 954862087519273109) (lf 8855446079352376918102) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1614019) (lf 990899677409542212) (lf 1614019) (lf 1614019)) (lf 8255299691) (lf 3293533)) (node (node (lf 52228882915343) (lf 882783596853706764) (lf 52228882915343) (lf 52228882915343)) (lf 7449862223) (lf 1859763) (lf 878304192388087836)) (node (node (lf 15503515811) (lf 140746079174668) (lf 15503515811) (lf 15503515811)) (lf 1117015867118911640) (lf 141304358985967) (lf 1008913531397734458))) (node (node (node (lf 13355835527) (lf 8855464061865049227292) (lf 13355835527) (lf 13355835527)) (node (lf 12953542837) (lf 8191237162221244547104) (lf 12953542837) (lf 12953542837)) (lf 7315693605) (lf 3391797)) (node (node (lf 1261038684137005076) (lf 98415820259340) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 98530627489893313900199942) (lf 69826438291503) (lf 3162479)) (node (node (lf 8191210140627843072142) (lf 720660604922314764) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1744981) (lf 16980549845) (lf 900827138461597726)) (node (node (lf 1071961176664227982) (lf 78070694576142) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 53332555767837) (lf 70927023808577) (lf 1144021520621748288))) (node (node (node (lf 95668115988614) (lf 7822284277342989189172) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362592303) (lf 107757508788260) (lf 4362592303) (lf 4362592303)) (lf 131407143297191) (lf 3408193)) (node (node (lf 837756402579759250) (lf 135799216144398) (lf 837756402579759250) (lf 837756402579759250)) (lf 876635) (lf 7584211025) (lf 3539321)) (node (node (lf 53330676293657) (lf 5369004044) (lf 53330676293657) (lf 53330676293657)) (lf 12618104422856248672278) (lf 17249018101) (lf 1035935127954047016)) (node (node (lf 93091568007182266614972436) (lf 1152999578523009038) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9298167940976408625308) (lf 141304358969585) (lf 1080980471888609364))) (node (node (node (lf 5570256915) (lf 9371900862525073948744) (lf 5570256915) (lf 5570256915)) (node (lf 17114325151) (lf 108858899480624) (lf 17114325151) (lf 17114325151)) (lf 8121098341) (lf 3293515)) (node (node (lf 10477894764999764770828) (lf 107764152565808) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 5436448781) (lf 17181843694) (lf 878300893584719896)) (node (node (lf 1008911880453062808) (lf 107759387836428) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14430052505) (lf 2072701) (lf 878304193998700596)) (node (node (lf 1564823) (lf 882786896194338836) (lf 1564823) (lf 1564823)) (lf 1843297) (lf 9482770506747171569856) (lf 1144037463741677664)))) (node (node (node (node (lf 2483134469) (lf 7822284261949826400280) (lf 2483134469) (lf 2483134469)) (node (lf 12416524441) (lf 882793492458536992) (lf 12416524441) (lf 12416524441)) (lf 6913040483) (lf 3408153)) (node (node (lf 5838725143) (lf 8855473106447699329120) (lf 5838725143) (lf 5838725143)) (node (lf 1613893) (lf 1153030364848586822) (lf 1613893) (lf 1613893)) (lf 2056427) (lf 3318163)) (node (node (lf 88521357615247) (lf 999877188910170124) (lf 88521357615247) (lf 88521357615247)) (lf 16040714439) (lf 8121131093) (lf 963877533110681628)) (node (node (lf 3288670245) (lf 7231790287708884205582) (lf 3288670245) (lf 3288670245)) (lf 6376087579) (lf 9445881521099734106334) (lf 1116999922454822970))) (node (node (node (lf 11275534470) (lf 8855464062964560855070) (lf 11275534470) (lf 11275534470)) (node (lf 1532061) (lf 8781541979780278698016) (lf 1532061) (lf 1532061)) (lf 134155788370116) (lf 3359031)) (node (node (lf 10805780629) (lf 12012879884) (lf 10805780629) (lf 10805780629)) (lf 8486466154191170060422) (lf 140203907735783) (lf 3309935)) (node (node (lf 35736342749213) (lf 990876586591076364) (lf 35736342749213) (lf 35736342749213)) (lf 12544308434414017740820) (lf 16443416757) (lf 1035935127282958366)) (node (node (lf 7583703081) (lf 990869989521489934) (lf 7583703081) (lf 7583703081)) (lf 105181121531399715726983244) (lf 70926889590897) (lf 1026930679290298440))) (node (node (node (lf 2214715405) (lf 9298239976024551850036) (lf 2214715405) (lf 2214715405)) (node (lf 4228341791) (lf 7248412708) (lf 4228341791) (lf 4228341791)) (lf 1108016365720617126) (lf 3178821)) (node (node (lf 981886983952621714) (lf 990873289868673044) (lf 981886983952621714) (lf 981886983952621714)) (lf 1794253) (lf 8657969261) (lf 3391869)) (node (node (lf 106113677910169) (lf 107756703318028) (lf 106113677910169) (lf 106113677910169)) (lf 14967038151) (lf 2056315) (lf 1144021519011135528)) (node (node (lf 516153) (lf 693635711844433940) (lf 516153) (lf 516153)) (lf 53332690001951) (lf 141304358904001) (lf 1008923977362178134))) (node (node (node (lf 10403111059) (lf 8486529204579442917448) (lf 10403111059) (lf 10403111059)) (node (lf 11806492703664705503264) (lf 130849266335792) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 8120999977) (lf 3244369)) (node (node (lf 10805813403) (lf 16576544816) (lf 10805813403) (lf 10805813403)) (lf 7315628109) (lf 958515) (lf 954870333587488792)) (node (node (lf 55528894308389) (lf 990900775847247884) (lf 55528894308389) (lf 55528894308389)) (lf 15101239449) (lf 14020102025499227553884) (lf 963877534721294388)) (node (node (lf 4362543157) (lf 8117459186528457113620) (lf 4362543157) (lf 4362543157)) (lf 70925010329681) (lf 3162371) (lf 1117018065000661092))))) (node (node (node (node (node (lf 155655) (lf 1117019164512288870) (lf 155655) (lf 155655)) (node (lf 4362543129) (lf 7305631313796454940698) (lf 4362543129) (lf 4362543129)) (lf 70925010313249) (lf 3178765)) (node (node (lf 46732801155093) (lf 9150620998433449492552) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526433) (lf 1153052355081388080) (lf 12953526433) (lf 12953526433)) (lf 8120770601) (lf 3359063)) (node (node (lf 10805813397) (lf 135802974240838) (lf 10805813397) (lf 10805813397)) (lf 5436465223) (lf 2007267) (lf 1080971123154092056)) (node (node (lf 6912548903) (lf 130849266335756) (lf 6912548903) (lf 6912548903)) (lf 15101141145) (lf 17249050845) (lf 1116999922052169780))) (node (node (node (lf 4764852231) (lf 8855473066865280729112) (lf 4764852231) (lf 4764852231)) (node (lf 11585104751532957909018) (lf 999887084515098656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8634112179769926238370) (lf 3244315)) (node (node (lf 14429642887) (lf 8855473108646722584676) (lf 14429642887) (lf 14429642887)) (node (lf 125908377247941) (lf 130849266565200) (lf 125908377247941) (lf 125908377247941)) (lf 13429734148749317144652) (lf 3309929)) (node (node (lf 105014166282383) (lf 81367081844748) (lf 105014166282383) (lf 105014166282383)) (lf 1071978770998018190) (lf 7852564533) (lf 1116999920441557020)) (node (node (lf 1433647) (lf 693632413309550606) (lf 1433647) (lf 1433647)) (lf 14967070931) (lf 2105473) (lf 963877535526600768))) (node (node (node (lf 106507) (lf 8486529186987256873000) (lf 106507) (lf 106507)) (node (lf 1581213) (lf 1153009474127659040) (lf 1581213) (lf 1581213)) (lf 16376438980) (lf 3359035)) (node (node (lf 1515673) (lf 7986610188) (lf 1515673) (lf 1515673)) (lf 5436416071) (lf 8855513644349823500462) (lf 3539315)) (node (node (lf 53330676293663) (lf 891800691847462924) (lf 53330676293663) (lf 53330676293663)) (lf 16443482325) (lf 974935) (lf 878300894658461736)) (node (node (lf 1482931) (lf 882783597659455502) (lf 1482931) (lf 1482931)) (lf 123709890928797) (lf 70926889394241) (lf 1144024264971190283))) (node (node (node (lf 5436219407) (lf 8855446067257749012544) (lf 5436219407) (lf 5436219407)) (node (lf 12953575599) (lf 990899676335603760) (lf 12953575599) (lf 12953575599)) (lf 6913040425) (lf 3342661)) (node (node (lf 15944730714125) (lf 1112497970349654048) (lf 15944730714125) (lf 15944730714125)) (lf 1794243) (lf 62129722499121) (lf 3359103)) (node (node (lf 123708011454621) (lf 7248150540) (lf 123708011454621) (lf 123708011454621)) (lf 14430150857) (lf 17114833147) (lf 1008913530592428078)) (node (node (lf 1564857) (lf 720657309608706068) (lf 1564857) (lf 1564857)) (lf 123710025162911) (lf 141304224686305) (lf 1135024766928781398)))) (node (node (node (node (lf 1335431) (lf 1135039060579942512) (lf 1335431) (lf 1335431)) (node (lf 12953526453) (lf 84667764441114) (lf 12953526453) (lf 12953526453)) (lf 15101321377) (lf 3326221)) (node (node (lf 954848893111279762) (lf 9372026963314640552008) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1597507) (lf 107759387934788) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 3178845)) (node (node (lf 990879889489084564) (lf 720654007852449804) (lf 990879889489084564) (lf 990879889489084564)) (lf 6375989319) (lf 2056403) (lf 878288799225069596)) (node (node (lf 11342766215) (lf 122053039210508) (lf 11342766215) (lf 11342766215)) (lf 1117015867253227672) (lf 70927023726687) (lf 900827140340645946))) (node (node (node (lf 1630343) (lf 8855337961075482624028) (lf 1630343) (lf 1630343)) (node (lf 2056379) (lf 7305793446681575456800) (lf 2056379) (lf 2056379)) (lf 6778806309) (lf 3309861)) (node (node (lf 10330428900450345598996) (lf 9372026978707803340900) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1630279) (lf 69826572574823) (lf 3260781)) (node (node (lf 8191075032088930599054) (lf 990873288056143884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 101553901350691461298487368) (lf 16712114389) (lf 878300893987373086)) (node (node (lf 16040583343) (lf 8191075022739054264334) (lf 16040583343) (lf 16040583343)) (lf 9224371956933029675162) (lf 70927023841345) (lf 1080971125838446656))) (node (node (node (lf 1171471) (lf 8855337970971087274030) (lf 1171471) (lf 1171471)) (node (lf 2072733) (lf 107756703318052) (lf 2072733) (lf 2072733)) (lf 7449927751) (lf 3522875)) (node (node (lf 85232590957989897477251082) (lf 98415820537870) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1646791) (lf 7584211053) (lf 3424633)) (node (node (lf 6509830173) (lf 1071944679626637324) (lf 6509830173) (lf 6509830173)) (lf 16443416725) (lf 2023639) (lf 963877533915988008)) (node (node (lf 1482805) (lf 999877188910710798) (lf 1482805) (lf 1482805)) (lf 9298167940976811344028) (lf 70926084087873) (lf 1008922877850550356))) (node (node (node (lf 5436219425) (lf 9150666030031676768320) (lf 5436219425) (lf 5436219425)) (node (lf 17114325179) (lf 1153029265336860720) (lf 17114325179) (lf 17114325179)) (lf 8121016393) (lf 3162443)) (node (node (lf 51129505521685) (lf 1112510064977739808) (lf 51129505521685) (lf 51129505521685)) (lf 5436448837) (lf 70926083956785) (lf 136352529055755)) (node (node (lf 8265006124671624773784) (lf 107757508788236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16711950551) (lf 17114816731) (lf 1116999921649516590)) (node (node (lf 1564851) (lf 882786895388868628) (lf 1564851) (lf 1564851)) (lf 9371954918371161194702) (lf 141303419248833) (lf 1080987068958376032)))) (node (node (node (node (lf 1597603) (lf 1144052856904466556) (lf 1597603) (lf 1597603)) (node (lf 12953526441) (lf 8117459189826991996954) (lf 12953526441) (lf 12953526441)) (lf 141302345474209) (lf 3227925)) (node (node (lf 1237015) (lf 8855464093750886432854) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1153029265337188420) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 3342685)) (node (node (lf 86441664369572614550798358) (lf 891790796242665484) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6375989263) (lf 9224480056518695862450) (lf 878307490923020316)) (node (node (lf 15503581351) (lf 1153052355081388044) (lf 15503581351) (lf 15503581351)) (lf 6376104027) (lf 141304358985951) (lf 1026927929907249210))) (node (node (node (lf 13355901063) (lf 9298239962830412316700) (lf 13355901063) (lf 13355901063)) (node (lf 1581243) (lf 882793495143153696) (lf 1581243) (lf 1581243)) (lf 6778560549) (lf 3424565)) (node (node (lf 10268893333) (lf 135799215603724) (lf 10268893333) (lf 10268893333)) (lf 98531217785703672605851654) (lf 110621361578709332567834702) (lf 3211631)) (node (node (lf 8191210140077751713934) (lf 84665616777228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 51132995510293) (lf 16980549813) (lf 954870333990141982)) (node (node (lf 4362477615) (lf 882783596853985294) (lf 4362477615) (lf 4362477615)) (lf 68725987057693) (lf 70927023743073) (lf 954873085252239432))) (node (node (node (lf 113260302033030) (lf 8855337974269622157364) (lf 113260302033030) (lf 113260302033030)) (node (lf 4362592287) (lf 990899676335603748) (lf 4362592287) (lf 4362592287)) (lf 1108016365720846534) (lf 3440961)) (node (node (lf 981871590655615122) (lf 882803943187972116) (lf 981871590655615122) (lf 981871590655615122)) (lf 99740291233317385855844362) (lf 7584210993) (lf 3187075)) (node (node (lf 6510092321) (lf 122052099211276) (lf 6510092321) (lf 6510092321)) (lf 12618104419007622332438) (lf 16712114361) (lf 1080971124227833896)) (node (node (lf 12416622741) (lf 5903651739295679725588) (lf 12416622741) (lf 12416622741)) (lf 1826911) (lf 141304358969569) (lf 1117009268907638868))) (node (node (node (lf 10134659219) (lf 9371909869724328706120) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 120952453726256) (lf 1581121) (lf 1581121)) (lf 7584129097) (lf 3342667)) (node (node (lf 10478164982626875818004) (lf 108863664209968) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 6241755205) (lf 2097393) (lf 878304192119652376)) (node (node (lf 1335331) (lf 1071964470836232204) (lf 1335331) (lf 1335331)) (lf 16711868569) (lf 70926889607277) (lf 878307492533633076)) (node (node (lf 1368215) (lf 8117450179329202356244) (lf 1368215) (lf 1368215)) (lf 53332690051153) (lf 9482770506746634698944) (lf 1035953271707844708)))) (node (node (node (node (lf 4630618117) (lf 8855337958876459368472) (lf 4630618117) (lf 4630618117)) (node (lf 16711622825) (lf 882793492458635296) (lf 16711622825) (lf 16711622825)) (lf 7181475939) (lf 3424537)) (node (node (lf 10671562903) (lf 9150666047623862812768) (lf 10671562903) (lf 10671562903)) (node (lf 55531042054213) (lf 999920069864292432) (lf 55531042054213) (lf 55531042054213)) (lf 68727060930667) (lf 3490145)) (node (node (lf 105014166282395) (lf 78072573444108) (lf 105014166282395) (lf 105014166282395)) (lf 13893165199) (lf 8121131061) (lf 1008913529384468508)) (node (node (lf 12349415590) (lf 666610815545278478) (lf 12349415590) (lf 12349415590)) (lf 6107586587) (lf 9445881521099734106302) (lf 1135014320964337722))) (node (node (node (lf 13423018118) (lf 8412616109902717845544) (lf 13423018118) (lf 13423018118)) (node (lf 2072763) (lf 990879885126402080) (lf 2072763) (lf 2072763)) (lf 16376439010) (lf 3408183)) (node (node (lf 10805780629) (lf 16576282636) (lf 10805780629) (lf 10805780629)) (lf 8486466157489704943750) (lf 132507192058031) (lf 3359091)) (node (node (lf 35736342749209) (lf 84669643309068) (lf 35736342749209) (lf 35736342749209)) (lf 14832804051) (lf 9298276040562678857908) (lf 1080971123556745246)) (node (node (lf 7583834161) (lf 999877188910448654) (lf 7583834161) (lf 7583834161)) (lf 105180088500219139439820828) (lf 70926889590881) (lf 1035937878545055816))) (node (node (node (lf 3288457229) (lf 9371846811632964010042) (lf 3288457229) (lf 3288457229)) (node (lf 8523341883) (lf 130849266335780) (lf 8523341883) (lf 8523341883)) (lf 9076870067985174806694) (lf 3195205)) (node (node (lf 1286173) (lf 882803943590625306) (lf 1286173) (lf 1286173)) (lf 1925325) (lf 7584194641) (lf 3416479)) (node (node (lf 123705863954585) (lf 108856349163532) (lf 123705863954585) (lf 123705863954585)) (lf 14967038103) (lf 8523849851) (lf 878304193596047406)) (node (node (lf 466967) (lf 8117261028144852451348) (lf 466967) (lf 466967)) (lf 69825498701855) (lf 141304358772929) (lf 1026938375871692886))) (node (node (node (lf 7748434236364146507923) (lf 8855464086054305038408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268019740704) (lf 140746078945328) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 6778593321) (lf 3375445)) (node (node (lf 121506840682651) (lf 12013371440) (lf 121506840682651) (lf 121506840682651)) (lf 6241755149) (lf 1007699) (lf 963877532842246168)) (node (node (lf 10773348921001831055364) (lf 108858899480588) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 16711852233) (lf 14020102025498824900700) (lf 1008913530995081268)) (node (node (lf 3825639465) (lf 990873288056635412) (lf 3825639465) (lf 3825639465)) (lf 53332689952801) (lf 3318163) (lf 1135032463510175844))))))
set_option maxRecDepth 524288 in
private def p18436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b825c2c2d10089193e32786ec969b03cc00d804c969703ec36b43f387560fca59ec33705492cee2cc85f6965300bc1668040956b2aec1cc80cd00121902558c44f056d19b634e866c911702f401e40c3818605d236fc39d0d891b7618e82b88db30c945ac46d780f2023a25dc491035212ea368c31f006a015a353c2910d4d1b260148ab08d8f011c5a646c580362cea1f9c32107e51b0e2a38b288c43012c59e435d81ce188218dc31b06b90a8614882a0854b0a4415242a385220a8a111c1c504450d562a383548d43151c55a45538a82154a1abc54706ad164e2a185928b23150c2c840cf8096033a159c29305650ade14982b68ce3118c44540cd809603320e8c1c303a107560e181d480a7012402942b585260ad2026c0470099196e1918b848c9f196c32746238cb6188a328c6d10ce117f636885fc8c531944314466f8db219ba345c6a10d151a0e35086828c571a8431546c18dbe1b0235ac6df0db9192636f86488d4b1b24352466b8d9219aa320c6d70c81002e36b800a8d331b5c35a46758dae1a62281c6c70a0519ce36285028ce31b0c28142d78ce60b5a337c67105ad190e33a82d68c8319bc16b41e38c86078a2fec64103c5002e2fe800a965f0a545a54b1d8a9a2cba576c54b15d92c0e2a68b0295bf152c56f4ad98a9a2b6215fc297057d16962a585a48b3f152c2cf42a9852a0aa22d1c54b0b4501fe0e6807e88b7153422d4aaf8a9a2aba22fc54d08bd115e2a68456955b153455644598a9a116222ec54d08b90af614b82bc85730a5c15c44278536109a156c29505590d8e2a7836283670c940d945e18bc22c7244cc54111312cee02380e700e62cec0264b81805e02f435ec2cf007d1a7634e86bc868b163c25d430386060a541a28b80970f00ac01681fa95872b74253463f83c6140c561863e836700cc0d980588c8b078c32d864496df126c5b74b85875604b45c242ab852a0aaa35dc7a90f6a16cc3d846938d261aec3314b8596fa035a2b7c56f0b412e0e014803c8d831b042814b8185a20aa25bfc0dd16fb003402b462d8d4218b25bccb79130d2dee48c806913552de60348a448d571aac36c867a8c2f1b2430b46258c4a1b5c32e4b778536126c17646bf893a126c28b46818d7e1a025bac97b00be272a5b9c01505d92dc61d580d896df05ec0d243f388220fca5b6c59909912dae14d851696d312641764b67805201625b2c3f907812d8e142817296c302f401f460f8ca2183a5afc02916bb06c402c4b5b893206925acc02900ad2d5e2a7854b07dd1a9e35382a287e716641f945818b02161428b4b558d621a52142c285051607ea0e5c1cd039600625a9cab909512d460cd8042969f17ec26085f48c631a7431841238246049c0fd4b4d8602006c0268ab9094d1ac634e86b095ff152c1378afe8b43152c2d04b4b85a20ab25a4c94301d628925a3c1eb03ce04da33bc67705ad2d1632f867a96870e2401f4b019602074a5a0c26b0bba0a32113c1c50196089a374c1c5044d1b9e37486e6967f244c03589ba8ab7152410f855a967b0e7408a80cc83eb07d4146465f8db2197a59dc0cd1576181a59cc60f0ca2199a59bc06114fd2cd6060803e8c6f1b4431b4b33810e074a323c6e90c8d2cc64cd89f100c2249a4ecc0eb13b12cbe0c8845a965b195413c4b2b93c624a407189d8965302741988356964f152c1f285a103ea0d8a584cb0903a52c962a4855a89b713bc27284db154d2bee2a48afa964703140b74b21867e145a58fc0c5007d2c762a4821f15f52c6e13984c68c77095413c46038c0618ea0e9c1c303a516762a585670b392c6636f8680962f251c4a282c312912c5609980b09627195c367c6d10d9d2c4605981338c021b4a097c12f03ea04ca587c0e912691966301865895fb2bf4059461f8da2187a586c5490a5a2c0c0f4855a9617152429882150ab52c2658280ae8d7f1b7c30e46058c0a1afc2814b078d0e186a582c6350c392c0e210845a888f078c22382789603195431ac6df0c692bfe2b885a08c7b181431e81e2957b078c55e861a95fb187c368865695f714ac2ad49d781e2275a57cc51103f52bde2b3851695eb14ec0ed462181d6038c4f446018c0218820e4c1c90a9615c428b41db838e076a579ca6b0af2299a578c25b15df158c11246878dd21a1a576c5670b3d2bae20a8ae9817e04240ba46198d761862573c3a501ad2b96286843e8ca7095413f81e3088f2af432944418882141c2234ae390d6228c2e588a495c301e406b4adf8bbe09ac2d0435d86ba0ae2353c665091617fe2ff86a695bb1ab4330c6c90cc10d662a3835885770a5c15d4adb842e08740b946a38d561b643514ad983221172558c05700b2010401f80a504e208745584ad785f210cc2534ad587822b4e3058ad18d761a4a567c29105f210e401282a2832706540c984c6959b02f40464acb8cca18be34e862e874f0e9c28b4ac9804a067421b817e958f010401f8ac5843a067a561c6df0d8119a636b86689583134c2534abf83c618cc55ec6e90c792ace13a85671565184636b861095771b5c3124ab98d621a743064ab7886a129a34fc6a10d3d08960e28224956b0cc41aa4ab38a960fa42e985a0956315340c881fa8987152c2618aaf832e117a445c46108ca222a556c19108b122662a285471131213612982551099) (ReplayFast.packedGroup 6 0xe641cb8a1a819f0e7408980ce95570ffc2048aaa95cf03fc08e8b7d15cd31fe0148b608887141428684428063048c0184c7d8a9e02940fd4345862a0d1263dc2c5054505fe012817e97ef08045fb4ab580962ad262ac52918a92bf609f8afc89530c042544bc5873a2f125d1c02517452f2e0728bca8977134c25d4c03882e300a63cc21f17e92ec60128bb095830be45604b3d80462cf21eac31307a930fe12f8c3e985b105c6164bd585f22f525f7c25f17dd2d3617f8b4c87e704841f94ac385f22b0c15144278936109a63bc52d0ab531d616283a098e72d141514c71813e04d2637c3a501fe0f42636c53b08792d2e05e8b4a96372c6c2624aad88422ab2635c2cd055508ae177830b09aa2ec408fcb45065d035607e822b023e0352634c121075603f406b4b1f80522c7a633c44f0d4d31961618ace96ef0b8c02b46db8c0a1b6c2bd4b6b85322daa558c0e11561127614a82ed16ee12745d34c6385260e5c187864098c30fa42d04ae187562b820bfc17f05452ede1cb8bb68c9f0b1c1d0459184be1594112864f0b21317e1af83f098bb158c2bd4c5b8a4e074a62cc0e701d2263262bc3dd0169315604483b5103130ce1068c3298a71b3c2a94be7814a04da362c2ff0d892bf604c820715fa2f9a628c3830119313e04d80ae989b191c319481d8a4a074a362c3990d89147e28f881c9897158c3744c4984e6168a623c55f0b2531163008bf297c7146c5f14c438b0e0f42620c61f015930fe2b2859295eb084457a4c3d86020132605c271181530ee0cf8044987306440cf4c3794d6304e547897580da25d25fec3a517f516262c48516820304045fe4c0f86c211540fd41c1834e070251bc06f146d30261788c0e97cb009c1d04bd997b20cba5b9c02f057519162108456823702ac1fa817280fb01f408d80d6875b071412e864484630eb41188b72819b0e6407280cc96cf00a45accb6716b2302a5e4c353182521561508693077920ae55f8aec83bf08045f240b5813a1a82056c0b503be02b240ec2030aa500de01b8bc8903703041ca481986620cea31fc82b0c7e021404188548c7f206440d80891039107620e863e96e72dcc06d482d86263022415c8191056021c4164c358b1210f2086c10d012930ce28e855298630f1429a858a985f0fa413a85a28daf150410680990bf912ae1ee86d6894b027c09b42d3894a0b4c25548b7985e22dc03388c8985f017c03688d49807031460141ad835a06bc0fd4c2d8216161c1e74c2b833a2122467c8b5119d30a617c843305920a8a613c5550bf504ce09980b29807042c60148cf91f6233c03088bc916b22d402f806d11a522d64628067116930964b780671229308e05180189217242c033892c923f27044b3891f00ce26124e0cc2314f601844e04c2380da017c4e84c218c06140a60fc3db0d413076013831300a5306e02f89c698330bac1718c178a9a152c2624c15970e010a254c4d30951304e08883f0982304440b94c0f872e0c2433743d5804e0ada1e7c3cf05ba0f52606c03f008206345624c0b807e01040c680ba96a70c045a9804c9813009c15a46c9859a1b225cec3991739301e34983c2980b1064601c28902e91a5e314869698030a8434983be97ff0c9402c4bfd80f22fee11680da97f30c945b34bf783aa2c140584459897e065c22c4bf5831a067a30ec09b040202bc30d861d0d0e18d41aa84fb03a52fce04c81410165098e131859097e3159c2e9858a97df15943744bed8a460eec2bd4bb3806a2eca5f5c55f0b212bb62918207166517462e8827309822bb2099c1330aa52fa625e85a297cf095c13d4be5810e02ba5f1c5c10412154c589827a96cb0e5c5b242d785260b5a451c3f7065d163e2c788a297c3190435484a88a0314041aa4b9f86422e7a5efcad107792b8607d812115c12f7608e816c97b70c8c094805697b3190433c42d78742124416b4acb873219ba564c025086e2b2456582a2801b00340214bd1804a2f42321c4910c862b020bfcacb02fd190e358864297af0c8c02b4bd5804a10e415242d78cd60b5a5accb5904e22d9a5e9c2cf0d930c7c01786c8863700bc14b82cf06352f465d88acb159115a61e883cd0a6a15a428b4ab180e62ac25e7c57104de167a5d4c02317512f36191812d16b10b2e16582a8958310e4063c491158102ee06380bb03f52f2e1cc8ab107f62aec5c64bb7862a1902364c2b90d920aea5d2cbb700992c661fd8ba49563044c1ce80cc8827104c1e543a186222ac21cfc39f07420cec339c6830ce51b5e198835506762c64344410382061b5a5e4c03903f52f1e03c83490182023a213c17b084d2f1608a86c49787085c0cf4bc1811a14f40474bbf82520c8c5ac4bbd864a06cc0918b5897770d2404a4bb9882a05b25dbcb3905451a6e337869a97470c445d14233875a08cc06d4bb5870605d25c4c11d17112ea617b8ba897670c7c02c4bb1858a2eb25aec32516b92ebe168803e975b10dc1514bab818a2e825d4c337054100c602b803103f52e9e1a0834b0a2d2e961cb83be974710dc16282a3089e197433482b697430b34017803e973f16641f74b5f864a2d7a5cec07301d203325cdc0c5083205b25ccc2fd0af213942554b97811e2e56006803e972714e421f4b9186d60ae25c7c60101652e3634783be97170bac2624b8981f6)) (q (ReplayFast.packedGroup 6 0x6061a38b2081a70e9408283d0806b034c03f4003806a060400188fb17a5036624884cf15ad000e2448181006a000c53d8a5101b227c405f8a71087200a45c18b5d079d036653882fb003e0b145d88a3d0cce29dc3078415009a28f453b80df0946039c16c82e3141e0f4408e80d9047605c2251ca3d01ce29dc5738a0e879f066c1e78a7c891300d40c08a7114f6000c51184a305f6007c24444a381be03b407180f113e2283c5e38a7689130134304866105f6007c2198c7a879f0bec00f84cf058a319a1cdc28901fa05ba185c41506920f3a151c0f30af22d4a0c0c30b0d4a00d42448b5f09c213c4001830b018a04e401482fb003e0a742208433104a06041608b610736031c35686b30cc2183c152804d010a0b144fd41818866138417d801f05462b0c332866709221ac4317860f14be0b4c026819d030214941008083092b074c58280ac891300d45af88268617000c01a848914860c2c18d8a41059e0c7c01482bb08920bec21984e116be291424883150d32031a185c029006a000c18584891472007c21984e1058a2b0c2488b5d14891226034800287370b1454d430b806a000c172c06914850ace24a839b0c8100d61648034845714cc22240b782160f3a01ac029006a031411580b7063e0b3c15d804516ba2ab4278843309be21fa05bc22b016e00d40628bbf00061ae45af82fb003e10cc26f82a30cc219f419783f505f6007c15186670c1e2b0c026849101be2a0c0ba83fd05122a1a115c0350d4a00d45df80b700060bec00f8b5f150a294c53a8a8106120a742788441086e0b94115844f09aa229c32e845d08ae19a40f9850d056616941ed88ae806b00a4001830b006a0b3c05b806b0da22ecc4708c0a8617000c17d801f016e1a9c5af806b14420c2c515849109a213c42198c29089e199433086b10d3a17fc33e84a3096e12245be85750b1a16cc2a883f509a51a9e0358a28816f01b40014055866a2f52001c0030d4e02da001c05512c2261405b8029177e031458f8983059e25ec5ae8003130d1a5e337869717391ade5aa82d28d4f0b0458f469397521a4c337c399066e03a41df461588322d8a2c7c44f10090156164805480e319bc35b405580aa259c5af896909a202dc177805516be03140148139009e01c430a861f0b1e1a961678b1e8b1f257c4b4896709e210cc22786a687b30694093c237047a05d208fc309114503fe07f816c80ab163c01480b716c2320c062811f177e1fe40cf81f3031a01540d98433053a110427384f1024e1a94144816107b11fe6083828703ae05d41bc80948b1f047c27380b7177e0a74220843316be13c4093887f0b1e1a9414482830b460f64457836d02c2225c1f0883c8d4b21b442981bb17ea21222c7c0b7050e047c219829d0882139c05b813916be13c443f886d10a60b3c0dd88490346087c43088ab04a62f8c16986ad0cc21a942c746ab8d560b4a2c7c4331852122c011892b089e24ca276c54907250f662d1830909ce0bbc44d87f9115e0ff41ec895b0c86265a093c95714e6264208fc0b712b2049c5df898f131a0fdc18482ef0b1e24c45c0897f176213b408f458f977e263c4c6839707ee0c2417783371752198c3308ad10cfa0efc19780df18b213bc49f8995023a2e6a093c0b7082a03145df898f11962334085816d02ea049c1448287132a2ef427783fd132613cc2d1858e8ce7124418886408be309ac2d144d38be228b21cfc113073a0f8a16bc8dd11b60e7c4ef41b1866219cc40c4103864a152c2a681b10932132a05bc0b712c202dc4aa8a5d11ca2b3c33286b115823232001c30f05f2134c000800300460b5c4968397073a260449d83490205134e21984d309222b0a52ec0b71309209e5538a5d15320a7422084f1033a10dc26b844f114e2b6442446a7807a066c56c86a7104e008c0564a73892223da4ebc6650d620b4a0bfc43902fd214e42981b710d923de012843915851ae6183830914e519e65af84f085cb00945d640b785ca23da03bc0b700ee023a117c22f034919ae04f81fa85cb0b9426f88e712be0c1c4a188e50cf2069c0d889690922113c25c86b70d72197c3358b7e8cf300a433c8bff12d119e626f82ef00b20c8c4b289d70cf619e432f866916ff30a40008c7485cb239c17788e509ce10cc172806f128e25045bf81b1089e253a1d0c66907410b96472843309ce0bbc014806f128e25045bf844f1911028602c82e105ca0c8c00c81a500aa02846454c8997fe253a5bfc025033a1a9a4ebc30907fe0cba47cc3ed0be9239e14b89d717a500d618f803491cb23942a6854f058200a415e88e7058a241a473c54f0a9a0b0401482bd0586239c03788f8920b0c8c0968b7e91ef2534037896691cb3224472802903960a5c162890491cb0b0c64788f700de2392647c029052e072a5f0c49109a62f82646cb5f130d190e1488642894f10e425346998d521a6425c81a717653226644831f14170b245054c8b84da034c0984c8985822d9a505c2c512f5275e01481ca86bb0d744eb80ed01e6282a4ebc35d13ae277a15fc2fb003e03ac15f8c8795a6013215fc39901d60f0201ac54d0a9e00d415f4c85823a0362312cba90c4a2e72641c0bd170528f65d48b3916990c2e1858307147902e603b80b9015129361fb8403149932060788b1896fb0c2c26a832e9437) (ReplayFast.packedGroup 6 0x26a4036890e8c5b0044020411784ba1ba408b85038c5a193220fc5210ac2107c28146b785fa15e435b88a2940b158c1134935967e26a222ac935141100e601c8455057524d650289348d5f0e5c17e8b990af20fe45ef86ae940b01b45024353805e0d4a25cc1a70971294e00188b0949b007c0758399180129161db808909fd28f65828b32945b086c59246c18a3a0cc4360466b84e219aa0e8c52503a11bae0ea8b0503bd099604d80b2816b0f8413280b5188e19de34586ea842b14c410a81da814f029c6114141813205040ef40b1813602c22bdc09b0662021c1ab8b07016113fe29181d30c72180c34186e5067613fc2bd46219576188218cc491063219da1dec2c30779285e1bf83790bf523d60b08056916b22d4460c8f5119d22d645a88c100da240600181cb120123d600181cb11e9281e16188f69183000c0e588c08a1f0fb413a80a50b42143c1b149af84c2026431e4925924a26ba4c5ca491156262a440ca27110228924edc0651225271614c829505b60f441a8497d84ce0a324a5c0e501d622ea071ca3b01c625f2494c26b0b41248e13585d905191a664ed89450d3224a21aec35d124624f449780e1129525c649c897101d224a2492c9c511c601b4475492392462c3c492492381de039449149e58bde13da4edc9db13ee03b451949db81e203cc4f149d78006247a4e2c06900d623f234bc1150d2d26be45d88bf00de2322337c66f13cd26b649789ff00da27ca455c069115522c6035806d00c226a2455c06b14ed22a60b485ef0519089e12e8226910f1c8400c48858e320062440c3fb07ee288a23bca41144e019c4d7446b88ee11aa43eca25147e019c4d6484b93422602421c013034921060ae8269026102d61f080b48ce315cc28b4481852a10f223bc67108ee221c23a888488f710a4421884088d711ec23588a7090222a2235c46f08d622aa23dc88110fa11a443f447788ee11ec458484785d2005c0d2484388fa11d43ab48418eb2203423c87fc81430eec1db87ce806705e401980a0907f20fc4258465108520fe233847f11091216420883f08da121443e483f908220fc23588469083118423c8477108126864b18067123525664ac89a092d725ac4c7cc2500da306a4b5c95d14ca01844db418f85fa0c044b8418b831e062a470c6470ac9198e0628b84893f087c0cf43bd872e0fdc17b833717521974331866118c62b4433e83bd093e047a35ec0c5005e1af2451c57916c9206e17b857c8317062c00c46d9869a206a2bfc18d036915f6074898e82131414572407b841a313a03bc8e10692042420a807700f60d8c585838e89f325ac27c8a6f0afa23ec2bf41b38db22fe401481b304e2228a4cbc32516cd18260628bb889f325ac53f800309f115fe59b89c48afb29fc516806b12d513e603089c482ff0be40bf4281831a182213ec57d09f215fa0eec28103ba09f2495c5d50b3d0af601782cd174201041b58aad05791a5e17b869681871064061430b85f60c2a000c2c500011a4e17b8692823f0bc408f4405880a2932484c2ff190112ee18c84ba83ab14a40ea456584be1592472c2ef11c91b260e586c891d30bd449540b9805602e2465c8b911d115a6465890885d70bac2b4456d8ada0bb24cac029023a2ddc5c44353859e2cd2145c44906a616645cf83211715030e14580c28ce70a4c339499398d60ab416c8b909323131458d856e89531244254498f8046046a4c6c0bd020e05aa4bfc0f315aa2d32336c66d152e20b62758a6a8cdb138426e8a6e899f017c4ce431197ca19b418844b985ba0b6460e8bc910590c46267844f09220c4425c459f898209cc2cf495b834609424acc05f13e5255e4e4805f12e124fe13881b48c1309c463e430b803e1824026424595d6042447082450615126e15582a90a72126a452c3210996131c2cc84f690e700bc15d8aad0081126e24d843e90d7104459d4425832a109422d41d58402021c0ea486990d621cc43485b9114921ce2db85cf10e521ae2e585c90b6221aa15cc36906fe0ae2499c81f06fa21e2482c05904e2015a2b2c565044901fe19980a300fd23fe45c89009197232c03688fe91c3042405f8bba839b071c0e68acc917b0c845b648b9917a01bc03688b8917b238403588bc87570eac48241cb8052072a498c52518b924ae17f82fb1515038e0718a16919b2a8c1fd8aa48d3303bc4b843a185f22332000c69901b200041d086a8907b0bec41e485385e2302433d811e8c13214c30448fb85a22c7a0e5c2950395239617982f11529233618082f312dd22be08886de91470b4405d803e912f10dc63348538cc20a9241ec2ef05ee2602320c4e90c811a9608e86a48d8f0fb42fc458989221b1a2c1c5830b11209e2028aaa8ff3101c54f450b8a1603b407189da8cdf03c44ff450b940e039c4f243438a162be203dc34300f6023a30cc24b0121046e5d4866315a2186419b862500e619bc088811b01151b4631180ae8d7305e40d24105820a2ff2352c0fd02d51a662488433099e2b0a333c68f16c919061fe832e8c5f0bec5a68b391679166e31a8b2c8a1b2b441e142bd805e0af226ac1a71839134e084830a896f269c073899e816f105405b44a38872275c56744898a92152c2fc43cf824203f41168b70806f0c742fd85f70ab2166c01b82b9181e0aea11dc1770349))) (q (q (ReplayFast.packedGroup 6 0xb9c29789c491af235c2c14a998aae0054046809302d20e0c2e44971898213ca423c237108d038627b80e08cdb0fa457f40e192e2155c1738295002a090412382370492036c2e4868101c2023410c81690cda155c407880d0b522044135828c81c30a5407088f512d52a5614a8a11147b11e420a80e094230054046837d012525c62ab82e705b60a5400a8b0b145a086c57d852f048e08dc1e980db012611e427b882d0e49217e14d829710bd20b626e882c8bcb1d6c3e2847f0ffd11ee23d85e48f8f0a6c14b81e9042e116c3e3447988f225c24f5c9eb14221fd42d487f2942316cc2df881693d7204c40a85ad0fe123d600882e111e9276604c827a897f0a6c14b84bf155d24c645388170b761fca453c5c70b5e1fd2448c5c70b9a204a447c875102617343f94889902a16bc40948838aae21d42e085af185e205243dc5570f661ec42d485bf0f6a30bc3d448778ec206fc3b648758b82171c3f848658e12170437c485f897a115a42cc29b052e202c58e875c90ab0a6c14b87ad163a1d22428c29b052e1fdc58e87528dcb201c23a87f688db11b4372880c9093152c2b38b6a908b1ec423187aa83a307f40e848438f6e11943e840b18f021f4438187df040202c241fc08713d502c604380b090770cec3b04831852a0a5c536844f14c520861c3803c8f930e2c01e47c7901a2014372c4710ead1b8e0f2850916491b6e36d88088dc31d242e087588db7201c2e087ac8d871e8c3e185c10f891a6e17382db07060e241e546498c92203c40685c10f5d17262e487f10fe616f43f746818e521c942de87268b931a0440785c910251a062e185bf101919ae33585b90b962052335c7b50b621ec2324c6490f6616f43d846498b9617144094641802200fa236c46908da1d620c8c19108bd17963fd875309061ff22abc55709f1166e619820d01362c422c7c05f13a9155e2ab829512f2262403380031241155e2ab801100da017c5ae89d48aaf01b427a82970536115c54e858f15510f0e56983c28a0f2bbc6268a8283eb026c1068b150aa507ae0f581f489ff24ec49680e91301136627184d91509126e16f849a895720f44c18981125a0e5c1fc833710a90c26184864088f328444ec89f688b320fc43f884908e6229a217c02f0332116a114c84301b506be0d784990452069220fc21d0cd507861ed86e70d0e311c0f08c1e87c7021c54143dd842e2d021dcc5a90abe2fb209eca5d027a166a19ec52d08790cee3b885c10edd0abe28d8be30aa60784588427d96020772058c33101621a0419e422182a602ca0e9c51b0b7e154a0a0c141145a08840e9882104021b8213dc2010106149458441d383a60886120885883a7074c0a08a2c83a7074c2f288910a4a169c1c4887b06ee0e0c43b887506620ecc19d86830dc624c411b885e83a70e0c43a8089048e20c20cbc5eb0ab5051e04d81de828314bc43a852b0aaa051c0cb814110c9065e2988859028e2084100852f10ea021c2aa81c30a5a220c295889107ba2bb431986390c061a1c34182af06de21ec1d985c709fd051e2aa853110b214bc43a838906ee21ec43b81971076315c346865903a621940fe82570442051c13d41d38a5e21d42988859032e20ec29588910aaa0e2443d83b306ee21dc28c8479095602244188c570d12192422c81d310a1065e2aa8557032e2194134815d0519065e2978875032e0ddc43b83310a8e14ac4488555071221ec1d9853110b2070c29688830a3207f411081d114ba20c411e885f0ac610bc36d4197813e0ddc43b83310a5622441c4887b0766155c29688830a62216428c85090a9218cc31c86030c8e1a0c3728c55067220c41dc827d10a2065c335888908ce21121dcc5550a622164295889104d209b4432885f044224c213ec5550a5a220c295889103a62194110843304f9074e11c8a9482831164428853110b2070c29688831122148c41080870402074c31986390c061a1c300868302820abc1b7887b076613fc2e184f7111d0abe4108523066a1f1c3e48877071a151c198809b0d420d5c40c83f5083e0c3c1cb83e307721a6a0a0c6870a62216410081c30a0e29fc0a0888910f60dbc43b85470d8626bc157818308b50f76585885908f204fc51e887506f60da443d887707ba2a6444885c715f92a6630e8083049e20c251ecb0b10b208042948a3d03bd11e604c809d10420ddc43b4459843628b4283852d08b22fd44224459910611e4233888f08b22222110c22107122bec43d85c711211bae04d86ea952f06dc12a827e952b2bc442f46e18b4e17b42f2887b1122149412382371062217c1db8c5d0dc218dc40e8a5d010620841c18874950f0b4402140f7989603dc315864c93bf151c0f1868b06b124f64ef80e7127903e607b80e701f1045e06581169507080440e4a818776277a49cc089010a1bd2070cb2b01ce2514070893894ff15140c489ae832f15340cb81fa94eb13140cb84c8884b109422d829b0031210604f884094e72a5421a8a5689db153c276466b831a19aa537c4171885039e50880e714320c0c5378a1288a70b3c2298b7294df283c001805f134d297e25e85f494332844073806100da268c00183031419284607980e7143201b45084897833a225a52ec08903a528262df83b3126126a610e821f0725186630c808e8b1f135c2c748a39356) (ReplayFast.packedGroup 6 0x219404b883b040e06240db844683030f14058871102fa1e7419c801501be0b9c06d8557052a063c55987410196237c42486bb0a6e07420bec3c5067205f419d8181038e14fe29b884882fb0f142ab85c10672005405880df05ce1c4406d80e10c92223c42f86db08c61ffc0be8a94878b0ce400a80b101be0b9c38880db01c2155c14d82950f620f1432487b3186e217c2bb85790b7e1b6c3d486e10e6609d41f485a10a0a10f442243c581c21ec419c88b5109214cc3d5847d08c6215219dc0b101be0054126853e8673005405880df05ce1c4406d80e10aae0a542c187b10f6a16a43d9882d06720cec23c433981c2160c41687770f62155c3da85a90f6610ac05880df002a0f140498338905b155c07085830f621ed42d4824d0f65160e2ab867f105a16d445a888905360a5414c8583186a1534400846310152226126833b030120b62ab867f01c210ac0588711116a1aec12681d181be0a5414c81d10a6a28441a846bb8162037c14d82950532005412683c50b061e1c04987d701122362215c42b0d751c4611f80e10aae13dc32446e18f1a037c17382db052a032c1138a150c9a0f4c31580f902761a6e1be86f88d0b0b9c00a80db0cda035a33fc8890b8216d440b4603852a28f229fc09306920cea1e4c54b0ace22d45b5433b8162037c00a80930a6a03842ab858b1422159c215882d0f510ce62ab80e1016222d419c87b50b661ea41e287a501120cea19cc54b067106062ab829b052a0a642da83c90a6a0d441e2842b0a96159c45a818087930f2429f45b98162037c1738015079a036c6348afe8a7f02c414a84790162037c218c2e7002a2fea1e6c29508f10f26058829b05320cec55483c78fb602243c5433b85360a5414c88d911ad074606f801501260a5406f82e7002a036c23c418f81be0b9c16d8295002a10ac3f8854b0ace22d45b585350a6e0f3404987d70f0e0ed404489f682fb0a6c14a8c6c82b310c42e785b90fe902c6058824b031d02c61bb8159031e03842ab829b053202c421481d10792192444783c70a7e0cec4098787111207241f882950216180c370817d143a254c02e89b28c070ba400b86028677074405884290792063c0ac855706ee223c1e3853f01c21924174829b002e0a642e085b5102e072419d83f10c0715fc0d245278b9e173440643c98aae0ddc0e8818f02b20f24215854b05360a6454f426f84de0692215c42b0fea16d43f8442b8b9a16ec40a41d188560742218c8110b761fba215c54902b2063c14d82950532042c47f433985360a642c141d1816210a40e8878908561794293837703fa05641d8818f08620f1c3ec836f0fce0cc419c86850c061a6c599870a88630b9c16d83cb0a5e156a215c15905ce0b6c1bf838507950746058837702b2063c2ab82e705b610c40e8842b114e0f2c233847f10be0dfc3df442b83361c420e8c5210b8e171414a87850fde0dbc0e1817d078e1f8c52d88f303a21f5419885770c6610ac3024431816214841bb85570b8e05641d8818f052a30dc2bb88e10e8e1d440e183c706de1d343a7854706620ce433f86850c0a180c21881d091c30b9c16d855b0a5e0f2c448c38510eb0e2432040b186ee05640c7855701620a6c14a83c9154608ac3f585cd0ff902c61bb8159031e155c41f87ff0f0217042e385250ffa1fac1e3836f071202c241fc295088120b62d987b48aff09cc260857e86ef13dc07087af0aae0a544164159831e05640708377049e1eca1bbc0e10aae0a5422087ab14e615e461b4159831e056411e8377052a155c5798557052a15d40708649186e15e42e0888910ea0fc44ab4377867a155c2e38295186e15e41bb8a730fd61c46008838900790dde174821f033e2fd435c41598e2205640c78557102616d440b88910fe60384324801105c20cec1bb827309820634617861980ae06d21bbc2e9002e08f40d2433b8aae204c2da881711221fcc070864906ee1c2c0b283f112e20cec4ce874304ea119604f83e902690fc600882e100ae01642608c2e86ef02ac008803c82b3063c388824b0f1205642ad833d0ffe0a5400a852f0fb20ddc385883f0c32021c21a89f886ef0a6c14b838b163a1f14232880882b31e2419e87ff0a4e0a543ad817d14ae23842ab82e7052a0b841c487f306ee0fe42038a59143a05641f848e1852a0a64385883f06d214bc1a887e70102026c5fb483f8e160a5400a87d90c3220fa19ec29b052a0cf2388c24f031f03842ab8717153a063c39387110b8e16ec394872b0a56159c2c547118e221c4c0c787270e3e0e2400a837b011e0852388c71f031e1c9c54e80e10e2e0a5414c8015039e07f438886f1011a2694394852b06a2162c5f8871b0ad61cac2948b330e2a238431949a5839e063c3938a9d01c21c5c2ab829b052a0a642ba85af0e56094461b81c90af214bc4fb80870e351c460c783890e4d063e54e80e10e2e155c173829500220b8400a85c10b9a16d42e587290e3e1cac3928bf10ba22acc61b85350a6e016c38880d70e1e024c0c7499d82860144451418f852a063c0288915134a27244ce839912fd2a7607087170aae0a6c14c8a9d154a1c9c2da872b1553152c54f4aa581c21c5c54e8aa385360a642a48a9f916a160a47fc8ff0b052a762ab82e705b60f4439483d30b820dec3934a9b901a20442d4880e938b)) (q (ReplayFast.packedGroup 6 0x61436d84bf1075060640985570d860a6c14b8b1d02ab11bc36d40e380b6038440982090a82155c44782770c92205c42f838706da0de436d870b0fce1f6404d833102a202cc30d868706ae1a841eb845115fe1e7c0e282530c79038619e805b0162155c3ff80e101c60602070c05b0ffe02c407087f301c70e143e2829f06f61f62070c05b102e217c404854516161e240e181fd015e1f141bf87d901c2156c1b9838b0a0a1f9c385892b013605543b881df04aa062455e40e18ffe119c3ad40af8ffe02c4160829f0fb214bc2ad85e480b7155c2e380af01c2016c07189310302167c282855b0495038e02d80af01c202c41bd833d01c60e1425f827906de09cc260859f185e168c282855d0ae20f5c1c4855b031e052c12b82250e9a1f4c37e87cd040a1e42112c29f0ea61fdc38187df0f2e0816102818701360ac40e289de831f1d2c3db87bd0df61ee43c787bf040a061c291809b0a8e0cc40e282530839038e19e85570b8a02c40ed80e280b702bc07080b100b608941bd818f04f60e1416bc33d04f109ee2ab85c5016230bc1c2833d04f61f043a587bd097a119c3df427b83b612f413d829f051f1d4c23987f684f7210c3e9418f816231dc1c28279031e14142ad42798f96200414f87da844b155c2e380b105360a5c49887670a1e09543ee8547044a31dc585855b163a1fac3bf852f0fda070c0fe87cf03120a7c3dd838b0e02026c41542258aae0604125893080b702bc07085570b8e016c49881810ece1ce4112824b84960cf43f5424b8ea2217c23387ec844b09542ab85c701620a6c14b8c771616156c58e87eb0efe14bc3f681c303fa1f3c2a28189053e1eec1c5870115da026455f40e3870a1f0202dc0af01c202c400b8011002a0e1402d8719067a221c14f837b0e35016e05780e1070a038c008813f00820044170805b016231dc1bd814b133a1da414f876482971cec14f8736827f0044170805b0ec6267439a40e3815e03841c2801102ca00fa070c5570b821c9c070823d0f390386070855704ee17042b180e310ca04fc0fe824b0f0d04fe2ab8279111e071413b867f02961d0412b801105c204fc1398c4907ca1f9404e82250c9617f40c18618827f223c0b2874104ee0044170813e84f3223c0b287410cfe09dc324801105c2130409fc83b00b62672071c563038a09dc2ab85c1111e19fc0a580e10e82095c3248207027e026407185fd0363046425e84c10db6062441d41198306155c14d829708be1b6c0c4883b04e631241eb81b5009e046428182248297155c324829b052e15142a386db0fca12f422f83e503e6168a071c5570b8203843a082570c962bba070c5570cfe223c13b86490b820a5c13a815b110619b41f4850f17d213043ce87e50db6226441d884d038a06240708709040e026c2fe864b189603241f8812e81c3155c13b8649111e19fc1f48275013e0fc409a40af81c2037c00a80e3015e2c2c62840af81c602042ab85c104ee0a6c14c8649111e19fc42f86db0a8a0d3c1be836503921c243f2879d040e052c04d81c504a602bc30d86470c7a28140c4874110761304441418f84ea3182071c0df0aae170413b82e705b600541e98093011e2c2c324888f0cfe1f5c342885f07761b6c14b838706e202fc36187e50562038a070c0df0aae171c2e085c504ee02c417382db051e0a5c0c780e10c92223c33f86ef0d0a09e41e987d70776148c42f88db13fa237436d82c5089624bc36182fb13fe0db418382d70fca2f642b081b084f3037c2ab888f0cfe1a142e0827701620a5c13d8279082a0df41bc850b0e121b0c0a582c313cd09ee19d83650f0e0df43f287090296026c13d41db8ff60a7c3ea40e1831e2c2c06f80e101620a5c19c838503b60b1416489fa86732c2c06f833901c2155c2e3827701420944058855705360a6449881c90a5a1fac109c4331405076e2ab85c70f761de43db838903fa20741b786fb0c721ee40a58601028d063e0c78b0b01be155c2e082770162223c33f868501ce09e419d87d7010a21940ed853b0ffa0a7c1c386c283b7084c0ed433b852a0a6429e835084f3037c2ab888f04ee0b9c16d8295052e0f4c20a837d06f21c24361814b162d063e06f85570b8e063c070817d071207463bf80890f9d063e2e08277111e1e1c041808910ca0df43eb417d92721dec04186fc81eb1f54044878481c30dec4e240b18aae0a5407080b101be05f40e8818f06760f1419c8447186e03d440b857913ee0dec1e340f582fa155c1e28377067a0a5405880df06760ce40c782e7002a16bc12c87890ffe07f423c870b0296020c4f18c5b0c7218d43158655079a09e406480d7023a133c07a447982fa155c0e883c501c20e24223c9310f6a1ecc2d687a8878b05f42a4829b05322a7c0be852b067602c406f82e905b60a54170858b046211e219dc18f02fa02c406f801518a2024a0e8c1d102fa14ac1e441d182fa02c406f82e705b600540c7833b07060f4c04981d0867702c406f817d031e005404681d106730b9c16d83d106f60f4a0e8c0b1052a16e434c418f961605f20c0c181101e173c3f941818b8a171c3f7417d8162037c070855705ce0a5400a871101b60ce41e2817d0f3a071412981810c92223c4098c3710be15e436d85450c0602041f8814d01ee032c3a08275185e0fa425281370982) (ReplayFast.packedGroup 6 0x2f3c2cf84bd10761b6c130818903c61a2c23186a10f5614e43d240dd80b602bc3da85570f6216fc3d483e50f4e0fa4399809d07ae035c3bb82030a8219240e1837d0f4a1a84344868d0d820eb442f844d0db5035e585805b0aae192405787b501ae14ec42f88450db5035e2a581c716d6192442f86db108a0a54221409981ba2c2c02d80dd0132032c09c80a881970cf43d580b107061e9414f838b0f4502a63bb833d0f5602c437c80a90f4a0a7c3d183730f4e10dc37540a9867a1eac297837f0ab61e8c23f87488133037417382db002a03d41bd816702d223d41e9808f01520264288840f15bd02a616d837b05ce0f4c05781df0fb61cac3c583bb0112057204cc28302ce00541bd816902c223d410d854900220dbc05481fb030608dc0658b0b0131032e00a837b011e1bdc3c88715010a0eec4d64099802a023c17380d701321cbc37a87130ef6032c0428a808133071400a808f027605f40ae83bb0dfa1cdc3e6820101322a0c12e811882bb2564497413b838a1c6c38786f10e3a0974100809907c604662a38abe81eb13dc07a411785ce0b6c08583d081eb037417382db048e09041e88a99138a02c42ab8a2d0a5a045c2e1872501ea1fec0508212822f1fbc38f81d10fd602842508a0281f30b9c170812518bd038e40885c30fe903762ab80e30b7e02bc02d81170f6a1ea406e840f15fd02ce2a0820d0166186c34385010c7903762ab80e30b7e016c08b87a9015e1ed4324854102720a5c3c681c501ba21ec287815f098212f43d386f910761b6c04d820d04b606245c781e281bb016c08b878d0aae038c2df87a902721ccc06e81650df2026410685630a8203e430d80b281f3026412e81c5015e016c3da85570c9218f408c84c1097a20ec53f86da81bb005417380dd00b61ccc3c685630aae16fc3d48717044e032c325864d0c5603e41dd87a50d3609740e280af00b61ed42ab8649013206c436b41178aae038c2df81170276091c38f413b815e155c14a81670e561a0427a84bd0e46118c2208720822f08dc2ab80e30b7e16f405781170f2a1e6c3d0816102d21cc437b820d02621d7c27a84bd0f3209043ba81c3010629fc3198a82826309ac47a8169002213040da818d0079045e00a80df05ce036c2ab82e9002e0694120811713d625c42e4411781be155c07185bd027202bc14a8299002a05840b4808d026204ec0658a05022e192c32687070dea18dc315859f0406207407c850502fa0ec41a8413b82c21cfc260840f0be1045e2b182950532032c50280990c9a045c31583d701f217c449483b10776130428283510fa904c63c587450e1a020c12e850681ef032c028890d01ce2662071c05b0f62090402d87b10f0e04ec07180f70e122a0c04182470e4d03de3f8805b0f6204e417382db002a05740b1874101ae1c9c1e883b7046e1e7412e80cb127a020407b40e380b61ec4319864701c61c240ae81630e821c9c50282370f39038e0578815052e038c04c809b0e82143c3f240e38c7218043c38201027202ca057c05b0aae163405789eb01c62a6c0c085a90f62076c3c38131027704e40b0816902ce1d0438489d90e4d04c611b85570b521e1c2af854305d20b9c00b80150f3a097c123872701b604c43ac821712fa0692098c1eb0a4a070c0ff81870ede0614098828d04d21d0411380cb0c96115431b85fd0276297404e87090fae0dac3f241318386079c10c87090106207431989af026218f20c3c1ff0386099c25f897d100e08640c387090106207431986470c7a089c098c09b0e821f941f3813083b702bc02d8557030216a43d8858d13d60ba400b820f03b625f411a81a483b7155c2d482e7002a04e40b0816902ce1d0406b87090e4e02640ed82350f39076e2af82270196045c32683e10c561f9407c83bb06ca1f5a0eac01106fa00fa0c0c18100b61ecc2ab80af0b1a038c54d89eb03e607540ed41f383022024057881308e21d6a0edc05b17861eca0eac2e905c207540c684cb09e907560f981e9002222a401e4181815e204c2ab858d13d60a6c0088297163a1d6c24388210f89038e2d885ab102502be2c6855701c602bc0c0837b03fa077c0ed878901620a5c1b7838507121f9c3e2870b053e08043ff8b0d03aa20220efc1c703bd076e2ab85ab015e06041bd81fd01620a5c3c2836f070a0e243f187c10e0e076c1008b0d03aa20120fec7d90b561f520c0c1810b5616b43f74181901e16dc3f940af8b1a155c17382db05c200540c080af07160e141bf870b06e61fcc58587d907961f9c1f7878901220f6c04d808704021a84500868d080e1b42057c33d030202bc3e24181867a22d4071858d0aae16b40c087eb03be0e2419e8781070a0dec3e8870304021ef41b787df03fa21440eac2b10af506062af85570b5a150c058852103aa0e2c1c2837f0e020dcc58587cf0fba06043bf41d58aae16b4071801103aa21d43e783830a5e065e0cb804283fb00445a841d58abe155c2d6854301620a7c0ea87ba83bf152417482e70a622dac11a857283ab02c414f852107122c2c1b786fb0ef21ee40c0c331038610dc2168c2103a9038e2c6805b0162155c223837b0f4a038619e83850f560a7c3d1405b8162155c13b805b0b1a16bc223867f070a0dec19e87c50fb20a7c3ff405b84ee038402d80e3030218b20c7c649030e)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc3d341eb8122169c12c81510e12082428d85530d961b9c0f58bea83e702442d3819b10aa1ec437c87a50a3607d404080870eee2bd442241338122169c0f981330f621be42cd87a48267096409981f917c61c22099c0910b4e1f5c37e8209026507e619882590122169c103809b04ca186c31186e70d0e1b545f583571866113c40341f38122169c37f87e50f4e081c157409783da0a5414b81dd00760744018858d01220a6c58e88b505d20b9c16d829905c217d40ed837f0aaa0dcc1e5851707de15cc0f980970fba1f341d9887d000628ca04bc1db0abe02442d383db0f521fb4380820704ca186c373809703461d9a0f9c29508ee000c51a41dd83ba07b60f681f9033d07760ee81eb895a13c20eec011007e00c40e888b505360a5c58e81eb0f46096404885a717d61634174801105c208740f981dd00b2132c0ffc9c314fa07f6030896883bb1bb432c80910b4e22d420f8735028607720f9c1b717ea1d8a0f5c295002200fc0f182c5058e077c53280c50f5a28c40a181b70e7a107c3b541e380220a5c01f82e103c60b240628a711472018c5b389ca83c70a5414b8a8914c601bc0628a2e83bf004401f8295058a0b1c2278a65152203144cb8a3100c6271a0e9c21717e90746018858d052e085c14d8b1d05d20b845fa84cb09e1025e25a8262806302442d3819b05320a5c01885eb0bde177440a87f510b207440ef803b0e1a08340e986d30c021a7c1108265012e1fa41b383630fb60f5c1d9840a83bf11bc3e541d1833621640a981d10e1900c6048829b052e2c740cd803103be17542ed81db0076078c42a87b108de1e8a0f1c1570fda1fc423787ba83bf066c3da885902ae05443fa870d0bd220540e8c46f00761f2a018c03101220a6c14b8b1d03a21ed40ef81e303d607a60f488a283d7024420c8c790be907a651180611285078e45a81e31146019c0f3c05f1291078e17482e705360a6420c85f5034615242aa867083bf066c42c82e900220b843b984cb036e078c3e5803f10620b240ef41e38ee602442d3803b0e1a081c0f08a97102a195c1b9861f04ca1fa20e8c0910b4e17542ed857f03a200ec0f187b10df21ea428d820d0aa61b4c300826517e61e9c0d5873283c702442d381e10fe21dbc38481b704aa081c13f86570c3e09945f987e503561d020f0c0910b4e082428d85530daa196454b82af0de507462bf80910bb6175414d8297163a004401f80910b4e07440f088070f5a1dac3f68209152e2c4c0e941e183c211bc3d841e188de1fc43b78329036e077e0628a2283a302442d387a30ec61f0c0db82550412146c13f8c530cad00c601882e10022303402c403183a20b8400880590062130427841db83b605440a987a883b71be40ab8700806300ec04885a70f6a1c340a88207006217a41b688150fd204ce28d813280631ed4170801100b200ec386820702a2066c42c8545031a241404888b505ce0b6c14d8299052e17d43fa8549043e0dfc2aa8373006207ec1e587db0a2e1fa404b852307660cc42ae822111da28ec30d844b0c090746170801100b2015c04885a7116a066c10b85eb0bde177414087f510b220543f4851b08de1f2c01d870d041a054c099c09b0265073e0c6893e836326dc16189ba8357016c14c8297014a0d8c20688f880b7016c04887b2832f02440578816831f02442d387030fa21eac3c0852302a2081c043827c830f00443e48040830b0a6c14a85190a42146c0c0c4450ff905f62508aa682d30a6c24041638bb60fc20afc5ad03c1057627784d882ab042c53741418a522972019c1ab006504ee16886d881f3103c07c411b863a114a08cc21b124500e618e8038812315d404840e981d2046a01bc489006d03d600d82a281c70be432140e185be0baa06bc2ff12fd02a618a82b2813b0be4253409985360a5c58e4091813a155c04880a913d602642e480d704322d0206bc09d0132155c04880a90b92035c4f540a98152279404e40d780220f7401e40a981ae155c2de809d015e0244054826b01321f1c14640d7813a155c0578091015209ac04c828d03d2085c14d829708da116c40340a9902a16f4408409181220e1443a80918132027410d8557015e024449180e28123027404c80af0aae0b9c16d82e1002a02a406b81cf01c21fd40a0838b06fe1c341b983cb0fb6024404383ef076627a42008a0081c300441ee804100221f2206bc09d043602645a080af16161e2a054c2c1013a026419e80af016202a419a829f04f20f7442f828e81530b0404e8099067a02bc05880a9070609e43e883dd10be1d3423387d28153027404c80af01520b0419e821b016214bc5a0827881530b0404e8011032d027602d809d01c21ea406586f901ae054c05440e1813a016c06ec37b0f4a0384058409d80b61ec42ab8099015e1ed406b87770a4a192410185bf0f52027406e86c310be055206ec36d08361e9c1d8838706f21be43d28087166620643418638813b016c2ab87b10b7e1ea406b8777040614940e180af0f6a0f5c1f283e90f4e1ccc04e80f50f1a158c06e86f902321b0c0ae86a10275057602d87b104061a2431a8b3302770de43d2411980b61ec40e1820301ea1e3404e85410aae046434683ad031e11bc42a4119813a02c4162835881eb027402d87b10a82155c32480af0f6a0a6c14c85710392) (ReplayFast.packedGroup 6 0x2fd401d40998132128404d40ad80760634108819e813f02cc05682110076256c01880510122087c2fd829500220b8448f80570006056c04f40ad8076063405640b38076063410b80ad852a247c00189030ad20a5400882e100ae000c091809f94d628dc547409b8f5606fc0c74099901a1f8c383878503a21f52040c081101a021e040880508c61fea040c6e508c211a43fe40518062203c14b829b0076021c261880900a202040df87b30136085c17082e9182e176408c85570dc62ef4272891e810f00ec02884ad032e205c2d381a30b221e7a040c051006200ec0c682e905360b8414b808108b61312040c297053600ec261880900620b841748051182e203c0c680811786016a040c8c105360a642ca85170aaa026a03dc003151d014601d829b052e2abc4048031101e014419e809a80a300ec14d8297155e20240188081101d00ee01882e905c200ec264805101660cf403d880f1012020623087fe80f70ba401880b3067a0b8401d84c900a201ec04380811022202c3b980ad10010206018803b05c20ba4264805101660cf403d8087052a020404c88050ff612d453684331509026601882e105d200ec264805101660cf403d8087010212cc54284df14f902063b6876b0ed212bc04f407b85d2065c17084c90bda01ec040876d0ece1dac3b484af065a05f2040c2e1002201640408805096a026203dc2e105d2132440887f500f61dca059c03b032e00c442385f2815b12c404fc4a11509026e2348812807700ec00b82e904dd018e03181e68077211c01d4099813229f44e9805f130d026604c89c300de0a24451409980ce07f2040c2e1002201640dc807b0fda12c40ff407b83720b9c16d832d14fa12c412383d10e460edc53b405185360a5c0c8403b80f60b8400880590062021c040809b007607a446080910a9600c414d829901661ebc048819b00a226fc4dd83ff0f52175c42a84690f61014604885a700a21ccc09a812f013e03240ed86f90bae05243d887170a3604cc06886cb0f1a191c2b1825b0dd100ee04d8031010e0204170801100b20a5c07b803b013226e40328a7081330a540d88065058a299201dc0f702a20b840088059007602b44dd403b85c2004402c82e900ca026426389c301f200ec3e084b10f7d03e638384b10e0903de170801100b207a2059c5970a2e1034613409b8062021c04082e10022016414b8761016628840a1815701f2026a059c7610062021c040807b01ee02cc0a1815701f31cb41f4876681ef0b840088059013602ce14a8a1f0eda024451182c3065a1d8c3b3803b0bae07843b7409b82a2050c3798c710e59021e43b81b703721eba040c03100f60244174829b002e0a6404085fb0aaa07240d240818832024203dc2e100220164018880f0ee2021c02d808101361dc440781b905d20b8404c84c700f6202204dc32d08321fca040c7b300b6169c018880f03720a5c4ce87430166288c195832d0f8a1fcc1b685d707d200ec3f38813026a1c2c04d847503ee02043ff8b03101102ce0a881570e1611943f940878ee200c440781b905c2004402c80870bbe1fcc19689bb051202be51180ad80ba2582043c7710062203c0dc82e105d2155c04c84c71012057403dc4b114f900c601881dd03c600c40ee80ad0fce02bc043881305360a5c58e88090136083403d805b0f66169c0a880810ee2130405983d7035502ce04d80810ee209cc14d82950b4a141421e84630ffd02060a8820d0a8a06240db8a970ca6195c27e86cf026501ee05580af03ba00c400a85dd07ba01ec1bc816302ce0584098840f0e521a1404787430ee22bfc07b879e80f702bc1ee813904d6085c01881dd015a1f9c0438813013602ac2a5829b052e2c7440488b500220e3c08b807b07ae03e45ed823703f615fc3cf81830ee2096c059407b8bba083404d8545052a0a6449485f115fe1414260879f06a21dc40e2825b0102062455e807a810f0e141bf838b0baa1fcc3ec870b00b62c2c51681530f121414043892907ae1872057c031015a1f9c0ee88b505360a6440b80af0b4e077c3d9825903d6204c2a4838506fe0e2c2aa87f30fb21c2c28b83db0136157435086770b2507ae3d98817015e169c2a882090bea0de41c387d90e1630cc04d81511621077e0188817015e02b43f381dd0bde17ac3f9881303be078e01d870a83bf0f6c05785a702a608340d5c2650136186c31186870daa0d5427d8132815b0774018837506e60db41b3870b10261fcc3ec815303be1e240d589eb0aae30cc2fa86d30c0202b404282430e5106ae01881dd06ea1c2c1b98813041a0d9c3ec836d0fe6078c2d385dd186606ac3698c450e85078e01881dd06e60db41ba870b06ce1f643f9815303be1e2414b805b0a1e0f74121816c83bf204c28e820d010e12520eec0310f8a0a6c14b8b1d101222d40ee87f30652078c15887e70a9e077a0f1c297120e078a0eec0310f8a0a6c14b8b1d1012004401f838908de204a0e8c08703e9029614c8297014a0d8a09bc81507b61fc2099c20d0aa5025e292851b0f0d00c6048829b116a0ba4173829905c200c42c681d103ba00ec0f68097083217d40b98175043e15541b9851707de15cc13680d1026607dc0cf413380220b841a18137031a016204bc29703ba00ec0e8803101220a6c58e80970bd20db41bc813303d6)) (q (ReplayFast.packedGroup 6 0x103c2ce84bd0111004604280111686005402d803b011a155c0428031002e1f5c2da87db156617440b180870e6e1d940488390802f07540424015866a016c04680b10aae021401e8081071220fc00a82790b6a1f0c14f87fc802b00f4018808501020e2402d803b116a005c00880151566174442485190a6e024c3e187350ec604fc3bc820904ae06dc0b2813d1109024e042803b02c600c42e88ab3066a02340588081107e016c14f814b0ed20246062899c810f0234042803105320a5c2b38b268103190401ec05b010a0e141b68387007a081c1048708807b016c01d808d0aae0214018803d010214cc04387fd0e061f7c0e181510b6a051c400861b1566174439d876910be29fc3fb408180b602342ab829b052a02042da8180810f14cc29b8780810322d4018884902d2200201ec05b116a02342ab80310536004414b803d163a021c04085b508c6202c29f8782810f0234058843700b6024423187e5010e1c22048c05b0fc21c14043c1510dd50206018824d0f0d016e02d808d010a0374018829b052a08ac3d888450f5611f442a403b80b602043d7803101220204406803b011a155c02d85b5102221240f281f11182067c043403b85360a5c28485330076025a040c091011a155c02d803105360a5c275866b1182212404b8533163a0202048c891010902360468449010a00c42f185e705360a541158080811b021401885d30bc6179c0468091100d023604280310ba6179c046809110090236018829b052a11d4241822b10a10216046805b010a00c414d8299016a2a7a046c0850062161c2ab40898fae1f4c23187d0810b02141278030810b00c40428585011a016c04481db02ea232c0188849010a0a6c14c80930e56160417382e10a9e2d5c47883db0e39024e042805b0112076c0ba88cb0062024c477894b08621152049c29b05321602046c0a5010b016c04481db02ea232c01882e705360a6400a8557016a02143d4871f011a0344424851702b215ac2f080db0ea211540dd8b48811b00c429a852b0a6e0322042c55700b602240ba81db00620054042808d011e024c2958537019610aa049c5bb00b602d446580311092028439587db078e024a050c2e905b60a6c14c82e1038e212428b823106ba1caa046c557011200c414a8299002a14d41a880d116160232042c55700b602240ba81db00620a5414c8015014202141a8808d038e2124585842a810b1be438b8015011e1e941da808513d1028602d87170062005429a8537178218fc3d28093876a27a2044c05b0062005405085350b0a14ac29b85570856024c06480cb0e2e1e943bb814f076a022406289e88197005404985270b9a17443eb87270f0e1dbc1da8089036e27ca064c05b085600c43d4871f0f9e1fc43bf814d0412172c0a087ef0c6a174432a8767036e18ea050c0a1014a155c05880d107060e2c3e787bb053e1fac63b8186814b00c414d8295053222d42c0854d0a921fb43f88463087a1faa050c03105360a6405280a100b600c42ab80c900b6032a052c03102ae02942ab80b10b7603441c1838b01f2212416b40f9818a232a068c05b006203261e4842a816b15242a5842a814b00c414d8299014322d42c080c512490266001896e812f0a6c14c809908f61534048853315ed024614d82970122115a02dc2490061014645b88d1117e018447e4031802200c40288041007a016c2d380a5070e0e041c58375012e1d3c3a887590e9a04bc2fa885f01f21d5204bc0310022010401e838b07020e1c02d8051012e17d442f80a10fae11c43e940a180a200c4008803d00820e1c1c5805b012e17d442f80c507020b9c16d8413014a02d409183b3014211c43d640b5812e00c4008803d018a01041c5838100b60b9c16d8413070e02943f887b1076602860dd8118812f00c4008803d00820dd41c58387014a016c2d380510bba090404b80a1022e0b9c17083ef0416154c36586cd0c8e1ad405a81310efa057c3c540b585ce0b841f787dd0fea02d439c884101922fbc1dc879501a21c7a098ca45141204c43c982390e3904c63438c5702be1d143d0872b01a22102050c031002200f4020838705ce0b841ba805b00a217741f78241018a0e2c1c082db082602942d387cf0f9a1f5c3ed877b07b6147c36586e7187e1e4411c898b01421c6a097c5dd04821d743a3815f0d96147a091c0510062004401e8041070e0e2c02d85f510be11c43f6411982ae289208bc031002200f4020838705ce0b841ba83ef018a0e2c1c0805b05b6104c05287f10fca0ecc09b898a814b00c4008803d00820e1c0188011007a03143f980a50f66055c018875b0376016c008803d00820b9c16d8295143e0e0420980c10fb2289419b89e0814b1fcc02d85a700a217742f588171026029412087890a3e1b2c3738c3f046e1e7a02dc031002200f4028805b032e08640628b4081f30a543ac846308821d4a052c3d707be0f6c3a180a50fcd03de4eb8a6a8167000c4ae40ad80c226c204fc4d112d1026e00f8ba480a30144018883f08f502662368755100a120c403409185d200441708015052e29d421284c4810f021c3ab81bb0f5d021e0de81bf0e910146018818680772c7404340318062074c01d40318076063424f8051012200c42fd809f030a02b42d382950022026c10e803f08820db41bc80988137) (ReplayFast.packedGroup 6 0xc3c02888b5008e01e44da843901c605a44e980bd005600b40078003035e2e1c30a80c301f62d1a0a9c133001a0e84035896f15162a4c544804712d6017452a801d027e181c5a68c3d13ea03ac5098289023a263209fc3970ce62d7c5484133801a04ca03cc05f136a273421c816916c2222c160819b02fe026c0bb80eb00f2269a099c0d50006064206ac8e712d500de2198168801b00dc06a800d0086054a01bc0d5006d00d601786dd02360d6c01a40d5801a03540a980d5001a04b636480b081ab003403688fb01aa042614e806702650356035800d11f62eac16883f709ce058c0c7841901770b1c43c405b882e042c1448031176a30b2006c00d130a016c172406385b20b2a02dc00d008723ec48f40378d92247a01ac581006d0036270800c8063105c2c38030801b018c35e800c80230c0417e8980801b0b44006849b00c6031447d805b03aa13b41a08011034e00d428a817b084e028c02181c9005a298422e81af0175028e4d48c38806b0b442768035008610bc09f40359352067c0f88179031a08bc5d3401186d20d8c01580a2801b0b4424d805b00c62e4c084830311f60d340ea82d108460d0400881a70a2a0a9c06284ed001a127419381af006a30542ac8196806b31dc24f8c79051207dc086812d034a00d4591400d8842145406283af045a2dbc63c8043001a00b406a80bb037206d202dc0630d7a016a097c12f1301076e0be892c80b72cbc1688063018a23ec0ea838d072a016c21f8513084600420eac419032d072621a8c2a8293020c42b406382921b24031414980c60b44480819912020724168806b0292074e15581c785b2070a0a4c303069a2de427084290c8a071c17e81488393018c16882a905b224040e141c7930228fc4ff8aa101da16220e1c92516cd052624880c702921aa40e180f30cdd052624880c70d521acc30781c3029230f20e1c97b089e200c6314199924a265a097c05f1399004e009819880d7070c097806b012201844b2406b838604bc4b2806b11f601844df412f838601b403381c90386071c033806d025d07461b2836b104507264b980031239071e0e181c700de11da0e3c0030386071c0378a34838f070c364815280d701ac51341c38386072453c41c3930629e40e188fb038d07265468003139e017c4c141c79482260c0348a7880d701ac037896480e301c41a241c581e603ac4f78a0d18fe0de45a5409d81e62d34569809c8387017c4e740ad815a25420aec2c902ba029a0dfc39901ad060e4348183037e17342dd88b2837f060c43488710b6621ba0dec8e9107a23944b741bb80be274a040c2e3010106e61718990813b0bdc04e415785e2055a031c06316f504a62738a06812704a404940a785de029a031c06700c5016e168805a8367012418c41ab85fe2932051c39308d6028c04240bb8176156460a41a7818a0e4a0ccc333002300441b141978b1e262205ac0b5032e06643fc8a40816b02d44668a46833310041fc8a3e832f102420283fd1491065654583f91519064635e80ae831f13e4033806d1241062e1a780948247048c27c40af815e02c605888b100de276a0c4cc7d17ce0fb453a418784ea09c426441439302050c4c141858b3210442fc418390d22b8c44f85b510cd02d641380b4830301ac00b40af815e2dec49a417d80be267a0b4c9cd0c5e267a0b3c911122a24744908025086e0bbc1648c73061105961668ba1165200e4562416382c62dd4538416382c6245c033895e82c701b401d416181fa057e0628c0482bb2d14184415b941625ba05cc1250171056621b809b85f6026a0abc40309d20cba074c2f1058603a20a9c06f002d028617782c30afa0284144840309f102be03180ae82a306b45ad414f80be29e45e28a0e829b24b402f89f082970cdc4cf4149803a006c4f6414795c2283a0a1c3f913110506585839080f301e400c413f890a116209ec337058a0bdc6038ba881830d340608094826f15642fc4085810a109209ac5510be904ce48d8303122904c61e78a18825f23ec48e412d847a1ae2091c3fd14d104660d3823a822f0c841d4849701b9027e273809e81730d7c05c40d1864230645ab40cb8642305c1d380dc8193012c56540a785922eb200bc017128e01b45104017819622c400b8325019222e405388e300520b445ac40a780da032a00bc0cb1162032c064829301a224940368a2b092200a417a804711720c0c1688b35144a2d644f082d9064603cc1548a2711020cd400b40118022029a086c011031503e60088b6881bb0044176401980220062068c0cb00da28a2065c0b10196032445d88b90365032e4a1894d129e2504052c49109ce0b1c22780a5086a0674351848a81030fac04040c980ba021a05ac405149502c6458894300ce243a052c2f309be2ada050c2c30d25027619b83be812f009444b4093822204b45ce8454812329a4046c003137d0226126810c80bb0174044806d00be28c400189aa811301745118a53143d017602e806b00d226ec0018a64810f25244a2894300ce000c4874085802206540cc8018810300442b7856d0b41016e296834b055900f652f85fa807701844dc4031851217ea00bc397176e2e3200acbd515ba0272008c05b007622d40468557010a00c400a8011070a0de43eb85b50fb62acc2e8816310921cdc3b28533133a))) (q (q (ReplayFast.packedGroup 6 0x9c02f892d004625ec000896f011201dc49d80730216103c06280a10aea02dc19a8347067e05b4088800a8143042c49684e5013b031405d408989ca26042bc8981125a103c0628089127613fc1cc813c8113048407e808302dd02062bc808280ef103c062812101fd009e062808900462b8400083a100920c1402f893b12de26044bd8399052215e4189808117c2261a011c04f123e01dc05080c50002139404e814d00be24ec4b78981130625ec0398415021604540ba80830aea02dc19a8347067e002e01188c9118a1afc01382910092049c4aa8bd50cba184400581191839027600084e5074201dc05080fd019215d404e805f12de26044bd8023082a0e9430480d3016e044416f833502b60a8432e8611045a135411440c981fa031404e805f1302105405dc1750107092441488370106090442e4077814200042d3807700be260203bc0c500ed0286027891f000202842bc83b1009e05344b5805f0046056c25540a180020284272805f13090286027891f009e031400080a101be25ac02f89830af2255421c84a30d5e0b0419a8b968143013c4b5805f13061adc21c8954813b017c496405b8af2110402d88ad106a2094124823f049a21b4430885b04a6088c0418c410c95016e1d88433032a2a344b789f5072e035a028c4390d5d00060068bbf123e016c064809d001a2efc0008b3100a213e420888c1018a0c6c0b180bb0142257205dcbbf1226009c186841100460b0c614865d0cd2193c15b82b5051625a202dc00d177e027402884f908222304062805b01430b443318baf172a04340158615050a04ac5c385590d8e26a202dc00d177e032404e831b02c6031459884f9082225ac068800100c200345df84f91346028402d89bc813b00345df891f001a2efc0288001031e019c03688cf09ce038c062831b05a2198c5d78917172a043401582c7050a18544318111036e067c05d809c81c700040068bbf031e003400080e3177e01b402d89a081c700040068bbf031e003418d800101922efc036806712d6242c0b18023079e0a24074890c81a304841cd40cb850e0a0c0fd40c1881e04ec58580c0819300040068bbf031e02fe1448411017d02e607980eb028e27c204dc28908220484043c0fd02e1014e219809a8003014c00084f900b629da000c0530172003418d8bbf0002261448c897b1302261c0d4830302b60c42000c0530172003418d8bbf0376247c02f89cd13960c0c00089c680a700345df808701720034207831b018a2efc0af805314f629f453889bb05fa0a4c08383cf051227c45078399036618a46088b9c80a7057c05c800d081e0c6c0628bbf020e0f3c14480cb130a24644bd898712760bf42488027062606a414980c90c26304402940cb82fa06ec5a6891f0c1a1a74358860705fe011c25485750bee163425d89cb134e0e6433940b9801a2efc05c8086817715640c240b9851202e4127886a8173126420780d106420c6c2cc88bd0512131453a8b23030a116c09285590a2a06b2040c0c5020e020404fc1d90315020608381cd064203e408b84990172103c06880cb02f606bc04081a3035a0a1c0eb8b2304a20fac09b858a81030c8407c8499081e2dbc45e84c9046e0204591409d909e073c41c4087832e13e2035c30b01ce2cc201ac2f500c22cc44de89a3059215f2018c14b13990036006803114f6259c353800d006203dc4b388fb138100c6006806b01c600c401a894307fe22fc46080b100062574364895f016200a41688baf0386265c02080ab05b2027c15582a9155a0df449981d1113a0ac444a40358062038c00688c100ba02bc0c0831f059a070a018c06b01c6003427c80bb17560274460895d0006244c024802f117e0a2420c82cf006a027c4b48491029e30b401880870571053e4ae829112c60b2442940bb80d6003427c80e3013a02ec60189628177038c035800d09f202744af83f7029e02ec4ae414f8006244c02483bd02662cc204ec05b0d7a027447d806102c626f41fb80bb88320b4426f80ba813b053c1a988e700c225ac4de8b31072e0fdc04e414f80c204cc14482f3083203140af817301fa04440a7800313de1b7c506414f92d6058c4de81b1166218944d14133817a041c60240e3801a01ac071896100ba0c0c53b82d1072e02bc3648a7114462584180804711fa23040e1899705b229f41548673066a1a3c48440bf817e041c0ba40e3801a258427c80e30512106406288fb175e198c0af8173005a03f45a3819e81c7299400189bb0187057c180810701fa053c4f8408785b20b8c0aa400d801a038c609813301c6030c006806f00da021c02d897882030404116821504a104ce00680e300d6030c5498133138e054c02e896e82a70e844b7841702160a24574817113ea044408e86df142504ce027800d12d6038e07180030162038c06180031806063a070cb2317ce07bc07081868113134c1a4808881c7038c07dc003015d038e001819700b6030e00680c31826000c48f80c3818604cc00680e300da25b44b5895316be02944bb40e38186139c0358133000601b4033816310960b0c08f867b0cbe319448840c3826600340a980c31302255400180af131211040ad84e1083210e443f889b094615d41d98289142e224a061c153000604cc006806b00ba017c4ea80798006017c4e6839702c6) (ReplayFast.packedGroup 6 0x54007801700de006400788b90026244c168819880330194007812d002d0056007812d0301004e009800f0066004c01482d1158d004e0098015001e005a00ac139015d004e1668ba1002621cc15e8062802700bc1668992801f004c000c00b05a2000445a84f709e2166420880c509da0a2400a800f005a00ac0d781fb0ab217d4127815e802b002c168800109ee13c424d80c508222a1c00a80a313522fd4452401580160b4400084f70136009c03f84f109360c6c042801903422292009c00b05a2000427b88fb08320314144815f02e6009407e8b4680170054005801312ba00dc00f8013000213dc005828912c60b2409989271036058449b401f80162584009c96b006e004c00f800109ee002c266828900c20b244d889bd014e198433e811f137e0f3c05f80348027002c009800109ee30b419a82890216105c528843709e200c4574806a8027002c00084f7007229c400984f1000100e600589bb14ee0b1453d80530172030a005c00b006f0004085815f09ed00c61d28499045a08a42c38101169d002e00580158cf20002005c98f00160054013800b00da242c033806d000213341648ba90cc219f408f891d09ee13c41f9890d0512206a013c107017a000460284f6804b00fc022802d033d002e000800b0b4e13da011c2c5012d002e00084f116be263c005840f063600042668023131226144aa85990866056c2518acf033a15d433285ff051204d4246402380160c6c00084f707e6058c02f89cd136a269c16280eb02b1002e35e800a802722d401782cf0dba153c1b08039050a10641ad831d0576046c0628581007a156461d400b832e03140de8001099a1064005898512f6056c4b78955086623dc2518acf033a2f4424785750cca05dc2ff8289091a15445a783d88017247c4c7805f00f2273a000c0010086002a000c00b0606002c5d58013004a002c47d80ad004a009c4af8013004a00040118962804f002c47d80010026009401d8061137a008e18382c70045004e005800109ba0c0c000800b004a25840098a77059a00bc0b28b6114fa27c424880f48027002c181800109ba002c012800114ee15e44b08a510b4e004c21a89f105a62ae45a64025801603145d0800109ca00c400588fb004a04242bc82d111f6031400085a70026242c0b182c7004d00c60368024804f207c446824f049a0524417402580160c0c47d812f001603145d0800109ca002c1818579002223ec012802707ea103c01880df01fa286c06b83c1123224ec4c1868f00e61882018c40f001603145d7802d05a22e5433180010b4e23ec041816b033e08445a3822d0466094406d8c3105ba0aa2013c00b018a2ebc01686630002169c168819f15b6087c4d482870a1e060a012c0010b4e002c47d81db00270b44062834d020e023c04a80c100260502011c4350049002e011800b01ed009627185790d56055a005c023004a2574005800109c6169c03089b7177e02440918a4f088210d444d841514ce071435b40258046009c4a88439004a002c0018913061a000427182f308820b24614815d10fe19743308965059e1844334867d081e257c0ab83d517ca258c224896907460c8424c80dd09722292013c0230006002c00080611362007c27182f30592057402984a3011a15e409889bd048a266a011c023001625d44eb80238016009c0118067122a00a44a98b5d01aa25dc052896c804f1af406280230006002c0008a0b05e613bc2d384330882019c0b1891102ce04a4632840f091e1994318889b033a128c5648177024e06942e381c0804701b4005401580da2682005c00b14f6000426e800b14f629940018015000225844f8802314ee105408580c5003e0be447e88c10b4e10cc3048175050e020c2ba80b7066a01ac15283a500fa0484637866501960b6416f86b101b229f40c98a7515fe0542011c4dd066e0be40798579169a03d430582d50a190056005800114ca29ec26e8015048a29da00ac107017a15e4528843909460b4c16086ad172a198402a808e8017002c00a807b13a10056005802300020e84013810b048a005420a80c500062efc5ee89f514262a344578608802b139412289c7006215d405b8335002a12dc219830a802b02dc19a810b082a03141d28c6f05be26d403e88d511a6005424889d302ea08b414381ad045100c64cf810b082a0272013c00b0046000427283a1060a00c435e80268063000401b803100062efc0ca8a8b13ea284c2bc81be8063271c4e6899f134e12dc018857907320f0c5a64037818a000407e803700062a2c4fa80810d4900de01b89c6804f00042728047018a041c04f80270092000c5df8a8b14262a24546857901d604fc33340498b4e271c4e689a7003e15e407582bf16a620dc1fc84910b16273c08b89d2804f2b844ca8b4b138e27344e7833500a226d2011c0991231002e027891f00160c6c024804f018a00041d084e50046017c46288c912de260c1488317004e1054085805b12760e7403b8575016e0cfc044898703521244038408982161054167831b005e0c7436e811b007203841b080ca80ef0c6c00084e5059e00bc062898312760e7449688c517c2020c4c3816f063a1b7424c8b47030e062202dc2cf018a2e540824027930625bc49684e50b4e04e40a189810d2e24ec07e805a80470d4c005c04f123e)) (q (ReplayFast.packedGroup 5 0xf600c800f0835004e00a8027002500b600c8001005900ee00c80470af2017200cc019060601e201bc01900f100d601a841f006d00e61d8806a800f005c003401389b6004a01bc015007d00d600a80408063005c01c402f80060142009c0030025007e001805a802f003c00c804f003d00260048016805b01dc00b402b8126005a014cbd7002d009e5ae8016804b321400b40238cb6005a010c059002d00761928016802b00a400b401180ae005a005c11d002d002608e8086800f01b407380311359001600780b4800700140018bcd002d000e0038069000e005c09c8027006a0024001807a8013007401e833501e20bfc6438908800f00f409c80450032007c1a68067060601ec01182d100ca005c00a8061066a01740058b190d2a1ac4037842903a50016002807b002e04e4001c3030006007a002c0670272001c0308015004a0014022831b005a002c0048011003d00260328017064604e40154005800e0154012801700e20ec401e8335005200140de834d007601cc55880210c4e185c04580ab175d00161fd811300ce018418a804b004a017c031803d066a04e458c8bcb0d1e1a44002800900e601d455d8675156a1984054803b019e0e7c249834d0aca007c32582a508761942003c069002e04e4460802f006e00d4191800700570b440e140078272007c01b8035063600ac01382ff00ce00f419a804917620b14003865d03562aec0a280cc806f005c17f8067007a0cd409c8bcb000e01cc01b834d003e239c024802a80cf005c09c800300ce007c1688103132d013e1a6803c803f007c03f804e80f301e4027403d810201f40078019007901e6007803d80f200f2040c01700fa000c027407f80d200f2035c0f300d501f600b81cb001e0b440e382a88047008c077803a80f7003c01988ab008d01260248ba3004d0036278800c806303cc075803080f301a400f4077847a0eac087407181ca03c402a400b87620bfc005805c80df0bf4063402381da01aa008c4d70045002e005801080db002c27f406b801619ba033c00b1201019600588c480c7002c46140618016261a02fc00b118d0176005898480b7002c4a44055801624ea029c00b11d501460058a42809f002c5324049801629f2023c00b1301011600589828087002c520403d801628c201dc00b125900e600589e6806f002c4f84035801629e2019c00b147d00c600589dc805f002c507402d801625ea015c00b14e1009e0058a50804b002c4aa401f801625ba00ac00b12c1004e005800f1445002e00a800b0026017200cc003002f003c0574015801603ec0098945002602c403780b28017002c009c00f025a) (ReplayFast.packedGroup 3 0x3000a000402d8019000a000400b8015000600cc01882ff0072006c003804c800b00140068037002a007445a80210022000c00782d100a600d2003c60700522aec01540058032000c00a80170b4e001401e8001005a0022002c017000e00b400780190b4e00140018043003e00c4019839701ae15e401740078032000c00a8007000200260118029003e00c4019845502221b12003c5a7000a00542d38007004e13ca003c0190026000c00a80171066001c0048249046e228401d803f004a002c1718010800b006400240098032000c00b80070012007c01fc0390065)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18436 : (runProg 6 (evenMask 217) (s18436,get4 s18436 0) p18436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h85 h86 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u85 Z1123 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1126 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1129 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1130 85) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1397 27),Z7278,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2445,Z3337⟩,⟨⟨Z459,Z5776,Z459,Z459⟩,⟨(R Z1632 u30 30),(R (R Z7679 u88 88) u118 118),(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u52 Z2664 52),Z3708⟩,⟨⟨(R u94 Z703 94),(R Z6538 u104 104),(R u94 Z703 94),(R u94 Z703 94)⟩,(R u37 Z1915 37),(R u57 Z2928 57),Z4096⟩,⟨⟨(R Z909 u22 22),(R (R Z7010 u70 70) u104 104),(R Z909 u22 22),(R Z909 u22 22)⟩,(R u108 Z2264 108),(R u94 Z3188 94),Z4448⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5020,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1430 91),(R Z7425 u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2516 121),Z3437⟩,⟨⟨(R u91 Z550 91),Z5848,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1734,(R Z7806 u104 104),Z1734,Z1734⟩,Z2764,Z3763⟩,⟨⟨Z754,(R Z6900 u70 70),Z754,Z754⟩,(R u101 Z1998 101),(R u57 Z2951 57),Z4168⟩,⟨⟨(R u86 (R u85 Z1069 85) 86),Z7047,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,(R u37 Z2296 37),Z3260,Z4512⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z5377,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z7463 u104 104),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R (R (R Z2590 u82 82) u116 116) u118 118),Z3575⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z6062 u70 70),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,Z1818,Z2841,Z3835⟩,⟨⟨Z784,(R (R Z6932 u70 70) u82 82),Z784,Z784⟩,(R u108 Z2145 108),(R u57 (R u27 Z3003 27) 57),Z4244⟩,⟨⟨(R Z1223 u22 22),(R (R Z7115 u88 88) u118 118),(R Z1223 u22 22),(R Z1223 u22 22)⟩,Z2353,Z3277,Z4576⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5694,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1570 27),(R (R Z7545 u82 82) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2648 52),Z3635⟩,⟨⟨Z672,(R Z6302 u88 88),Z672,Z672⟩,(R u101 Z1894 101),(R u52 Z2872 52),Z3876⟩,⟨⟨Z813,(R (R (R Z6974 u70 70) u88 88) u104 104),Z813,Z813⟩,(R u108 Z2205 108),(R u57 Z3110 57),Z4380⟩,⟨⟨(R u27 Z1372 27),(R Z7190 u88 88),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2401,Z3301,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4704,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1401 27),(R Z7299 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2455,Z3375⟩,⟨⟨Z478,Z5782,Z478,Z478⟩,⟨(R u94 Z1648 94),(R Z7733 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u52 Z2668 52),Z3718⟩,⟨⟨Z710,(R (R Z6618 u104 104) u118 118),Z710,Z710⟩,(R u37 Z1960 37),(R u121 Z2934 121),Z4112⟩,⟨⟨(R u27 Z954 27),(R (R Z7015 u70 70) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2268 108),(R u94 Z3203 94),Z4464⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5052,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z7431 u88 88) u118 118),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2541,Z3449⟩,⟨⟨Z560,Z5854,Z560,Z560⟩,⟨(R Z1760 u66 66),(R Z7817 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z2777 u22 22),Z3810⟩,⟨⟨Z759,(R Z6907 u70 70),Z759,Z759⟩,(R u8 Z2029 8),(R u57 Z2956 57),Z4184⟩,⟨⟨Z1158,(R Z7070 u88 88),Z1158,Z1158⟩,(R u101 Z2316 101),Z3265,Z4528⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5404,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z7474,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2594,Z3591⟩,⟨⟨Z618,(R (R Z6072 u70 70) u104 104),Z618,Z618⟩,(R u52 Z1830 52),Z2856,Z3854⟩,⟨⟨(R u8 Z788 8),(R (R Z6938 u70 70) u104 104),(R u8 Z788 8),(R u8 Z788 8)⟩,(R u108 Z2156 108),(R u121 (R u91 Z3029 91) 121),Z4272⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7131,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2371,Z3281,Z4587⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5735,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1585 91),(R Z7647 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2652 52),Z3642⟩,⟨⟨Z678,(R Z6318 u104 104),Z678,Z678⟩,(R u101 Z1899 101),(R u52 Z2876 52),Z3881⟩,⟨⟨Z822,(R (R Z6980 u70 70) u88 88),Z822,Z822⟩,(R u108 Z2252 108),(R u121 Z3136 121),Z4400⟩,⟨⟨(R u91 Z1380 91),Z7196,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2418,Z3307,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4720,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1422 91),(R Z7337 u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2471,Z3382⟩,⟨⟨(R Z509 u66 66),Z5788,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7746 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2703 37),Z3745⟩,⟨⟨Z724,(R (R Z6887 u70 70) u82 82),Z724,Z724⟩,(R u37 Z1970 37),(R u121 Z2941 121),Z4136⟩,⟨⟨(R u91 Z971 91),(R Z7029 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2273 108),Z3233,Z4480⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5156,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 Z1483 94),(R Z7445 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2548,Z3550⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5863,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,Z1773,Z2813,Z3816⟩,⟨⟨Z773,(R (R Z6914 u70 70) u118 118),Z773,Z773⟩,(R u57 Z2067 57),(R u121 Z2976 121),Z4208⟩,⟨⟨(R u85 Z1190 85),(R (R Z7083 u82 82) u88 88),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2329,Z3269,Z4544⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5550,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u94 Z1549 94),(R (R (R Z7504 u82 82) u88 88) u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u52 Z2604 52),Z3613⟩,⟨⟨Z647,(R Z6124 u88 88),Z647,Z647⟩,(R u108 (R u68 Z1859 68) 108),Z2862,Z3861⟩,⟨⟨(R u8 Z794 8),(R (R (R Z6947 u70 70) u82 82) u88 88),(R u8 Z794 8),(R u8 Z794 8)⟩,Z2168,Z3052,Z4288⟩,⟨⟨(R Z1329 u30 30),(R (R Z7149 u104 104) u118 118),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2379,Z3292,Z4600⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z5749,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u91 Z1596 91),(R (R Z7652 u88 88) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2656 52),Z3663⟩,⟨⟨Z686,Z6332,Z686,Z686⟩,(R u37 Z1907 37),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),Z4052⟩,⟨⟨(R Z827 u72 72),(R Z6995 u70 70),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u108 Z2256 108),(R u121 Z3144 121),Z4416⟩,⟨⟨(R u91 Z1384 91),(R (R Z7230 u88 88) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2430,Z3311,Z4664⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4910,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z1426 91),(R Z7371 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2480 108),Z3417⟩,⟨⟨(R u27 Z518 27),Z5829,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7773 u104 104) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 (R u85 Z2742 85) 101),Z3750⟩,⟨⟨Z749,(R (R Z6893 u70 70) u104 104),Z749,Z749⟩,(R u37 Z1974 37),Z2946,Z4152⟩,⟨⟨(R u91 Z982 91),Z7037,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z2285 37),Z3245,Z4496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5273,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1529 94),(R Z7453 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2560,Z3569⟩,⟨⟨(R u108 Z595 108),(R Z6042 u70 70),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1813,Z2829,Z3821⟩,⟨⟨Z777,(R Z6922 u70 70),Z777,Z777⟩,(R Z2138 u44 44),(R u121 Z2980 121),Z4228⟩,⟨⟨(R u8 Z1211 8),(R Z7109 u88 88),(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2346,Z3273,Z4560⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5616,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1560 27),(R Z7526 u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2642 u116 116),Z3619⟩,⟨⟨(R Z668 u69 69),Z6196,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 Z1889 101),Z2867,Z3868⟩,⟨⟨Z804,(R (R (R Z6956 u70 70) u82 82) u118 118),Z804,Z804⟩,(R Z2195 u44 44),(R u108 Z3097 108),Z4304⟩,⟨⟨(R u94 Z1352 94),Z7178,(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2385,Z3297,Z4616⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5770,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u30 30),(R (R Z7662 u88 88) u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u52 Z2660 52),Z3689⟩,⟨⟨(R Z695 u30 30),(R Z6460 u88 88),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u37 Z1911 37),(R u57 Z2915 57),Z4080⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7000 u70 70),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z2260 108),Z3172,Z4432⟩,⟨⟨(R u91 Z1391 91),(R Z7254 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2438,Z3315,Z4677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4693,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z1398 27),(R Z7280 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2449,Z3339⟩,⟨⟨Z471,Z5778,Z471,Z471⟩,⟨(R u94 Z1635 94),(R Z7680 u88 88),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u52 Z2665 52),Z3713⟩,⟨⟨Z704,(R Z6560 u118 118),Z704,Z704⟩,(R u101 Z1936 101),(R u57 Z2929 57),Z4100⟩,⟨⟨Z936,(R (R Z7011 u70 70) u104 104),Z936,Z936⟩,(R u108 Z2265 108),(R u94 Z3194 94),Z4452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5038,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z7426 u88 88) u104 104),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,(R u121 Z2523 121),Z3439⟩,⟨⟨(R u91 Z554 91),Z5849,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1735,(R Z7807 u104 104),Z1735,Z1735⟩,Z2774,Z3794⟩,⟨⟨Z755,(R Z6901 u70 70),Z755,Z755⟩,(R u101 Z1999 101),(R u57 Z2952 57),Z4172⟩,⟨⟨(R u86 (R u85 Z1070 85) 86),(R Z7056 u88 88),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,(R u101 Z2304 101),Z3262,Z4516⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5378,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u94 Z1538 94),(R (R Z7465 u104 104) u118 118),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R (R Z2591 u82 82) u116 116),Z3578⟩,⟨⟨(R u68 Z608 68),(R (R Z6069 u70 70) u104 104),(R u68 Z608 68),(R u68 Z608 68)⟩,Z1819,Z2850,Z3837⟩,⟨⟨(R u8 Z785 8),(R (R Z6934 u70 70) u88 88),(R u8 Z785 8),(R u8 Z785 8)⟩,Z2150,(R u57 (R u27 Z3012 27) 57),Z4248⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7116 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2354,Z3278,Z4580⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5713,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1571 27),(R Z7643 u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2649 52),Z3637⟩,⟨⟨Z673,(R Z6304 u88 88),Z673,Z673⟩,(R u101 Z1895 101),Z2873,Z3878⟩,⟨⟨Z815,(R (R Z6976 u70 70) u88 88),Z815,Z815⟩,Z2222,(R u57 Z3112 57),Z4384⟩,⟨⟨(R u27 Z1377 27),Z7192,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2406,Z3302,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1403 27),Z7301,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2458 u44 44),Z3376⟩,⟨⟨Z481,Z5783,Z481,Z481⟩,⟨Z1651,(R Z7742 u104 104),Z1651,Z1651⟩,(R u52 Z2670 52),Z3722⟩,⟨⟨(R u94 Z713 94),(R Z6884 u70 70),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u37 Z1961 37),(R u121 Z2935 121),Z4116⟩,⟨⟨(R u91 Z964 91),(R Z7022 u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2269 108),(R Z3205 u118 118),Z4468⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5116,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 Z1476 94),(R Z7432 u88 88),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u52 Z2542 52),Z3456⟩,⟨⟨Z565,Z5857,Z565,Z565⟩,⟨(R Z1761 u66 66),Z7836,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R Z2779 u22 22),Z3811⟩,⟨⟨Z760,(R Z6908 u70 70),Z760,Z760⟩,(R u8 Z2030 8),(R u121 Z2973 121),Z4188⟩,⟨⟨(R u85 Z1186 85),(R Z7074 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u101 Z2317 101),Z3266,Z4532⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5408,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z7478,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u52 Z2597 52),Z3593⟩,⟨⟨Z621,(R (R Z6090 u70 70) u118 118),Z621,Z621⟩,(R u108 Z1846 108),Z2858,Z3858⟩,⟨⟨Z789,(R Z6940 u70 70),Z789,Z789⟩,(R u108 Z2157 108),(R u121 (R u91 Z3038 91) 121),Z4276⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7137 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2376,Z3282,Z4588⟩⟩,⟨⟨⟨(R u8 Z368 8),Z5737,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1586 91),(R (R Z7649 u88 88) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2653 52),Z3645⟩,⟨⟨Z680,(R Z6320 u104 104),Z680,Z680⟩,(R u101 Z1901 101),(R u52 Z2877 52),Z3885⟩,⟨⟨(R Z824 u72 72),(R (R Z6981 u70 70) u88 88),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u108 Z2253 108),(R u121 Z3138 121),Z4404⟩,⟨⟨(R u91 Z1381 91),(R Z7205 u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2424,Z3308,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1423 91),(R Z7354 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2473 108),Z3384⟩,⟨⟨(R Z510 u66 66),Z5803,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7747 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2712 37),Z3746⟩,⟨⟨Z728,(R (R Z6889 u70 70) u88 88),Z728,Z728⟩,(R u37 Z1971 37),(R u121 Z2942 121),Z4140⟩,⟨⟨(R u91 Z973 91),(R (R Z7034 u70 70) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2274 108),Z3234,Z4484⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5174,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1493 85),Z7447,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u52 Z2553 52),Z3563⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5870,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,Z1786,Z2815,Z3817⟩,⟨⟨Z774,(R Z6915 u70 70),Z774,Z774⟩,(R u121 Z2106 121),(R u121 Z2977 121),Z4212⟩,⟨⟨Z1193,(R Z7085 u82 82),Z1193,Z1193⟩,Z2341,Z3270,Z4548⟩⟩,⟨⟨⟨Z326,Z5573,Z326,Z326⟩,⟨(R u27 Z1554 27),(R (R (R Z7509 u82 82) u88 88) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2632,Z3614⟩,⟨⟨Z656,(R Z6138 u104 104),Z656,Z656⟩,(R u37 Z1876 37),Z2863,Z3863⟩,⟨⟨(R u8 Z795 8),(R (R Z6949 u70 70) u82 82),(R u8 Z795 8),(R u8 Z795 8)⟩,Z2170,(R Z3075 u44 44),Z4292⟩,⟨⟨(R Z1330 u30 30),(R Z7150 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2380,Z3293,Z4604⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5751,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1597 91),(R Z7655 u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2657 52),Z3665⟩,⟨⟨Z689,(R Z6363 u82 82),Z689,Z689⟩,(R u37 Z1908 37),(R (R (R Z2909 u88 88) u104 104) u118 118),Z4068⟩,⟨⟨(R Z828 u72 72),(R Z6996 u70 70),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u108 Z2257 108),Z3155,Z4420⟩,⟨⟨(R u91 Z1387 91),(R Z7232 u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2432,Z3312,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4980,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1427 91),(R Z7372 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2485 u104 104),Z3432⟩,⟨⟨(R u27 Z522 27),Z5839,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7774 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 (R u85 Z2745 85) 101),Z3752⟩,⟨⟨Z751,(R Z6895 u70 70),Z751,Z751⟩,(R u101 Z1995 101),(R u57 Z2947 57),Z4156⟩,⟨⟨Z989,(R Z7041 u88 88),Z989,Z989⟩,(R u37 Z2290 37),Z3246,Z4500⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5276,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u94 Z1530 94),Z7455,(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2561,Z3570⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z6044 u70 70),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,Z1814,Z2830,Z3823⟩,⟨⟨Z778,(R (R Z6924 u70 70) u104 104),Z778,Z778⟩,(R Z2140 u44 44),(R u121 Z2981 121),Z4232⟩,⟨⟨(R u8 Z1218 8),(R (R Z7110 u88 88) u104 104),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2348,Z3274,Z4564⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5639,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1564 27),(R (R Z7528 u82 82) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2644 u116 116),Z3620⟩,⟨⟨(R Z669 u69 69),Z6209,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 Z1890 101),Z2868,Z3873⟩,⟨⟨Z807,(R (R Z6958 u70 70) u82 82),Z807,Z807⟩,(R u108 Z2198 108),(R Z3100 u116 116),Z4308⟩,⟨⟨(R Z1357 u82 82),Z7179,(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2388,Z3298,Z4620⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5773,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1629 u30 30),(R (R (R Z7664 u88 88) u104 104) u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u52 Z2661 52),Z3690⟩,⟨⟨Z698,(R (R Z6462 u88 88) u104 104),Z698,Z698⟩,(R u37 Z1912 37),(R u57 Z2917 57),Z4084⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7001 u70 70) u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u108 Z2261 108),(R Z3181 u30 30),Z4436⟩,⟨⟨(R u91 Z1393 91),(R Z7257 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2439,Z3316,Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z1399 27),(R Z7295 u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2450,Z3341⟩,⟨⟨Z472,Z5779,Z472,Z472⟩,⟨Z1642,(R (R Z7685 u88 88) u118 118),Z1642,Z1642⟩,(R u52 Z2666 52),Z3715⟩,⟨⟨(R u94 Z707 94),(R Z6570 u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,(R (R (R Z1957 u70 70) u104 104) u118 118),(R u121 Z2931 121),Z4104⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2266 108),(R u94 Z3197 94),Z4456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5043,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7428 u88 88),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u121 Z2529 121),Z3441⟩,⟨⟨(R u91 Z557 91),Z5851,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1737,(R Z7811 u104 104),Z1737,Z1737⟩,(R Z2775 u22 22),Z3795⟩,⟨⟨Z757,(R Z6902 u70 70),Z757,Z757⟩,(R u101 Z2000 101),(R u57 Z2953 57),Z4176⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z7058,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2311 101),Z3263,Z4520⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z5381,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u94 Z1539 94),(R Z7466 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R (R Z2592 u82 82) u118 118),Z3579⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R (R Z6070 u70 70) u104 104),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,(R u52 Z1821 52),Z2853,Z3840⟩,⟨⟨(R u8 Z786 8),(R Z6936 u70 70),(R u8 Z786 8),(R u8 Z786 8)⟩,(R u108 Z2154 108),(R u57 (R u27 Z3014 27) 57),Z4252⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7117 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2367,Z3279,Z4584⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5716,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u27 Z1572 27),(R (R Z7644 u88 88) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2650 52),Z3639⟩,⟨⟨Z675,Z6314,Z675,Z675⟩,(R u101 Z1896 101),Z2874,Z3879⟩,⟨⟨Z816,(R (R Z6977 u70 70) u88 88),Z816,Z816⟩,(R u108 Z2250 108),(R u57 Z3118 57),Z4388⟩,⟨⟨(R u91 Z1378 91),Z7193,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2414,Z3303,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1404 27),(R Z7333 u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2467 108),Z3378⟩,⟨⟨(R Z506 u66 66),Z5784,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1657 u88 88),(R Z7743 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u52 Z2673 52),Z3724⟩,⟨⟨(R u94 Z716 94),(R Z6885 u70 70),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u37 Z1962 37),(R u121 Z2939 121),Z4120⟩,⟨⟨(R u91 Z967 91),(R (R Z7024 u70 70) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2271 108),Z3211,Z4472⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5139,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z7433 u88 88),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u52 Z2544 52),Z3465⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5858,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R Z1762 u66 66),Z2806,Z3813⟩,⟨⟨Z765,(R (R Z6909 u70 70) u104 104),Z765,Z765⟩,(R u8 Z2031 8),(R u121 Z2974 121),Z4200⟩,⟨⟨(R u85 Z1187 85),Z7076,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u101 Z2322 101),Z3267,Z4536⟩⟩,⟨⟨⟨(R Z272 u22 22),Z5529,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z7482,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u52 Z2598 52),Z3595⟩,⟨⟨Z640,(R (R Z6092 u70 70) u118 118),Z640,Z640⟩,(R u68 Z1848 68),Z2859,Z3859⟩,⟨⟨(R u8 Z791 8),(R (R Z6943 u70 70) u118 118),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u108 Z2158 108),(R u121 (R u91 Z3040 91) 121),Z4280⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2377,Z3283,Z4592⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5739,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1591 91),(R Z7650 u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2654 52),Z3649⟩,⟨⟨Z682,Z6325,Z682,Z682⟩,(R u101 (R Z1904 u69 69) 101),(R u52 Z2878 52),Z3886⟩,⟨⟨(R Z825 u72 72),(R Z6992 u70 70),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u108 Z2254 108),(R u121 Z3142 121),Z4408⟩,⟨⟨(R u91 Z1382 91),(R (R Z7207 u82 82) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2427,Z3309,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4728,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1424 91),Z7356,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2474 108),Z3394⟩,⟨⟨(R Z511 u66 66),Z5819,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7756 u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2714 37),Z3747⟩,⟨⟨Z739,(R Z6891 u70 70),Z739,Z739⟩,(R u37 Z1972 37),(R u121 Z2943 121),Z4144⟩,⟨⟨(R u91 Z977 91),(R (R Z7035 u70 70) u118 118),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2275 108),Z3239,Z4488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5179,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1527 94),Z7448,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u52 Z2554 52),Z3564⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z6030 u70 70),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,Z1787,Z2824,Z3818⟩,⟨⟨Z775,(R Z6917 u70 70),Z775,Z775⟩,Z2117,(R u121 Z2978 121),Z4216⟩,⟨⟨(R Z1199 u88 88),(R (R Z7087 u82 82) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2342,Z3271,Z4552⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5599,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1558 27),(R (R Z7523 u82 82) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2639,Z3615⟩,⟨⟨(R Z665 u69 69),(R Z6140 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 Z1885 37),(R u52 Z2865 52),Z3864⟩,⟨⟨Z796,(R (R (R Z6951 u70 70) u82 82) u104 104),Z796,Z796⟩,(R Z2193 u44 44),(R u108 Z3090 108),Z4296⟩,⟨⟨Z1331,(R Z7151 u104 104),Z1331,Z1331⟩,Z2381,Z3295,Z4608⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5760,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1598 91),(R (R Z7657 u88 88) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2658 52),Z3668⟩,⟨⟨(R Z692 u30 30),(R Z6454 u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,(R u37 Z1909 37),(R (R (R Z2910 u88 88) u104 104) u116 116),Z4072⟩,⟨⟨(R Z829 u72 72),(R (R Z6998 u70 70) u118 118),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u108 Z2258 108),Z3158,Z4424⟩,⟨⟨(R u91 Z1388 91),(R Z7249 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2435,Z3313,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5003,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1428 91),(R Z7401 u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2490 57),Z3433⟩,⟨⟨(R u27 Z531 27),Z5843,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1712,(R Z7775 u104 104),Z1712,Z1712⟩,(R u101 (R u85 Z2746 85) 101),Z3756⟩,⟨⟨Z752,(R Z6896 u70 70),Z752,Z752⟩,(R u101 Z1996 101),(R u57 Z2949 57),Z4160⟩,⟨⟨(R u52 Z1002 52),Z7043,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u37 Z2291 37),Z3258,Z4504⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z5299,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z7459,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R (R Z2588 u116 116) u118 118),Z3572⟩,⟨⟨(R u68 Z602 68),(R (R Z6054 u70 70) u88 88),(R u68 Z602 68),(R u68 Z602 68)⟩,Z1815,Z2837,Z3824⟩,⟨⟨Z780,(R Z6926 u70 70),Z780,Z780⟩,(R Z2141 u44 44),(R u121 Z2982 121),Z4236⟩,⟨⟨(R u8 Z1220 8),(R Z7112 u88 88),(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2350,Z3275,Z4568⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5648,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1565 27),(R (R (R Z7543 u82 82) u104 104) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2645 u116 116),Z3632⟩,⟨⟨(R Z670 u69 69),Z6211,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 Z1891 101),(R u52 Z2870 52),Z3874⟩,⟨⟨Z809,(R (R Z6972 u70 70) u88 88),Z809,Z809⟩,(R u108 Z2201 108),Z3105,Z4312⟩,⟨⟨(R u27 Z1363 27),(R Z7180 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2389,Z3299,Z4624⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5774,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1630 u30 30),(R (R Z7665 u88 88) u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u52 Z2662 52),Z3691⟩,⟨⟨(R u94 Z700 94),(R (R Z6464 u88 88) u104 104),(R u94 Z700 94),(R u94 Z700 94)⟩,(R u37 Z1913 37),(R u57 Z2918 57),Z4088⟩,⟨⟨Z898,(R Z7003 u70 70),Z898,Z898⟩,(R u108 Z2262 108),(R Z3182 u30 30),Z4440⟩,⟨⟨(R u27 Z1395 27),Z7259,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2443,Z3317,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4700,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1400 27),Z7298,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2451,Z3372⟩,⟨⟨Z475,Z5780,Z475,Z475⟩,⟨(R u94 Z1644 94),(R Z7687 u88 88),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u52 Z2667 52),Z3716⟩,⟨⟨(R u94 Z709 94),(R Z6572 u104 104),(R u94 Z709 94),(R u94 Z709 94)⟩,(R u37 Z1959 37),(R u121 Z2932 121),Z4108⟩,⟨⟨(R u27 Z945 27),(R (R Z7014 u70 70) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2267 108),(R u94 Z3200 94),Z4460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5047,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1470 u30 30),(R Z7429 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2537,Z3445⟩,⟨⟨(R u91 Z558 91),Z5853,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1755,(R (R Z7815 u104 104) u118 118),Z1755,Z1755⟩,(R Z2776 u22 22),Z3799⟩,⟨⟨Z758,(R (R Z6905 u70 70) u88 88),Z758,Z758⟩,(R Z2009 u104 104),(R u57 Z2955 57),Z4180⟩,⟨⟨Z1148,(R Z7060 u104 104),Z1148,Z1148⟩,(R u101 Z2313 101),Z3264,Z4524⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5403,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z7467 u104 104),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z3589⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z6071 u70 70) u104 104),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,(R u52 Z1824 52),Z2855,Z3841⟩,⟨⟨Z787,(R Z6937 u70 70),Z787,Z787⟩,(R u108 Z2155 108),(R u57 (R u27 Z3015 27) 57),Z4264⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7129 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2368,Z3280,Z4585⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5734,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1584 91),(R Z7646 u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2651 52),Z3641⟩,⟨⟨Z676,Z6316,Z676,Z676⟩,(R u101 Z1898 101),Z2875,Z3880⟩,⟨⟨Z819,(R (R (R Z6979 u70 70) u88 88) u118 118),Z819,Z819⟩,(R u108 Z2251 108),(R u121 Z3132 121),Z4396⟩,⟨⟨(R u91 Z1379 91),(R Z7194 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2415,Z3304,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1421 91),(R (R Z7335 u88 88) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2468 108),Z3380⟩,⟨⟨(R Z507 u66 66),Z5785,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1659,(R (R Z7745 u104 104) u118 118),Z1659,Z1659⟩,Z2700,Z3742⟩,⟨⟨(R Z719 u70 70),(R Z6886 u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,(R u37 Z1969 37),(R u121 Z2940 121),Z4124⟩,⟨⟨(R u91 Z970 91),(R (R Z7028 u70 70) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 Z2272 108),Z3219,Z4476⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5153,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z7444,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u52 Z2545 52),Z3495⟩,⟨⟨(R Z588 u44 44),Z5859,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1765,Z2811,Z3814⟩,⟨⟨Z772,(R Z6911 u70 70),Z772,Z772⟩,Z2032,(R u121 Z2975 121),Z4204⟩,⟨⟨(R u85 Z1189 85),Z7077,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2325,Z3268,Z4540⟩⟩,⟨⟨⟨Z300,Z5547,Z300,Z300⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z7502 u82 82) u88 88),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u52 Z2600 52),Z3596⟩,⟨⟨Z642,(R Z6122 u88 88),Z642,Z642⟩,(R u108 (R u68 Z1853 68) 108),(R u52 Z2860 52),Z3860⟩,⟨⟨(R u8 Z792 8),(R Z6944 u70 70),(R u8 Z792 8),(R u8 Z792 8)⟩,(R u108 Z2159 108),(R u121 (R u91 Z3041 91) 121),Z4284⟩,⟨⟨Z1307,(R Z7147 u104 104),Z1307,Z1307⟩,Z2378,Z3284,Z4596⟩⟩,⟨⟨⟨(R u8 Z373 8),Z5747,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1592 91),(R Z7651 u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2655 52),Z3661⟩,⟨⟨Z684,Z6328,Z684,Z684⟩,(R u37 Z1906 37),Z2879,Z3962⟩,⟨⟨Z826,(R (R Z6993 u70 70) u104 104),Z826,Z826⟩,(R u108 Z2255 108),(R u121 Z3143 121),Z4412⟩,⟨⟨(R u91 Z1383 91),(R Z7228 u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2429,Z3310,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1425 91),Z7364,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2477,Z3415⟩,⟨⟨Z512,Z5824,Z512,Z512⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7767 u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2740 101),Z3749⟩,⟨⟨Z747,(R Z6892 u70 70),Z747,Z747⟩,(R u37 Z1973 37),(R u121 Z2945 121),Z4148⟩,⟨⟨(R u91 Z980 91),(R Z7036 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z2278 37),Z3240,Z4492⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z7450 u118 118),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R u52 Z2557 52),Z3566⟩,⟨⟨(R u68 Z593 68),(R Z6032 u70 70),(R u68 Z593 68),(R u68 Z593 68)⟩,Z1788,Z2827,Z3820⟩,⟨⟨Z776,(R (R Z6920 u70 70) u88 88),Z776,Z776⟩,Z2135,(R u121 Z2979 121),Z4220⟩,⟨⟨(R u8 Z1209 8),(R Z7108 u88 88),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2345,Z3272,Z4556⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5613,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z1559 27),(R Z7525 u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2641 u116 116),Z3616⟩,⟨⟨(R Z666 u69 69),Z6194,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 Z1888 37),(R u52 Z2866 52),Z3866⟩,⟨⟨(R u8 Z797 8),(R (R Z6954 u70 70) u82 82),(R u8 Z797 8),(R u8 Z797 8)⟩,(R Z2194 u44 44),(R u108 Z3094 108),Z4300⟩,⟨⟨(R u94 Z1345 94),Z7173,(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2382,Z3296,Z4612⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,(R (R Z7661 u88 88) u104 104),Z1606,Z1606⟩,(R u52 Z2659 52),Z3670⟩,⟨⟨(R Z694 u30 30),(R Z6458 u88 88),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u37 Z1910 37),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),Z4076⟩,⟨⟨Z830,(R Z6999 u70 70),Z830,Z830⟩,(R u108 Z2259 108),Z3160,Z4428⟩,⟨⟨(R u91 Z1390 91),Z7251,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2437,Z3314,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5017,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1429 91),(R Z7424 u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2493 57),Z3434⟩,⟨⟨(R u91 Z544 91),Z5847,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1726,(R Z7803 u104 104),Z1726,Z1726⟩,Z2755,Z3762⟩,⟨⟨Z753,(R (R Z6898 u70 70) u118 118),Z753,Z753⟩,(R u101 Z1997 101),(R u57 Z2950 57),Z4164⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),(R Z7045 u104 104),(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,(R u37 Z2294 37),Z3259,Z4508⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z5376,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z7462 u104 104),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R (R (R Z2589 u82 82) u116 116) u118 118),Z3574⟩,⟨⟨(R u108 Z604 108),(R (R Z6056 u70 70) u88 88),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1817,Z2839,Z3833⟩,⟨⟨Z783,(R (R Z6929 u70 70) u118 118),Z783,Z783⟩,(R u108 Z2144 108),Z2998,Z4240⟩,⟨⟨(R u8 Z1221 8),(R Z7113 u88 88),(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2351,Z3276,Z4572⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5671,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1566 27),(R (R Z7544 u82 82) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2646,Z3633⟩,⟨⟨Z671,Z6254,Z671,Z671⟩,(R u101 Z1892 101),(R u52 Z2871 52),Z3875⟩,⟨⟨Z810,(R (R Z6973 u70 70) u88 88),Z810,Z810⟩,(R u108 Z2203 108),(R u57 Z3106 57),Z4376⟩,⟨⟨(R u27 Z1365 27),Z7182,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2392,Z3300,Z4628⟩⟩,⟨⟨⟨Z455,Z5775,Z455,Z455⟩,⟨Z1631,(R (R Z7666 u88 88) u104 104),Z1631,Z1631⟩,(R u52 Z2663 52),Z3707⟩,⟨⟨Z701,(R (R Z6482 u88 88) u118 118),Z701,Z701⟩,(R u37 Z1914 37),(R u57 Z2924 57),Z4092⟩,⟨⟨(R Z906 u22 22),(R (R Z7006 u70 70) u118 118),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u108 Z2263 108),(R Z3184 u30 30),Z4444⟩,⟨⟨(R u27 Z1396 27),(R Z7266 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2444,Z3326,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18436 ok18436)
