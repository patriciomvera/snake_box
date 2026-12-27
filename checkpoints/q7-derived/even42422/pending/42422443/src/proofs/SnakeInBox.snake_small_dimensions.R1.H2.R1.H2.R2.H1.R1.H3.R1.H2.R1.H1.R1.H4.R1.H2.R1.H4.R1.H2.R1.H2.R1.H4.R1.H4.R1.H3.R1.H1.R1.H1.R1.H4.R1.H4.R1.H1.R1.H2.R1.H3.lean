import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s26514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877533244899358) (lf 57349) (lf 57349)) (node (lf 11745419427) (lf 12616958003) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 738668408778031118) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023655)) (node (node (lf 9961593105864873598986) (lf 117660831318102) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1360121175547961382) (lf 990890336124108848) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12618104422856248672278) (lf 122058407919676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227913)) (node (node (lf 1286173) (lf 954865385248292922) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 738678302235164680) (lf 516153) (lf 516153)) (node (lf 140202699612319) (lf 6936768495413189017636) (lf 140202699612319) (lf 140202699612319)) (lf 3547567)) (node (node (lf 35736342732825) (lf 16576544776) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810925) (lf 693631313126834188) (lf 68723570810925) (lf 68723570810925)) (lf 68727060930661) (lf 3424633))) (node (node (node (lf 1597603) (lf 878297596391964716) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 15838666860) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 78070694838286) (lf 745551) (lf 745551)) (lf 14020088513050675347548)) (node (node (lf 792721505079378060) (lf 13087211632) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 26941189365801) (lf 129749620408371) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255152219) (lf 129757271130206) (lf 8255152219) (lf 8255152219)) (lf 3391763)) (node (node (lf 121506572230797) (lf 1135032460087623780) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564839) (lf 96761587040264) (lf 1564839) (lf 1564839)) (node (lf 123710025212065) (lf 990882084149575716) (lf 123710025212065) (lf 123710025212065)) (lf 3244369)) (node (node (lf 123705863938193) (lf 806234502648332300) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557073053) (lf 738667309400621068) (lf 106115557073053) (lf 106115557073053)) (lf 17114456239) (lf 138551552344075))) (node (node (node (lf 4764917767) (lf 878307492533633076) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 98417028759584) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 10335322138) (lf 1695823) (lf 1695823)) (lf 139104127525053)) (node (node (lf 10671562903) (lf 1134992877669023772) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 76970377445384) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057749) (lf 84667764621338) (lf 68725987057749) (lf 68725987057749)) (lf 3309861)) (node (node (lf 17044242358287) (lf 1008900882047959084) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 120952453726216) (lf 8120639513) (lf 8120639513)) (node (lf 64328745918533) (lf 999895880608301104) (lf 64328745918533) (lf 64328745918533)) (lf 3342685)) (node (node (lf 1368227) (lf 990890333708189708) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 1062926485121695756) (lf 4228341791) (lf 4228341791)) (lf 2023669) (lf 9664593987))) (node (node (node (lf 1206980094170578948) (lf 1144021520219095098) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15906349229) (lf 98417297195044) (lf 15906349229) (lf 15906349229)) (node (lf 6107603027) (lf 11006427172) (lf 6107603027) (lf 6107603027)) (lf 139654889996480)) (node (node (lf 1269787) (lf 810742500590780460) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 10737680392) (lf 417811) (lf 417811)) (node (lf 9298167940976811344028) (lf 8707655924293503942688) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3359031)) (node (node (lf 122606218076303) (lf 98417028366344) (lf 122606218076303) (lf 122606218076303)) (node (lf 16845856923) (lf 84671790792716) (lf 16845856923) (lf 16845856923)) (node (lf 1892519) (lf 120952453726276) (lf 1892519) (lf 1892519)) (lf 3539303)) (node (node (lf 125905692598437) (lf 135799216062478) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 9530032142) (lf 35738221944865) (lf 35738221944865)) (lf 8389566517) (lf 878297595318222876)))) (node (node (node (node (lf 286739) (lf 1144021518340046878) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 2023492) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 8191093037137563779086) (lf 1728707) (lf 1728707)) (lf 206716307161144)) (node (node (lf 113811198713999) (lf 1026943873429831776) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702695) (lf 103358791122995) (lf 11879702695) (lf 11879702695)) (node (lf 14967038103) (lf 14764703812) (lf 14967038103) (lf 14967038103)) (lf 3178765)) (node (node (lf 33537051025421) (lf 102264246042682) (lf 33537051025421) (lf 33537051025421)) (node (lf 417815) (lf 87966299193352) (lf 417815) (lf 417815)) (node (lf 9371954918371161194654) (lf 8191147092427720228900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260741)) (node (node (lf 10625612834976808796184) (lf 135804584968200) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714816837451367415836) (lf 6051252709085342334988) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 13429734148749317144620) (lf 3539321))) (node (node (node (lf 2483101701) (lf 954870334929666092) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 990876586591281178) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063621130) (lf 78070694854670) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 14020088509751603462204)) (node (node (lf 5570256915) (lf 711652313672171544) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446959) (lf 135804450734160) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376087579) (lf 6493992588950267789338) (lf 6376087579) (lf 6376087579)) (lf 3490073)) (node (node (lf 121508719763613) (lf 6346391613663047041048) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023575) (lf 1062946276330831880) (lf 2023575) (lf 2023575)) (node (lf 1843421) (lf 999889283538616356) (lf 1843421) (lf 1843421)) (lf 3391829)) (node (node (lf 123708011454609) (lf 1112485874379390988) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100905971885) (lf 8707601870102859120652) (lf 139100905971885) (lf 139100905971885)) (lf 17047339182) (lf 107213659177000))) (node (node (node (lf 11208351879) (lf 1035935128759353396) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 1062937480237834272) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 90170691190816) (lf 6375989319) (lf 6375989319)) (lf 1720444884563509310)) (node (node (lf 10671546503) (lf 783713206245113886) (lf 10671546503) (lf 10671546503)) (node (lf 97318390276241) (lf 999876089398525960) (lf 97318390276241) (lf 97318390276241)) (node (lf 12839366271999406669852) (lf 6493992592248802672672) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3457321)) (node (node (lf 52231030431759) (lf 954865383637680186) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526441) (lf 1062970465587003400) (lf 12953526441) (lf 12953526441)) (node (lf 13134604253569890156580) (lf 8191345257408394657840) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440993)) (node (node (lf 55528088969251) (lf 1062947927746248716) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575611) (lf 1062926485121712140) (lf 12953575611) (lf 12953575611)) (lf 2056419) (lf 139651064135806))) (node (node (node (lf 95117487743109) (lf 1026927930309902400) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 990890335318802468) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 129753378816036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 1008900884195442732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466515) (lf 557064) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 87966299488288) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 8191075032088930599054) (lf 90167939727368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 103363488743436) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876137) (lf 120952453726278) (lf 1876137) (lf 1876137)) (lf 3260781)) (node (node (lf 6641602578041397330052) (lf 1062947927880466446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779502624) (lf 129751902421006) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16980549845) (lf 954870333855924252)))) (node (node (node (node (lf 1204357) (lf 878307491728326696) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1466448) (lf 26940786647049) (lf 26940786647049)) (node (lf 1459221259480481796) (lf 792711605111881742) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8523833403)) (node (node (lf 927837191354318991) (lf 1144037463741677664) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11745419407) (lf 12013142084) (lf 11745419407) (lf 11745419407)) (node (lf 1761433) (lf 14764703814) (lf 1761433) (lf 1761433)) (lf 3293453)) (node (node (lf 51129505521677) (lf 1135012668878323776) (lf 51129505521677) (lf 51129505521677)) (node (lf 93696104730989123072213014) (lf 792723697592205320) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690051153) (lf 8117414159328276348964) (lf 53332690051153) (lf 53332690051153)) (lf 3211591)) (node (node (lf 106113677910173) (lf 1112467182681440268) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 720652910891106316) (lf 139101174472891) (lf 139101174472891)) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 4630814725) (lf 107213927350316) (lf 4630814725) (lf 4630814725)) (node (lf 102266259734690) (lf 792721498770374688) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695939) (lf 990869989521752078) (lf 1695939) (lf 1695939)) (lf 139105067180253)) (node (node (lf 945853788618670227) (lf 774704907478728732) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 62126769446953) (lf 1112511168515915868) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853147) (lf 792718201510559770) (lf 14832853147) (lf 14832853147)) (lf 3277083)) (node (node (lf 990895282853224588) (lf 7822194193255813709854) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 3825639465) (lf 4698177544) (lf 3825639465) (lf 3825639465)) (node (lf 1859683) (lf 8707863092075386617892) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 8265006124671624741008) (lf 76973800456204) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401697948) (lf 8191147079233580695564) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 202317723467824) (lf 107214867136570))) (node (node (node (lf 1188963496369373188) (lf 878307492936286266) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879686309) (lf 792723702357032996) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 10737991712) (lf 14966972559) (lf 14966972559)) (lf 2089183)) (node (node (lf 1253401) (lf 86871083253790) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 738668406630367240) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510733455517) (lf 738678305187987488) (lf 121510733455517) (lf 121510733455517)) (lf 3178801)) (node (node (lf 88521357615247) (lf 76969236594696) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 6051171644292049518604) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 1062952873400762428) (lf 16443613413) (lf 16443613413)) (lf 3424613)) (node (node (lf 55528894308389) (lf 16577052686) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 8707854071681992327180) (lf 12819325103) (lf 12819325103)) (lf 9224480056518695862450) (lf 878307490654584856))) (node (node (node (lf 918828891648401540) (lf 1135014321366990912) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 846773490995847216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531287651155091538) (lf 11811815472) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3326211)) (node (node (lf 85232590957989897410068490) (lf 94567664648236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11363716799950966136882) (lf 14898937864) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332690001951) (lf 87966299504672) (lf 53332690001951) (lf 53332690001951)) (lf 3195197)) (node (node (lf 8191210140077751713934) (lf 96765009592328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504349) (lf 120955675049996) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630370142566047842) (lf 1062971565098647622) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3441009)) (node (node (lf 8412526040113556504708) (lf 12013797408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575585) (lf 720654010268516366) (lf 12953575585) (lf 12953575585)) (lf 16443416757) (lf 107212853674012)))) (node (node (node (node (lf 1335431) (lf 1035935127954047016) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 14764925020) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12027736546106338197510) (lf 846754799835119630) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114816699)) (node (node (lf 97317584773263) (lf 1135032463510175844) (lf 97317584773263) (lf 97317584773263)) (node (lf 1433743) (lf 12013142086) (lf 1433743) (lf 1433743)) (node (lf 123159665344664) (lf 14898937936) (lf 123159665344664) (lf 123159665344664)) (lf 3244303)) (node (node (lf 88521223397517) (lf 123154966904928) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023609) (lf 90165322481672) (lf 2023609) (lf 2023609)) (node (lf 1585320401457348640) (lf 990882084149559332) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3195211)) (node (node (lf 123705863954577) (lf 806229005090111500) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021021) (lf 8707583855704349605900) (lf 139100906021021) (lf 139100906021021)) (lf 138554371571884) (lf 3359103))) (node (node (node (lf 1006706695) (lf 1026927929101942830) (lf 1006706695) (lf 1006706695)) (node (lf 12483674274) (lf 87965494042656) (lf 12483674274) (lf 12483674274)) (node (lf 15906611405) (lf 87971265249306) (lf 15906611405) (lf 15906611405)) (lf 16980484317)) (node (node (lf 5838675991) (lf 963856091828633628) (lf 5838675991) (lf 5838675991)) (node (lf 11216124835161333661736) (lf 693631310173929480) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698569883) (lf 8117414153830718210074) (lf 14698569883) (lf 14698569883)) (lf 3277089)) (node (node (lf 52229017165851) (lf 7084333443002902364200) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 129749620391944) (lf 4362543129) (lf 4362543129)) (node (lf 1035953273856082082) (lf 990888681219326000) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490135)) (node (node (lf 6644080675) (lf 135799081844748) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 76970512121868) (lf 4362592315) (lf 4362592315)) (lf 1007699) (lf 123158389719136))) (node (node (node (lf 106507) (lf 1026927929907249210) (lf 106507) (lf 106507)) (node (lf 12684992677) (lf 98417297096740) (lf 12684992677) (lf 12684992677)) (node (lf 184725470322766) (lf 129753110380576) (lf 184725470322766) (lf 184725470322766)) (lf 17114603713)) (node (node (lf 1261038683667218440) (lf 837761899331797032) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466419) (lf 990869989521211400) (lf 1466419) (lf 1466419)) (node (lf 139103053717661) (lf 792721499911225376) (lf 139103053717661) (lf 139103053717661)) (lf 3326257)) (node (node (lf 105014166282383) (lf 417800) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 639588118269378572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 5369282628) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408231)) (node (node (lf 88255274414894044026257412) (lf 806241099852414990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 90169483231246) (lf 17114325167) (lf 17114325167)) (lf 8121131093) (lf 1135014318682636312))) (node (node (node (lf 25840603750407) (lf 116561319755860) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488437388) (lf 96765009772592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134155184283858) (lf 12617023548) (lf 134155184283858) (lf 134155184283858)) (lf 3383707)) (node (node (lf 981871590655615122) (lf 95667176210478) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675520925874) (lf 84666958954504) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105784551419033653416149022) (lf 990879885126402080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375425)) (node (node (lf 53328528793629) (lf 16576446472) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977629) (lf 6051225687487578062860) (lf 35738221977629) (lf 35738221977629)) (lf 62129722712109) (lf 3391859)) (node (node (lf 6912548903) (lf 16577232932) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 8191075022739054264334) (lf 106115288670369) (lf 106115288670369)) (lf 1040503) (lf 878296495940796446))))) (node (node (node (node (node (lf 155653) (lf 1008913529518686238) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 12617932860) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 738668408912248846) (lf 1597507) (lf 1597507)) (lf 2023639)) (node (node (lf 87420906365063) (lf 117660831383638) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243183) (lf 990888683031461936) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 129754989428796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260681)) (node (node (lf 18143888236557) (lf 1008908580776837178) (lf 18143888236557) (lf 18143888236557)) (node (lf 466983) (lf 792721498568917000) (lf 466983) (lf 466983)) (node (lf 140202699579551) (lf 792723698934480932) (lf 140202699579551) (lf 140202699579551)) (lf 3178821)) (node (node (lf 53328528777241) (lf 120952453488648) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 693631313797922828) (lf 68723570810909) (lf 68723570810909)) (lf 62129722662957) (lf 3449251))) (node (node (node (lf 873787397950718084) (lf 878300894926897196) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653541) (lf 16577822828) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 990869989521653774) (lf 876623) (lf 876623)) (lf 14020088513050675347516)) (node (node (lf 96767761850510) (lf 138551552344176) (lf 96767761850510) (lf 96767761850510)) (node (lf 62125695688749) (lf 129754385449030) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869851) (lf 6936696432321592819738) (lf 6241869851) (lf 6241869851)) (lf 3375385)) (node (node (lf 121508719730843) (lf 9664659568) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564823) (lf 96761721257992) (lf 1564823) (lf 1564823)) (node (lf 1843423) (lf 999889283538534436) (lf 1843423) (lf 1843423)) (lf 3260753)) (node (node (lf 123708011454621) (lf 1112479277309526028) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 738667310071709708) (lf 139101174472877) (lf 139101174472877)) (lf 17047535822) (lf 107212585435160))) (node (node (node (lf 4765048839) (lf 954870335466537012) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350157) (lf 990879885126164512) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 10335420442) (lf 5436465223) (lf 5436465223)) (lf 9335178535360133824700)) (node (node (lf 10268893319) (lf 1144000076923781148) (lf 10268893319) (lf 10268893319)) (node (lf 97318524493969) (lf 76970511663112) (lf 97318524493969) (lf 97318524493969)) (node (lf 53332555767837) (lf 1062934181703106586) (lf 53332555767837) (lf 53332555767837)) (lf 3375401)) (node (node (lf 34636696870927) (lf 1035922480349102124) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526453) (lf 122052099571720) (lf 12953526453) (lf 12953526453)) (node (lf 59930162274341) (lf 1062946276331012144) (lf 59930162274341) (lf 59930162274341)) (lf 3162463)) (node (node (lf 1859747) (lf 1112510063635562508) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 76971183226892) (lf 8523341883) (lf 8523341883)) (lf 2056437) (lf 13087408240))) (node (node (node (lf 1206988890263601156) (lf 954870336271843392) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218125) (lf 90167940087844) (lf 15906218125) (lf 15906218125)) (node (lf 5704933395) (lf 11006509092) (lf 5704933395) (lf 5704933395)) (lf 139654889996480)) (node (node (lf 17044376608787) (lf 837764098355052588) (lf 17044376608787) (lf 17044376608787)) (node (lf 1482931) (lf 11006148616) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811278492) (lf 846764695439769632) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3408183)) (node (node (lf 122606218043535) (lf 87968916439048) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150620029082) (lf 87970325725196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 999920069864292420) (lf 1892581) (lf 1892581)) (lf 3441003)) (node (node (lf 125906229469349) (lf 98415820800014) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953509409) (lf 9530114062) (lf 35737953509409) (lf 35737953509409)) (lf 7852564565) (lf 878300893853155356)))) (node (node (node (node (lf 548883) (lf 878296496611885096) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1466438) (lf 26940786663461) (lf 26940786663461)) (node (lf 1859779) (lf 8707601871202370748430) (lf 1859779) (lf 1859779)) (lf 2056315)) (node (node (lf 783713206245908614) (lf 123158389456992) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015240155279) (lf 103362079539260) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 14898937924) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195149)) (node (node (lf 51129237069837) (lf 1135009370343440442) (lf 51129237069837) (lf 51129237069837)) (node (lf 516135) (lf 990879885126008840) (lf 516135) (lf 516135)) (node (lf 9371954918371161129118) (lf 8707655926492527198244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293509)) (node (node (lf 10625756950164884652056) (lf 129754385448968) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899516968988) (lf 6493974566855176880140) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13429788193594314407980) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1008913530458210348) (lf 4630585349) (lf 4630585349)) (node (lf 11745468579) (lf 738678303241830432) (lf 11745468579) (lf 11745468579)) (node (lf 1695949) (lf 990869989521670158) (lf 1695949) (lf 1695949)) (lf 16980599021)) (node (node (lf 10109185075051814371347) (lf 774702708455473176) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416605737) (lf 122057803939920) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967087323) (lf 738675005847797786) (lf 14967087323) (lf 14967087323)) (lf 3522841)) (node (node (lf 121508719730829) (lf 7084306414808068325404) (lf 121508719730829) (lf 121508719730829)) (node (lf 9076653869361316282518) (lf 103358656905224) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101304993) (lf 1062939679261327396) (lf 15101304993) (lf 15101304993)) (lf 3473749)) (node (node (lf 8264866511433774596240) (lf 846775145632071692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905971869) (lf 792710504794947596) (lf 139100905971869) (lf 139100905971869)) (lf 139653413453998) (lf 107213927612460))) (node (node (node (lf 91269532598407) (lf 107214464221236) (lf 91269532598407) (lf 91269532598407)) (node (lf 59927477723173) (lf 1062947929088426016) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302181903) (lf 96767761055776) (lf 5302181903) (lf 5302181903)) (lf 14093884496544902398014)) (node (node (lf 14429708439) (lf 810734804009386014) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766673) (lf 1062926485121237000) (lf 106114751766673) (lf 106114751766673)) (node (lf 12839492374438441861148) (lf 6936714450018637217824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3506473)) (node (node (lf 86441664369572614550798358) (lf 1135012667536048192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 1062971565098647560) (lf 12953526425) (lf 12953526425)) (node (lf 15906676963) (lf 8707854091473201627184) (lf 15906676963) (lf 15906676963)) (lf 3490145)) (node (node (lf 55528357404707) (lf 9529876494) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575599) (lf 990868890010124300) (lf 12953575599) (lf 12953575599)) (lf 2056371) (lf 878287699444989976))) (node (node (node (lf 95118293082253) (lf 1035935129564659776) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 1062939679261089828) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 103365904662576) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 1026915282704957484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 573448) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 990879885126303776) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 135800692178952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 9395798028) (lf 35738222026781) (lf 35738222026781)) (node (lf 15436906664) (lf 122052099571782) (lf 15436906664) (lf 15436906664)) (lf 3309933)) (node (node (lf 8412526040113757855906) (lf 1112518859862933518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238511067168) (lf 693632413309550606) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16980549813) (lf 1008913529384468508)))) (node (node (node (node (lf 1335429) (lf 954870334661230632) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 974928) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910645915652) (lf 8117360104038119899150) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114833147)) (node (node (lf 927837191354310790) (lf 1035953271707844708) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1433767) (lf 135804450734148) (lf 1433767) (lf 1433767)) (node (lf 1843413) (lf 14898937926) (lf 1843413) (lf 1843413)) (lf 3326221)) (node (node (lf 51131384602653) (lf 1008922874427998292) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515699) (lf 846766893925957640) (lf 1515699) (lf 1515699)) (node (lf 53332690051105) (lf 8707709969688055742500) (lf 53332690051105) (lf 53332690051105)) (lf 3227975)) (node (node (lf 88521357598865) (lf 12013633548) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399665325) (lf 720652911562194956) (lf 103916399665325) (lf 103916399665325)) (lf 138554371768524) (lf 3416479))) (node (node (node (lf 11074117765) (lf 107213927415852) (lf 11074117765) (lf 11074117765)) (node (lf 11678351522) (lf 792721503333777440) (lf 11678351522) (lf 11678351522)) (node (lf 1794255) (lf 8191345238716696985614) (lf 1794255) (lf 1794255)) (lf 16980549869)) (node (node (lf 1237015) (lf 837755302262030364) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681343016) (lf 1062970466325332060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 792718202181648410) (lf 14967070931) (lf 14967070931)) (lf 3490077)) (node (node (lf 1302559) (lf 774706005379743774) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 5369266184) (lf 3825639449) (lf 3825639449)) (node (lf 6913040483) (lf 8707709976285125509168) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 8265006124671490523280) (lf 76970511982604) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401632412) (lf 8707655913298387664908) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1007733) (lf 107215269789760))) (node (node (node (lf 1188972292462395396) (lf 954870335869190202) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12685025453) (lf 1112485875990003748) (lf 12685025453) (lf 12685025453)) (node (lf 1695887) (lf 10738073632) (lf 1695887) (lf 1695887)) (lf 2089151)) (node (node (lf 18143619768329) (lf 1134993977180651550) (lf 18143619768329) (lf 18143619768329)) (node (lf 864788446912544912) (lf 792711602964119560) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 139103053766813) (lf 8117306070738196004896) (lf 139103053766813) (lf 139103053766813)) (lf 3211569)) (node (node (lf 122606352326811) (lf 76973799997448) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638710399003) (lf 6493893502061884063756) (lf 34638710399003) (lf 34638710399003)) (node (lf 15906676901) (lf 990895278289109052) (lf 15906676901) (lf 15906676901)) (lf 3457381)) (node (node (lf 55528894341157) (lf 1112477078420455438) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 8707863078881247084556) (lf 12819325087) (lf 12819325087)) (lf 2007157) (lf 1026927927625547800))) (node (node (node (lf 918828892453732493) (lf 1008922877850550356) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304812884133) (lf 135801497747504) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650685304900) (lf 120958090969136) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3514795)) (node (node (lf 102815008792731) (lf 1135001673762045996) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716797751741530148) (lf 15838576648) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701855) (lf 990879885126320160) (lf 69825498701855) (lf 69825498701855)) (lf 3277117)) (node (node (lf 1318945) (lf 135801497583624) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 122055186694156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 1062971565098647632) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 8412526040113757855876) (lf 10738393120) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 720654010402734094) (lf 106115557105825) (lf 106115557105825)) (lf 1135041811574325428) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 107213658914856) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 16577691740) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 846754799969337358) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846119099)) (node (node (lf 97317584773261) (lf 126456924340326) (lf 97317584773261) (lf 97317584773261)) (node (lf 11745419407) (lf 16576544838) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 15838576720) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 103914654638235) (lf 123154966970464) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564851) (lf 990882084149297160) (lf 1564851) (lf 1564851)) (node (lf 1585320401323032608) (lf 999889283538518052) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3342667)) (node (node (lf 88521223381137) (lf 720652909616037900) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557138605) (lf 6493992581253686394892) (lf 106115557138605) (lf 106115557138605)) (lf 1135037413527748780) (lf 3383707))) (node (node (node (lf 4764803079) (lf 107214061568046) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 87968916733984) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 90170288537626) (lf 14832738445) (lf 14832738445)) (lf 16980484285)) (node (node (lf 5838659603) (lf 1008892088102420508) (lf 5838659603) (lf 5838659603)) (node (lf 97318524526761) (lf 738667307118723080) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846119067) (lf 84667093516314) (lf 16846119067) (lf 16846119067)) (lf 3326241)) (node (node (lf 18144022421519) (lf 7084360464600666636328) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120705081) (lf 120952453644296) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 999895880608284720) (lf 1876069) (lf 1876069)) (lf 3539287)) (node (node (lf 11208532131) (lf 76971183071244) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 76971183210508) (lf 4362592303) (lf 4362592303)) (lf 811091) (lf 125357412974692))) (node (node (node (lf 122891) (lf 107214866874426) (lf 122891) (lf 122891)) (node (lf 11611185293) (lf 135800692441124) (lf 11611185293) (lf 11611185293)) (node (lf 1513271053890756686) (lf 96768029491236) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980385985)) (node (node (lf 10805780631) (lf 864783497096069160) (lf 10805780631) (lf 10805780631)) (node (lf 434227) (lf 999877188910170120) (lf 434227) (lf 434227)) (node (lf 139103053652125) (lf 792721500045443104) (lf 139103053652125) (lf 139103053652125)) (lf 3391797)) (node (node (lf 122606352326799) (lf 1466376) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685107355) (lf 8117206980551277395980) (lf 12685107355) (lf 12685107355)) (node (lf 1892455) (lf 120952453644356) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 99517145063587) (lf 792711607729127438) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 96766553096206) (lf 17114325151) (lf 17114325151)) (lf 8121131061) (lf 878288799225069596))) (node (node (node (lf 9961448981879698046982) (lf 1135023667417153620) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1433647) (lf 135801497763888) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 12617039932) (lf 1761367) (lf 1761367)) (lf 3424519)) (node (node (lf 981886983952629915) (lf 864790094165835828) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098979476296319140) (lf 84667093172232) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664121374) (lf 8191345248612301635616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408193)) (node (node (lf 35736342749209) (lf 12013060104) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 6493947545257412608012) (lf 68723839311925) (lf 68723839311925)) (lf 68726792478821) (lf 3252619)) (node (node (lf 6912598055) (lf 11811577904) (lf 6912598055) (lf 6912598055)) (node (lf 12953526449) (lf 8707583856803861233678) (lf 12953526449) (lf 12953526449)) (lf 974951) (lf 878300893987373086))))) (node (node (node (node (node (lf 155655) (lf 1026927928028200990) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 12617441340) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 738668409583337486) (lf 565315) (lf 565315)) (lf 206716307161204)) (node (node (lf 96216999387271) (lf 1135024766928781398) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702671) (lf 1112511165563125808) (lf 11879702671) (lf 11879702671)) (node (lf 14967038163) (lf 573508) (lf 14967038163) (lf 14967038163)) (lf 3293449)) (node (node (lf 33537319477275) (lf 1035930178541109306) (lf 33537319477275) (lf 33537319477275)) (node (lf 516147) (lf 87965493886984) (lf 516147) (lf 516147)) (node (lf 9371954918371161194702) (lf 792723699068698660) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195205)) (node (node (lf 53330676293661) (lf 120954265763848) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570745373) (lf 8117261023746805940236) (lf 68723570745373) (lf 68723570745373)) (lf 68727060930605) (lf 3473785))) (node (node (node (lf 1089541) (lf 878304193461829676) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 720660606197432346) (lf 12416524453) (lf 12416524453)) (node (lf 647179) (lf 999877188910612494) (lf 647179) (lf 647179)) (lf 14020088513050675216444)) (node (node (lf 96767761850508) (lf 139651063988336) (lf 96767761850508) (lf 96767761850508)) (node (lf 35737416622121) (lf 129750358917190) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087635) (lf 8117288053041151606810) (lf 6376087635) (lf 6376087635)) (lf 3408153)) (node (node (lf 103914654638221) (lf 138548129792112) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023615) (lf 990888681219162120) (lf 2023615) (lf 2023615)) (node (lf 15101321377) (lf 1062939679261245476) (lf 15101321377) (lf 15101321377)) (lf 3293521)) (node (node (lf 106113677861009) (lf 792710503654096908) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472861) (lf 8117306059743079727116) (lf 139101174472861) (lf 139101174472861)) (lf 17047535790) (lf 107212853870620))) (node (node (node (lf 79187223900077411688054791) (lf 1008913530995081268) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 59927477755949) (lf 1112510064977739808) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 120956614574106) (lf 6376005711) (lf 6376005711)) (lf 2089087)) (node (node (lf 10671546515) (lf 756691608480841758) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783057) (lf 76971182751752) (lf 106114751783057) (lf 106114751783057)) (node (lf 68725987057693) (lf 990876586591518746) (lf 68725987057693) (lf 68725987057693)) (lf 3408169)) (node (node (lf 52228882915343) (lf 94566053969964) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622761) (lf 129749620490248) (lf 12416622761) (lf 12416622761)) (node (lf 64328208785445) (lf 999895880608383024) (lf 64328208785445) (lf 64328208785445)) (lf 3277151)) (node (node (lf 1351717) (lf 999897532962947084) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 990868890010042380) (lf 4228243487) (lf 4228243487)) (lf 2007219) (lf 13087408248))) (node (node (node (lf 1206988891270258698) (lf 963877535526600768) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 135800692539428) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 120957285662756) (lf 6107619411) (lf 6107619411)) (lf 17047486656)) (node (node (lf 32437673631771) (lf 864785696119324716) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 11811553288) (lf 1532083) (lf 1532083)) (node (lf 9298154428528259072156) (lf 8117414157129253093408) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424567)) (node (node (lf 122608365592719) (lf 90163376324616) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 90169349013516) (lf 1548349) (lf 1548349)) (node (lf 15504023721) (lf 1062970465587003460) (lf 15504023721) (lf 15504023721)) (lf 3195245)) (node (node (lf 125906229502117) (lf 135799216144398) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 120955809267726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852433461) (lf 878304192388087836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300894658461736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 974918) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221260487139394) (lf 6936768483318561112078) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8523849851)) (node (node (lf 927828394321764486) (lf 123158389522528) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819243183) (lf 990895278289027123) (lf 12819243183) (lf 12819243183)) (node (lf 1761493) (lf 15838576708) (lf 1761493) (lf 1761493)) (lf 3244301)) (node (node (lf 51131384569883) (lf 1026926277821235264) (lf 51131384569883) (lf 51131384569883)) (node (lf 516119) (lf 999887084514967560) (lf 516119) (lf 516119)) (node (lf 9371954918370892693662) (lf 846766894463025188) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3342661)) (node (node (lf 10625756967207516225564) (lf 135805524606984) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187765) (lf 6936696424625011425292) (lf 106115557187765) (lf 106115557187765)) (lf 13429788193594314358828) (lf 3219847))) (node (node (node (lf 2483134469) (lf 1026927928967725100) (lf 2483134469) (lf 2483134469)) (node (lf 12550791341) (lf 806234503990509600) (lf 12550791341) (lf 12550791341)) (node (lf 1679555) (lf 999877188910628878) (lf 1679555) (lf 1679555)) (lf 16980599005)) (node (node (lf 10403111059) (lf 83572548304920) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 135804584968272) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832853203) (lf 738675005982015514) (lf 14832853203) (lf 14832853203)) (lf 3162395)) (node (node (lf 990879889489084556) (lf 1134992876326813724) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515577) (lf 103358791122952) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 8191345250811324891172) (lf 15101304993) (lf 15101304993)) (lf 3490133)) (node (node (lf 8265006124671624773784) (lf 76970377764876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905906333) (lf 792710504929165324) (lf 139100905906333) (lf 139100905906333)) (lf 62129722499121) (lf 107214061830190))) (node (node (node (lf 22541666164743) (lf 107214464286772) (lf 22541666164743) (lf 22541666164743)) (node (lf 59926403915789) (lf 1062937480976498720) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 103364830920736) (lf 6375989263) (lf 6375989263)) (lf 2089211)) (node (node (lf 14429642887) (lf 864777999537930270) (lf 14429642887) (lf 14429642887)) (node (lf 106114751733905) (lf 9529573384) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492372788973043740) (lf 738678304382681120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3440943)) (node (node (lf 86441664369572064459407374) (lf 1035945570093285462) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (node (lf 15369789605) (lf 103358791188540) (lf 15369789605) (lf 15369789605)) (lf 3514795)) (node (node (lf 29140078370853) (lf 12013649934) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 999876089399083020) (lf 12953575583) (lf 12953575583)) (lf 1859763) (lf 878296495538143256))) (node (node (node (lf 774704907479523460) (lf 107215269527616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304812916909) (lf 1062947929356861476) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132995625029) (lf 11811717168) (lf 51132995625029) (lf 51132995625029)) (lf 3227907)) (node (node (lf 85232590957989897477251082) (lf 1035922481959714860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 64325524299813) (lf 655368) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332690034719) (lf 999887084515262496) (lf 53332690034719) (lf 53332690034719)) (lf 3506491)) (node (node (lf 8191210140627843104910) (lf 96760446189576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 9395814412) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742819) (lf 999920069864292422) (lf 7315742819) (lf 7315742819)) (lf 3342701)) (node (node (lf 8412490009117514285188) (lf 12013748250) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208974138999439392) (lf 6051252710184853962766) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16443547861) (lf 1026927927893983260)))) (node (node (node (node (lf 1597573) (lf 1008913530189774888) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 14764703795) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027736550504854511682) (lf 8191147080333092323342) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980599003)) (node (node (lf 88520417992845) (lf 125357412712548) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819226767) (lf 129754385449028) (lf 12819226767) (lf 12819226767)) (node (lf 1745049) (lf 15838576710) (lf 1745049) (lf 1745049)) (lf 3162383)) (node (node (lf 51131384569869) (lf 116557897138260) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564857) (lf 90164517175304) (lf 1564857) (lf 1564857)) (node (lf 53332689952801) (lf 90164651655204) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 106113677910169) (lf 9396215820) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021045) (lf 8117288045344570212364) (lf 139100906021045) (lf 139100906021045)) (lf 138554371768492) (lf 3441021))) (node (node (node (lf 11007000709) (lf 1135014320024813612) (lf 11007000709) (lf 11007000709)) (node (lf 12483674284) (lf 1112485875721568288) (lf 12483674284) (lf 12483674284)) (node (lf 1794243) (lf 8707854072781503954958) (lf 1794243) (lf 1794243)) (lf 16980549853)) (node (node (lf 1677910035) (lf 864776900026302492) (lf 1677910035) (lf 1677910035)) (node (lf 11216124826914795126824) (lf 639588113840177160) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846151899) (lf 8191147086930162090010) (lf 16846151899) (lf 16846151899)) (lf 3440927)) (node (node (lf 18144022454295) (lf 954849990474891294) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639541) (lf 120952453627912) (lf 8120639541) (lf 8120639541)) (node (lf 7181492323) (lf 96761721421872) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 1335331) (lf 98415686500364) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 846753700323491852) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 958547) (lf 116561319952468))) (node (node (node (lf 1188972293469052934) (lf 963877535123947578) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11879686285) (lf 846766893926080548) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192783) (lf 120957017227296) (lf 62128917192783) (lf 62128917192783)) (lf 17114833121)) (node (node (lf 31338296188937) (lf 783718703803252776) (lf 31338296188937) (lf 31338296188937)) (node (lf 864788446912512144) (lf 846754799297871880) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 139103322218709) (lf 8191093047033168429088) (lf 139103322218709) (lf 139103322218709)) (lf 3244337)) (node (node (lf 88521357582479) (lf 135799081369608) (lf 88521357582479) (lf 88521357582479)) (node (lf 67624059232283) (lf 639588117464072204) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443547813) (lf 999902477678067772) (lf 16443547813) (lf 16443547813)) (lf 3539301)) (node (node (lf 88253503491431971867082756) (lf 806234502782550030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 84671925010446) (lf 17114325179) (lf 17114325179)) (lf 8389599349) (lf 107212585173016))) (node (node (node (lf 918828892453707908) (lf 1035944475614822484) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739076749) (lf 96761721282608) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 122057602613296) (lf 14832804051) (lf 14832804051)) (lf 3547567)) (node (node (lf 120409073901723) (lf 837765197866680366) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 738675003700232200) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364418591) (lf 999887084515278880) (lf 69825364418591) (lf 69825364418591)) (lf 3309885)) (node (node (lf 18144022470681) (lf 103366105989128) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 129751768203276) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712165) (lf 8707863122861712195676) (lf 62129722712165) (lf 62129722712165)) (lf 3482023)) (node (node (lf 1368103) (lf 11006271524) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 720654011073822734) (lf 12953559217) (lf 12953559217)) (lf 2023543) (lf 1144021518205829148)))) (node (node (node (node (lf 1335443) (lf 107213658980392) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 15838576691) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 8117414147233648443406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2072701)) (node (node (lf 87970662170764) (lf 126456924405862) (lf 87970662170764) (lf 87970662170764)) (node (lf 12819226767) (lf 122057803939910) (lf 12819226767) (lf 12819226767)) (node (lf 6376104027) (lf 122060555403356) (lf 6376104027) (lf 6376104027)) (lf 3293455)) (node (node (lf 121506840682651) (lf 1135030261064368224) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466535) (lf 999889283538255880) (lf 1466535) (lf 1466535)) (node (lf 15101321437) (lf 1062939679261229092) (lf 15101321437) (lf 15101321437)) (lf 3178833)) (node (node (lf 106113677893785) (lf 806232303625043980) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 6936714439023520940044) (lf 106115557138589) (lf 106115557138589)) (lf 17114652879) (lf 3441023))) (node (node (node (lf 1543626759) (lf 1135014320159031342) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350181) (lf 135800424005664) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480269) (lf 96767358402586) (lf 15906480269) (lf 15906480269)) (lf 16980353213)) (node (node (lf 5838725143) (lf 85771571560476) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 792710503452475400) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 84667764604954) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 34636831121423) (lf 7084387486198430908456) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825541145) (lf 122052099489800) (lf 3825541145) (lf 3825541145)) (node (lf 59930162520133) (lf 1062946276330995760) (lf 59930162520133) (lf 59930162520133)) (lf 3195229)) (node (node (lf 1351843) (lf 98415686582284) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 990868890010025996) (lf 4362592287) (lf 4362592287)) (lf 679987) (lf 126456924602470))) (node (node (node (lf 221195) (lf 107214866939962) (lf 221195) (lf 221195)) (node (lf 15906218149) (lf 98417297113124) (lf 15906218149) (lf 15906218149)) (node (lf 184725470445649) (lf 103365099356196) (lf 184725470445649) (lf 184725470445649)) (lf 17047716064)) (node (node (lf 12416458905) (lf 92368641327144) (lf 12416458905) (lf 12416458905)) (node (lf 483379) (lf 1062927584632881160) (lf 483379) (lf 483379)) (node (lf 9298167940976811344076) (lf 8117360113933724549152) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3506485)) (node (node (lf 87421577519247) (lf 2023432) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845873339) (lf 8190993956846249820172) (lf 16845873339) (lf 16845873339)) (node (lf 1612353544697692198) (lf 122052099489860) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3457383)) (node (node (lf 99517413531813) (lf 1112485874513608718) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 103363622961166) (lf 1581121) (lf 1581121)) (lf 8389566565) (lf 878294296783290396))) (node (node (node (lf 9961593097067773902854) (lf 1008923977362178134) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189316623) (lf 96762392371248) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641470535) (lf 12617121852) (lf 52232641470535) (lf 52232641470535)) (lf 3178761)) (node (node (lf 981886983818403986) (lf 98965711093812) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1098981675319574692) (lf 84667764260872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105785658223678075989245982) (lf 8707854082677108604960) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440961)) (node (node (lf 53328528793625) (lf 16576462856) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 6936669403027247153164) (lf 68723839311917) (lf 68723839311917)) (lf 59930565189677) (lf 3375481)) (node (node (lf 11745435815) (lf 12013928496) (lf 11745435815) (lf 11745435815)) (node (lf 12953526433) (lf 6493992582353198022670) (lf 12953526433) (lf 12953526433)) (lf 974935) (lf 878304192522305566))))) (node (node (node (node (node (lf 286727) (lf 107212987826206) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 1466436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 8117306060842591354894) (lf 581699) (lf 581699)) (lf 1693419988264583224)) (node (node (lf 96217938927759) (lf 1144031966183538774) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450159) (lf 103366106054716) (lf 1450159) (lf 1450159)) (node (lf 14430134423) (lf 655428) (lf 14430134423) (lf 14430134423)) (lf 3326217)) (node (node (lf 51129505521691) (lf 102264245977146) (lf 51129505521691) (lf 51129505521691)) (node (lf 417831) (lf 87965628104712) (lf 417831) (lf 417831)) (node (lf 8265145767599913156766) (lf 8117360116132747804708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227973)) (node (node (lf 53330676293657) (lf 135804450734088) (lf 53330676293657) (lf 53330676293657)) (node (lf 95507501207548606221221916) (lf 8191048000041778364428) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 68726792429613) (lf 3506553))) (node (node (node (lf 872488965) (lf 878307491996762156) (lf 872488965) (lf 872488965)) (node (lf 12416589993) (lf 792718200235491354) (lf 12416589993) (lf 12416589993)) (node (lf 876635) (lf 1062927584633323534) (lf 876635) (lf 876635)) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 138551552344184) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 135805524607046) (lf 62125695688745) (lf 62125695688745)) (node (lf 8255168603) (lf 8707583863400931000346) (lf 8255168603) (lf 8255168603)) (lf 3473689)) (node (node (lf 121506840682637) (lf 138548129792120) (lf 121506840682637) (lf 121506840682637)) (node (lf 1368215) (lf 999895880608120840) (lf 1368215) (lf 1368215)) (node (lf 15101321377) (lf 990882084149657636) (lf 15101321377) (lf 15101321377)) (lf 3342673)) (node (node (lf 123708011454617) (lf 792710508217499660) (lf 123708011454617) (lf 123708011454617)) (node (lf 103915996946589) (lf 8191093036038052151308) (lf 103915996946589) (lf 103915996946589)) (lf 15436726446) (lf 107212988088350))) (node (node (node (lf 10134610055) (lf 1026927929504596020) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 1112511164489383968) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 129752707727386) (lf 5436465167) (lf 5436465167)) (lf 1720444884832141374)) (node (node (lf 14429642899) (lf 774706006990356510) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 990868890009567240) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725718556701) (lf 8707854079378573721626) (lf 68725718556701) (lf 68725718556701)) (lf 3424553)) (node (node (lf 52228882882575) (lf 837768494254080052) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622745) (lf 999920069864292360) (lf 12416622745) (lf 12416622745)) (node (lf 13134604257418382426148) (lf 1062946276331094064) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3318163)) (node (node (lf 24741763391523) (lf 1112511163147206668) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341871) (lf 999876089399001100) (lf 8523341871) (lf 8523341871)) (lf 2056439) (lf 138551552508028))) (node (node (node (lf 9887652997285959254020) (lf 1008913531800387648) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 990882084149420068) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 122056797306916) (lf 14698569875) (lf 14698569875)) (lf 16913268928)) (node (node (lf 50029859659795) (lf 954857688666898476) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466531) (lf 12616957960) (lf 1466531) (lf 1466531)) (node (lf 9298167940976408625308) (lf 87965628399648) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3473719)) (node (node (lf 7010483411371519295630) (lf 98417296834568) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 96766418878476) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892521) (lf 1062971565098647620) (lf 1892521) (lf 1892521)) (lf 3244397)) (node (node (lf 125905692565637) (lf 1112510063769780238) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568160) (lf 122055320911886) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16980549861) (lf 878307490923020316)))) (node (node (node (node (lf 1106053) (lf 878304193193394216) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 655411) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459212463387459588) (lf 792711604306575374) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 1135030264486920288) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702671) (lf 1062952878165819452) (lf 11879702671) (lf 11879702671)) (node (lf 1843415) (lf 655430) (lf 1843415) (lf 1843415)) (lf 3260685)) (node (node (lf 33537319477261) (lf 105562780860480) (lf 33537319477261) (lf 33537319477261)) (node (lf 974871) (lf 1062937480237678600) (lf 974871) (lf 974871)) (node (lf 1843297) (lf 846766894597242916) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 88521357631633) (lf 806222408020246540) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187757) (lf 720652910756888588) (lf 106115557187757) (lf 106115557187757)) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 4630618117) (lf 1035935128222482476) (lf 4630618117) (lf 4630618117)) (node (lf 12550774947) (lf 1112479278651703328) (lf 12550774947) (lf 12550774947)) (node (lf 1794253) (lf 1062927584633339918) (lf 1794253) (lf 1794253)) (lf 16980598973)) (node (node (lf 14161240211) (lf 711654512695427100) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 129754385449040) (lf 62126769446957) (lf 62126769446957)) (node (lf 16846135515) (lf 792718201376342042) (lf 16846135515) (lf 16846135515)) (lf 3195163)) (node (node (lf 8117414157133615939724) (lf 7822176178857304195102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543157) (lf 990895278289027080) (lf 4362543157) (lf 4362543157)) (node (lf 1843361) (lf 8707854084876131860516) (lf 1843361) (lf 1843361)) (lf 3539285)) (node (node (lf 8265006124671624773776) (lf 98415686483980) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808194401697964) (lf 8117360102938608271372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 202317723697200) (lf 107214464483380))) (node (node (node (lf 9740061028098481635332) (lf 1135014320561684532) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 792723697793630244) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827023) (lf 10737975328) (lf 1827023) (lf 1827023)) (lf 17114816735)) (node (node (lf 7895918115861830975622) (lf 86871083188254) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864788446912544936) (lf 720654007852449800) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053766869) (lf 738678304516898848) (lf 139103053766869) (lf 139103053766869)) (lf 3522863)) (node (node (lf 88521357615255) (lf 135801497608240) (lf 88521357615255) (lf 88521357615255)) (node (lf 864792845361676440) (lf 5903597691702104670220) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 130307497681061) (lf 990895278289092668) (lf 130307497681061) (lf 130307497681061)) (lf 3391845)) (node (node (lf 55528357437477) (lf 9530433550) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 8191345237617185357836) (lf 17114341567) (lf 17114341567)) (lf 1728691) (lf 878300893584719896))) (node (node (node (lf 918820095555379332) (lf 107215269593152) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 1062939679999754276) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327672045637) (lf 11811733552) (lf 64327672045637) (lf 64327672045637)) (lf 3252619)) (node (node (lf 85232590957988797898440714) (lf 94567664582700) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93091568025198314593337380) (lf 14764703752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 1062937480237973536) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 8191210140627843072142) (lf 98418102239240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 9395896332) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255283307) (lf 1062970465587003462) (lf 8255283307) (lf 8255283307)) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 16577151002) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575601) (lf 6493974567954688507918) (lf 12953575601) (lf 12953575601)) (lf 16443547829) (lf 107212853608476)))) (node (node (node (node (lf 1204359) (lf 1026927928699289640) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 14765416540) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12027664488512300269574) (lf 8707655914397899292686) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980598971)) (node (node (lf 97316511015053) (lf 125357412778084) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564847) (lf 135805524607044) (lf 1564847) (lf 1564847)) (node (lf 1843353) (lf 14764703824) (lf 1843353) (lf 1843353)) (lf 3211535)) (node (node (lf 10478164998020239958042) (lf 1135023663994601556) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515671) (lf 90164651393032) (lf 1515671) (lf 1515671)) (node (lf 53332555735073) (lf 90165322743844) (lf 53332555735073) (lf 53332555735073)) (lf 3162443)) (node (node (lf 106113677910161) (lf 16577036300) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100906021037) (lf 8191075021639542636556) (lf 139100906021037) (lf 139100906021037)) (lf 130307430383788) (lf 3539325))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 1105927) (lf 1105927)) (node (lf 12483657890) (lf 846764694902824992) (lf 12483657890) (lf 12483657890)) (node (lf 119860593524930) (lf 8707863079980758712334) (lf 119860593524930) (lf 119860593524930)) (lf 16980549821)) (node (node (lf 2080579607) (lf 954848892573876252) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333678124) (lf 9395339272) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070875) (lf 8707655920994969059354) (lf 14967070875) (lf 14967070875)) (lf 3490079)) (node (node (lf 18144022454287) (lf 7084324435803647606824) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 122052099473416) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 96762392510512) (lf 15504023779) (lf 15504023779)) (lf 3473751)) (node (node (lf 2617548835) (lf 76973800472588) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 8117414146134136815628) (lf 1564735) (lf 1564735)) (lf 1007715) (lf 117660831580246))) (node (node (node (lf 1188972293469052932) (lf 1008913531397734458) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15906250925) (lf 846775147242684452) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 122056528871456) (lf 184724396580942) (lf 184724396580942)) (lf 17114833089)) (node (node (lf 1261038684137005078) (lf 810740301567524904) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 864788446778294416) (lf 78069889089544) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 139103322218653) (lf 8707601881097975398432) (lf 139103322218653) (lf 139103322218653)) (lf 3309873)) (node (node (lf 122606352326807) (lf 135799215603720) (lf 122606352326807) (lf 122606352326807)) (node (lf 11585104751533025091634) (lf 639588117598289932) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 1062952873400778812) (lf 134706081079461) (lf 134706081079461)) (lf 3359079)) (node (node (lf 88255274378863047984037892) (lf 792711603165724686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 87970459942926) (lf 12819226783) (lf 12819226783)) (lf 8121131109) (lf 107212585238552))) (node (node (node (lf 1171471) (lf 116561319690324) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 98418102419504) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482325) (lf 129754184122416) (lf 16443482325) (lf 16443482325)) (lf 3358983)) (node (node (lf 837756402579759250) (lf 864786795630952494) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 792718200033984520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664186958) (lf 1062937480237989920) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3350935)) (node (node (lf 35736342749213) (lf 4563820552) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977645) (lf 5903651734897633214476) (lf 35738221977645) (lf 35738221977645)) (lf 68727060930667) (lf 3359091)) (node (node (lf 3154452519) (lf 12013830180) (lf 3154452519) (lf 3154452519)) (node (lf 12953559201) (lf 8117288046444081840142) (lf 12953559201) (lf 12953559201)) (lf 991351) (lf 774706001822973982)))) (node (node (node (node (lf 1597587) (lf 1135014319756378152) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 15839158380) (lf 11879653543) (lf 11879653543)) (node (lf 647235) (lf 78070023749646) (lf 647235) (lf 647235)) (lf 68726792364093)) (node (node (lf 96766755192972) (lf 1135033563021803622) (lf 96766755192972) (lf 96766755192972)) (node (lf 1450033) (lf 135804584968262) (lf 1450033) (lf 1450033)) (node (lf 6241869907) (lf 129757136912476) (lf 6241869907) (lf 6241869907)) (lf 3326223)) (node (node (lf 103914386186381) (lf 125353990160484) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466519) (lf 1062939679260966920) (lf 1466519) (lf 1466519)) (node (lf 15101321437) (lf 90165322760228) (lf 15101321437) (lf 15101321437)) (lf 3211601)) (node (node (lf 106113677893777) (lf 720652914179440652) (lf 106113677893777) (lf 106113677893777)) (node (lf 139101174472885) (lf 738667309266403340) (lf 139101174472885) (lf 139101174472885)) (lf 17114652847) (lf 3539327))) (node (node (node (lf 4764852231) (lf 878304193998700596) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 87966299349024) (lf 26941055082509) (lf 26941055082509)) (node (lf 129757137707148) (lf 103364428267546) (lf 129757137707148) (lf 129757137707148)) (lf 139104664527069)) (node (node (lf 10268893331) (lf 85771571626012) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526737) (lf 846753699786227720) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332555817045) (lf 1062934181703090202) (lf 53332555817045) (lf 53332555817045)) (lf 3227941)) (node (node (lf 52229017165839) (lf 7822257249148155150376) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639529) (lf 129749620408328) (lf 8120639529) (lf 8120639529)) (node (lf 55531981545509) (lf 990888681219342384) (lf 55531981545509) (lf 55531981545509)) (lf 3277149)) (node (node (lf 15235063971) (lf 76973800554508) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 999876089398984716) (lf 8523358271) (lf 8523358271)) (lf 111830139851395718072385586) (lf 9664593931))) (node (node (node (lf 1155085) (lf 1135014320964337722) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 90165322604580) (lf 12684992653) (lf 12684992653)) (node (lf 5839167571) (lf 11006410788) (lf 5839167571) (lf 5839167571)) (lf 17047716032)) (node (node (lf 101165808427158) (lf 1134999474738790440) (lf 101165808427158) (lf 101165808427158)) (node (lf 417827) (lf 10334978056) (lf 417827) (lf 417827)) (node (lf 8265136760400524181660) (lf 8191147090228696973344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522869)) (node (node (lf 105014032031887) (lf 87964353036296) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325083) (lf 8707502790911056789516) (lf 12819325083) (lf 12819325083)) (node (lf 1892579) (lf 129749620408388) (lf 1892579) (lf 1892579)) (lf 3506535)) (node (node (lf 95119098552453) (lf 98415820701710) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356162593) (lf 9530015758) (lf 35738356162593) (lf 35738356162593)) (lf 8389566549) (lf 878296495806578716))) (node (node (node (lf 9961593105863866925062) (lf 1035945575126450262) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 990888681219186736) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232641372183) (lf 120958896275516) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 981886983952621714) (lf 864793392700719162) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466995) (lf 1062934181702746120) (lf 466995) (lf 466995)) (node (lf 140202833862815) (lf 8707863089876363362336) (lf 140202833862815) (lf 140202833862815)) (lf 3522881)) (node (node (lf 53330676293663) (lf 12013142024) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 693631312992616460) (lf 68723839311901) (lf 68723839311901)) (lf 68726792478765) (lf 3408249)) (node (node (lf 15503532199) (lf 11812134960) (lf 15503532199) (lf 15503532199)) (node (lf 12953460897) (lf 6936714440123032567822) (lf 12953460897) (lf 12953460897)) (lf 2089207) (lf 878307491057238046))))))
set_option maxRecDepth 524288 in
private def p26514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x397c3b34e618a52138a35dc6f70d75397e20f861d0a3e3976328865c9cb7056c2934e59985e187c6154e5787c2063272ac2390032024a728ce270ccd1ca61a184008d4b1a943944e2f838608e2293c5271c5d38f632885a88fb71f6c0cb87e69c671944332476580661d926d9c40b0ba1355e12d893c972304645c8806e8de31e343784d558696100267ace2703612e4621780f88ed7004407e441f883e323a3b4c033037a3952379c76f0de51a4e37b8692883f107c2238be0883f107c222876902b6324a3b4cc7b1cba1d9e2228c928ecb096c03a473d8c9a16a235cc76f0d71110611c8e33046910963c6873c883f111c6ab84450882108c20f8c2f185a306c67986510b1630ac3b287690f1a1dbc369873f084a2fcc29384411cb60adc1ee8664884b108472c441f98f6111422084250846107c5c88b3f167a25ec4be8e3d0a4e194459d850b0a121dac25a8ac3012a02340488049008e0a7471387669723107c2238d57088a11043838d711c8e2f1c04a894b853202423b3c60303620374330832b0b8a190a383c4411ca1107e2238d57088a11042118421083e2c1c59f8e3d0b16395c59d441f888e355c5c884450882108467a83e11cba35543b287670ed21e343bd876f0da61c7c383873f056e0ae413d82090126006c0248047083e39646b6441f88ba111454e8a9f0882143c20f8db30abe12b425785a909161744329863508ee0cac4a5834b093136ce21d8436883f107c2b5853b1b66357272eccf50846111c6ab8c950b1619441f084410eca1e3436982b71cb709ec2d44e598a2e392272bc51702261da46d884ca9cab096c0f44e538a46142a67ac441088a33d4728c6511c830a642d44b91853e11045c883e11c821e3436982b704f6393e05280909c7b2cf4679c4ab0ca238f25c8c445088210942118cf5172219446798e4d895638f26abcd57185e091460d4d57847639346ab82411c96343a726c23b047a09146928e4b853224f2724c1130995391e0138e229c870d4411c4d55884635c47218d549c8b10ec04a812700dd390e122858a9c831a2c3b284230b162cfc5e48e3f804e018a71ec51d0a15388e2118e229c77180c2ff85049c7302646cf4e1d82b6387271bc02700a538d61ad80fa972333dc3b58b908d631dbc3584e33837a09e2718c1bd047138be328850a9c5b18bc31b85d09c5706f40f64e239c46018a3b5c61f0ed538a6147893c8ed7093c08a858b0ed60192713c3f107fa0caa712c2e905ce008a711c76b0b15388610881d49c3f384c6c44e1d8532024a70dc299011d1b5e3a386d69c3319442824df7805e37da70bc43d00e9385621c84369c2705540ac832a9aef07e46bb450d8a2e1172284c50d08661422306c60d0c8f17e43234e1185c60d1c17c46958d2a1e2c33e4e0f862e0c540b8471b8e3610a2706c7050e3d382e0178e0980c6115c703c6930dee1c9a6f3c0630d1a014c340c77b0d011e666f387989c0b1e343b246fb8df60bc21acc2dd01ca0d62701c2dd06b138063cd87989bff12a40a280ea9bfb37d40314dfb8d2e1c163c687049bf31ab43444df780c2103c6fac6930dee1c326f9c7130ef61a626f8c5fb1aed1bfe37f87010f2d1bae3cd86ea9bdf042c6204ded8a9617426f5c0bd08be120a0b6c16d05e1365e23a85d085df17dc19a82ee87b30f642d347318bee17646c686071bce1cc236fc2170622365c36146758cea1b7a178c2db05e137a63c98728873f0b8c1cf83430bd60be2370c3110c0e1b846f3c79b0ef9086619f85f704311b263ba86c89bcb130c0728c449bc71bf43c0c7830f013786339878685fb0b8c17e42198432181c6efc6c90eea1e126eec2e306860be26edc33f0bee0b6c2ed81cd05df181c177816d8db61dfa0b4c169064605b261fcc3f021631fa6ecc6750dfd1dde39b875d8eea1d72352c7930d4919e633c87770b7d1bee37d86db8f261b6a6ebc6790dc20c42363c7830d8d1d5e3cd87569bab035c1888d970d451dce3ba87729ba7044461c45cb8b960caa6e8c5a70ac20caa354c10b02063152339c6730d51373e17285ff0c32174217bc2e305ed0bee17182fa9b9b183c1abc2dd06ad372e3ab879b0d4537260e782169b8f1d5c3cd86c29b8b1b0c6e1c79b0e6124f60de8232837706ec103493b896203e217ac2e305e924ae495893b06e224f26e0c5e90c851be61888d970df136fe1fd83ef065536f613a843d006601c26ddc7671b731dec3834db784ce01c215ac02d047e018c15a868b0f1a1b4a6dac2870b4d36ce01584108cdf018c346866f0e0e10426d8c76f0e7d36be2028543082136b62028543006210426d5c2630b2d1c2e38586c18e8e1b026d4c4b30ba1369e25b84368d7f00b435f806380b2018a6d2c0311b47084401d80529b43016c03f4d9f850a023a6cec4810b7e1ccc6cdc7930ef11c3e3c5870e9b331af43c6867e9b2f1e6c3704d95807e01fa6c9c6891b231e2c34a46ad8f161ab26c7c6af0f1a1a5a3b5c76b0e8e1a4235fc1d70d1a1dec35f474b8e9a1d2a6c6c45f090107fe30081ff06550f561ea861906c5362e2f185831b01362622980929b0f0e6426d81309b0b0ef40bf83ea9b0707ec1404d818a66151a6bfc2c91afb01ac13c4d7b844e087c195494d8bf617f44a64d79865e0d9c1f24d778a661572302c5f70c09250e2fb85fb1285) (q (ReplayFast.packedGroup 6 0x26c13780729e3b08fc0314f1b838614e278cc52b0c72138a78bc44d028a020278ac61706c5386e2298e1a9c73114c71c4df59bea1042789c6970d16018a788c6390b313c3e20c827b0ab6169a786cce5086d3c2e14c82389e1314ec208436189760d8407e4f07889a1e6a782c20900a53c0e12b85969dcb11347724f01847e0844774cee91b353bfe20c8efd9be6365277dce3f1d0e38da77cc25704653bde06e81b29deb05440494ef389721742778c09919e60a3c745815902aa384c6bd83f905a93bbe14c894c9d0b14cc0fc855d0bc618fe3ac86f50a8d18c621c85930c7e18c46728e850ba13bb621c85510a96339427184df0c62365a775c23f1b4a3ba67438e3e9dcf1c143408ec79d8e38fa772c14500f93b8e12e85969dc3364c6ca4edf8d16019a76ec6330ba13b6e21c86390b253b6629786669daf023c0c780929bdb15446f64ecf9d9e104276ac42b0b2d0c463ae83109da70234023832a9da339dc30b85989d9f14ec2cb4ecd850a2532077c4a301dd3b2e24e84c89d931a4c030407980b209ec11a823306a206d403c868900c101e6356866900f203a2763c02f1b36073c2084ec58aa6165a761c3d11ced3b06388868b00c13afe387867c9d7b00cc133806c9d7719442d14eb98c360d8a75bc0c50192008a75acd9100f91ac6358869b00f93ace04d82551d62004c0364eb184aa3a3a6d3c44f1b4d399e1ee8e669d5f3aa4208454d8066096c03641bf837e153274fc2870b513a5638b87589ce7128c0764e5b8dde1e7a2c5c58b084e132a720c013046537fe0a386e89bef0ffc3334deb896e149a6c6c02700c135e601c807c9aef091c71f454d8a9a157c29c4cf381320a3c22980908f3700e46d042078ac2081a3c9c063000236823c8c1450e9e0016002807c8f1b00e43448d911b411b7e01386de8f1701646fb466f805e19ba3c1c4431d291dee221845885df176c1774779880a3a7a3bac4531ce51d8e2278e3c8a4f113c293475388a6396a3a8c5fd1bd51d3e02e8dfe8e9b17ec6bb455d8bf61572207c405081d104e2028412881b10142064411880a1042240c5fd090119262fe8d8c8c1317dc30446078bee181a241c5fd090517e62fc86488c9717e4325441d880e1072078c05d01e103a602e80e881df017407740ed80ba03b220ac4070829106e203841a8833101c20c40eb80ba03aa040c05b01010bce16d82f280f7016c03d407d80b601f220bc407082d1d1e1dc8d7880c30164030406580b20192033c05900cd1d0e2298e408e03113c67946ef8e021bba367c7010d9d1aae38086aa8cf71e0c33d466b8f0619aa37bc7830ea119c637b86708d3f1bdc34f44298f1a10a2006c78d00191af63c686bc8e731d3439c472d8e9a1cb2359c74d0d651c663ba87528e2f1e4c3bc40ab8f2602aa389c7930f211bd63c9874e808b1e6c02246e78e8e1bd2336c77b0cd91b963bd87128d431e2c35046698f1619a2371c78b0e8515c63b1857088531c6421446a18e2e10a2188c6e7062119ee37283108cef1b8c18840ab8d4202aa022c677008919ae33d8044801b19ac00646718ce20032336c66d001919a6334800c9b2b112c02d8d949d5b0f1c3064469881211a2058c2e901610be617182f88a73102c29c448b8c06122a745c4531d15253612e893c8edf17dc4a647458ede1d12755c25112793aa6382867e9d4f09440f64ce5895e3392752c42b0866137a751c0d1093138a61288e289d43114c14785a69b3f114c6cf4e97813610ec74b407f807e016c203867f0d2e1c44028805300fa01fc20b80b9078a07dc36f4e9f805e09342a1866e9d3b185c11b4e9b80b619fc34b805100fa034409981aa9d33026c21d81271d2f09540394e9580b23a5236fce3700a20cf436f4dc786221b943c186cd0501148622784ab0a42141a6ddcdc7042d16266dd85889d2300bc7484e95804e3a42343c6f70d0d3a4674884589d27047449d4e918e3e1a2c0304e8f850e08ca746c61f0995366e01d8e368b7f0c442df8d9b0dc507ce112832a83d707cc00981ea9d17012414d808e9d13179c3214e6b82ba0caa672c4ad0ba10f561ea8e408e0f1c1c20f8ce51cd6323c672c443088a16b46b8412f825e22c265cc505093212d46e046e986221c0437446af8f1a1aba651c25b1c951cfe1a484008d071a0c39f4b7d99462e345be8107176d328e6518103022232e2651cce50216328a743c67f0d171e343454e85881210da741c2391d030b941ea4e7f8a4e39f60cb86648e131cfc3b787089cf7005c0464e798c3e162a14ac295065539ce329829d0b512e161e68e7302dd0c8e1a5832301bd0d8e17283d306c52dde5bb810f020a044c5c24ca5853236225bbcca5022a04345bb4ca5972a04246524e7785ca0d8a73ac299046539ce18b84009ce3096c737c1bd046d1d6e3c1875a9cdb045464b46d98dee1b62735c449193139a613c82991c611de63bc85be883f107c22484431932107c22584430e0e2f8a72ac2991ca91ade3a686b69cb31d946944c7b9cb21742341c76f0d05107e20f8c7a80af109438f405580ae000402a4e6781a206c2191c32308011d263c087488e6b1e0c39a4e65837a07ba72cc40b086d1d9e0e18022883f323c20f84450ece39646b6861f1ae1398e30e8e5f8ca2148c32e4e59883e111c3b387071cb1394e3288e528ecf) (ReplayFast.packedGroup 6 0x12ac21a84cf02e20ca406480c51c5e08ac0114767819a031c25884ab0ece3ae411b823505ce070c14b81710652383a3b3c4b1095610d41fb863d076a0ecc27082e30be20f4c0b88329019203143b38ce4819b12c40638013019a08dc8078eb8819b0334807c3f71ff718f433340cd819a3fec06384ab0962004c805817106520c7c75c82390b3e3c6c707cce50a6f18d423b84e0819b3fec11d80c7095612c4009900b02e20ca418f8e0f086614ec0f3900d19ca14dc2a585a704f60a1c116900f04f201a40d983dd0cae138423580cca01f0fdc31e82fb0761403631a85ed09c13fee06384ab0962004c805817106520c7c21985a30cba18d47fd407b807201ea805c3d707a608e2804c47719c9133e19283d71c5d031e26784e108ee031a803c44708b140162178592818f133c0d683ff035610bc063859904c6027a7a2c5db1e893fe63c087709ed71bac3c74dfd805e37f42074e25886637ee30085ff0b4514e6014841f8072014a100c42f00ea004c11b40c7835a401426784b1095e0fdc7e283ff07e20ff40d584330cba169c2ff827b0526031c1008237083e39c404f404b809606fc672441f847619742ff81ad07ee0ffc0d5827900d2012c672841f0a71012e21a831f0096389220fc4e1035a0f7429d846b096212ac066440d9bf63652066c40d019a402480382b7083e1b5c7b5440d991a10343818d911ff236545f45009819a16b4803cc6f17b6365434b8705081a31b2066caed190e323c6318f5118e1031e32e85ff096212bc1fb8fc507fe12b4255843509160c7c06680c719ca070c11b85390046079c0348278a00b18040d683f7096212bc7e284cf1ffa38ba6c7cd911b291d3e78b8d8f0e9d38be11c8e2f05ce33927fec59f0cb9133e0d68433099e18d432b85a31ffa1262801cd95141540064f48d951545080621a801d0032004c06782009fff004400780ce9ffb180425684ab09160c7c7fdc55f19c93fe66b88cc31e2e30ba7fbc68900c533ce25784b1085e10d4219829919e6395475c84410472004c7224e55835a3f1472a4ff58b5a116a7f9c11b1fbd3fc609985069fdf127422284289fdb1a343458db90e3e103c22b846b0a1e13827f5c03f0831139e36f8e3e89c3138421784e69fd300bc7c34fe7850a0fcc1694fe5807e105a7f1c263046d3f86703845a8dbf009c01c879b00fa38dc02883c5016e0a840fb86de9fbf10bc7eec35b1fb703f47ecc01d046d3f5e01d84169fab38342074fd382163f4601780609f9f0d6c07e4fcd8bae1812100c0231c4a080419546158c2a10da7e5c3c70c8d0a76007801903e1056614e815901213f2621d812709bd19be202866e9f8f176c3034fc5879239da7e1c5df06720dec1784fc18bb2035c6f086069f7f17ac30b8e77062a0f444a682f687cf0efc1f34fbd877a0f9a7ddc3ab1c213ee62ec8f8c9f6f03cc1b14fb58676181c7d9cde307cd15ee2bd86a09f6314bc24c4faf88461c8422c4fad8b5a1dea7d5c44708b21a7c6d04f6380b605142548f6300f93e5604d80729b5f1a343458db91b5e3e542084fa98956113c21b4fa7805a09340314fa588a6169a7d1c29901453e7622b820d01723e72679c28508a638e467984370032054475c82389f433dbc3bd4f6d82223db47b94f718a523dc27cfc61d0b313e762888f9a9b6f00cc6db4f9b8b5e1dc47ccc75b0e6a3e5e2ae85bb09013e5601d867f0e2201440298419067a3cda0b1c51d0ca21c042b5866502c615846df44a18076127425046c5842e1b142a34f93807600ac202867f0e221c7c028841708ae034c28a818300c21e2c34687331b72178c20841b18132056c0d84f8f8a563e3a7c8c4b109bd3e3e1ff86390ccd1b1637a86c49e633cc40d64f8d8c0e378c1f24f8b8a3e38627c4cf891c0e3dca7c4c0271f0f04440304f858cee115a7c1c4b101f93e0606e80db065538662278e189d6b3ad433e466d8cda1a327bfc45102b602327bec3ff03653dee1ff82d69ef33ad438e469f8d3e1c9a7bbc44f0a461944099850a9eeb1c746c88d789ee7145c22b46778d0e1c9a055c00d015619da7b8c63909b93dbe37287209edb381c0304f6b8e4a11627b4ce0700c53d9e25184288da336443684f658e0636447a54f638d3e1c6a7b0c02b089635e47afcdfb08213d262f78f48800f001c0294189826606227a8c02b1ea13d7630b8e769b3336640eb470b8e16075a7aac0971ea93d6e10482d09eab09547aa4f598d0e014a7abc52309313d56142808f1ea700641194f519b4a150c7574f4f8e0a10427a6c6e90f1112d625a84369e9700fc225807c8943128424f802b082e014405c840f0822105c20c846f0a6636727a4c1e505ed3d1e21d812100dd3d1619a86069e8711ac2074f418e26188a79fc26f00e13cf634f87409e77095403a46bf8872165a14ac53b0d7d0a46148829482cb058c0b2832a9d97144c7654f398cfe1a2c6c64e6b8832106c224848082bf057c735472b88be14cc23885470e321caa79bc1f91b761d32399c45f090211c46f487329e6b1ba439d84810c92127c26446b1894604dc35880ea9e670354374873a9e6304cc03e4f2f889a04fc03e4f2d890a11a2795c03f089604dc0818f2980fa364c0304ea7837a3a9a793c03900a13c966fa80609e4310f47904f23887a09d401980749e43098c03a4f1f887a))) (q (ReplayFast.packedGroup 6 0x1ba2732c13f017d395609e8d789ca30d6c11a4af788962bda720c25d1cdd38be2a98e23887a37de13a85969a6700fc6c8870f1e1e3682689c097050a344c72080709a2710ac7aa4283846608dc1418ed09a0310f413b807281d7128c08380ea99e7044c289849d1d1932ce015840e982300bc2074c0d8a6615bc74a8df095ef1c3c6c8803f1fca01f423d8ff093d300e436f81cf1c6d278e0de835b046d277e01d841893b3091c0314995848e388a4a1c5530b2924ce088874189963b243a0493181a206ca494c63b0b29245625588ed88723dc2473c0bd0c91238e805816e915b04847c848ab88f63a8a3fbc039088e1a243468d910d02368403e8053041602dc1e281f70f230cf46ea4767821205523a7cf8500a11b8611181ea8d9f085c6ef86068cc7399413c45bf85e61b6c2df466188be11c22dfc77f1f8d13460e68d1c899f0b1411944af82063f421c5c1cf03a20e2a256c3b91e990f562258fe486ab111c22b4353828a35e2198c03305db096c038422f8492019a115c43b024e01ca063c5d90c0d030621d812b00e902fe01c8eb500a501a60668bb2809718d4333403585da00d431a804b037e0d52025c0350c7a18d405f804b0c7212bc258827900d2389425640bf896210cc143822f1d0216a2034c3530465012e01a863d095e12c40258fc51d021992025c0350c6a0bb4025822f052601a4300859f0cc21992034c4ab0962012c01a8635045e0a6414b80c109a6080411582ed086638942d18657035e01a405f83d4818303040b8407980563abc105403585da012c25784b1085e0cc426885bf006a1d942678079018e199c0d2806f002608e414980db1c4e15ee2ff865c80f30fdc2bd4035806a0fdc33340358b7e0cc4176804b095e12c421780c70cc6166412e80791c4a17b471784ad014e00d405f4663809637dc25884af018e199c176844105263894330c0db1c4d16fe06e804a8af7097c1da40c38d9e1d8205fc435018602fc01143d581ba029a1aace2519c90d4e143829704f239dc11b4331809613840ce866685db012c4ad82e50b8a08bc14c827b01a228444e684470072368434c8681140e082e015805083cf00bc03140b3888e3682053c293052e0caa041c1290c7a138203cc6392009012e25884af010604a409384d3041601e414f82ed0106012c25884af0252134c26882971cee029c7fe8352814f020c09484b1095e0a5c73b810103ce01e4198824700ca1a4436b829f0416012c2e985c50b82049c2698279052609ec05386671ffa0f740cf8e27128623b415988c711c622ac47880b303f20cf416e83c10dc10cc60418129096212bc19882971cee0a4c13d81e700f20a7c105804b0b8a170409384d309a204040b98c8d1fa21a4436b86671ca23ff41ee819f01660d4c13c80cd11ce22ac47882b3067a3f021a9c1bd0aaa08dc2b581dd0be50cc603c829f041612c425780830252049c26982ec83cf082c041812703ce2dd2176c0c70881079e03c820b009612c425780830252049c26984d1053e05cc33380c7014e067c1fe84411ffa2dbc2d681e70bde0bd42b581bd03ba08da0aac6ad1b2211343c840b18d161c7c22c407980f2082c0258433096212bc0418129024e02c426984d1020212ac24d85f31bee031c175844104f6199c5b383dd07fa016417a81bd046e31b411d84051fa21a4434486e71b2205541768c0d182a305c1c584450af619ba176c4470f362c9c1ea8af682ab30446a283d5196501e62588433010604a409380b109a6012c6fb820b014e13440808173096212ac5ed8c75187a2d9c2aa814518ee316c13c832907aa00b449487f702aa02d403c420b8096020c26985512009079e47e88ad122a233c49181d7866602dc7e04155926624c449480a986823f02053c1910ccd012e21984b1010604a405884d102aa08bc14381e7095a012c11b825d0476134c2688129024e040480281e704f61984053898f0a6d029e25880a7133214da053c4ab16ce14ec05389c50a6d029e24d8f17028a1d3c34b800900060b8405480a70d5e1af45b48993132a2d940768ce503b2075c1a983550a620cc4176820b0b7d1986802853b0cc2152c67281df13bd1986802827b00ca1a246c890030a6f152c67243d59e2e1d3c34b80031dbd079e301849883bf00bc792404b886612c40418129024e02c40aa84ad046e08bc143827903be079c149804a83bf055411782870106049c09484ad046e09e411d84d307aa10cc25880b103be07bc01281bf04f6049c269810119ca199c1ee899300ce1a4434486d71b22400c4f489e313b216b415b41df8526077c02544ad85ce070c67243d59bba199a117c6611c5d055625884af010604a426980c79d023f1433140b185323b5c00c823905ca0f52041c4af096210cc06382990cc2020c6798e550c72401475c900d1c5d020e0638537095a12c421a83f70c7a096412f81b3035a138404181550ece17c41d880b1006a08bc011476784be096414c86611c5e08bc25684b1086a02c401a80228cc310cc30085ff0b5514de14c84ad096210cc11982350032070c0478d89032e3ae431e83b509c217c46e78660899f17c417d4329849e093468040cd819a34cc1248d0a819b090c11f8d12819308f45d440c7818e12c42558435019a1d9c06483d3045e3adc0b840c98ece033406385370962) (q (ReplayFast.packedGroup 6 0xa2c04883cd05a51aa63548dd3188928a61f983b4944f10bc2cc4a2582a203ea50acc55022a3132507c3f9044e0b5a500c6410b2927d601785039ed2116227fc4ff0a0612624e5c26d203d256621c8f0c929f044476546c188561662209c451051e38f21c3d06d20810e1622284a90d410c26254813901d90c1e1428234860b132c210845683b30ba417280fc829b3aa46594045808a05320aec3dd0a5e06b2022c04504ba08ec01780630d221b044ac8e2113e905364fd8257008b01144e54067823a054473d893a808b0114033853b02ba05340ec42d989763bca022c04500ce14ec78e855313e90116022806702ba0b644a78305025214ac776430582ba01141838304808b019c022853b02ba00bc0ec8f1d20d2090c03186910dce0e1a0a6cf1d005e1044386869300c6090c7258a54808b407c033815d140205341c2814d0a76283c017804506121a346dc8413098e40921c3c3870aa628aa0ecc53b14e207642a98a4e9403019c5008a2514524092500c0670a76057401789fb1e3a37d42ab8a671fd228aa379c2371d8608ca335c5151da10e1653e8c7d147e3fa43798386861300bc03180611fd20e1451b4307823605447ec4305944e37e453f42ff8e3e3b5a033c15d0b2a187449486bf142a27ec50082dd05b600bc033404585ba0b6c017814d008a28c451b806784860454033414d805e2a3453f8a4304860e1c3798062808b3fa40888517008a1a3c7c48db101b3108426540459bf20c2417f8307060a101402c8fe90222145c347868b0cda1ae46d8871f09963fac24e866b008a1ad4351814d01b2062a0aec15d1397283c4e54fe19fc2018283fc45102b6024283ec015004207a2769c5ef05ed384e7098ed2a0f7180c065832a9b7f18042b54a25944a37e45214a298222040c51443db8cd219f20aec2d920f60a1411981c1003208d42298dfb0e86362474083db02ba35ec6df82cea0f70a1483ccea10c760fd42ca90778aca0b3a83ac02f20da1dea706c4111c1a4132839c61d0b291c2e018870a9ec711347b14fb986763ee2358c1070d6140d62f290349f1b0ac47c64793888e1e4a732c44d1cc93fae2218f729d77113c75d4e21805238821c4c24f07113e460838f909f7f175c3034329848e0ca201ac52d00690bbe16d82ee972302545c8464b88963faa1e1c3c30c95278e12c89e2810714b40414f2d872a3efa0acc45302b137ae2598f2c82a7054c6f545898b121042801c43b2005408e1ce90229f7717ac7dd4f1d805e3c72838d06d08b141be17c81eaa0db3834208506b88723c420ecc02f0492076403150698aa62952507ca0f12b1417613085989e3b3c7411f81d98d221b040ec4a0f941e2854017840500b60b8416f80390cd21a2471f823b20ba27d4126824920d1417682e8b7d13f54176202802f00b60b8416f80390cd21a2471f823b141e285482e824320d32874500901f8872407a7ecc35b1fb203da1c3c243070d419e14382d2941f283c4ac8447005e101402d82e105be00e4334866d0e061c7465984c308ad37e60858fd31bf203ba832c2871ca103be17082dd01dd19b617082df005e19b47e843d987b2168a831c7030821076616f82db005a0762830c4050f15417e223840500b60b8416f80390056116433887269c430b7c16d8e2087130b7416d81150c3e0e221c3c2dd05b6043c1c3505d85c20b7c33689d8870f0f841c3505b8076082a82cc44313bd415e2ba86a0a0ab0084119505381f210cc046422b812a098c11550519cb613ea827c27b0f353a6e01c8e9aa09b11142888456a0831114820504b80723cba762c49d099509a61348ec4a09310dc6d9c4091b65411e8088d94a08b34cc33e4f5b84f63d6a821c407093a11243504f75888e3dd47b94eb98e061c346dc8d910d0e1c846d08053054e1162456c43b115903d607a8eb88e171c2c20850418a2a115a81fc4471ee540f6226807ca07711ac6084f599eb21c3272dc3c30c220d5c72d8646a073026c6de45a18b4210da5bec2871d551896307862496ef2ddc5be503789e2239a81ac4c30cc138462f88e10a067175c818c33f0c0d37363758dcca05f1dcc2d74f8d866e176c7c6502d8baa181a815c1f7042d40a62f582f6a04f181c31287130efd3c5e34f8f169f6b17547da464b8c22192a79cc02700723ce402950258a76077a699c44b1a65019e03383890de71bcc34750238be23772810c63b0b31407e3208598a03b1ee40114b9182a204645c8806f002e10ac046501b81021b4415b40e9826e040c04086970d161abc030800301d135466a882431781400e0959002a033048403a5017805a3c7280ac23b1c953f3e2588fcea02718d47fe4e358962048c71a501184f6355a1a9c44d06a5403e12f8072a00700cc801500d8ba2102c7d4500b84be01d2802c51708b5400e1388074869b0d341144ffd8c5a17427e0c03b1f821dea7f8c34705e9015e02b84ca8f231e6c0fb803900fa009c02880b7078a1e42689c2551a2500f601e813b00f93ad675a80509fcb08c400e80fc9f8f111c01c84591f8319dc0294f938ef619dc6cd4f91894604dc0764f71815a053c07c4f5584be3d36092806c9caf044c72b4f2584b224f2787c44f1ca5155e13989e28a9f155c2a785d09dbf0e540f54ed78a223b46222845a9d93110c7c94eb7885e165a74ac2dd0782) (ReplayFast.packedGroup 6 0x126467a8665095211ec099864509f903762978aa3154e00bc031868d1b72104429d86811bfa11ac14d80d101ba069402a820b0cca082401b90c11c3d0a6e0df852f15462a9c14d81bd2176054475280171d250a6e297849908a6021c14d84d3035a138471386350c5a121c2e841f39316263459f90150886071401780631bfa1a24346846b0e1e36e420885e3202611ec7d880db0eea3e040f980490ed50626004805f014a06245878e530476386c14c8f529ca700bc0318e45a11a1a32587cb3f161e2c7c221823f1c1614546e98b4a88ab0d0c19541898012017c0528e5308aa034480a8453038a00bc0318dfd0d121a34347868b0e1e1a046dc86b90e3e104476585e3211201541058cf71c8a0ac401b8cc3011a040c0c44455a02a394c0df81c5005e018c6fe86890d1a1a2c38786811b721c7c20885e31d96422467b90411ae2194472f8f4d0a46199422a8707074623a27a6c02f00c61a2c38f90411ae22a8c5538dfd08d6382c2878f731ade3ebc24c4ecb931a2cfc80c8b0e9ca7325485e8af29c8b114c8208d7102c212dc7294b9185ca0b9c11c494b80663d32286cffd08f1003e8298b908013143486180950012114c4a540098a1a42c4004815118850026004800f0a1a42d486140099d96143486190b105322bb472284a302660254229808f0032328c638800918c539167228c969d9742c464d40f188a2056c04940099b5a09041088ecb0e06002435680f0a17708e411982592175430e8588b6ea183167c2b55053801e004404a81510232414a845c02b0ef61c7c38e87210e0a1c3c3408cb32116104267ac52f19e942fe5518aa7215542f60158fc10ef6084472e50b18a1a3d548584f4d84e23d327aac09508a60a6470d8091001e00640a88f55047242ee7408742a173180c2ff8508a16f091430f858ca16b025470d50b1a1622d9a855c52f02b6194475d85090cca158485550b1a162110c5b650b1956e14348588b74a1671d346e5cdcb01ad42c65b685ad08b21c7c3828cb308d61c84340871d0e1e3f5c82d847b01a23ec2857c73b0d571aac06b50ad8076422a855c4891c4d422e015908b00a522ae340870f11553a960a8811d1d4a024a779c6611de61d32854c47b1e19422e7eb841920b602e4845504988f63ec2269c52b033e199c02584db0c5a134c8244e1d88a23872852c1511d25387e0dd8e1e876b0ed411683b098f7384417c85eb09c114362868c7b214a31c2853d081082142965768c9b2142328c63150a38abe168a850c02b1b5a150c120800784221c343858687000d3676237846d1b391ce639c8480a13707cc2b550918ab63c7614c85a698f72dbc286cf1d0a1a424463d8dd31cf6426c66d8ca3199236b4381909f8e1e42764ef8fa58ab60a647d2509b9cf6328c84c904118e9426638f87051b5a341484bc02b0e3e1c1420887210d021c74387803b13be416c0298dbb8e9a07e406a8dbaa12b09ec2d250098956147453d8a77201131ee2868b0321222c8c221896f12e6114c6518b111b5a00c42a18db9070e1c845938feb08ae2c94287843b0956397c70c862d0c6a121463d50918a1a31da847c139095213ea843c03b088600ac38f871d0e421c1438786810822277c029853b212141a6104856a9cbb00ec221802b0e3e1c7439087050e1e1a04659841113be3a14029450d8a1a39742c48ca318913c3629484989cbb143462c4df98a7641a2286c5ab210e328c72e8f0d0b1216b46fc8fad0a1a34826fcd08719463974786908f0e3e1abc2128589212a348c6908cf31a1e0a6412f8201046a37e4656509580561c7c38284110a761c7438785ad08863f04849c9df212308242ad856aa11f3c3427485890b5a3184015871f0e0a104465987210d021c7438784431f82416c7eb89df01a6422e32487770e993c3684790411ba6422c6b84e5da10e39742c48ca318c216b425e8f0c9cbb328c843908f20823974650508f8e424236340908c83ab001c0ea508d98d2369464a48ab9fae22ac82d4f0d88863c32845cfeb1ae9420e2428e189cbb147450f90831cb94226221803b13be014c107863ea10f328c57990858b122b8a841c43b09563864242900d8c5a18d480650818a7638aa834c2091c5700cc12d8e2a8b17091430f81130b154066221898b20823fac22b8b4b1692143c2559009837e4022809c417082a010c31fc5330c7e157278ecf1d16cd40263288e190cba3ebe24290129e3b3c745ba8b650b1316b42c44f1d853202942298b750b5a023c72780190036392c11c825901ea1c1c21b843f097a2adc5b68f0d80561dec7e0871f0e3a083c382870f081e10444ef8fd70bc637c43308ef38e5a1d7a768c6790ef916ae22985ff0c020a642d54ecb8a861c2a761c3cd0742100273dc443088a3502721c6511c8539e66ef86089c87148c3324e3d84b2392a2c4cdad0062150c1208db91f5e1622710c2451cf137e609c810706a239ca078ce4301e1132625184c89ba719443a14a8d887604843b244c9820e132252aca550a5218b431a8d97115929f621d901894e304ac63e42078382081a533c1bd14cd07ce10e81f294cf0d6c12c82308ed70a6c0ddc561037513e609c84a909f1080612f835b023e3f7c100876b00e9295621d8121147f14a451f4a4f8c6a1742521c35b02d528fe271900909c128de0878c529457)))) (q (q (ReplayFast.packedGroup 6 0x1c7c820876315b5136e3bc84db15a10b5e14f802f00b210143bc8717088e00e416b87590cde24e471f8dfd0b3a382c6f3833d0d121a4c2ba81f7042e364438d86cb00fa12fc3a584ed02fa14623acc717050e017c145809d04761b3c127823b088e1de4145802f0eb20b441fa820919963ce405f878d02f20d523c6c4470e3e1c74390868b1b221a046c68d7902ea3c9a38bc28700be0a2c04e829f005e1c5c031868b05361c7c5f990410ec630b238bc23b0d9e08ec4b683f505a51b3e11182d08363106c11d824f03620fd463e44db8476093c0d883f515a90b5e01784470e2e1e34031428b930a136a0d8c22305ad012604c907f051614940ad90b91efe012422881b087f30cfc36741b19f02384c1fc81b0930b38e400c828f0b563bc41728238930711343504973872a08da4b8c0391d6925be2ff85a492db09341278bfe92d31c1438e87210822364434089e892cb19fc34b86de8a13142468f425184a20b42284c02f12c9055e24481570a1125962258dae927338fc7438f268e5b17fc332459d888e140a2bec46b0105136e5be84db0afa1de458c457d96fa136c2ce872d0ef2089c1ff857d163614b402589390476093c58981290c7a0bec51449398ef215f458d852d127115f63bc8447005e0164202852f1c662c7424e904d0a221c7c7058705085215f4208472d96fa136c396459d96fa136c2ce872c91571c147a180828b3b0ffc455859d0a5a0ffc49cc447005e140c3bc896512d22c5c2208e33163916761ff859d115708ec3b5c287059d1cb63bc8ad08cc33f5422c459d805e0164202844700c6382c281866f1bfa1a2428785750d4212fc4c289831c662d1c2208b3a89b7136c1ff8b7d0cc21de42ce875918c516763bc8039005e101471f866f1bfa1a24346868b0e1e1a0438f805101a216742358fb108f60f5468f459d9b22111c1aa859d00fa143c27684bf1c6634b2330cb7d0cc209345ec459d80b2111c82b900689b7136c127852d07fe16743968759807208ec017871704f60b3c1048fc700a6160c757472d9ff631f238bc039005e111c7d5879b0b063d7a2cec4db049e093429683ff16fa3fec5ff44db805e018c34686810d121c3c6c8852d07fe012c3bc866f0a76198401c805100a603441048dbf16fa15ac33386650ab6157c316859d0c9629746d98d1f19ca10dc22384db1e611c1e09981ac8cc31de40178063053e2df4602829b1805134e16185a6853700bc14d446588ee365a230c5131d89019e08a8c7c8013019c0048c7088bb14bc332441b8ef2318a1c2c0a51c3500260048385048e019c6fe846b0cde14ec01789d90d1a1a04344870f15da323c01d8d9b00a20824068803b0ad6156c4ef841b089211ec7ab8c98870b019c64d41898bce156206cc7990c8d019e004806701b231dc0c484610ef200bc02c840509a60e142c1857908221c0c3868db908ba1c3c35086870e4241646cd905b1fae115c0fc833d017213ac23282171b8a1202269c44314f629dc8558e7a870b37f401780630d1219bc2ba877900b210146d78e0b0d4212fc02c84050d121a8424d802f14f629dc6828d3f215606fc6a083851962047451290a51fda185c0578a4e88c3134c4b7897321562c9c73d8b2312e225b4220c02f00b2101433780631bfa382c2a0853d0aea1a24350870f08c2129c2758717082e10543ac80430ab90626004806718ee19843bc818908ba05663bc8059080a110c01d90750ef6422c2a084410afa1c7c38e872120863044214870f0d0211840ac445da02a34120c4c779005e27d427e80631bfa391c345871f08ba130473d81891a0919860338ae489fb3da43bd44d3847609347258b10895300bc0318dfd0d121a3423588aa88831c0c386870f0d0e41646cd905b067a073c79b42b58ab641620f9c71f0e423b9c72e40d980ce036400441599f26416482d833d03f2085c238872d0d9503660ac8c770ef200bc06c8583082236e43828721202a2c446648d051fd63b2206cc779005e19bc03185810aea07cc06c8b111a0a0a6e2218dae83e71a2c38f802f1cf607cc6d78cdb208235020f9cb0320822c9a06cc02f00c61a3c6d881f31646336c8048d3f1f12145c08880d883e700bc03186891bfa016420284431c1636bc350850f12e625bc24d84bf037e397c70c8faf164905660ac877903e62c446648d050ef6110c84c41f3a02a00bc031868b0e3e1dec22c845d19b639ec28b8189a01234fa0accb291a8603c6843877a80cf002403385ad005e2764345871f08ba091c6fe8459132a13043bd846b01e2111430e850f0e0e056472f8d6c82b304a427040f18012019c02f80a50b5a00bc4ec868b0e3e11741238dfd08b22654260877b08d6111430e850f0e0e398c6b684e10cce0e84477406780120624033802f01e20564722845300c60a8c15782ad019a0a641fb85a70ace24e20acc05f1316263459f8b1f088608fc8558dfd1c162d2c23585111692020c13c82990e8611041198e81003a4292078c159217a34941089017047e0ad434689f504f61a042228e371ae200dc0784159967e2c7c3bd8e07202d037605c80d70d4a1982033c189001207cc80a8453038a00bc0318dfd0d121a34345846b0e1e1b8c3408db90e3e10442f19089154e2a8c85f8d710a5e11148268d6f01ba05647458e1300ce3e0418b83fd1986) (q (ReplayFast.packedGroup 6 0xf6c4558447025214244f98a150e0d0f6e223823b005e10e41ed85f4838f272c0e388ab95c2142457741c78476111c0178aa712d104a62238a1918aa28a43834067808a071c0948aed1426325c3fb870704a2019a3fbc44b191d094601c8a13047601141288707805e2c0a128c02f0202042c6218fd91fbe04cc781825100f904a6094870715ce09245be8ae28e0f111c11d80450e0e0d5445583ff0fed22ae01788ab049204545be8c649157040463f84c307fe2592383c02f0e3e22ac3458a0514320454030412987e604a457789710e3e1c1c1aa4971847600bc345870500c23f4c208810115be14ec7ef8596825300bc1f9823b0fee04040948969882214ec59247f7888e3ce46c682090d120b3c6c8904e838f10e44e587f70872071c2facae7049209a457141c7847600e4223852b087205cc022802f038e3c0c080853b082201e4381870d02522a9c6c88687058a107c5c8859d0bea3bb24b2c129081d22ae01789690e3d1fde63e824904d2318a3c5c4390b2a289c58784e28cdb038c5668be30cda2f943fb8bdd0f162f5c7c4844317c11fde1248b7d17b11e2e07180ed07e61c1c5f081f3888607cc22b47078a1e29aa0f9c71f0d1607ca336c43913962f74124826917b115f61ad8fe481c703b457980e30f1603b402f809d0afa287464d8a21162115f60768c59143a326c5108971088e28a46c681c51601038e071878b01da326c0b980ed15e600bc0318a1d14421fda071c78b01da038c5798c9b007203b4017840500b2111c2be81df00c23ce4336868b039e28844b2457d81da15f41f98c83022a327a2bec101005e04a4208840f088e00bc50e8a21193e2c2c26189e90cee0d52071c0e301da320c1248b7d18d1038e202857d01da326c07680e315e504a601c87030e1a36e46c886870e421c1a071c447047603b40178059143a28840948c4701c622aa3c5c0ed17d104a625881291fb915f62be878a8d4f042c0aa46a59d3a1bca03dc6a504ae00bc71f868d1b72104429d8681083e08243478db10d12364449c8a4f0b2a0b44210844b0c3a09ec6788d6900f6044456a46a5808a03b414f8b23061e2c1c2848b3a861f00bc0d8830e8b3b0cf401c879b00fa07dc352430f805e018c34686810b3a24e420f8b11067a0c3c06b902f0d4d12a622184a897d7110c8564b3d82722faa592c26d12512a8e01780630d1a36e45518410964700bc031868d1b721044345871f0d121c3c6c88dfd12f60d52589cd910e1e25ea588ce3f005e06c43fb46a5816e0f146ea447188e21a9406b43db954e0f6a0e3c1c703bd2c3e080902487b710440e3c53b1e05038e01c840507b61044381870d1b221a1c03e841f01c6071c33843db839e072c1ed4b0d8a760e1a585c6971b221c1438e840f09860d52581c1df00c23ce434581cf12c92c063458964860b41cc1824a29888e00bc3c6817908ad25c6223823b01da00bc3c68355154e10440bc80611e721a2c0e78a2882f305e40c1897095ab05f42654acf8c561742553c7030e1a36443438a4e94ef082453b4aa38a7610e47814a7787fe0b3a537c209083d1c1e793844706aa01f4068850f0e0d29ae31d8666949f107c7ad879a946f00e420f84471eb63682514cd2b088e29bc5358965163d289610482ce93ab36443cd48ab915625924cac67d1b350f6e01c80bf00a6038c1ed498d827e3d2a4c5c55b212925ee32583d51e9636540fd8df10eee40da4b6ca3718f90a364ea8d9514b90a26144828c92c70fec167495f87ea390a3acc2e305ce07a238bc3f51ff50a36146832a8d9f0a1c1684509a07e136e7038fe885af365413d82d6897f048c7e74455821e044459744419af60b4220dc0b90e650fbe171845485370a1c11c425187de1a5a10fc6511d3d06c6031868b0e3e1a246c88447127205966bc817d06a9058e74780191b1103b60d88e2901da106a0acc70f0d1103b60d8802f01da0564128877900c61a2c38f904108a6058c111821f044e25ac4b38b17163a3fac32881651c9a2c6a0b1c1b101da09443bc81590cde14ec01780630d161c7c8208b7d1b7e259c58b8b1d1fd6058c58d415984760564725824f049a08ec02c8b13162e110c8328af50206077c2c18e9084a303b40acc28b15c103b607681b10ef200bc14f806305360564345871f20822df42098d2282b300bc0768063053e0a6c3bc828b16fa333a076c1b1202a06c4142824f0ef206c414f825102b203b468741598ef2110c01d90970536056422b8d8d0b06060c03c40ed84761de47479065046a006465683511b12040c09981df1b1a160c344868b0d5a1c7c076842108b10b5e1fa82ce84a31de41458c4883630b5c0d8828b00be027414387791632088c12841b185ae017c145809d050e2f8c0d88441005e00e471f868d0d02014c1048250888338fc3bc829f0a110fbe3828f0885af0a1c02f828b013a00bc02c840505ae1de426d84470d9e19bc6fe80630b3a382c29d86890d2615d4287870f0e36126c25f871704460b54220851507f60fbc2b5855b0c9625ec59d8b3d0ac2386483d87008883111c7058dfd00b21014337802f0b3a15d403186930e3612fc3448d9112be258c5838b0b1e961104099870116191c5e2878b010a2a2c742278af7162d1b3e3bc823b0d9e2b8a26dc28b05ae0a1c02f809d005e2b3c26d80630d16) (ReplayFast.packedGroup 6 0x2b5638f807a955f009c760864a954f040c0aa8689095d2a3e01d874e95032c4c34445b19ff216c2536cf6b1c0529ae0fb82a11b911bee1a290288c4f189c2d9862887d30fb418083e887cf0cbc37d83e694d306a4200416d8bb605b47a24a5da0821a7c797466b9e5e1a7c3354a578052368a4e6c52f1399281621c8f18843b0dcc50241638532058a103c293040d06ee10e81ba832306447614a4f84c23f62179c5e505e51e4e21e879294970cfc8164a4181022902516c2b5155d01fe225807e945315046064a2784363b2250fc64d0b45058625b81611e1d284e22380391ef2115a505c03f0ca2113c4f8c5a90b4609ec2ad8efe939b0ff477b40058e3e001438e49c98052084402949598a962562384c4110e12132a4e0c5530ad525a634e8968936b18e45138f18935710ec09387648a73084429c49a184121c14853499d88b219dc793499987fe3b62220cd9f008e0a3c5158440932703b4004498f8052366420f409188a602424bac21115a91d3e221874e8123386c14c8019003610dc04880f50471094e129906491e7096473748eb91de23cc2c088ea92cf37cc1ea4329995e34ec0a28c0e819b0ca4066495b847e091c697492b877e3ee2486c24d048e340a47fc1331ec923ee31c8e6091bb344c00448db8012027a46bc277018100163578d91000904ae095900e91ab147c2558e190ca21214806865c843f113c10f458b8a2e16b4802871f084a38142c5479384ee408236ec10b1b191ace09b8f4a822f0bc408b86b30db90bce19982f28f1b1b042d440078062001c20846f1821601820d8c0270f1a08ec0d8469d88863e222e7c2551f29173601c903c88b7237446d82a911a90e2e7d09058856b281c50f8a2905690ba608c8f1e856b0b9450f8e4112b600ac2e285cf05d211e415a844f1cbe390c328861d0c760f742d1855b1416110c01d908708ae416438887150de21c143438cb30822014c1c58a811b4a29a21c5c4c313ee0e2c50142b5810214bc189831d0452173c18f848b09320344505803b20b601e433e853b0e1e0ad42b542e9805610e431c85930a761044386869305d2116c49b89a088b700ac208870d0d0e27f46d28a0a85d32584031428d824a34020bfc02b12b5059e21c8fa8810329ac46b828d0b9a0a6c551823b0102272452590010d2e1a2c80b806514da043c12c8a02810327c414d8aa3047616b40b389cd088e0ba43c980810d221a2c36b871f056e05fc22d42e98d2e1a746c8868b0dae1c7403282b7030a116a0b3c29b0b5a2a8c11d85cd06360c7c4ce898f088e0ba480d808107c236444d5871d200a116c4e0816713310ba64c7813705d1059e5098166851b24ac14646d188a6393a173c02f03be018c0808fec851b280c4f885cd051a043c4c9428d853627c41f082e705ca08e414f831b062610042e6828d11fe0a64050428d92ce0a6c4f883e105ce0b9411c827b1546390414f831b062610044b0861d0b1e0a642e6829b053e0b8c05088fb121a0a3403289a1131e07446ca86d105650a3634886890dae1b9c6c882b307160a324b3c29b13e20f8417382e5047209ec5518e41053e0c6c189840112c2173417189b514ba043c03286910dae0acc1048299014223fc527858f1219258611d8aa29257098455148d785ce0b9413d82388b9b2a9c551829b16022c0c2e6829f06360c4c200831d045208ec131896111ae08445168a6d07c216b448748d785ca0b8c46b88d906ce24aa4b0ca87151e162452b45cd853e0c6c1898401063a08a42e685c505c625844b38975047a0f844728a4f11fe24342c7855896070a6c14f80a3126e0a6c14f8009140d2c061728e7095ab16b47e04aa784be2a8e173891185ca08da47fc2e505c623ec47f8373122129ae17282e71e1524de17382e51fc524ae17282e3126e24ac03588da949f236c0e888fa85370a6c4fe4a21804e06c23c6c05f088e009c04e878d1442115c0bc8d8c938b1094223805b0a2e041c2519005085215dc265429b85ce0b9414d49998a2a1c044e242e982660b94174898f133204fc07f84b7138928a617382e504ae08da510c027088e1a243468d910d02293a50ec68b0e0a1a1c7634a1982063634345871f20811cd63ce8735090527a609089e89427048c4f44a058bc218924f9c2771c2d27a625881d892e301ac09849598aa225624b6c5ef0ba1142614282530a1114de2a8853692d300ac031868b1d9125963bf860491570d1c63d47f78c72250a383c53b1db502ee05d87328cdb42bc24045f58a46199a2e5c43d1e7d167621c82571e2115f619f82168a1312c4091857c860f095c183422f805a08ba26dc42b1e2112a641181d110590f6e5b5802d18bd0cae1428ef8861f145c2888b96821330fc084811518890946017870501c5088676990290b29086e26d8fea838f094c11941298b8e172a075c22104360caa002c137000a03aa071c4110a76165203dc44308ad019e0888c7e808b04a457681c7025200bc03380630d1a36e4208853b0d021a246c880e3008a017c49c841f14263c0c21c87f70b3a05cc04e807a838f2f8c094c06701c60114076829f02520c3c5918aea8253019c01780630d161c7c0718acd15462f948268be70a4612a45f040678cda08ec071805f00ce02740948aed038e25b479c82090d9d071e4e58c970fee0942094c045038e))) (q (q (ReplayFast.packedGroup 6 0x267450249d993b2381c7fa499d8a6e3b6a4c1c3f70c763b624acc5ad05690c5618b831502dd045e26181168e7f10cc4ac473587920f2c11c45558816102421885550ac6287c2e847098c5618cc6d946ed960e1cfa35bc92d1d9d03d61318453053208cc11a80190042024c07a8916851b025414645b58b32165c30e853b0e1116ce0fb82a70af90f061e08e0302961adc37643cd879a05ba241c4830efa181c2d985b50e6a191a241ce011b86191c2dc84828d3f111c03e869f207d256e38686870e06364451b4949884a3e7c265493f8e46413249ac44f1a661c0a26dc25709b63852497c24118d524b601c844700563ae2493c65119012486826870f17d524763528598922f10f421b4913869207f4114490b8e0636e457b87210a1e01ea479c247121631621aec35d11e5242e11f890b0aa63122485c23b0b2a090c31d8c4c916b22f415788b4921317ac17c459b9c82253421e8f230aa60f443ca859a920b00bc46c490380563abc20f490184f623d6131823291bf18fc82c48d99a663fda220c4530881230e1118e2a91830cf46e348bf8076411402940eb811e011c1688a2b01d522e602d8982916f035c6f08f4491670d042ea902682ef0cec0bb8fbc861b06047da830d0151031e19d81851f66031a397c285001111ce22f84728ceb0cbc2f2903506f21cbc33a82f0915f06844b848ab81e6021c0b4479587323d723c8c0971b6d1e3e01c8f628e83127428887408f0f364c2e6474b8926199a312cb2300fe1c1431246a980721aa20b6c33502d906ee0dd860483ab0e0c0ea46a99b2202ca2efc02b0072111c2c184591f56069c7e3871d03ee0cf46c885df14d5189601c84471b5a10442c184591f56069c7e0871d03ee0cf46c882170bbf01f436184c7878a02dc6eb43ef8072111c0318a210f223bea1acc03900f10d1e204842d09c611e2190c42d0b321562180c5850b5d08c62ec860483eb1aa40fa8b70811b02341a383f701bd01b6019806c83eb2d8c0838b6083b73f340ddc7490a35069e223899c832b002469e40fb92b62f441208ba4811b06ec1f7808d03fa076c7f8408d873e023207bc7c30f5a0a9c3d4408d868e33241f78321080206740d38e1109c206940dd88b3011a242c1a38cc907de0c8420081a503762424457834719920fbc1908401034a06ec46c834719920fbc1908401034a069c0dd890319920d1c1f78321080205cc26385df04621df43bf87870eae1c4c3a5851b18e60d1c66483ef064210040d281f50376241c2d682a70c4223d42db8c550aba2412046c8b3068e33241f78321080222bc0ca81a5011a131c2ef83750c1e18943ca878f0f021bac07d80f719920d1c1f78321080206540d288d081f70f041ac40f78462031c1808e0301ca2312046c34719920fbc1908401034a069c48e834719920fbc1908401032a069446988af11660b741a38cc907de0c8420081a50782237c0dd8cc9068e0fbc1908401034a06540ce81a71c2213840b981f51fe20be42e985ef011a1534455408d898603dc07d8017086602344908927206617dc460833f0efa375c0a38be491670d1c66483ef064210040d28e11122e0d1c66483ef064210040d38e11034a244c457834719920fbc1908401032a06ec70884c5116624d44a483c101ca0dd43078e030dde1e5c17c85d30c4922ce45784c5068e33241f78321080206540dd8e110baa22cc0d284c50baa40c43bf8713120218961ba8624916724bc49f83c101ca0dd43078a6d0c4922be1a38cc907de0c84200819d034a384445b834719920fbc1908401033a069c4598195034a22ec45f88af09e2124445c48bf8c3a24b40b984c1117e230630285198e921462459ccc907de06ec1a38321080206940ca819d034e38444608657118622ca672c7ed0045230e45b85d9117d22ce4598ce5117e1e64461492d8bb2177c4964231867e031a0edc1db03ba08c2672c8bb115e13cc4614cc799d614546b047998c0a1e641e143ef87de06ec7188ff0994f10f42c94105820a320c089810d194d04166418cfd020a331a66dc0f7003b007411c4ccf98fa043462143ef868e0f2c1f785c105f1332e3f081f70fb933261a383ff01bd22ae08088ab02113116216843509bd04260848c4516d131ee0fb83f88e6302f427a873098ab0f2c300820307dd31160848b61021a2dc20ddc1bb1fe121ce26384c510e524e60138938981b15f42ea8ddf0c09081630b8fc483770d1c17c85c10792303411681dd07de17bc2b58205037530fe6a88245048e2ed2606c34705f20f242e083ef052624f25f9c02b089a3ce403087918d1a1a043448d910f212b560858ad497af12c4502474f805e3c4c797466d888600ac01d807b0e9e1c7c38e87210e0a1c3c340840f1fae014c23680b9067a19b24f8c02b1bea38fa4e2c03f089627c209bc0131d61002e22381370d6201f400586971b221c744e24b3b87fe390a592c4470e0636e46c8870f0e422c3e7a583d509e2115a37dc287046917e60ee86fa878f0f1c30387990bf119c616f82e10ce11b5622984368da7176c7a286bd9e821dfa0eac0290da61b5435e868103a92b3e2cb85990aa2152c5674b0b8052013a2e4c5c30b9215622d8c5b10c0d2c1e190831504512c0e0a280be800b111c002903e95ab00bc3788a81a0c2077c3458a8115a92c067a5869f00f5) (ReplayFast.packedGroup 6 0x3240e8c7a90f5e07443dd46ef9c9a1f1a0f0c4f30f4d03363d487c305621eca064c7c7019203340f086ee92db25b42c0889705de211a4b6c84b05de2282377c0c90c1a1f1a0f0c1e11c99033606682c11b5d033637787c7019215cc77f80cc8ddf36bc3e380c9045a18363e185850f550fb601080150036007c67285810fdd078e2058ec0819310b40f185930b320fb406483451e9103266d7842d03c6166411687c70bc2032406643ed885a41740f1430388161024171896c83c70c0c1b287c7019236bc13d82c7085a008400a81e300e21f0c3d987ab055e08dc1ad8d431a7a2ecc6a38cb706a200242218c170f8a03a456a833b07d9078e18183650192078c3e38daf045a1ecc3d8860f0c1a1bbc3cb8eff0c450c0e1818c830192078c3e38daf058e10b400a83450b0e08b403880691c97209c1bd88228b0f3bdc72543039b5e07f416381e3045103362c387b2819336bc0f182c080d3320c06680c900d1078e3e381c5060607840f187c50f561ebc1c082ee9b0317fc32f4303838a1f1c3dd85670bba1ef46c087c50c7e1bd4181877f0c1139363dd85810f8518460b480ce81b3184406c8f449b5f10c42b385a69aa30cd42df47818812032c24546fd8816102430185d1091a17ca314c3410c0d17862f085d51099061e01080150036007c3d9901d030e1e8a306c60f07720db41ab45878f8a1ec419d860707720db46d743eb86760fac37e87810c0e17542eb889886170b5441a8eb910610b562c385850b062262163c2d5053e102c3e387c304461f142ea86050f0a1e243b98dd9061618342b985850ab21eac2f782c705761ebc3d987ad065e0dec6a8460d853e1f1c3e285d50c0a1e143b985af0f850c2e3e187bb0b0216ba180c30b1e1618343e442d58f8e1ea414f87c30f8a292c3be87851c021dcc31482d50cbe1f2475687ad057a0c043d542d58f521f0c3e28a4b0f1237643bf86db0816102432c87b305aa0f942cf87b10ad6373c24b84930bde1e8c3da8fc30f5d18a63e387a90f861f1452585d5053e008400a801b003e4074333865d07ea0fec78583f9038a39342b187bb03a21ebc17b85f10f6a13043144e4d8f8e199c32e87c50baa0a7c3d48f0b07f23934788c4310b4d39360e287a9085a102c15e859f0f5616642b581cd1c9a1562785c1f703f21eb42cf87bc9e1304fc7b04eff8816174c2ee85d50ab2225a443c4f1110d3bde1bd836d107d0f9619b83b906da0f920e7c1c5039d06c60b981b094ab016452a42f18bca0bc2455c18f1155166e12d859a9d2309b4810433386660bc2186c37f061912860178410825710ec09544218842128203fc02700fd282e2258a0a836301dc0d84a5588863a424c9c573132526d621c89b493d327a452a4eed8012028a773c02109530b2c11941d38952205c40681d310153b2e0a28c389d93007c21a80fd1116216c3f788771bca201a3f5c7eb034606a43d247eb8042005400d801f0fd6067c80e4ec5881217c423c4eaf820210b400a900b1d5d039640380e510b53b0e1528c7a87330eb40108398839f102c0e681cf109e2264760c5ef0ab1075e40387d5114221dc0eb884a8bf3008400a85e70bf13ae62c0882c9d2b10b400a8e949d6b04243d24587912a161c4514eaf942a2daa752c38d046d3a5603a819f00e112a625481cd039e211a2c7c58f0aa2102c01084091d27373c11b4e8987220e8c11b4e87856a2a42737c81b069221b2731c5ff0c2636ca730c4c10fd5397640d81d11095394e2218e089c9f04fc7944df5862215722fcc5eb03dd0e661cc823685570abc155856910350dc642887e71bea0dc42fc88409c9b17bc3d74e4b90820dcc428436f9c8e209c1b788409c8f0da41b388229c8b10b400a8071074201ba71cc0151e4138ce74e8db29c630ab44134df7885a154c6fb4e1f8f5e0d9c3d84e179a661c7270ac7b30f8e0dec3d74dff841e0854015892d081e104401f84470b5a3eb482f838b1f561c7439085fb0e9a09fc6c8870f0d0242b43b08dff1af11ade13186b69c27112c017840f1bfa198438182a31b1d2a065408fd09c0f178c107870f11bd380e438884f06ce217a6fac7e710a20dd44384def8e4201ea6f3c35b04c23f6a6f1c02b1c1937864a4871e9bab14bc0d28498942b37bc6444067942a019c087811316e1373600e80fc8c531dfc38987850e32160433386290c420d0c1b285b70a8e071417a4dc99bc635426e2c3cb058a2faa6aac2b1042e0c2c1f54beb834a35525dbc3dd0562116a50aca1516c5251e30b864292270dac1bc894680cf244c0338beb176d244e50a8b8c8dff07ec31f4627873a3772160c2c112250f9615883e487db161415783ed0dfe189a6d7cdcd0ef9368e2c78e889b3f0cec30443d389b23702079c0f307a61e526ccc3a90bf1365e0ce8d549b270d2416384009b13074c1774d5187760f92695c34307361002692c33b07d6378c7df40b1854240aa032c0b100c9340612f809e9167183c45943c181ca0f0267ac7dd0fc607443f64cc98bf607ec26348b3898a22ca62ac0b71d293136018866098932e2c2d68b988407168c10185a897d7044c5b44b61805a09240314a6d82660a643684a6b8d2a107a51bcf171dad24fe288849d088a0a3c229893f09f604cc049803708323dbc826493f8e8a24fa515c73f0da928161fb8ed8933b)) (q (ReplayFast.packedGroup 6 0x1a603480c908621954037855b0b4501be03787c4819b0b8c2f585d080df1f0c3de860100de033408b80690192195420584090f921ebc3d483bf1e8a3e343c283771c3e1b243d582e50c2e08b42e887ad0bce07442d940cd80de0334300811700d2032432a840b081210c42b285a9053638b406c87af0f761eac1bb8d8881b3045c11682bb1c3e31aa066c11700d2032432a82af03661f243d783b901b101be03480c90caa045c30085eb0816102417185d10c2e0b1c305806f0efa380432387c880df367c08b406981ee1ecc03480c90c7201a4064813109b21ed420584090c6a18b403787af065e03341b387b105ca03cc6e785d10f4e1f2430187b70e621f12066c0c900d218b431a863d019904c603480c9086a10b43d284df0bd218f4316863900de1ebc1bc80cd8686320c14d83c90f8501c61bb882480df0324034862d0c6a18f4205840905c6174418c890880d301a4010801f002a006c80e80f701921cb415480f70f661f0c06680c9002a10b4038806f075a06cc1b3813118f901a60348021003e005400d901d01ee0a7c06480cd05531ebc17181858bd6398c33240cd81ee1ecc3e2833b01923d143c48dd91b0a1d1c3d387b101e61e940c2837907d101a607b80690f65031e4a3823680d303dc39680c7019201a41d680cd18d631f43e181318b5a320c15a8708819b031c034813102e603340d980c9075a1ec430b80f31b461e9c3dd83bd1a4a1f120d9c7b10f8608b415487ac830f08b442d40cd81ee1cb40648367030e033438482e30f5d033606480c700d20eb432186130f8603240638069075a09e40e28367026205cc01080150036007c80e87c9019a1ebc1e18fbb1b321e743cf87a30f521b1c6ec83391aa901a607b872d0192102c20482af053638b438480690bd6251c0d94069826205cc06382af081203dc39680c908160a6c7168c6b1c8e1c2401080150cca398c2f381f105b601a44168301077a3492034c37700d2212c1b0c583108d0c0641280f30ff10b6e426837710650b1e1df83b910c10abe3d582af0f8506ce63587ab06d21ec2098c0c701920e640984187819217ac3d740c781ee0324063818703660b1c2e986370bce17ac31980670fda1fc43f18c4f18b2150c6a842c781ee031c0c381b31482032421a84311cc61ee43d287c903b2033471d8a4683b3102c2048e2d0602174208bc0f70f65031e08b80c90c76031c14d87c3145a16b450840c78042007c00a801b203a076407b87b30f4a0d940648e630f921f141df80c7058e1ed20ecc6370191045e07b80c9086a008400a801b003e3ad407081d906c21ecc3d2901d030a0b6c3d7832f06f20d0c2e985e9022e1ed21a1c021003e005400d901d019210d420584090862398c2e887c91c76033464042db8042007c00a801b203a032421a840b081210c470885eb0f6a398c2e884c30f9238ec0668ab0843b04243f440f781920e7c010801f002a006c064821d0f6a17a407b82c709aa407425e87af02e6195c3e480cd0a320b6a163c40908f103de064821d0f6a17a416387a5068610b400a806f00423a24205840906020e342e8831301ed0e3618c832508010d0e2168015058e01bc10e80c908161024218829f07fe0fd414d87b50f4a17a41808dfb0ba10c0621a801f0c2e18b407e8b7685eb17a473142c7819208743da85e9058d0b6e7a287c4858f102426c8478843b087410480c9085a102c01080150812006c00f86570cb61f0c3e4901d0f8a0cfc2ec80cd078e1e643d687b105ca185c11680710f56078415687090ba2179c2f585f90f7607442c18d1d1a162ea4397804483c310c46fd40cd819a078210ec7a9086208742b385a2843b195c06440f786361002066c4e909de1e043db40c98192102c204821d019a03dc3d487c70f861ecc19b865f0f8a18243c287890ee637641f287b11b9e17bc37785ae834707940f1410387da1fca07bc42d043a03dc1cd8599071a007c21a839d01fa391406682c707ee1f1c30687a519c22ecc0818cb681ef08740d18343019a0bd417c80f7038a174c3d68c7b0f89068e10e8343058e0f2c20080cd043a03243d487c70a5e19743e28f0b0b3e30342b581c51da506462c083ed06ea216207bc0c90f51033606487a90f8e087406480cd06860b1c21a842d0f8603dc15683cb0f5634ac1cd8f490b2639343dd822d190617743d883750c1e1e943f590230322365c0d187b50f4e1e8c26e84c1067a2d243108ab3041e31543cb421d85b61f1c2f080c9019a10d400f87a90f861f143d79031055a1dfc3d58713060239141fb83a1071e1e9407e87b103ea12f410e430181921ea43e282db0f8e1ebc18087c3055a1eac07b822d0f62183c36983c98b5a31f2180c2db01921ea43e182ad0f5603dc3d787c706e608b43d842db81920b1c6728301038a1ea43e387c30f8a1ebc0e682db0f4617241b28d471c2a0dcc6cb83c90f6117263e2816d0f5d0b6e06487a90f8e292c3be87850ee61eac19f87af0ac605b43de87af05b61f1c1b28d4706e61ec42e485730b5d17262e48fb7045a1e9c66487ac860303243d487c70f8a1ebc7a2877d1c020c046064ead83f215f2701c009175536be2ed8d509a8f1f1c3d783830f490dee451884b06f621b22c3c5871c0533960648021002a07bc2168593058e33943778d0a9a87207c2c0881a99cb) (ReplayFast.packedGroup 6 0x2540548c45015210d40388431091a1414235862d0c72039407b8177081e05c45428a7b164a27720bbc4350862141454d89e5155a103c47f834282e3103c6dc872102e224b44f08fad13d505c64be8957164a262207bc02b12b9039621a84310a0a11ac205846513d20c7c18d829b145a05fc0b8840f068636e45558a9d0e423eb2063c0c700d2039431c83ff11b5039605480710cc9031e05480710862031c07283630c7603dc084cdfb0e1103de14d8109065d03961ff8664818f01a421a801f1cfa03e2054c52f018e039405483a90bd60bf42168765086a007c06380e501520ea42f5849305f20c64066861701fa18b46cc82fd05c6071432d806903b2029410e87f10fba0f0c15f85d919960fe2063c0e5015201a40d0806b018e0c641bb80cc818f01a407280a900d60ea40d08d990bd6005417b8f491d4e0292054c07101ca031c054801f002a124c1cf842d00ea17ac21a80f705f20c641a280cd0c2e18b407e821d02121fd43ef83c30fe21f941b4892a81ef039400f80c7002a03dc216807505c610d42058409072a18f471680fd02ee14ec29781f503be265a0bbc069004200540f6852f0446029207bc5eb05c6102c20482fd05f60c6471640a981ca031c00a842d00ea125c249839f0bd60b8c43780a9091e2192054c7d101721f9c2188863015205cc6fd81d8818f03942f584d70756008406382e3085a1c242cb83190aa63b4a072c06901ca03dc26b83ad115d03de291865b01ca135c03481a10a1e10b401080f70ad2165c1638eec81ef0404205907d01ee14ec2f385590c562a8c6d989f9006205dc5228aa9070e2ac20bbc42d0b6a104424e8db9153e37bc55640f780d210b42cb876b1dd9039624b865b01ca03dc30b84930fd21f8c3f387cb0bca05dc19986db0efe3d143f840f781ca063c216801501ee18bc316810900ea09540cccc3d18d6043463940f781ca063c07b862f0c5a06066678c9681ef124c0728617031e196c03880f70b5a18bc315862d0263311c641810d193d03de452884b10da13543ea88770bca06041f340e5831e01a407b813105360cbc50889ed010225640cc80e4865f0cbc3f741b3853628442c489f68263063c32d8071086237ec2d485a30e12159c034801b003e14bc24b848f0a463bb41a78289051e184207bc18f00d2006c21881b3026203dc049839c81ef0b94205840908620f4407b8e768367063c1728069085a102c01084090a5e06cc15f82c30de641f47488e2d031236fa0d9c0210466071c0d9436391b601a2098c069085a008400a836303320e5c03a8130831f007c034843501f2066407e818f045a0e5c0d9831d04c63bb218ec0a500d106ce034842d002a0b2412b8eab1e7606240cd852900cd066e3f187ef0fe21f7467a87e11e8a377c2d9418f886a007c03480f903320084747842d002a01d421a801f01f201a4010813183660282038c131063a17fc30980cd00d210b4010801506d615a40f8837906de0a7c00488db01462c1c03a81730232066c0c78e950f2a0f4c0eb80710792320a1b7c379002a04c42ff8613019a00841b5856903e201a418e842d06de002463588db01462c1c03a81191d2a1e54038436f80d20084163407186de2144038883e86f304c418e85ff081610241bc829f053638b21bcc069085a005400488db0146049403a436b826217fc30980cd063a41f40c4802105b615aa0c4c40b031104c618e85ff0c2601a421a8021003610c4098806b11b60a7c16482bf053636cc2fc823901e6024c0228b6516ea2dbc5a68b6d1b5a242c5928b72826313bc32b8655063a17fc30980cd09e6174c2f485e70c6a01a409882311dda025c14f82c9057e019c67a87dd0fc231ec3f8423180d21364051419382ee1f8c1b5883e82ef0de41b387e48263007c0348435019612440c980f91d0213d4098884d1106223443786750fe104c6118877d0f12370c6ec84ff02621f8c42087fb06d605da098c435003e03e409887ff10ce37943f344ff8ffa215c81b885489eb210c43c88530262218a065c409093206b406584ff091513ce32b8655063a184c0348435085a102c204801f1b9e398c32180fd063e0c6c14d84df053e12540048eed035a19440b844ef863a17fc20584091c5a0a6c14f8009053e340403444d984aa027226ac91310d90c76216831d053e0a6c0e88f02863b17fc21684d50ad2165c384823b041215cc189831d056a2a644bf822904ea3ba44de44d58bfe163c2b5859f17221c22254ce5d11290fa603487db0fd613cc3fa437d80423a4a158c8a310e20ac440f437780d2008430b80a5057e08e2175c37710e20bac420437786fa213c1bb883486fb0df472543c7856238c21e1c7dd0fce0ac43f74325864a0c6c38443bf8cbe19741a48a68877b0a9c1588836873b14bc05143018602229a1ccc5650b450d1e2f4840b081214321a1c3431122221c40443438686200c2778800868713cc27a887c867320740b6880c819b102c20480cc865f256450843019142161441942eb85d60e0472542db8b3e08ca163c2c304650aa621a82a88577175419d86bd0c0d0abe2ea833b1b92181a154c5ed068d07462f38e628367021c11941319e8a1e246ec83670e8e320c63e858905dd045e2ae85b71f9503de6fd8e2c8193032403440d9858a12a2064c2c51dce01a2037d0871fd5))))) (q (q (q (ReplayFast.packedGroup 6 0x1342ee81991a86150c2c0886d10763b0c4504199818e15ac2ad8071000e199c32f86450a1e10b42c98191033206940cd803f0a4614a407b8b49169624fc56e41a580e210b406385931689066e221807b1ede10620ccc071085a031c2c98b3e832301c4063842d0b26325403880070cce143c21680c70b26326c0c0c443210e115a026c071000e197c063856b0b3e156c333848f092e10b42c984030f4221c440f88a705621f64442883d066e17dc7df85d701720eec0fb877d07f208646e18dd70062150c02685bd154219c438a8e6a82ff0a9441d4103818e01c408141718c323eda07bc52f01ed041601581a681931c743bd40c7818e01c4003874a818f01c40038d81081610242b485630cce197c24b848f0ede031c2f783031b9e182c064810502e221bc40e88a10fae220c42e889d066e02e416e83e5077207e437c4171834615cc2b4800702e22044407836d057505c62ea81a30ae607942f790310efe1c4c311836505f904163b78071000e21c443d87d9103e229c442889f10be0cec2ec8629017207e416e84ac81bf206c756889a8193102c03880070cbe102406385ef06f9031e03880070cce197c24b85630ad2102c204834f018e373c2a88f11020a032411682eb01bd041603880070be9037e06f8c7c819301c424780071b0201a421885a7019222ac1da40c985ca125c00d801f019e029a063c071000e199c03480210192031c0b8810518f905c60648071000e199c034802101be04161d783b100d6068405282bf038d037e03880070cce143c32f8d811906041438f870501be280c2aa410588ae111449340df9b5a3172063c0c900e2001c32f8d81081215cc0638c7d056a0692064c00700e2161a063c071085a1664003866700d209dc74883b103420c7203ac1cd1091001e03a800700e201a421680210cba0f3c063819f2046037c2c980c9099e03da06fc00700d2031c811819f00e2037c165806b0639037e2f6840b00420054190856903d1031e003807500e20aa421a807500e210b42718007092a1234063865d0b26037c08283f707ea03da082cc83020a05c474087e506e63b143f14171879e01a421a840b0812007c07e80f91b9e065c2f887e307021f7c1168d93033504166418069086a102c204801f0706041407e80f91b9e065c2f88845098a1f3c0c18cfc820b320c1ba8069086a10c4740810510aa215c0cb84c50a0e1ff42788d7481bf001c03a8495091a01c4063865d00d210d400f817707da037c0b9819707ee03e474081710b02222c440885b100e02e4307837509e20f020b8c3ed1112225444b8859032222ca06fc06900e20c2c165842d0b2603da064c069033e005416583a100d6364c33140c780e2229c03a800700e201a421a842d081619742ff83cf092a1f641a086090f0a032436484e3033e408c42780df02e20e84063864d08c9032603880070f0a0324762884e81931b240388007091a221424a87d901720d0403a888f00d203243f9819f01be05fc0b8c071103e01a42168599106a073c05880f7058a20f206fc06900e201d44478007092a1f642468885017203243f9819f0cba0f3c21682cd069210041d0818081930d040c188b680eb124c003c0750cb201d40648071086a10b426e81990252001c17185ff00e210b42048c9118e6325c57790871f5a06a2003c075079e032406f81710b3e01c4003836503ae031c2008317069215ac2ff8409093203dc24581d98c9e37b20ebc435085a13742ff8069081205cc0cb81d7142e31cc64b85ad0353327c2c981a58c9a37b2003c071086a10b426e800707ee31fa003c19900e210d421684dd019201a400a81a5047603dc05285931bee27cc29d8d1118d6001c59741a580e210b40c04199819201c4034819f085a10d426e817f0303166407b40df80d2032403a83cf17d60d2c0d285ff085a102406f80f7063e029413b8ace82e301c421680750816008420481710b2615446e7823882ff0e844b841778faa16043e94171886a01d40348021003e05c40cf819707ee03e47414171819203da098c021099d04a6094887b0fe6130c447412990e639843f440a980d210b4165859880eb01d403481a90152032477640a980ea01a4038842d0b320b2c0d48263014901d632e8071815201c43328075074a01a40cf8129053e0e340988325018e1c22098c06900ea067c094829f1dd904a603a83a500d2067c14d80c9071a1c2477641099ade145c67b40e590960d844114075815201c403480210cca0364072807501ef3bb403440e580ea02a403884310cca18ec1928109018f0c4c14d829f080101d6054807100d210d420484310252180c03a8665032e142c384831f091501d600f8069018e04a42488015091a039404d8095085a01d40548071086a10c409880f702e2142c07c81ad07460814764817f0b5a32820b8c071015205c207bc071015201a421a84311cfe01c4054842d002a031c03a8069013603940948491091a04c407b8d448263007c21a84e90f0203e40d683dd07d20e8c0cc82051d9204c42d68180825302a4038817102ee0394063842d002a04a403a418f9bfe3f02094c0a900e210c4034801b003e19940d28dd507fa0fc41d180cf1b82080c094417f886235044e28c1482ef38e406341719cfa01a207bc0c7085a2d0c6b990a11cb1039603480c70136) (q (ReplayFast.packedGroup 6 0x7c0038069053e16b4450889511360e2c22c85f71f9a159c4bb871d0efa206c387833f0c96106456b8043008202546eb8b05076e0f7c695886c80e3001c743401f803e01c4058800700d210b42048a07141232143848acf0b2601ac2a98b6b07b6021c2878e53190d021e034806b0cce02a4043401f803e073a043c19f063901c600f80b1000e10b42048a071412323438485930aa2321c043807108f1021e0038c85088610b45038a090e12164c2a98409159e10d42728c890252143c13183db1c122daa038c347085a102c51f401f80e215cc058840b003e228441881a310960cd47a2877f0db6021c0c485590bda21dc17888a3109601a41b2837b07060b2c6be87ee810f156c2b98071003e22840588831034615a440d81f910963d143c286c90efa38043ab853b038a0bbc06f829f010e18742c6876d0db2024c436817f06ce061a049c3dd0cae0adc08b88a4810f212c03488a306f60e0c3f7819f00d6029200fc0710ad201c42ad8431003e168c02681d0803f007c0348021010e03643334087803e0a7c03885730162156c034849709263c4416282bf104e20cc41a880b0f9a20a452581f90efe303436d81c51f86078c411401f80e215cc058855b081610c4049855903c617042e285ed0b46169c32880cb092e1964247834f003e0e74034401f80d2006c00f8291010e033a065c00700d210d421684dd0196340c5908d391a6e39ec69d802902521444704882b00d62eaa065c435085a137400385ad1666345c6b08211103e20542608812812701c4218804d1bf61552038c55b0126032c038856b019a0c2c03482c90862169c14c82c11db2028a066c30b00d2006c218801f03ba01346fd85a307b2193484d8db30dfa17cc3a584951b26065c0674071800e228444a85d70a6601c42a486f512c901c62ad856b00d2032c18580930ae60714066829f04f201ac3f788a30162001c21a842d04122c1c1df80710cce222c27183dd098a353c59a81d5057101c645188a1092e1964038886d0e960c3443b40cd8196228c18580930ae6156c0038069086a10b4066856b18d608246bf861f0fde34e41bf84e310da39bc5838a6881fb001c2978a731a7206945d540cd8162156c03480cd1061032e06580930ab6001c21880fd150e168c32886551cc63204445863518fa14446a740fd8196024c2b980b1000e01a44508895106214cc2eb86050efa1e143ab87190e9a37c42a4881b03f607146cc883b1afe0b0411680fc819b0b242b540cb8ab6024c026856b00d207842b98021002a102421885a30c9a169c1ec86510caa0bd432b80cd03fa0b0c0c981711f021264065848b062e08a40f8822d00d639a404f419380d205cc7d1416b804e22fa07ec19306e1024e2058409012603f40f0804d1c5903f6003863d016210d400f8831075a0e5c3f780fd1d5d024e2ad8199038a0c2c2058409012605ac1c786670cbe373c24985f282d70c2c04980690ad60b24010816b058208e20b5c0690cce0ec403581a10149024e034856b05922c1c21a801b0862007c1cd8345074e0e4c333822901fa0c9c0fe85231db2028c0b5809283330d942ad806900420c2c0d3856b059206641a28393045207f411c41a786160d942ad856b03ba06664b688a705de213a058c23b016206640d382d5039d079600381e51a06091468641e5849624ba0e7c0071919069e058823b0332156c003840b00420054204856b034e2a5454b8e2d1906073c68e81d703e1073e11d800700d2008411e82c71a79069e11d8021039e079448880690476008416381a683cb073c11d8007004200540f8822314e6075e74e80cc839f08ec0108015048a09040e381f1044a17ac0eb82f8838f001c205840914b2343452d8e2c834f001c205840914e6340c716824b18d506662168596816302c40cc862b081210c44b08dfb1bd9066611d842d0b3102c60e382090476073c83e81990162075c0d3823b00423a946c041d7847600844b941998476071c10481cd0ab610c40d48007033102c611d81c70412073c83e81c503f20cfc73c823b000e085c058829f05560ab461f883b10da3a541e58728839f08ec0e381f9000e01a42058021031215640f185d303ca40c43c286c9039e0bac11982c503ae08f41228d1c83af001c2be824b1a79073e0f281d7039d079611d80070602134442641d7855a376c818884f0f0a161481741cf9142376c42541cd881600542e287590ab1071e11d840b002a071c0e681cf0b8a0c842b48758839f15a40e381cf03ae078c19c41d79036073440f8585039e320c0038a970476069c83e41cf800e206c0e6881f0b0a2a5c1c0880d0aaa078a0e6c23b0ab6005421881890ad21d640d441c7885a08ec2cc89610ab610c40d4c1d10b45069e1ae8302834b049c21a842d09c60d1c6224199860232320b8c007085a10246748cd90b5a33bc384859302e237b20bfc3bd02fe21b20c8c02702f704447274177800e32120b8c4310c9a0e6207bc007190d031e0f784a91a2901c60bb87d8809b001c54889590535001e03880070cce01342b3842d018e01c42c980690862134c07b41038a222c02026c0c700e2001c333865f0ad6125c2cf804d10d2226444b87d3102e20e41dd82a50baa0abc0fb83eb04320d941bf836d02f60644081885902e22012026c071000e197c063856b0b3e) (ReplayFast.packedGroup 6 0x38ac07e4021989603946288a570cfe1c1478080290042067c0b88b8e833f067c01041a1800228f4221870f1fae364421c808102ce33b427885cd1db628ac5f8419f84c641aa0b8c707082103966258c51004203942b981710333154c76d4171807633340b88b8881cb008431c80e504ea250a072c0e5010228bc6668ca70a76152c20880c7125a2fb20c4d0710cc2178c31f402198a200840c48199033e2e2c670877919b1067e0148f01042231247e0419983322e2c66c802719c228cc51880090c4a2fba0cccc591f5a1c7c3458d7716c5065e33980d68313008462881890326336467080091b5a2fbc592893519bd064e014844314ae084433f867d0d023f0438287210b5a115c67780090822103c5898bfa83130624625407580ea3f020c4c03b031200ac6778ccd0b5a061a0c4c1890b5a31620c4c03b08863f043bd838b042a1c74390870f0d023f5c02880b901fa04c40c3cca31aae2fc413d8faa826342cc83840fd999a335c0048dff17d903960158c4e804303f46288021189607142b9813102fe02942218f0114ae2e3c33f867d0d021c1438787210822103c82c8fd7209a115c29d846b1626156c23d8b970a1e12645a7856b1c860d2c74582288043312c628857301fa04c4628857301ca05fc2218081030e413422b850f004228f46668ced037e025622780950152420a010c1890d1200820c4cc5100761c3c82c855b031219fc02982ad20d214ec2a9866f17110626345802180422d8a0c3c57301ca05fc01d871f0e3a1c84345870f0d024164029855b04120ab471f89c1171103960bf80e5171e061647984fc826300ec6758b9519ba008447989f11e0204c20bfc02700562e3a0b8c02111e627c4098c6891df6381c6fe4117841e237a07ecc51022e00a421e803b088604c40b88cd901fa1c7c38e87210e0a1c3c340841120b23f5c82d80530e9a02e40bbc2131b9503f60008a350102413407e8cde82e3045c0988029038a110c0408a570cfe19f434087050e1e1c8482c8fd7209a115c2ad847b02e214ec2088ebb19d905c621e859704ee05c4676856b0dda390a0b8c50f0822103c2358b130252274c5fc8159889e02a470c4131805207142218ceb19ba369433f867d0d021c1438787210822103c82c8fd700f614ec2358b130ab611ec2878bf70253114c2b584990b4e07f41a64117800210f40408e2f145e334c66681810a22335407ec44f015210da07bc02b01cb110c3bd8fc120e219841c5871d0e42178c299870f0d02151c7eb905b0eaa02e419e86aa81bf110c83886611d0a0e2a06cc1f90c7d033633b904c8197045474640c78002114c21c8a2b0c6102c632b8a24815312cc32890a3012b397c3158edc8127025c22040758412420483840718cae0b3a035c2df05c219a2034c3a91e91013600084da808718e43c5804184761c1c173402191e6079a00fcd3b0037002460a4003807e112c35880031e5500560618280800f0d6c08d8cda800310b4000801b000e158c2c9400780360054333801f113a0054435833b000e006c44f85d5091e21fc303877f1bd211cc2498874802b005400dc0010ae601c40f08708802b00042168593000202a40038c6d0002007c0038ae90aa615a42b18c5f04222062000c01f000200542b48567113620bc4498583039d0056000801f086200542b181cd11362064417801b0b0a06a444f401b8ac620bc0038a970aaa001c0f180751a3900560008007086215ac00a830b1abe006c82a89c50532309a00dc02105b500560008015004207b46df8007003634740eb81d2803700046df802103ae00046df8015004207b400381d314b238cc0008015004207b40e981c706ca03942f4801b0ed6000409880688037001c0348d0303ca20cc418880b10523d1415383c70efe20846e286db05e61f32000c007191a03dc00d823b003e001c0108015008200042d6889b00d6159c2b1804b0099000614d805f0476007c00380430002012c590850f000e01a415f82cb0cca199c7318635166a1444043c763166d012e82c81591c7d010e0f0823b000e01a42188b311a6a38fc01382bf05961a2c3b1873d0e3e35746d98445209a38246ad850f0095010607b801b003e001c0348041177201ac2d680431a6901ae0038021002a226c2b38563018d010607b801b003e001c0348021002a010438e870f20b2192c5608ad7012e2c842d6889b0ace158c026c1ef09522c52020c0f70886001c034843108ae11642d6804d008201ac0438095012627142d48299181d024e2878007086a10b432b865109c6024c69d40958a1e001c33386651c860bd469d8c450127144469c408780d2010e04d80970461010628781e1000e01a42188bab057e0b2c3b1873d0cce2efc6d985110c6a2ef200dc0f70476007c034804100360b2c043850f02ee0006003844308ae1c74387905908322b040008e0880370104034801b013e02942978087032e3292020c1cf0346007c0038041008634d42d6889b0ace206c598821104b63452021c00700d20b2c04d8097010e2cc46738c1f0a4600e452e8d5c8083007c00380690886010402182cb012e021c28784570e3a1c3c82c864b15ad021e17181850ccd010e02f82e3000e01a459090590dca1c8402180a3181e03f4505904d1a75010e0038069012a1dd466c8d2b2082390c69d40418886))) (q (q (ReplayFast.packedGroup 6 0x1c3c208840f12f641647eb853b08d6156c23d81291866279c0ac42a98e421a046d28aee84d309a463242919bf602a45a341a59fd61c743878d91007e297434f8d950c9606941ea426b80de008206cc03b20b2036402942698a2e0604571425180ba3d9a05dc0bb0cd1092e5d78ba51b4a2b1a0fec44f03f908c622788d8843b01643a090430aee3b5a000c0010da908660008614841f00047d441fd800212d20fbc0011b4d07be000843683db16b428141e38c8201020f0c27303bb154c494404188860104128871f00f6143c3c541d784c224a20eac705094101c6000843900e1059e0008166825f2ddc09741d38a76230a010c02115c1074651f8e0f0c5a119426f41cf926a36b20d2c8e704fa1ddc6f8419f889e34ca09bc71d1b22411a081c44308b21c7c38e84251c0a13342658b130b1902162218031010903f60a281028113171c37940858e1641c420882a70819008e0008033129a39040de8e230112021448b80230c36119c2a740c1800210f4038c6d50e7e3b6a010c07101fa008462880c1026d05fe0cf871c826f00a422181a503a2074c09b81ef171e07846d64137834a07440148443026e073c0768fa71c121a246c8870f02fe3d2c7eb865109e233b20e7c1a503a22e3c0e78dad089e07720e9c1a503a2016c01481d703d241340e981e3047607dc07681d519da0af472141d3888606940e8805b03ae07a422b8029026e0a1c0ea8a0b03a50696014844303da06940fe81ef849a07bc70441fd834a07b42218b8f1b5a36e4390845703df143c38b41a588a604dc0e781a5009507b61478029007607b40f781f703ab110c0ea41f788862e3c6d68db90e42115c4af81d283df00042b9843f08a608ec1268163172a1d0c6da84370ab61404187819a83db114c1478029088604dc0e781d581da012c7048ceb0ab614442d2865119d9073e5c78dad0e06067e38781d4826f09341258b8c818300840cf8c5101fa01c40e7826b026e03020e7c2551d620a1c37d801314fa3a042d2855b20b21c443828dad189d01f601d84ab0e02147c03e8e18833f008403880fd18a2067c0e741e9805200ec203871d00d61c74049870f0bf6416203ec13308f601f46f98fd683c7078c6758a3b1472024c826895f19d9073e14381e9039e36b449a8b2518ad07a65fb8bf11b5a36e4390904d0ec62fe20f2c60112dd025e22980971bf611020f1cdad0a86240c38182091b220b5a038c07118b1075682c81a58ab636d20d0c711143a1c52038c1a501fa008462880811396031c03880450052110c671824916c238240d0868880e301c40408021034a031c5a7807101fa00a46288b8f03aa14ec20881e1926a07765928b9683ab3b6c0d240c788a63a846fd855f018d06960d28c5883a70c3c5ca41a5804201c407e8c51034a08ec0e981d1141607540eb8511061e011467641d7972a011467541d58052110c7048355133e266c0498b9483a7110c750855b20b21c44372868b0e4238fc22b8b9508260c3a0d2c029034a02740e8895b03a614ec20881cf947628e46758093039d074e014803b1daa34cc4e2867d00a6082486082d0834b00ec14784531d4216a42ad90590e221c54372868b0e0a1a1c390805304120b3c32b85950a7610446758b8f209a1b740d28cec83a32d3c0228bf080e301c462c8021038f09bc83541a989e23f5a049c05b005200ec22184070e3e1c743908d910e1e1a046ca8f4b20b23f5c02981fb078a02f4109867b0dd21ad43b0855d0a6a10a47f784a3029501c6628802101fa01c467e8d1317f6024c8268a0b19fd024e5fd8a4d005200ec221871d0e42364438786811b2a3d2c82c8fd700a601440fd80bd042606a2038c07100520a7c040826f087a16642cb853b038e073404980b1039f41345058cec8163000401d871d0e4234cc0bf8681086616840588052839b00a401d8443082201e4381870d1b721c3c343872120b23f5c7ce8052812728f40498bf0838f09bc21e85970a7602046758a450822024c5fb8935164a33ea038c02900760e2c3bd8fc10e3a1c84109868100a2110c3878fd701723644104855b026233bc137843d1d4216645f88d9502fe09ec03841a994922fec06b8d951e96069e26386a2834b058461c419f9a2600820bfc03b1b221c3c059898b20b103f607e817f199903f607e817f96fa008207ec0fd02fe0084628803b010228bc5c480ed008a335c750855b0abe41640cd80c70e22334c34587051b1a130c20740fd80422df407e4185895623542278e3a81fb061407e802118a200ec66b8ccd005603c46898bed145e10ec203808111aa14a466a8b250822103c2ba846b1ec622b461c418598a200845be8cd3199a421c8268cd50ec60a3c5058bec81fb008407e8e2f000228bc21e826f01023b6c31c8acf0a521cfc23a84dc81fb03f421e802118a206140cf41a3a09a14446f0419f99a63334221802b0ae60a7c01d8f030a7601e420887030e1a36e438786870e4241647eb8053209a064e05c81f91f35061e22190710cc21dec1c58fc10a66178c39081f90d021b1419e905a81fb00842b98c5101fa061621e826881fb03dc66640218042312a072c4ab1f15008607285ad00423162072cc51004203f40c980e481fb05fc0c28b99171e00247e08dff169d0396072803b030e3332072c443005641c47e0853b0412) (ReplayFast.packedGroup 6 0x2fa4147876319410b7e25e80ff0a2a0b1c0b382df0cfe295c63a42df806205c63828170858f00245f442b781020adc68e8c0114b6030215bc08105522c7c568896b01810aa625e80790a2a31a40b38c6681bf00ac06f8fc084ef16ac06041f5805225d20ebc443189a1dec0eb8b130e39076601f8a5d00622c0403d819b02761c7c38e87051b221c3c2078411055236520ebc443006241c20bfc44300f62a3c38f871d01a21c143878cb31fae11ac85440ff805200ec221819b00f61c7c38e8721058e1c143878681070e32cc7eb80530a8a3bca050c64104ee235c01280e280f300ec221802b00f6066c38f871d0e0a1c3c6598411082e178c395406f8a3a18e448a857b0cba11d40ec8eda803b00840bf82e700de01e416f801d03ae028407f821f0042075c1298bb505ca2efa07fc03f00162dfa050c02100de01e40bf82df05ce007401f80a1004200fc0eb80fe825b2af456485ad0cd503fe21f8bab03ee16b43358bbe814301dc05080210016145c5bd85ad03ea04b433588bb0a462e1a00ec03f00162de400e8b9b050e094c5ce82e50ec62e9a00ec03f00162de428b84430b5a162c7fa866b173a1c745d3835b1b2212dc7a58d95026609ec00e80fe82ff01bc03c8b4d00420b9c16f806f00f20adc0bf8abb03ae2b020bfc45302fe3faa15bc009056d0b9e037807916e10b7e037807916e9075e2a181d68597110c28b8ff50e3e127438e86e30d5e162c083813920a20c22154c3d50a7e0b2a0bac589007b00fc2218dad14ba1c0c6c8870f1e96365401e864b07aa04f40fd8d831f321b32058c27b0ec501e6010807901620aa40ba8af300420b7c590803f00162be4143820116561d8c59b82e5931a3cf467942df807e002c57c844305bd05d662f8feb0e3a36446ca870f20b207ec2fd84431fae1c84340871f084a3dd409d813d007e297402d8517080e00a420f8f2700d6084c0ba8f3485530084058807905522ba2171c61f1c910b862fd85fd08290b7e2c5820116550aa662f82a905b731b46898bde816301e401080b1007e297416d42dd889e389471d42db9416358a058c07918ca02c4164cd1317c909ae3b18d6281632bbc6b280b10d021c847d68d388163295c63940798886008403c85171fd61c7c38e87051b221c3c058805b007e297434f8d95007a192c1ea813d03f617ec16a8ae31b5a2bca058c02100f23fac38f8705016205646d6826b1a262b720d2c03b00562a3c82c80531b7610420accd1317b101e601080b1053e01e401f8a5d034a056403d82c90a8636b416b8935168d0b5e7b0817d06b10b2601f8a5d02b201ec3bd803108862d24164867d0e06416c207841101a605f42a282c19e961ccc4b340798886008416080311a2630d456c85431b5a00ec03c83870e060344619870f089e390c20b86511cbe148c1fa847b19710b066898c068163110c05885171fd61c7c38e87051b221c3c16082cd00b600fc52e869f1b2a00f432583d5027a07ec2fd8ae305ab101c0158a8f196601ac79988e6859b00245ec42c19fd61c743878d910e3e1c14004844303ae00c46d6853f081e0b0401f8a5d1b2a00f432583d5059719240fd87370eba1572160cadd0552305a058c2bb016200fc52e8159058235d47d68d48858301ec0588031039e24d45a48d4b057f32cc2088a57162619f215dc0091636341c6038d2f056300ac0c7c5ad031d056638f82c70e0a36b45a440b1801230d42c48c1280df0564058806f00420ac455b803b1fd61c7438790590ab63a845aa8a5d05810ac601080b102b201bc28b818183022ada0ebcfeb006241b2037c26f0042344c0378ae9087a145c221840700763fac38f871d0e423644387868120b23f5c2fd8c5f00522a3c02980d501a608345ef805b0d3e297472a806b02ea1ba44a4873b093e1202037c43d1fd61c7c382806f15c600c476740b182b22dc414f8021010209bc21e85970a76025c0eb8081012e10f413785990576346459a8c23005202c41aa4219889e086415f41d7810210f42b9844303ae00fc52e82cb0ef60ac4164802b20c50b2e38f871d0e0a34cc208844f006234b20ebcad900560e1c0eb409784de025a164cd910e1e365401e864b07aa07ec7cd42c78056110c38f871d0e421c143878681196610447eb905b0a8a106a162c411058714ec15942c19a66113c5df42b3887a36aa0acc1590566008215fc44f1bf636a40f742bd889e37ec157c43d055d0aee549843d0a2a0abc6b142b385662ef415bcb6715820aa45cf42b3856631b462f82a915d10ace59a8d391a32295c342867d0dae1c3c82c855b05661e4c6a742b3805208441f0823d056609ec2d3876308a6358c7328c2285533fac33b8a5684d3295c57441d793ce0abc61941a5807e29745058d2c82b3008413480810552056428b81a503022af20d2c0311fd61c7c382840f082214ec39386bb0e421a046d281a5156a075c28b8abf14da395a0acc443158e270c125867d0d021c3c3908fd7208201ec23d8bcf0a1e0562154cabb00de2e92134c021010209a41548c730a2e060457242ab88f604a2154c031087a0aa428b8feb0e3e1c8421287050d0210442078da50a7606945668597194e000413b861d0936392457342a98552410403d82ab056310f44c38b47055f113c05481ee8557143c01884431b4a19fc33e87051b22)) (q (ReplayFast.packedGroup 6 0x246238be901fa282c65040859e46049404241298e061c3c82c802b00761c34343805303f2082c2218fd7017224b47cd4085887a09d40de891c8093021464f8129010a012404d826f087a0aec16441298092021409441a380560b12094c02b0076110c6328c731b4a19fc33e86810e0a1c3c3908cb30822106420b807b162611ac29d855b08f6143c0948be4810b0124042809b0346311c21e826f0576344c5ea41a383460afc160cd1317d10afe07e8b3b1941068e04d82b5087a172c1378f1f0022040415d8d13094600ac01d89d103462f9c5678f7b133237ac104861d08d6014c34184cc8347128c0d142bb8056256c767419f8d2e1c444bd40858092021411e8c46810b05cc11e8c7700122fa463480fd03b219b2024caef010a2b7c15a819f0092282c566419f81362bcc57885cb01fa004c1958acc810b02140cf8008810b2b340428af2819300ac01d8407164a0d4c7b184111b2215d406442af81ca309206ec02b0076110c2d68fad1f821984838871d0e4208542f1870f0d023f5c06e820a851b017c00e423d80be002c078819f851a03d2078c23d17be2b3421e8573033e2ff413180f10b2e14ec0e6419f805615cc15a82c50e1a36e434387211b4a01ec8268c090a1e067a144c935164a2c9a11ec17305122ba411e82af0f263432157c05b088607a422c82af0f2631aa157c2b30a76295c108867d1b22365413d82a311ea06d44c7423d98be016c0f4904d056614ec11e8a0b1a7508f652b8211047a19f44c78d91036a24046ca4289851202165718263087a15cc0188ecf0e0636e45928d910e1e1c847a58d950c960f543bd80bd04f607ec47a82b31f3606d429d82a301090a260158573056a06943bd904d056614ec208892d039a294c1578d088113076403d40239b7a028c13a8dbd004606f40444203850e1bec74085a483b300ac49682be834b00ac02d871f0e3a07a43828d910e1e32cc2088d950c9611bc37f419f85ba04ea0b3d08715b9055e60b8add14ae302a09ecad300122c8209dc44f0a4a1944721820302ae389a09ac15315b504c622184590e3a1c3c7eb838b0e421a04015905b1f8202e410a813081df15cc09a80ef026f16b40ec41358b1207d459a40ef8576346206cc50f1d3501b603b803d81460bb2005c01d00da04d401080ef038a00fc01e8573001610fc06c8ab914ba07dc56440d9807e016c28b84431fd63dd452e871f0e3a04ec09e87051b221c3c6ca8fd720b207ec2fe82d516fe07dc5df403d807e00f40028a5d15722b2406c81f6807b00fc28b8feb14ba1c740cf803c826b00740368b4d003a2df409a80ef003a01b4221802116ce162c71e8b68826b00740368b4d003a01b409a8ecd16e904d600e806d026a00245e041359dde0072069c079005632cc16b85e301a503be00e806d16e103662158e171fd501b60d28021026e2df40d2802102ce110c7b9871d0e1e1c7c35784250a2e101c06c8ca31ce2028c1a8854d00da04040778e7304a213245ef8acd139e04d42b6856f1fae36741658bda81b31c84340871d0e1e1c7c38284250a2e110c2c582e30946328c4ed80d8834b059c14481a483b300fc0ec428996fa09de01f8c7304e316b40ecd0111f5506960b38b7d02fa328c611417d8ae6110c0048ad9182601d601585ad00e9059e010816702ea04de22181371ee505d67178c9e82cf328c7178be8823f00246b240d98a2e110c051806d0b160b8c6078ad313ae1082036cbd517ba047c138806c807b00f45df40c180560e1a038c00918d900f603d87210d021c74387871f0e0a00ac03c8cb3082211bc06c401d80420074060803d16d501be2298070807b020403781670a2a143c0ba858902fa069401e8b5c834b1624255844f039e38ec5a98e4301ca1d8c1fd8489051105f65b98573059905d64d18ba70ca2397c072844f0c6a18b424290a30ba1059e2b9807b0e3e1c74382870f1b5a059c5a8803f14ba2c041ea8ba7026611ec255844f0a3a141a0b3c07b0e421a0438e870f0e3e1c140048abb053e0692037c4bd010209dc01881d90a1e145416d84ab089e059c0ba890b15ee1044207867d0a8a034c0378aca81a71454793817d01a60b0216dc2a917a5059e0b382cd882600220ecc08104ee12f40ec80ff059901c66fd8070859b2b2c55a895500e109de1548ba8830b0984500417580de2d7a060c01d003705d401080c1003605c4010803f14ba322a0bac0210182006c0ba8ae903ea0b6a0bacc5f0037006c0ba801b007e29740b88c668037020413b8dad1b721c8403d850f030a15cc2c480310a860e1c00d8d1317cd09de0b882770a2a410438f871d0e421c143878681059a0a7c0d28ae2859b15cc16642778ae6237460440c18042030413b8c8d05bf0204154c6390a5215ec16f4277807e10ec0408a5d04ee0aa40ec850f1942061621d8184855300fc52e8d310a3a061213bc03f14ba020413b82a903b2143c0b3898905c90aa60b382a885cb18e416fcedb0cba152c29b864d08ca23b2154c03f14ba319a13bc2a903b21c1c16b40c181823234040827717bd0ade09084b111f5030601082b701020b7c060803105ca237456e42e58876059c13780970b2e2c3456d40c1856e00c406082c682e310ec10740c1810205c428a81671312030456d417180f605c438f42df897a03fc28a82df038e) (ReplayFast.packedGroup 6 0x51c45c82710839017e28880fc80bb003c55b402587ee390a00dc4430036009c01189fb13fe316c12683ee8047091c0f6401b801e2d9c0fa8b64801f003c5be805f0036009402f81270039006e00e800f1d2e0092007c02500460484258843b11f6017403880250046048421d8765004a008c042800f00350216042802508760adc011408580ba2fa456681f517b1017602e8023004a01dc090843b04c602140518072810b04845eb4075966e272468d405d804a10ec01181210eca01742218c69191a2bcc63b8a5703b23e1202ec05f003a05cc01284bd010a03740784049823e30d2012c07500920174012805f001604647918c9e80eb009402f804900ea002c04d81191d7901d603a805d02b2009203ac05f00160124007805d184601740778d3880bb0174012805f04ea002a02ec05f0016028403a802500ba003c08c8f23184e059c8268153186d0286012805d02323c8c03a8c8d01422bca03ac05f0016009402e800f0192110c5668bdf00ea2f6a064c03f088640446d08fab1b2216b438e904d0191015e24e851100ae3b5a064c15318e90096012802300be002c0078be501920494012805f0016008c08c8f1f001e2fa404d80230232003c09b8dad0e1a36e4343872100f641342878f7d01a2416c09a41378046003c5ef41258192008c02f800b001e0094092823d17d104965ed85730b1209da064c02300be002c0078bd9004b017c005802302323acc01280f1019200940b981f50262317a078cc5b18da04945928dac81930214012406d9b221c3c0a5402580da008c08c80f1004a327c64680a182e6069406440259e42009400988f504f6365434c86810a7208f40508d1881e331dc0368023087a07dc11e8d491a722c940d140c9993e41340a98ca080db01dc03640a19e420acc009853b11ea104413d840c80db2bbc0788af28047012421d806d00460654050879117a9008e0118b7d0141008e064813700da008c654817d196a073c657417d804601b409b8b251b5a32ba064c0490876017c064801c826f04dc010806d02fa311a0cac28d026f028474c80488193049c2e740a180da008c61e406d814204dc0508023009210ec064806d19462f6a036c03302e601b209bcb7d019305cc14640a1804203240248127014215cc011843b0b9e01c60388bda8193012401081270876173c0118c6d0092008c57280a10886032403e8c7481a711ec07240a1809202840b9805f003a10ec09b879101a605f45f440d38d661a5c34c87050d0205f40b9805f003a071425e8c8d01a62bca0bec17300be38bc00e4137814205cc02f801d004604dc2cd80e2826f0124050817300be007421d807701460cc2071c195182d02860108049024e008c21d822b0b9e31da011c443004616b422c871d1b22028402480e302fa008c071829f026d05f62b98021053e10ec35981b9006600f209bc137188100f677682ec8047012407180a1087600f40718023053e083a01ec033053e00f2011c04920060284040829f0045038e14680a1814201240938173087612f4071876501bb110c2d684590e421a0406e817c81c702840248127053e10ec3b28085810a2ba2050c0a1188e012409380e2850711ac01a8fc884570124071c43b04c63c84009901f12390286024812708761d9414f80a101c6083e0048c8c81c7012411580a1856a012409380a113a226745f440a1809210ec221820f01422bcc6468c69194200ac1088b02814301240938f2104c60094009823304f6365434b86990e0a1a040be80e301421a920a1c5cb002609bc14140498092322402ec05f0016012462081430092017404d894b04ce06f437985c304461da450782f880bb017462f8ae9141205cc14f829b1de22f7c0f4904d1676322a13bcad703ea309a138c56d1be909a665f8af903ea32aa0dbcd910e1e3654325827d0a6a15743ad85708287050c0248c6d009206dc0dccca317bd06de024803f1c5e09c464641b397b2295c566417d84d2317a0a1c04918da01240a18ae903ea317a0a1c049047a323207ec76315e1012602f800b02862df40a180fd0092056613b817c8287012407e81b302b1030e01f805d080e36b43818d910e1e19a47a58d950c9606e40db8143018506ce14f829b18ca286c6d68ef117ca2c940e78c9c82b331942c48c7281fb01240ac80fd04ea04de2b98009187a04dc5ea40fd809205640b981b301fa09d604d826704463dea07ec1310ae600245ed80fd141631d20d9c04902b22df4024857300122b340248159026e2b920acc2bf02e606cc0ac8c3b13de16246d68c3d0e0636e47788d910e1e1c845ea904d02950566221802b007605cc09882750582056433f87110e3e082c0298fd720b2413419e81f90172035c35182c58eae370c7cb41598e0a36b40ac42c182e604c413a84a301fa0aec59d8c6684eb09d407e8124826316b4098414b9e96365432583d5078a07ec05e814b1f321ad215fc08515be0afc6898acc857f128c14f80fd0576087c63342bb80ba110c2038dad0e06364438786a11e963654325856d028607ec061cd830186157213ac57300122f6c0bac58917b1049662d81cf18e902168428ae4809302140ba8048810b01240428125013636dc217842b2072099c62382c1005600ec0b980fd0cda32842878af71ef619f47824125a0722bca042c049010a)))) (q (q (ReplayFast.packedGroup 6 0x3062040c081004103be08b8081810200b422180630d121a2c387871f13be156c6da8453089e308c8268c2481030a7c14d80ef15ad012e0258001025e0924126823b004202040d88137049a2ce2040c081191a01bc4e58c18825f04bc02582de825f012c0108001028206c40974141805a018c345871f0d121c3c02580210002110c820814113be3f5c2ad847b1d420aba0a0c02d00c61a2c38f904115ae104c59b4137a03e2caa025c0011f1e0004025829f025e045c09ac03f005a0164203806312723bec3448213041a3644387806b1b2a3d2c32583c5016e17ec6e3412f805a110c59c824d1f4e38243448d910e1e08c47a583d509e22cda025c04b17bd049614781e51de1045e1268c8c81df25e4778404b80020a7c018c29b0a56006e1ff872d1de1000600080c90002316c07780310002012c00d40ef8036000401880ef0492260c63540ef88862b94044c1e70d1a36e4250853b0d121c3c8498ee88097008410d804118e500c600d80010ef231da000c031000203ba018c01b0002045c00e800f0062022455b4031824a162415a800f0062012c0978141169904be0078b728097003c2888180806300c409784110a76103c235852f0b120ad400784430496270c5ad8ac70cfa1dd4025870f02ae0aaa097c589056a003c3868db90d0e1c846d2824b209a2ad40a08ac8824b162407d41178b12003c56580430113421c04440fb856a0aa2021c00916bd000600d80430002045c07d8b22822f006c0218001088600bc0118137022e090c11d812f043600844c1812517fd04be00d80430002110c0178023026e045c121823b180e04d422982990ac6169a08bc443005e008c15a81e70d161c7c07e8b1b15a2413458e8feb0282008207ec1e70d1a1a04344870f1bfa19bc2f18443005e008c08b8d9a8003006c221802f004608fc59190170d1a1a0407e8e0b1e02010c15a800f02b20084052821b0a2a2b645a384530522397c0b080010c7616440974159803600bc11f8b231bfa11ac22190170d1a1a04344870f00460ad422181b308a61dd46fd8f1d02af156c2b084151f024122092c45305321d0c73a82351d02006477a40438886006c01780230086055c591812504760a8c1568d950d2e1a6438286810942366c29d86bf163d055e0218443003600bc0118041026f002460540438886006c0178023202e08fc3468e0b16461a04287804301f903ee121823b088600bc011800f1c262a0409282a31b2a1a5c6c887050e3a128403d853b098603ec09ac9291a21010631c8040824b110c3bd871d1b221c3c6ca864b04fa062207ec00902ad034e7f782fe814313ac350405f801e2daa025c44314ae3afc7eb401b80be006c05080fd13fa340c607806f1a7a3e9c344868b0e1e1c7c02580211642110c8208fd701a634ea025c0fd1a06003c60789fd00de34f47d3868d0d021a24387890d005a110c590803b00963bec7eb80510ab6082423d80d11f6201d42b5847704f215640e18e7481fb2f7c0ac8b1514b203c403781348143006c02f844301fa27f469c8b21181e3e2401081251a7a02840a08d3a824b110c0138573121a012c704855b0a22007e75d801e81fb03f415a8125026a04dc0accf0115d105062298dfb028104de2298dfb0886346458a8f89004204dc68d814181521d4a09bc03b209a03647d2838a826b34747808b38824b2b5c7808c0081fb110c0788ad7166a2c5401689d90a22374c59b40f18886009c011405f8036003c0788b55135e01bc5e0805f158103c60078443177a2e7c5d58ac114ae19f4340870f0e42277c826855b1d762efa050c443209a427c38e40758c7a281200dc00f00ee027c00d80f100ea27f459080a1055234f2050cd03005200fc03b8443121a0284510810100423ca4118811d065101d603a82b501fa3c041548b3881fb0ad41548d1c80eb00fc2218573048e16b40498b15202e1a246c88da104f6021c7a58133001e01dc04f803f1dca09a471a807481e3003c00d8bab001e2e7c4d78ac103ea0aa45e040ef801e2d92064c00f16cd01d613c88ee8037006c572801b166a032400d80ef007e41340789017005a08fc34682310d0201d2078ca0b163903be38f868b202e2b8a064c01b017b003c560401b807e016c22184070036009c06481011b1a3ce455787831e521a2434685fb03f23644387806b0d0236847eb8051078a0a9c05e88c08193006c0078077013e032469c8f011a3103761538ee08193009c01f84430d3a008406480dd209a115c2878e9b0d161bc4030806d022a19f4635805107ee24c206ec69d004e00fc02d8443080e1c7c38e872103d21a2c6c8806b0d02294427340c98d3a0084013803f0886024c06480d908ae143c74d868b0de238fc03682ad1329036638f87210d161a0471f82ad1c6d032682685110e3a38246c882a31b41024e01384431f261dec281871d0542363a00dc00f003a05cc00d8b9b175e26944d38093209a282c5d8401b8036003c5de800f003a05cc5cf803f00b6110c2038539005208440f4867f0cfa02fc8268d910e1e01b46d089df1fae0504128827d0a6a06dc2ae85b90e721d7a050c44300be24340138e3f14423824345808581b2008202fc00f173e07d45d5401b80360174572803f08862b8c7d3802d0d1227646c88da104f6017c57740718e1e00fc20384ed09e2) (q (ReplayFast.packedGroup 6 0x77c490906080e315cc0058443005e01be004802317b501962d6824700c90106020800a80ab045463c4043964a128200ec5530001002e0058055008600040078071007e01bc52e8bbf16fa003c021803f14ba2ec4158812c801701c400e800a80e300045be800f169a015404a406f94ba2f4a02ac06f0017010c0b9800a80a709cc494401b89da13ac00d40438086012e5be800080870324021805300aa0ac4010804b0a56010c02985ad0ef61c746c88f4b02661c3c1ea847b0a4201dc007809f159213c448c405580a616b4021803f00ee012c0108001001e110c4d689b10a5602f47d6809f1f561c9438e872104f609f413f86d71b221c3c340893d1e960f5411d813308f601542908215177e01c448c4053801e023c5e08043009600842218acb125a00ac85e84110a7601f40bf8bd300ba19f482d841f01a20a9c77e80528087003c02185730116380c5a9408b8116110c0218fad0e3a1c3c7eb847b0e421a0438f870500960084007852b016a2d54659905b08d63a8a05ac0430ae60256007800916d5010e0078043011f01bc025c00f011e02540258baf177a24b401584110a76063c0158001001e2f4412e894d1daa34cc4e2867d14de4302025c00f012a008402589fd13522eac843904d02762ec2025c00f011e0254025813116d5012e15a800f00962f040d2904d14162f4a025c0010042003c2a9825d129a3b5413d8293052e34cc6fd8d951f021c7434c904d0dca014c025405580aa399c15c4095801e2b1c047800f012a2af42d6803f0002003c221895312a22b047d5845904f609f438f871d1e4a24f47028d910e1e2afc11d83d50c96187c71090b7084e28a4081847d021a052a04ac08f001e2dd4000800f0aa6097476a8d330e3a41345058ac8811f003c5a6808f0ae6022c007845300122eac2d690910715023e0458001037e008400782b5011e26445ad8b5f16aa14bc843904d012a2d72047c001001e3bbc0214053805600ec22189df1fae156c23d856b1f620824235814d00a5010e0218bc08117003c55a8001001e3bbc0048ac0810f000411185530886253413d8d950ad61a642ad86e513bd01be0cc800080bf14bc010404b94162efa018c2611ca1007638080e5026611ec00dc9671e95003622186970e221c7c5874001801e000400d8b648003003400d801d16760002006c04b005200ec00d801d02e6000414f800f0062017c006806f17a6021c5e7866d03ae073409483ff19662c4c33e80530412095c3b54087803600740b9804b0062017c006800f00020a7c0378f8f17a501be00680291b5a1c0c6c8870f1e96052c15d80e70185003602d80290076110c2038b25082200346c8870f00d601746ca8f4b13be01ec0a481470bf607ec390868100a637c41098310801b00a459284111966178c02d803b080e19f438e905b00a601ec82682130392067c00680b508c611c202fc01b00bd01766c8870f03523d2a018c04b005200ec00d801d02e60004007844300ba00c4045806f010e4134288871f0e3a1c840cd8a8f0e0a1c3c34084111fae014c3a6847f02ed022e014803b001e2d745ad904d0a221c7c390819b0e0a1a042ad841100a614ec8344087853e0a6c4e18ef080bb000400d801d130a0172037c29f053601ba02ec00f16a900c6018805c80df271c778403180020a7c00d80310039017600d800f1699012e02e801b80020a7c221804b01da00bc037801b0076061c0408fd103ce021c7f48a2700f21c140c18c11094216bc10587710cfa1bdc3878d8b13bd021e010800100960114037801b053e03b404081e7047603b40458c688103110c344868d0e1e1a046dc89df1b36416c60884a103f20cf429985e30d89006e037800100960114076829f05362c7c00d80210436031c58d401b80de0004025804501da2c7c7c78b1b00363f4c7e88af502020454047406f809600bc02c8443080e020410d806f007625a40d08a2701fe105c34587050a2a30442508ec70a8a072c05d867c80df00040258045010203b414f829b010e3f442578adf00de094c22a406f80de2bca043c0010096011410d80ed0d161c7c820808708262d1a043c29f053601bc2098b4a8103012c010808701de2d84000804b008a079c11d808b03ce08ec076808081df0684221803b082e1a24346868b0d0236e438f8d9b20b6304425082130172248422f854508e1021e000804b008a03b4043801b1fa2079c5b08101047603bc7e9808f15bd03be0458b48811f05445798a4f15cd006e14f829b0d161c7c03d850f0035021e000804b01da3e3c57940618e1e01ac4ef85fb00fd012e62f80610096000414f8ae90362008409a823b010e023c82683ff01de08243b540ef9e72366c085806d0cf9023e02c81e8810f092412681b1004235944c18d4e810302647f38c8280c3012c016800108860204043803b0d3a308c750855b13be1c4438a86e50d161a1c390806100a2060c22b4087810e0a7c14d802d15ae2cd40888f870a2e1a2434786ad0d723a842b0828f12f2095c183816306a204cc739818d15f20f740af8227059d021e0168443010e1a746b28c23049a382428a828f04d5021e0168b391f4e1a24345871f166a0444143821d010d02060258001004203bc04082490476045c045c099060e0cac142801905a6023c04583f30d82054478a41179306) (ReplayFast.packedGroup 6 0x2c6466881911a51000e0008c530006310a00ac43d1e3e026c08c8142801f32645768f0918a500361198597036a0a52005c02b1eb21042000c00b0002110c006801f004e003c07880231b1a38fc00a824f003a115c0bc802116fa01d463540238016007c00780f1004e00ec02c8001038a110c20386890d1a1a2c38786810e3e3f5c4ef8e3700a2115c19e81f90172085c36187571b8615742dd856d0142120200ac0010016005400780b51c522f7a007c015003e003c01280231919009600580270076016400081c50886101c344868d0d163644387806b0d021c7c6ca82e11c6e1164153807e80470034007800b003e009c2218d8d1c7e040411d801d08ae05e4012401d801638fc013803b00b200040e28443080e1c743908d910e1e01ac34082e10dbd003e00a800b003e009c01d800d0002110c00786890d1a1c3c3408fd713be014423d855b01a2007454b8c27056a114c0df8f0d143e119200ec00f003e110c344870f0016277c01d868d0d0238dc104855b0185003e00a801f001600046c68e3f001e00740118e29184d008e11d8101002a00340058001004600964da80208047043c7668c18801f005400e8c6d003e002c71f823b002a0034000800f0fee30fa00ec015191a00340118000802b002c00f80270076016400081c50886101c00e80f1004a2c8c00a858309421c0c3828060804b007400f800b01da264c0788bda803b002c00e8077008a002c00e8a81020201dc00f8027001e110c04f80250e3e289c042807a804b007c00e8025008631da00ec01d001600047148044804b012c005401d804a007c00580490d16079c00e804080971c14250853b0d16079c11d86bf001901260058001038a110c33f8711144e366c82d8fd713be02e419e81f90092085c0cb86ca8093110c005871f08b219fc6cd8001038a0ab407e40419906090c0714025804a002c00681e3008a0a3c229801f053e01240008265056a110c020807b1d4237ec2ad80eb13be026438a80210d0e0192020c01f053e01240058045056a003425e806f14463bc40104025801600340f1801f007600040e280e3017603f415680d9011e366c03d81010c7a19fc28784e10e0a40ea011c5530309007e574800b003e01dc00e8045001a2c8c00a80231652160c14484a0804700540058b23047600bc00084431c26008c12182a308d6320c0de823713c6020c1a88aff01d2008200ac00b005e00040e284430ef6198483a871d0bc636443878d951e96192c1e281fb0c7e37c40118014803f002c221801d009600bc0638094803b0104006c00b0002007c0408025003a00346b28b7d00e1003600f8081010e007c0408025003a00fc00584431a72024c06c84571416358c0068cc70d16260c71f82431a9d0076021800b00ee00740228001038a2a0c6a58a7f164601fc2ef81d4808700fc0058093125a384c06c8b23094201ec1568b131329007603b800b008a002c2b980bb003a31cc591823b055a3b540b5402580022df4029800b003e02040218025016a02f2029c00b003e0204021802500a9010e0058d8d0f0601e406e8f38804b110c0058f89004e00fc02c840715022b54029807d1b221c3c0358d9505c200942ef804300d90096221800b1f1200040e2808b01ee0a8c012408195de007c5748077001601140058a8100fa36446ca827b15aa2b7c08a802f0002110c4a689e318d6008c641407d80161c0c38e8c11098601ea03cc00b004e00ec00081c508863634344868d0d161c3c340871f1fae277c71b8051209a07e419e80b9042e0b14361401f8096007a037c001038a1c84340807900cb060c82d4049801600040e280811fa10096005844300fa00040e2821b01ee130c2888c110e061c3438786871fae277c6cd819320b5007e00580010092007c61180711dde047a00fc0490016009402a80490016110c03780271b1a1a24345870f0e3e277c2ad80c90ae60194038821d003d0326037800b0076363434686811c6e082422186890e1e277c2ad8049000203244e08d648193002c03784431b1a1a2c38f803b0d1a1a0471b82090d121c3c4ef855b009241340618ebb1acd030e4e0800080df2ba4024c0250016110c017806f0092008c4c98c6b022a304a024c0c300de009400580c90092045464140c9819231cc0058001038a03f41218eef183903260058001038a110c10d811500a603dc0458c6b055a130c6cd8ea91821030e037800b005e009422180c30ae6031e011813c8187002c00080950186045457340c39dde2b6204ac00915b901be005802f088602542b9806e812b002c7e88001038a030c047809481872bbc15a800b1fa21a2c38f821b00fa41340108af312ba2b34578815b08a202a429340719a7203c459a402580e2009400580b595d203c4636407180e2009601280b5017b002c50a80010aae323205ac025000202d40248273003a24a205dc001038a037a05ac2c70002002c221805304760772045c1f30015014e6fe84c31c1500960298c89001602d4010808b1b1a1a2c38f904d130600946b3408b8116000205ac00b00021a74045c1e11671014e000800b03be14ec04580530091025607e80808117000403e808b04e62bca047c00b1fa21a343408a550002071401d8e37055a0202045c00b03be14ec03e892915e501f60058fd10d121a2c38f868d0d02))) (q (q (ReplayFast.packedGroup 6 0x15bc3468db90d221b9c6fe84a108de11b426184c10aea22f449288ef075a31f41c489230bee3b447e6400d893a410c006871a800f10fc0188d611666356400380a5004e006404840079776091c71f86890e1e12743478db11b22112484e8c211b2a3d2c353827b026632f40038c7d00ba032a013cbbb16663084674844d004d014e0008c94804f009c03040518a5e246201dc03b02d2233a025c00116d9012601389d8808f14ac25e817300ea09e417e88e911e2238428d87491e89006670d82990eea006402386d1148608e2021cfcd0c1218147a285d5123e0cb447e8069124900fe1208247174500c664c80298002324a012c44b0111008e12c88ee803f00ac8384015805e24ca009c7871c7d001622d8005176e012a002c90f054a23e2001c01f000a000c00980150ae600fc0df8553006200a40de8e410092008c12e87350c2e37ec75b86570c66168c2e88025044a07fc200814f1ee2189c0ce81f1090e3ffa012c25d1bba07aa00ec5db0039008e2158ee2803b03542df400d801a35ac2268c28802b390c0028553002a10e47714015800a39040188043000a38bc009809f002a08944848573000600fc0028225129a154c12e8ed51bf6029c0df86330c56174475b81bd0d4a38bc00e829d0022121c234849518de033c079814f00ce009200ac0310c5618cc0218005037e154c7178573000600fc6df856b0ba2008c79680af037a09744a6906f0b2e167c18b845d1b0e238c00a404b854e23da021c1e1000900fe15a8a98806f00846784031800a09744a1402d80762cf45fa402987223902012c8b51161008e12e81ea803f3bbc002401d837a09740f8401585b203e2009cb7d000b001400e400b8072113420f86951b41001600a80050f26007c2b982b5000a000c6908b171a1e03d4601800b057a348a005c039088e413438e8d91001636848258cad04f6008413182330232004a00fc0050f260144002801f087a010a00fc01f000a000c01280231a7e30ac6ad8029087a1ada011c003000a00b4018805514f229d40118d34806300a421e8d410d6e3572016cc1f185a0b0c6f140258006007c0148005087a09bc2cb853b004a35b46158d5b01821044010809b12b500960258005087a09bc2cc861d0006007c012802d05d20082016c00d0226145c64984611b621c8c22b40259aa6306c6408a8b15123534011c053007d007e07a8005800a0072007ce3f1df6140c34482a70d51001600a80050049002e0868154800b00140018c90800b000c0118005003e0144005800f005a084411f8efb006e00c470e83848063000c649402d800631ba007c02d088a14448268e090e3e003c11f868b053200c47e98cb08017001400580031ba63572005c023000a007c22980031bf61444222802d0ae60ad470480651eda003c005802080a3000c575401f805a15cc15a805100da049401085171f0e0444347868b03be36c438f8257003d01b600184131ab90146229828f0b52191414f802d0ae60ad400184450a22127409280211f0e0444344868f1fc21b8c6d884fb09ee253c3a8902f0e6d0016001800500a2405c346868100062bac29c8be080a315cc15a8b5713722f145618447042200a40288b8100a602fc5e38133089e02a4787405180a22ee202ac0cd0a710016001805500090196826871f0d161bc465d4055800601540228c6e80c300e40bd405580063212002cb57175a2f145618bb900a22e04002802100a62cec5e34053828a14445094051936e26cc070803f178e12dc0a98c511eee3dd201fc405005200e402d8511209a284c38f8721028e052438286811966104420f846d042608340e480aa804b000c630402380062db200fc53b060900760018c8e801f003c68282431a1d00562b980fa801f092411f8c6a801b11142238c2c801709847f980228007000c005829f0536025c0008be300061e4c000800d190e000c21e800b04de16642cb85e7053e0a6c2a582190a760004007400d80060054005400380162df4000800b001a000c00e801f16b100760018001003a282c5e6401d800600040128b93001600344e5826d17960074083825317050076289813f0896127401f8f2f0d361d1427d86450d2e252421589c48007002c0068253001a000c0058001003a007e147826d20f1000e012800b001a272c001800119f2349c00f8cc4804b260c006c02500020034028800b053e0a6c00e828704ae3be40f28019038232940af822712c500760228c20801b014c000800d007e112c005807718fa0a7c1438257013a1b3c169834904421d8c02a8249003a349a02ac8ef11c223c42ed83350b6100360008c7d1cda01dc0058001001a011468b400d8016000463e8249045e1a24006842b1a65003612b828714ee0032029c59d00150146005804b850e095c10186fb1d023a7c3c68ed5040a41da024c1bd04ba1a942ca4043889e07bc259844f1bf610f449b826303fa37b42cb4041824e2dba01dc13f1d95002e0058001190d002e0008c71001600ec0008aed1dd6318c2a9825d1c82250c76a890502d6090c1048edf18f900ee005800117c62bb4643800118e23bac7778c628027004c790402384c2008c2cb84b9097637b2011c11b1bcd002e0118025000231c45768c870002318c108803b0586002a012c00116dd008e0008e2f16dd007e0168f2a803b) (ReplayFast.packedGroup 6 0x8c00f84ab009a00b2011c00d01da00045ab800d16fa00e4223805b000203b401584051742150c6d6890306b21c0c10682131b2201ac6bc80b3016e0f1414086cd136e19ea00fc01f1a26008a013c5430181008e01a80270002008a013c03500760034000802b043e30b47068543004d00d60018053001a00d45be8001004200dc6304035801a007c04d8039005600fc000803518c100ee00f800d00760004615403b807a000c64f8001004200dc01d403f84ce252c4ad84110a76088c50786e105a2242413d88eb0b063eaa01ec001000635bc000803500772df46904037888e150c6d683590e0636e46c8872102c900d604d802b1b5a09544ad401f801a0a6c001801f01da011401a8125006e00040108d71088a3e2201bc00d003e104c02240358002000c0768d6e803f003410f801f0002000c0158bc71c1a2f24019c543004900be2848c82805b00045e4402796fa300a012cb7d1741008e0018c2e803f00045e2401d888e11145ae401b8006001a00cc00b18e1001e003800500170004637400798e20016002800d190e0016004800517d2001c005800500622bcc01c801594ba0082003c00b000e001400a80010a5a2cfc496828319650056003800b000a000459f8aa1154a2f244968c1108d6020c6418243162100460158fc6800b001c008843b000a00cc4d5803c800b00240058175000e0044018800b0b5a00540048eed000a00ea00ac00700160044296803500023f242358aeb125a32ca009c00116ad004600580310032012a002c0091dda0012005cc9b00160052002ca8d0009002e0058eed000e00c4008801308760cc2009c031001600247768405002605a401688cf0036091c2bc8ac50f1e2e0a00dc405004e008c5538ac5005600e48258f630d2e15d47a740138062001c00580110012004c11d824518fa12fc1ad8a670c7a048c71a80ad07660f2c0b740138062002c00d813f15da004c5b7401b96122e4c1238025006d00460048eed003e10ec0028169005a233c62980110476091453880728023231c0958c7d07c223343768323118a22a415388c90796234469588cb15da084400e400588763d1c090801100e63e0c49d8315000a0c9c114812b170a006a00fc0091dda101401f801f02d200b446388cf04f218f446985770046009c5538f6300722b12013cb8300262bf2011cb0900262e4a00fc03f00123bb400f813f004638d400280c5097d00160b783cd160e0012011cc7d04f20f844728b85118d007e0118b08800b0f5c002401b845a0012005c015000e002c093843b0eca001c005803115da049c21d852d214229845328d1f03a214c452f8a63007200ac226855f00361c0c3868d910e1e1a1c2e68d950832107c0a4814704fa157410a83108037104429d8f1a801700c400388db001614b425e801f158a26ec4df8bc3008200ac226805b02e6101474d8705082214f42a080270aea10a425384a5003619e448d877d1f99009e48c81db1245007e03a8c7d048a0714226852d005e018c344868d1b221d9c340801f002600e40448f070266009c08e8cc0804f06bc0d580d101b6023402782a7124636bc47e401f8a5a26044bf8afd023a12c47b889cd037e029c0e88dcd08560d7c6e8400b91b600fc2968173097a01d413c804711d223c42e981ba800f002c00380528017326c003c00b003e001c0008d5a800f002c0038031004e010c2d680491946028a021c0270062002c00f8007088a16b476b871d1b2200045988043007240446d040498f820122013c0310016007c00380270b5a3b5c39286d70002111459880211a2a162c12082111a9a0ae41f183df1dae1c9c35d871d0dc6000428884450402097c65d89450272041c27c908f090602e40c540278016007c0038027008700047aa8c1e804f002c01885ad1dae1c84340871d1b221c9436b8001003e11140038b311a2a00e41a98d79048208445858cbb02660ae4068811902b9007e02180270012002c0188007000230ac22285ad15de00ac00f8df91f8d010e00580310b5a009c202800700863bb4024c7bf01a6096c2a688ef020215fc02b4043801600c40038027000200245f085ad1dae1c746c880010a22096c6ab827b016628dc01c804304022bea021cb2d048a14bc4a04027801600042c48c608017002c643402399a23d4401b400b801600560048be280170054018800715da404401c802b089a368400589a10d2d00566478c631ea22bb2003c031000e008c00a84450002356c59885110091008e00385ad0062002446d800100322b0c5e28b570a2200e452e805f123100662d68445048e27d200ac001177100360008c84800f2dbc00388db001210140188059048e079c344868f0d2636c4013849d001a0064211856f00a2032c01180430aee00545848cd11dd600da021cc7d11de248c021816d0efa23f437583930736241c48783b906ad008e12381e70d1e36c40658c7d004615dc00a8c5280a3144c584803700ba2fd2013c247168230c46b4844d01110066123800703ce1a346dc86930d12016446d8009080a00c40068019004e12842ba8050804f05cc1238009006237f43bc84c31632298c52f8bf3180900660038031093a091c0f3868f1b62101400480590d121a4c006868d1b72236c00c80cb18fa12842ba80228033101402c824703ce1a24349800d0ada)) (q (ReplayFast.packedGroup 4 0x4631400d80022f8a005c3ff04aa419a000c00d00022bac001800b053e005c0088013053e001c007844700022f242d684590e3a36446bc81330e010046005829f0006004400b80070072111c00a84590e3a364405880b2802b00ac00085ad003a0a9c20f86810e42005200ec039088e00046d08d910e3a00560848354801f00e4223802b002a003a008c1730016005c01c84470006000402985ad1f56417c008810508b209f410a871d1b2235e405b80d7141a069a00bc00300160a7c004800117c1001614f8004802b00ac2238015200e004438e82a113a9005615182ad14d61e6a009c171000d002e00580131a26007c2ce8013003e003414d821f002a000400b8d71179228648208cc30e3e1a2c7e8810f005d005e00080ed178e00cc0604015824a0082009c01f0026071c006801f0026005400e801700462f9c0e980c08047005c5f48be7004e2f6200bc255002d007600a801d00722974014401d8026095400f8013002f008421d81271f29005600f81710027003402280130046005c01c801500022f1a00bc01f1f1e008c00e801f001a0a6c0168001005600e45e38035170212c408e8f7113720ffc22e86531af6005c0998d790d2e1c146d68024802f0474258852b01f206b400b82071f0100d6772869700663d3a011c00d008a) (ReplayFast.packedGroup 3 0x42000400280030011001600280030045001668980ed002d000600680030042008c0008a0b0021000600e8039001e005c0188005003e001c00e8001002a026c0054001893a1134289904b027e1a5c34d84250d5e1d1467984fb000208040098e5b1f21001600e80050072003e018801b004a0a2c3a78014800b0014008801d002e00c400c800f1d320052007c13f1ec2150c007402580460934007cb7d001d00060008c7c8047000464d40218002321a00fc001192d00760008aec802f00045b740158002314a009c001188500460008c8e801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26514 : (runProg 6 (evenMask 217) (s26514,get4 s26514 0) p26514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h10 h38 h55 h74 h85 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4224,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),(R (R Z6189 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,(R Z7085 u98 98),Z1653,Z1653⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z324 u8 8),(R Z4636 u120 120),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6470,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z2193 u44 44),(R (R Z7243 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3353⟩,⟨⟨Z671,(R Z4840 u8 8),Z671,Z671⟩,⟨(R u27 Z1363 27),(R Z6779 u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2424,Z7501,Z2424,Z2424⟩,Z3620⟩,⟨⟨Z789,(R (R Z6000 u68 68) u104 104),Z789,Z789⟩,⟨Z1518,(R Z6923 u99 99),Z1518,Z1518⟩,Z2764,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4316,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1026,(R (R Z6223 u10 10) u74 74),Z1026,Z1026⟩,⟨(R u37 Z1879 37),(R (R Z7129 u98 98) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z403 u104 104),(R (R Z4712 u120 120) u124 124),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1202,(R Z6589 u99 99),Z1202,Z1202⟩,⟨(R u37 Z2284 37),(R (R Z7284 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3403⟩,⟨⟨Z706,(R Z4892 u8 8),Z706,Z706⟩,⟨(R u91 Z1387 91),(R (R Z6819 u68 68) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2465,(R Z7533 u99 99),Z2465,Z2465⟩,Z3691⟩,⟨⟨Z818,Z6046,Z818,Z818⟩,⟨Z1540,(R Z6950 u99 99),Z1540,Z1540⟩,(R u119 Z2852 119),Z3966⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4428,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R Z6318 u104 104),Z1108,Z1108⟩,⟨Z1958,(R (R (R Z7178 u10 10) u74 74) u98 98),Z1958,Z1958⟩,Z3204⟩,⟨⟨(R u91 Z544 91),(R Z4766 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,(R (R Z6721 u68 68) u98 98),Z1232,Z1232⟩,⟨Z2341,(R (R Z7362 u99 99) u104 104),Z2341,Z2341⟩,Z3495⟩,⟨⟨Z735,(R Z5490 u120 120),Z735,Z735⟩,⟨(R u27 Z1404 27),(R (R Z6857 u68 68) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2558,(R Z7655 u99 99),Z2558,Z2558⟩,Z3749⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6078,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),(R Z6998 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2930 121),(R (R Z4035 u8 8) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4512,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1130 85),(R Z6370 u104 104),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u57 Z2070 57),(R (R (R Z7206 u10 10) u74 74) u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z618,(R Z4800 u8 8),Z618,Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z6749 u10 10) u68 68) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2378,Z7431,Z2378,Z2378⟩,Z3572⟩,⟨⟨Z765,(R Z5970 u68 68),Z765,Z765⟩,⟨(R u85 Z1493 85),(R (R Z6901 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u119 (R u116 Z2627 116) 119),(R (R Z7742 u98 98) u104 104),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3792⟩,⟨⟨Z922,(R Z6136 u99 99),Z922,Z922⟩,⟨Z1620,(R (R (R Z7044 u10 10) u74 74) u99 99),Z1620,Z1620⟩,(R u57 Z2953 57),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4252,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R (R Z6196 u10 10) u74 74) u98 98),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7090,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z336,Z4652,Z336,Z336⟩,⟨(R u119 Z1181 119),(R Z6497 u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u108 Z2203 108),(R (R (R Z7251 u10 10) u74 74) u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3372⟩,⟨⟨Z679,(R (R Z4846 u8 8) u124 124),Z679,Z679⟩,⟨(R u27 Z1369 27),(R (R Z6785 u68 68) u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2431,Z7507,Z2431,Z2431⟩,Z3637⟩,⟨⟨(R Z798 u8 8),(R Z6012 u68 68),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1525,Z6932,Z1525,Z1525⟩,(R Z2776 u38 38),Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4336,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u68 68),Z6269,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7137 u99 99) u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4734 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1210,(R Z6608 u104 104),Z1210,Z1210⟩,⟨(R u37 Z2291 37),Z7308,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3437⟩,⟨⟨Z713,Z4922,Z713,Z713⟩,⟨(R u91 Z1392 91),(R Z6826 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R Z7541 u104 104),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3708⟩,⟨⟨Z823,Z6056,Z823,Z823⟩,⟨Z1544,Z6956,Z1544,Z1544⟩,(R (R u119 (R Z2856 u117 117) 119) u120 120),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z6337,Z1112,Z1112⟩,⟨(R u37 Z1969 37),(R (R Z7188 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R u91 Z555 91),(R Z4770 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1239,(R Z6726 u68 68),Z1239,Z1239⟩,⟨(R Z2351 u38 38),Z7399,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3512⟩,⟨⟨Z744,(R Z5677 u124 124),Z744,Z744⟩,⟨(R u91 Z1425 91),(R Z6871 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2565 u52 52),Z7673,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3760⟩,⟨⟨Z887,Z6090,Z887,Z887⟩,⟨(R u91 Z1580 91),(R Z7006 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2939 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z285,Z4532,Z285,Z285⟩,⟨Z1134,Z6378,Z1134,Z1134⟩,⟨Z2112,(R (R Z7212 u10 10) u74 74),Z2112,Z2112⟩,Z3317⟩,⟨⟨Z639,(R Z4806 u8 8),Z639,Z639⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R (R Z6754 u10 10) u68 68) u74 74) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,(R (R Z7445 u98 98) u104 104),Z2382,Z2382⟩,Z3579⟩,⟨⟨Z772,(R Z5975 u68 68),Z772,Z772⟩,⟨Z1502,(R (R Z6906 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R Z7770 u99 99) u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3814⟩,⟨⟨Z930,Z6158,Z930,Z930⟩,⟨(R Z1630 u64 64),(R (R Z7050 u10 10) u74 74),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u121 Z2978 121),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4272,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1001,Z1001⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7110 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z350 u69 69),Z4672,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1186 85),(R (R Z6538 u98 98) u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3378⟩,⟨⟨Z686,(R Z4857 u8 8),Z686,Z686⟩,⟨(R u27 Z1377 27),(R Z6794 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2437,Z7516,Z2437,Z2437⟩,Z3644⟩,⟨⟨Z806,Z6032,Z806,Z806⟩,⟨Z1530,(R Z6937 u99 99),Z1530,Z1530⟩,Z2799,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6301,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z7146 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3192⟩,⟨⟨(R Z455 u74 74),(R Z4753 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1219,Z6656,Z1219,Z1219⟩,⟨(R u101 Z2311 101),(R Z7334 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3446⟩,⟨⟨(R Z723 u74 74),Z5213,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1396 27),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2488,Z7558,Z2488,Z2488⟩,Z3716⟩,⟨⟨Z828,(R Z6063 u98 98),Z828,Z828⟩,⟨Z1549,Z6977,Z1549,Z1549⟩,(R (R (R Z2884 u52 52) u55 55) u64 64),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4472,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1122 85),Z6355,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1999 101),(R (R (R Z7193 u10 10) u74 74) u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u128 (R u119 Z3245 119) 128)⟩,⟨⟨Z565,(R (R Z4781 u8 8) u124 124),Z565,Z565⟩,⟨(R Z1250 u120 120),(R Z6734 u68 68),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2362,(R Z7403 u104 104),Z2362,Z2362⟩,Z3545⟩,⟨⟨Z752,(R Z5953 u68 68),Z752,Z752⟩,⟨Z1447,Z6887,Z1447,Z1447⟩,⟨(R u116 Z2578 116),(R Z7694 u98 98),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3778⟩,⟨⟨Z898,(R (R Z6104 u10 10) u74 74),Z898,Z898⟩,⟨(R u91 Z1590 91),Z7024,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2945 121),Z4080⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4548,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1138,Z6449,Z1138,Z1138⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R (R Z7230 u10 10) u74 74) u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3327⟩,⟨⟨Z644,(R (R Z4810 u8 8) u124 124),Z644,Z644⟩,⟨(R Z1330 u10 10),(R (R (R Z6759 u10 10) u68 68) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2389,(R (R Z7453 u99 99) u104 104),Z2389,Z2389⟩,Z3599⟩,⟨⟨Z776,(R Z5983 u68 68),Z776,Z776⟩,⟨Z1506,(R (R Z6911 u10 10) u74 74),Z1506,Z1506⟩,⟨(R (R Z2722 u21 21) u55 55),(R Z7788 u99 99),(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3828⟩,⟨⟨Z934,(R (R Z6174 u10 10) u74 74),Z934,Z934⟩,⟨(R u128 Z1642 128),(R Z7072 u98 98),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u121 Z2982 121),(R Z4180 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),(R (R Z6211 u10 10) u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1788 u36 36),(R Z7118 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z3144 121)⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨(R u119 (R u85 Z1190 85) 119),(R (R Z6570 u99 99) u104 104),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R (R Z7267 u10 10) u74 74) u104 104),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3385⟩,⟨⟨Z699,(R (R Z4885 u8 8) u120 120),Z699,Z699⟩,⟨(R u91 Z1382 91),(R (R Z6798 u68 68) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7525 u98 98),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3663⟩,⟨⟨Z812,Z6038,Z812,Z812⟩,⟨Z1536,Z6943,Z1536,Z1536⟩,(R (R Z2803 u117 117) u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4400,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z6309 u98 98),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1939 101),(R (R Z7173 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u27 Z522 27),(R Z4760 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1227 u8 8),(R Z6715 u68 68),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2320 101),Z7347,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3472⟩,⟨⟨Z728,Z5329,Z728,Z728⟩,⟨(R u27 Z1400 27),(R (R Z6845 u68 68) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2537 u117 117),(R Z7646 u98 98),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3722⟩,⟨⟨(R u1 Z840 1),(R Z6068 u99 99),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),(R (R Z6992 u98 98) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2924 57),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4492,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1126 85),(R Z6362 u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7199 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4787 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1254,(R Z6742 u68 68),Z1254,Z1254⟩,⟨Z2374,(R Z7424 u98 98),Z2374,Z2374⟩,Z3551⟩,⟨⟨Z758,(R (R (R Z5961 u10 10) u68 68) u74 74),Z758,Z758⟩,⟨Z1470,(R Z6893 u104 104),Z1470,Z1470⟩,⟨(R Z2592 u98 98),(R (R (R Z7733 u98 98) u99 99) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3786⟩,⟨⟨Z908,Z6122,Z908,Z908⟩,⟨(R u91 Z1597 91),(R (R Z7039 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2949 57),Z4116⟩⟩,⟨⟨⟨Z317,(R Z4612 u124 124),Z317,Z317⟩,⟨Z1147,(R Z6459 u99 99),Z1147,Z1147⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R (R Z7238 u10 10) u74 74) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3341⟩,⟨⟨(R Z666 u69 69),(R (R Z4822 u8 8) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1356 u74 74),(R (R Z6769 u68 68) u98 98),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2404,(R Z7462 u104 104),Z2404,Z2404⟩,Z3614⟩,⟨⟨Z781,(R (R Z5992 u68 68) u98 98),Z781,Z781⟩,⟨Z1512,Z6918,Z1512,Z1512⟩,Z2757,Z3835⟩,⟨⟨(R u27 Z945 27),(R (R Z6180 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,Z7077,Z1649,Z1649⟩,(R u57 (R u27 Z3012 27) 57),Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4228,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R (R Z6190 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,(R Z7086 u99 99),Z1659,Z1659⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z331,(R Z4640 u124 124),Z331,Z331⟩,⟨(R u85 Z1176 85),Z6471,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2194 u44 44),(R (R Z7245 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3355⟩,⟨⟨Z673,(R Z4842 u8 8),Z673,Z673⟩,⟨(R u27 Z1364 27),(R Z6781 u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2427,(R Z7502 u98 98),Z2427,Z2427⟩,Z3632⟩,⟨⟨Z790,(R Z6005 u68 68),Z790,Z790⟩,⟨Z1519,(R Z6924 u104 104),Z1519,Z1519⟩,Z2766,Z3861⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1028 116),(R (R Z6224 u10 10) u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1880 37),(R Z7131 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z4716 u120 120),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1205,(R Z6590 u99 99),Z1205,Z1205⟩,⟨(R u37 Z2285 37),Z7296,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3432⟩,⟨⟨Z707,(R (R (R Z4898 u8 8) u120 120) u124 124),Z707,Z707⟩,⟨(R u91 Z1388 91),(R (R Z6820 u68 68) u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R Z7534 u99 99),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3692⟩,⟨⟨Z819,Z6048,Z819,Z819⟩,⟨Z1541,(R Z6951 u104 104),Z1541,Z1541⟩,(R (R u119 (R Z2853 u117 117) 119) u120 120),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4436,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1109,Z6325,Z1109,Z1109⟩,⟨(R u37 Z1959 37),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3209⟩,⟨⟨(R u91 Z546 91),(R Z4767 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1233,(R (R Z6722 u68 68) u99 99),Z1233,Z1233⟩,⟨Z2342,(R Z7367 u99 99),Z2342,Z2342⟩,Z3508⟩,⟨⟨Z738,(R Z5500 u124 124),Z738,Z738⟩,⟨(R u91 Z1421 91),(R (R Z6858 u68 68) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2560,(R Z7657 u99 99),Z2560,Z2560⟩,Z3750⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6080,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),(R (R Z7001 u99 99) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2931 121),(R (R Z4036 u8 8) u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4520,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),(R Z6371 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2074 57),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z619,(R Z4801 u8 8),Z619,Z619⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6750 u10 10) u68 68) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2379,(R Z7434 u98 98),Z2379,Z2379⟩,Z3574⟩,⟨⟨Z768,(R Z5971 u68 68),Z768,Z768⟩,⟨Z1496,(R (R Z6902 u10 10) u74 74),Z1496,Z1496⟩,⟨(R u116 (R u100 Z2676 100) 116),(R Z7754 u98 98),(R u116 (R u100 Z2676 100) 116),(R u116 (R u100 Z2676 100) 116)⟩,Z3805⟩,⟨⟨Z924,(R Z6138 u104 104),Z924,Z924⟩,⟨Z1623,(R (R (R Z7045 u10 10) u74 74) u104 104),Z1623,Z1623⟩,(R u57 Z2954 57),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4256,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z990,(R (R (R Z6198 u10 10) u74 74) u99 99),Z990,Z990⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7092,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z3105⟩,⟨⟨(R Z347 u69 69),(R Z4660 u120 120),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1182,(R Z6499 u99 99),Z1182,Z1182⟩,⟨(R Z2222 u99 99),(R (R (R Z7252 u10 10) u74 74) u98 98),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3373⟩,⟨⟨Z680,(R Z4847 u8 8),Z680,Z680⟩,⟨(R u27 Z1371 27),(R Z6787 u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2432,Z7509,Z2432,Z2432⟩,Z3639⟩,⟨⟨(R Z799 u8 8),(R Z6018 u68 68),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1526,Z6934,Z1526,Z1526⟩,(R Z2777 u38 38),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1069 85),Z6293,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1889 101),(R Z7139 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z429 u10 10),(R Z4736 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1212,(R Z6610 u104 104),Z1212,Z1212⟩,⟨(R u101 Z2304 101),(R Z7310 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3439⟩,⟨⟨Z717,Z5077,Z717,Z717⟩,⟨(R u91 Z1393 91),(R (R Z6829 u68 68) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2474 108),(R Z7543 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3712⟩,⟨⟨Z825,Z6058,Z825,Z825⟩,⟨Z1545,(R Z6972 u98 98),Z1545,Z1545⟩,(R u119 (R Z2858 u117 117) 119),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4456 u120 120),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1113,Z6338,Z1113,Z1113⟩,⟨(R u37 Z1971 37),(R (R Z7190 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3237 u55 55)⟩,⟨⟨(R u91 Z557 91),(R Z4771 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1241,(R Z6728 u68 68),Z1241,Z1241⟩,⟨(R Z2353 u38 38),Z7400,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3514⟩,⟨⟨Z747,(R Z5748 u120 120),Z747,Z747⟩,⟨(R u91 Z1426 91),(R Z6875 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u116 Z2568 116),Z7675,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3762⟩,⟨⟨Z890,(R (R Z6101 u10 10) u74 74),Z890,Z890⟩,⟨(R u91 Z1584 91),(R Z7010 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2941 121),Z4052⟩⟩,⟨⟨⟨Z287,Z4536,Z287,Z287⟩,⟨Z1135,Z6389,Z1135,Z1135⟩,⟨Z2117,(R (R Z7227 u10 10) u74 74),Z2117,Z2117⟩,Z3319⟩,⟨⟨Z640,(R Z4807 u8 8),Z640,Z640⟩,⟨Z1307,(R (R (R (R Z6755 u10 10) u68 68) u74 74) u99 99),Z1307,Z1307⟩,⟨Z2383,(R Z7447 u98 98),Z2383,Z2383⟩,Z3589⟩,⟨⟨Z773,(R Z5976 u68 68),Z773,Z773⟩,⟨Z1503,(R (R (R Z6907 u10 10) u74 74) u98 98),Z1503,Z1503⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R Z7771 u99 99) u104 104),(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,Z3816⟩,⟨⟨Z931,Z6160,Z931,Z931⟩,⟨(R Z1631 u64 64),(R Z7060 u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 Z2979 121),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4280,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1003,Z1003⟩,⟨(R Z1737 u38 38),Z7112,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z352 u69 69),Z4676,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6548 u98 98),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u108 (R u100 Z2260 100) 108),(R (R (R Z7260 u10 10) u74 74) u99 99),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3380⟩,⟨⟨Z687,(R Z4869 u8 8),Z687,Z687⟩,⟨(R u91 Z1378 91),(R Z6795 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2439,Z7519,Z2439,Z2439⟩,Z3645⟩,⟨⟨Z808,(R (R Z6034 u10 10) u74 74),Z808,Z808⟩,⟨Z1531,(R Z6938 u104 104),Z1531,Z1531⟩,(R (R Z2800 u117 117) u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6303,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 Z1895 101),Z7158,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z3195 128)⟩,⟨⟨Z512,(R Z4756 u8 8),Z512,Z512⟩,⟨(R Z1222 u8 8),Z6663,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2313 101),(R Z7335 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3456⟩,⟨⟨Z724,(R Z5219 u124 124),Z724,Z724⟩,⟨(R u27 Z1397 27),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u57 Z2490 57),Z7640,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3718⟩,⟨⟨Z829,(R Z6065 u99 99),Z829,Z829⟩,⟨Z1550,Z6979,Z1550,Z1550⟩,(R u57 Z2915 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4480,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),Z6356,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u119 (R u101 Z2000 101) 119),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨Z570,(R Z4782 u8 8),Z570,Z570⟩,⟨(R Z1251 u120 120),(R Z6736 u68 68),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2365,Z7405,Z2365,Z2365⟩,Z3546⟩,⟨⟨Z754,(R Z5955 u68 68),Z754,Z754⟩,⟨Z1450,Z6889,Z1450,Z1450⟩,⟨(R u116 Z2580 116),(R Z7699 u99 99),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3780⟩,⟨⟨Z901,Z6112,Z901,Z901⟩,⟨(R u91 Z1591 91),Z7028,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2946,Z4100⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4596,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1139,(R Z6456 u98 98),Z1139,Z1139⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z7232 u10 10) u74 74),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3337⟩,⟨⟨Z647,(R Z4811 u8 8),Z647,Z647⟩,⟨(R Z1331 u10 10),(R (R (R Z6761 u10 10) u68 68) u74 74),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2392,(R Z7455 u99 99),Z2392,Z2392⟩,Z3602⟩,⟨⟨Z777,(R Z5984 u68 68),Z777,Z777⟩,⟨Z1507,(R (R Z6912 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2753,(R Z7809 u104 104),Z2753,Z2753⟩,Z3829⟩,⟨⟨Z935,(R (R Z6175 u10 10) u74 74),Z935,Z935⟩,⟨Z1646,(R Z7073 u99 99),Z1646,Z1646⟩,(R Z2998 u124 124),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4300 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R (R Z6212 u10 10) u74 74),Z1016,Z1016⟩,⟨(R Z1789 u36 36),(R Z7119 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z3150 121)⟩,⟨⟨Z393,(R Z4696 u120 120),Z393,Z393⟩,⟨(R u119 Z1193 119),(R (R Z6572 u99 99) u104 104),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2276,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2276,Z2276⟩,Z3386⟩,⟨⟨Z700,(R (R Z4886 u8 8) u124 124),Z700,Z700⟩,⟨(R u91 Z1383 91),(R Z6800 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7526 u98 98),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3670⟩,⟨⟨Z814,Z6041,Z814,Z814⟩,⟨Z1537,Z6947,Z1537,Z1537⟩,(R Z2804 u117 117),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4408 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z6311 u98 98),Z1095,Z1095⟩,⟨(R u101 Z1940 101),(R (R Z7174 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u27 Z528 27),(R Z4761 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1228,(R Z6717 u68 68),Z1228,Z1228⟩,⟨(R u101 Z2322 101),(R (R Z7353 u98 98) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3475⟩,⟨⟨Z729,Z5341,Z729,Z729⟩,⟨(R u27 Z1401 27),(R (R Z6850 u68 68) u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2541,(R Z7647 u98 98),Z2541,Z2541⟩,Z3724⟩,⟨⟨(R u65 Z859 65),(R Z6069 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),(R (R Z6993 u98 98) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2926 57),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4500 u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1127 85),(R Z6364 u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7203 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u108 Z598 108),(R Z4788 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6743 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2375,(R Z7425 u99 99),Z2375,Z2375⟩,Z3564⟩,⟨⟨Z759,(R (R (R Z5962 u10 10) u68 68) u74 74),Z759,Z759⟩,⟨(R u85 Z1481 85),Z6895,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2594,(R (R Z7735 u98 98) u99 99),Z2594,Z2594⟩,Z3787⟩,⟨⟨Z911,Z6123,Z911,Z911⟩,⟨(R u91 Z1598 91),(R (R Z7041 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2950 57),Z4124⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4616,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1148,(R Z6460 u99 99),Z1148,Z1148⟩,⟨Z2170,(R (R (R Z7239 u10 10) u74 74) u99 99),Z2170,Z2170⟩,Z3343⟩,⟨⟨(R Z668 u69 69),(R Z4827 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1357 u74 74),(R (R Z6770 u68 68) u99 99),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2406,Z7474,Z2406,Z2406⟩,Z3615⟩,⟨⟨Z783,(R (R Z5994 u68 68) u99 99),Z783,Z783⟩,⟨Z1513,Z6920,Z1513,Z1513⟩,Z2758,Z3854⟩,⟨⟨(R u27 Z954 27),(R (R Z6185 u10 10) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1650 128),Z7079,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 (R u27 Z3014 27) 57),Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4232,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),(R (R Z6191 u10 10) u74 74),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7087 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z332,Z4644,Z332,Z332⟩,⟨(R u85 Z1177 85),Z6476,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2197 108),(R (R (R (R Z7248 u10 10) u74 74) u98 98) u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3357⟩,⟨⟨Z674,(R Z4844 u8 8),Z674,Z674⟩,⟨(R u27 Z1367 27),(R (R Z6783 u68 68) u98 98),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2429,(R Z7503 u99 99),Z2429,Z2429⟩,Z3633⟩,⟨⟨Z793,(R Z6007 u68 68),Z793,Z793⟩,⟨Z1520,Z6926,Z1520,Z1520⟩,Z2768,Z3862⟩⟩,⟨⟨⟨Z35,Z4324,Z35,Z35⟩,⟨(R u116 Z1030 116),Z6233,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1881 37),(R Z7132 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4720 u120 120),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1206,(R Z6591 u99 99),Z1206,Z1206⟩,⟨(R u37 Z2287 37),Z7301,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3433⟩,⟨⟨Z711,(R (R Z4899 u8 8) u120 120),Z711,Z711⟩,⟨(R u91 Z1389 91),(R Z6823 u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2468 108),(R Z7536 u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3694⟩,⟨⟨Z820,Z6053,Z820,Z820⟩,⟨Z1542,Z6953,Z1542,Z1542⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120),(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z113,Z4444,Z113,Z113⟩,⟨Z1110,Z6328,Z1110,Z1110⟩,⟨(R u37 Z1960 37),(R (R Z7182 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3211⟩,⟨⟨(R u91 Z550 91),(R Z4768 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1235,(R (R Z6723 u68 68) u104 104),Z1235,Z1235⟩,⟨Z2345,(R Z7371 u104 104),Z2345,Z2345⟩,Z3509⟩,⟨⟨Z739,(R (R Z5503 u120 120) u124 124),Z739,Z739⟩,⟨(R u91 Z1422 91),(R (R Z6860 u68 68) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2561,(R Z7662 u104 104),Z2561,Z2561⟩,Z3754⟩,⟨⟨Z883,Z6082,Z883,Z883⟩,⟨(R u27 Z1570 27),(R Z7003 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2934 121),(R (R Z4040 u8 8) u124 124)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4524,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,(R Z6372 u104 104),Z1132,Z1132⟩,⟨(R u57 Z2076 57),(R (R Z7209 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z621,(R Z4802 u8 8),Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6752 u10 10) u68 68) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2380,Z7438,Z2380,Z2380⟩,Z3575⟩,⟨⟨Z770,(R Z5973 u68 68),Z770,Z770⟩,⟨Z1500,(R (R Z6903 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u116 Z2677 116),(R Z7756 u98 98),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3811⟩,⟨⟨Z927,(R Z6140 u104 104),Z927,Z927⟩,⟨(R Z1628 u64 64),(R (R Z7047 u10 10) u74 74),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2956 57),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R (R (R Z6199 u10 10) u74 74) u99 99),Z992,Z992⟩,⟨(R (R Z1733 u36 36) u38 38),Z7107,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z348 u69 69),(R Z4664 u124 124),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u119 Z1183 119),Z6509,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R (R Z7254 u10 10) u74 74) u98 98),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3375⟩,⟨⟨Z681,(R Z4853 u8 8),Z681,Z681⟩,⟨(R u27 Z1372 27),(R Z6788 u68 68),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2433,(R Z7512 u98 98),Z2433,Z2433⟩,Z3641⟩,⟨⟨(R Z801 u8 8),(R Z6020 u68 68),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1527,Z6935,Z1527,Z1527⟩,(R Z2779 u38 38),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4348,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1070 85),Z6294,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1890 101),(R Z7140 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u65 Z443 65),(R (R Z4747 u8 8) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1214,(R Z6612 u104 104),Z1214,Z1214⟩,⟨(R u101 Z2307 101),(R Z7311 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3441⟩,⟨⟨(R Z719 u74 74),(R Z5190 u124 124),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1394,(R (R Z6830 u68 68) u99 99),Z1394,Z1394⟩,⟨(R u128 Z2477 128),Z7552,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3713⟩,⟨⟨Z826,(R Z6061 u98 98),Z826,Z826⟩,⟨Z1546,(R Z6973 u99 99),Z1546,Z1546⟩,Z2875,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z149,(R Z4460 u124 124),Z149,Z149⟩,⟨Z1114,Z6339,Z1114,Z1114⟩,⟨(R u37 Z1973 37),(R (R Z7191 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨(R u91 Z558 91),(R Z4773 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1244,(R (R (R Z6731 u10 10) u68 68) u74 74),Z1244,Z1244⟩,⟨(R Z2354 u38 38),(R Z7401 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3539⟩,⟨⟨Z750,(R Z5829 u124 124),Z750,Z750⟩,⟨(R u91 Z1428 91),(R (R Z6884 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2571 116),(R (R Z7688 u98 98) u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3763⟩,⟨⟨Z894,(R (R Z6102 u10 10) u74 74),Z894,Z894⟩,⟨(R u91 Z1585 91),(R Z7011 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2943 121),Z4064⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4540 u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1136,Z6390,Z1136,Z1136⟩,⟨Z2122,(R (R (R Z7228 u10 10) u74 74) u98 98),Z2122,Z2122⟩,Z3321⟩,⟨⟨Z642,(R Z4808 u8 8),Z642,Z642⟩,⟨Z1325,(R (R (R (R Z6756 u10 10) u68 68) u74 74) u104 104),Z1325,Z1325⟩,⟨Z2386,(R Z7448 u98 98),Z2386,Z2386⟩,Z3595⟩,⟨⟨Z774,(R Z5981 u68 68),Z774,Z774⟩,⟨Z1504,(R (R (R Z6908 u10 10) u74 74) u99 99),Z1504,Z1504⟩,⟨(R u37 Z2706 37),(R Z7782 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3817⟩,⟨⟨Z932,(R (R Z6170 u10 10) u74 74),Z932,Z932⟩,⟨(R Z1632 u64 64),Z7068,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z2980 121),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R (R Z6209 u10 10) u74 74),Z1006,Z1006⟩,⟨(R Z1786 u36 36),Z7113,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z3137 121)⟩,⟨⟨Z381,(R Z4680 u120 120),Z381,Z381⟩,⟨(R u85 Z1188 85),(R Z6558 u98 98),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 (R u100 Z2264 100) 108),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3382⟩,⟨⟨Z691,(R (R Z4872 u8 8) u120 120),Z691,Z691⟩,⟨(R u91 Z1379 91),(R (R Z6796 u68 68) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2444,(R (R Z7522 u98 98) u99 99),Z2444,Z2444⟩,Z3651⟩,⟨⟨Z809,(R (R Z6035 u10 10) u74 74),Z809,Z809⟩,⟨Z1533,Z6940,Z1533,Z1533⟩,(R (R Z2801 u117 117) u120 120),Z3876⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u98 98),Z4364,(R (R (R Z87 u68 68) u74 74) u98 98),(R (R (R Z87 u68 68) u74 74) u98 98)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6304,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1898 101),Z7160,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u27 Z515 27),(R Z4757 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1224 u8 8),(R Z6713 u68 68),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2316 101),Z7338,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3463⟩,⟨⟨Z725,(R Z5282 u124 124),Z725,Z725⟩,⟨(R u27 Z1398 27),(R (R Z6842 u68 68) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2499 57),(R (R Z7643 u98 98) u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3719⟩,⟨⟨Z830,(R Z6066 u99 99),Z830,Z830⟩,⟨Z1552,(R Z6982 u98 98),Z1552,Z1552⟩,(R u57 Z2917 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4484,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),Z6357,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2019,(R (R Z7196 u10 10) u74 74),Z2019,Z2019⟩,(R u128 Z3293 128)⟩,⟨⟨Z582,(R Z4785 u8 8),Z582,Z582⟩,⟨(R Z1252 u120 120),(R Z6737 u68 68),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2367,Z7406,Z2367,Z2367⟩,Z3547⟩,⟨⟨Z755,(R Z5956 u68 68),Z755,Z755⟩,⟨Z1457,(R Z6891 u98 98),Z1457,Z1457⟩,⟨(R u116 Z2582 116),(R Z7700 u99 99),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3783⟩,⟨⟨Z904,Z6114,Z904,Z904⟩,⟨(R u91 Z1592 91),(R (R Z7037 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2947 57),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4604,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1140,(R Z6457 u99 99),Z1140,Z1140⟩,⟨(R u108 Z2144 108),(R (R Z7233 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3339⟩,⟨⟨Z660,(R Z4814 u8 8),Z660,Z660⟩,⟨(R Z1354 u74 74),(R Z6765 u68 68),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2401,(R Z7456 u99 99),Z2401,Z2401⟩,Z3603⟩,⟨⟨Z778,(R Z5986 u68 68),Z778,Z778⟩,⟨Z1510,(R (R Z6914 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2754,Z7834,Z2754,Z2754⟩,Z3830⟩,⟨⟨Z936,(R (R Z6177 u10 10) u74 74),Z936,Z936⟩,⟨(R u128 Z1647 128),(R Z7074 u104 104),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2999,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4304 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1019 116),(R (R Z6221 u10 10) u74 74),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1791,Z7122,Z1791,Z1791⟩,Z3158⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4700 u124 124),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u119 Z1194 119),(R Z6582 u99 99),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u37 Z2278 37),(R (R Z7278 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3388⟩,⟨⟨Z701,(R Z4887 u8 8),Z701,Z701⟩,⟨(R u91 Z1384 91),(R Z6801 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2462 108),(R Z7528 u98 98),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3689⟩,⟨⟨Z815,Z6042,Z815,Z815⟩,⟨Z1538,Z6948,Z1538,Z1538⟩,(R u119 Z2849 119),Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4416,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1106,(R Z6312 u98 98),Z1106,Z1106⟩,⟨(R u101 Z1941 101),(R (R Z7176 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u27 Z531 27),(R (R Z4764 u8 8) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1229,(R Z6719 u68 68),Z1229,Z1229⟩,⟨Z2329,(R (R Z7354 u98 98) u104 104),Z2329,Z2329⟩,Z3489⟩,⟨⟨Z732,Z5352,Z732,Z732⟩,⟨(R u27 Z1402 27),(R (R Z6851 u68 68) u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2547,(R Z7649 u98 98),Z2547,Z2547⟩,Z3743⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6070 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1559 27),(R Z6995 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2928 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4504 u124 124),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1128 85),(R Z6366 u99 99),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7204 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z4795 u8 8) u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6745 u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2376,Z7428,Z2376,Z2376⟩,Z3569⟩,⟨⟨Z761,(R (R (R Z5964 u10 10) u68 68) u74 74),Z761,Z761⟩,⟨(R u85 Z1482 85),Z6896,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z7736 u98 98) u99 99),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3789⟩,⟨⟨Z920,Z6124,Z920,Z920⟩,⟨Z1606,(R (R Z7042 u10 10) u74 74),Z1606,Z1606⟩,(R u57 Z2951 57),Z4128⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4624,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1154,(R Z6461 u104 104),Z1154,Z1154⟩,⟨Z2181,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2181,Z2181⟩,Z3351⟩,⟨⟨(R Z669 u69 69),(R (R Z4834 u8 8) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1358 u74 74),(R (R Z6771 u68 68) u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2408,Z7476,Z2408,Z2408⟩,Z3616⟩,⟨⟨Z784,(R (R Z5996 u68 68) u99 99),Z784,Z784⟩,⟨Z1515,Z6921,Z1515,Z1515⟩,Z2760,Z3858⟩,⟨⟨(R u91 Z967 91),(R (R Z6186 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1651 128),Z7083,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 (R u27 Z3015 27) 57),Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4240 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,(R (R (R Z6194 u10 10) u74 74) u98 98),Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7089,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z334,Z4648,Z334,Z334⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z6494 u98 98),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u108 Z2200 108),(R (R (R (R Z7249 u10 10) u74 74) u98 98) u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3359⟩,⟨⟨Z675,(R (R Z4845 u8 8) u120 120),Z675,Z675⟩,⟨(R u27 Z1368 27),(R (R Z6784 u68 68) u99 99),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2430,Z7506,Z2430,Z2430⟩,Z3635⟩,⟨⟨Z796,(R Z6008 u68 68),Z796,Z796⟩,⟨Z1521,Z6927,Z1521,Z1521⟩,Z2771,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1033 116),Z6245,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1885 37),(R Z7134 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4724 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1208,(R Z6592 u99 99),Z1208,Z1208⟩,⟨(R u37 Z2290 37),Z7304,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3436⟩,⟨⟨Z712,(R (R Z4901 u8 8) u124 124),Z712,Z712⟩,⟨(R u91 Z1390 91),(R Z6824 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u128 Z2471 128),(R Z7540 u104 104),(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3696⟩,⟨⟨Z822,Z6055,Z822,Z822⟩,⟨Z1543,Z6954,Z1543,Z1543⟩,(R (R u119 (R Z2855 u117 117) 119) u120 120),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4448,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z6332,Z1111,Z1111⟩,⟨(R u37 Z1962 37),(R (R Z7185 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u91 Z554 91),(R Z4769 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R Z6725 u68 68),Z1238,Z1238⟩,⟨Z2348,Z7385,Z2348,Z2348⟩,Z3510⟩,⟨⟨Z742,(R Z5594 u120 120),Z742,Z742⟩,⟨(R u91 Z1423 91),(R Z6869 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2563 u52 52),(R Z7664 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3756⟩,⟨⟨Z884,Z6084,Z884,Z884⟩,⟨(R u27 Z1571 27),(R Z7004 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2935 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4528,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1133,Z6377,Z1133,Z1133⟩,⟨(R u121 Z2109 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z631,(R Z4804 u8 8),Z631,Z631⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6753 u10 10) u68 68) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2381,(R (R Z7444 u98 98) u99 99),Z2381,Z2381⟩,Z3577⟩,⟨⟨Z771,(R Z5974 u68 68),Z771,Z771⟩,⟨Z1501,(R (R Z6905 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7760 u98 98),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3813⟩,⟨⟨Z928,Z6148,Z928,Z928⟩,⟨(R Z1629 u64 64),(R (R Z7048 u10 10) u74 74),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u121 Z2977 121),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4268,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R (R (R Z6201 u10 10) u74 74) u104 104),Z995,Z995⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7108 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4668,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u119 Z1184 119),Z6522,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u108 (R u100 Z2254 100) 108),(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,Z3376⟩,⟨⟨Z685,(R (R Z4855 u8 8) u120 120),Z685,Z685⟩,⟨(R u27 Z1376 27),(R Z6790 u68 68),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2435,(R Z7513 u99 99),Z2435,Z2435⟩,Z3642⟩,⟨⟨Z805,Z6030,Z805,Z805⟩,⟨Z1528,(R Z6936 u98 98),Z1528,Z1528⟩,Z2797,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1073 85),Z6296,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1891 101),(R Z7142 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u65 Z450 65),(R Z4751 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1216,(R Z6618 u104 104),Z1216,Z1216⟩,⟨(R u101 Z2310 101),(R Z7333 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3443⟩,⟨⟨Z721,Z5199,Z721,Z721⟩,⟨(R u27 Z1395 27),(R Z6833 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7554,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3715⟩,⟨⟨Z827,(R Z6062 u98 98),Z827,Z827⟩,⟨Z1548,Z6976,Z1548,Z1548⟩,(R (R (R Z2881 u52 52) u55 55) u64 64),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4464,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1115,Z6353,Z1115,Z1115⟩,⟨(R u119 (R u101 Z1998 101) 119),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u128 Z3240 128)⟩,⟨⟨Z560,(R (R Z4780 u8 8) u120 120),Z560,Z560⟩,⟨(R Z1249 u120 120),(R Z6733 u68 68),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2361,(R Z7402 u99 99),Z2361,Z2361⟩,Z3543⟩,⟨⟨Z751,Z5906,Z751,Z751⟩,⟨(R Z1446 u124 124),Z6886,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2574,(R Z7691 u98 98),Z2574,Z2574⟩,Z3776⟩,⟨⟨Z896,(R (R Z6103 u10 10) u74 74),Z896,Z896⟩,⟨(R u91 Z1586 91),Z7022,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2944 121),Z4072⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4544 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1137,Z6391,Z1137,Z1137⟩,⟨Z2134,(R (R (R Z7229 u10 10) u74 74) u99 99),Z2134,Z2134⟩,Z3322⟩,⟨⟨Z643,(R (R Z4809 u8 8) u120 120),Z643,Z643⟩,⟨Z1329,(R (R (R Z6758 u10 10) u68 68) u74 74),Z1329,Z1329⟩,⟨Z2388,(R Z7450 u98 98),Z2388,Z2388⟩,Z3596⟩,⟨⟨Z775,(R Z5982 u68 68),Z775,Z775⟩,⟨Z1505,(R (R (R Z6909 u10 10) u74 74) u104 104),Z1505,Z1505⟩,⟨(R u37 Z2708 37),(R Z7784 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3823⟩,⟨⟨Z933,(R (R Z6172 u10 10) u74 74),Z933,Z933⟩,⟨(R u128 Z1641 128),Z7070,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2981 121),(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1011 u52 52),(R (R Z6210 u10 10) u74 74),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1787 u36 36),Z7115,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z3138 121)⟩,⟨⟨Z382,(R Z4684 u124 124),Z382,Z382⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z6560 u98 98),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u108 (R u100 Z2267 100) 108),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,Z3384⟩,⟨⟨(R Z694 u10 10),(R Z4874 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1381 91),(R (R Z6797 u68 68) u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2450,(R (R Z7523 u98 98) u104 104),Z2450,Z2450⟩,Z3661⟩,⟨⟨Z811,(R (R Z6036 u10 10) u74 74),Z811,Z811⟩,⟨Z1535,Z6941,Z1535,Z1535⟩,(R (R Z2802 u117 117) u120 120),Z3879⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6305,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z7164,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u27 Z518 27),(R Z4759 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1225 u8 8),(R (R (R Z6714 u10 10) u68 68) u74 74),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2317 101),Z7340,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3465⟩,⟨⟨Z726,Z5316,Z726,Z726⟩,⟨(R u27 Z1399 27),(R (R Z6843 u68 68) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3721⟩,⟨⟨(R u1 Z833 1),(R Z6067 u99 99),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1553,Z6986,Z1553,Z1553⟩,(R u57 Z2923 57),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4488,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),Z6358,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7197 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u128 Z3294 128)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4786 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1253 u120 120),(R (R Z6738 u68 68) u98 98),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2371,Z7408,Z2371,Z2371⟩,Z3550⟩,⟨⟨Z757,(R Z5960 u68 68),Z757,Z757⟩,⟨(R Z1469 u21 21),(R Z6892 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2585,(R Z7702 u99 99),Z2585,Z2585⟩,Z3784⟩,⟨⟨Z906,Z6121,Z906,Z906⟩,⟨(R u91 Z1596 91),(R (R Z7038 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2948 57),(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z300,(R Z4608 u120 120),Z300,Z300⟩,⟨Z1141,(R Z6458 u99 99),Z1141,Z1141⟩,⟨(R u108 Z2155 108),(R (R Z7235 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3340⟩,⟨⟨(R Z665 u69 69),(R Z4815 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1355,(R Z6767 u68 68),Z1355,Z1355⟩,⟨Z2403,(R Z7458 u99 99),Z2403,Z2403⟩,Z3613⟩,⟨⟨Z780,(R (R Z5989 u68 68) u98 98),Z780,Z780⟩,⟨Z1511,Z6917,Z1511,Z1511⟩,Z2755,Z3833⟩,⟨⟨(R u27 Z941 27),(R (R Z6178 u10 10) u74 74),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1648 128),Z7076,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 (R u27 Z3003 27) 57),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1022 116),(R (R Z6222 u10 10) u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1878 37),(R (R Z7128 u98 98) u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z3178⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z4704,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1201,(R Z6584 u99 99),Z1201,Z1201⟩,⟨(R u37 Z2281 37),(R (R Z7280 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3390⟩,⟨⟨Z705,(R (R Z4890 u8 8) u120 120),Z705,Z705⟩,⟨(R u91 Z1385 91),(R Z6803 u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u128 Z2464 128),(R (R Z7531 u99 99) u104 104),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3690⟩,⟨⟨Z817,Z6043,Z817,Z817⟩,⟨Z1539,(R Z6949 u98 98),Z1539,Z1539⟩,(R u119 Z2850 119),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4424,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,(R Z6317 u104 104),Z1107,Z1107⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z7177 u10 10) u74 74),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z3201⟩,⟨⟨(R u91 Z541 91),(R (R Z4765 u8 8) u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1230,(R Z6720 u68 68),Z1230,Z1230⟩,⟨Z2330,(R Z7359 u98 98),Z2330,Z2330⟩,Z3491⟩,⟨⟨Z733,Z5354,Z733,Z733⟩,⟨(R u27 Z1403 27),(R (R Z6853 u68 68) u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2551,(R Z7654 u99 99),Z2551,Z2551⟩,Z3746⟩,⟨⟨(R u65 Z866 65),(R Z6071 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),(R Z6996 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2929 57),(R (R Z4033 u8 8) u120 120)⟩⟩,⟨⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R u85 Z1129 85),(R Z6369 u104 104),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u57 Z2067 57),(R (R (R Z7205 u10 10) u74 74) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z4797 u8 8),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6748 u10 10) u68 68) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2377,Z7429,Z2377,Z2377⟩,Z3570⟩,⟨⟨Z764,(R Z5969 u68 68),Z764,Z764⟩,⟨(R u85 Z1487 85),Z6898,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u119 (R u116 Z2621 116) 119),(R (R Z7738 u98 98) u99 99),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3791⟩,⟨⟨Z921,(R Z6130 u98 98),Z921,Z921⟩,⟨Z1614,(R (R (R Z7043 u10 10) u74 74) u98 98),Z1614,Z1614⟩,(R u57 Z2952 57),Z4132⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4632,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1156,Z6469,Z1156,Z1156⟩,⟨Z2188,(R (R Z7242 u10 10) u74 74),Z2188,Z2188⟩,Z3352⟩,⟨⟨(R Z670 u69 69),(R Z4838 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1362 27),(R Z6776 u68 68),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2418,Z7480,Z2418,Z2418⟩,Z3619⟩,⟨⟨Z787,(R (R Z5998 u68 68) u104 104),Z787,Z787⟩,⟨Z1516,(R Z6922 u98 98),Z1516,Z1516⟩,Z2762,Z3859⟩,⟨⟨(R u91 Z971 91),(R (R Z6187 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1652 128),Z7084,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u121 (R u91 Z3038 91) 121),Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26514 ok26514)
