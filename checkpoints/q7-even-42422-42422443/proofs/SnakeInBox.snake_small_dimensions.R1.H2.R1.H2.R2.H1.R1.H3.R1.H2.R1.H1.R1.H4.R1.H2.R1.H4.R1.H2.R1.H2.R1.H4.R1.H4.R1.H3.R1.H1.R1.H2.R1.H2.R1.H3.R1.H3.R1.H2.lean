import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 972865486616985632) (lf 57349)) (node (lf 1319065) (lf 1135024763170685014) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 1144016568389795898) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574767) (lf 8781316788803793485836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 92919001325703) (lf 1143997877564981272) (lf 127550328700988) (lf 92919001325703)) (node (lf 128105521160357) (lf 83570400493592) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 806232303625043980) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 9445795892225754628108) (lf 991351) (lf 991351))) (node (node (lf 7822230220957885309074) (lf 1026913083346157608) (lf 8781695132953935151192) (lf 7822230220957885309074)) (node (lf 131403384938639) (lf 8412580074508629049372) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556701) (lf 16576643140) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204578824415) (lf 693635710502256660) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 33537051025429) (lf 864793392365174842) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639513) (lf 1026913080728682536) (lf 8120639513) (lf 8120639513)) (node (lf 131407143526599) (lf 9445453616455050592264) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244315) (lf 8191120065332397817882) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8707628904894762926116) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1117019164512288870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1135012667536048192) (lf 1630403) (lf 1630403)) (node (lf 70926084202601) (lf 8560009903114404757516) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1215997190170861574) (lf 107212853280796) (lf 108857825738820) (lf 1215997190170861574)) (node (lf 129204227498147) (lf 711654510547943452) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098997070630109332) (lf 1071955127001006092) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641238745) (lf 7969687072256372719630) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 107213927022636) (lf 8781713156148537688168) (lf 14429642887)) (node (lf 1369129474180087848) (lf 9298113862040845713436) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1144036915530088606) (lf 140749501890652) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590849) (lf 9445453623052120358932) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 86322065875085) (lf 963877535526600768) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 7084333445201925619756) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500754985) (lf 1044909887320457224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 8560181047596826542106) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 1044925280483508260) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 6198808653873847435288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661100425350) (lf 1144040757645852744) (lf 117661100425350) (lf 117661100425350)) (node (lf 2056439) (lf 76971988451340) (lf 2056439) (lf 2056439))) (node (node (lf 1319049) (lf 1144021518205829148) (lf 140746079043652) (lf 1319049)) (node (lf 59926403964965) (lf 6862963500321660567580) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061472918) (lf 1071955127135223822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 738668410388643854) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394325) (lf 954870335063883822) (lf 119307817394325) (lf 119307817394325)) (node (lf 101716973625493) (lf 7084324430306089467934) (lf 101716973625493) (lf 101716973625493)) (node (lf 15772442787) (lf 8190993954647226564616) (lf 15772442787) (lf 15772442787)) (node (lf 3227907) (lf 1062930883168206868) (lf 3227907) (lf 3227907))) (node (node (lf 122606218076303) (lf 117660831105096) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 9298023798844391161900) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355080093924) (lf 9445624753240890982408) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359031) (lf 738678304382681120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 7969885246033140170794) (lf 13355786375)) (node (lf 15503581351) (lf 756688307798474776) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 1135043453861691504) (lf 1925315) (lf 1925315)) (node (lf 8389566549) (lf 8781541968785162420236) (lf 8389566549) (lf 8389566549))) (node (node (lf 83417800140907063963435012) (lf 107212987826206) (lf 999907975236386886) (lf 83417800140907063963435012)) (node (lf 95119165653132) (lf 783712104586002460) (lf 95119165653132) (lf 95119165653132)) (node (lf 136903762043093) (lf 891811143516471332) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304224768237) (lf 1044913185855406094) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1270046982634954770) (lf 107214463893556) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1466535) (lf 7822194198753371848744) (lf 1466535) (lf 1466535)) (node (lf 134706081079461) (lf 7969687068957837836296) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162383) (lf 8560289130689348747284) (lf 3162383) (lf 3162383))) (node (node (lf 1297071879269629980) (lf 1035944475614822484) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4362592287) (lf 9150449847353957941294) (lf 4362592287) (lf 4362592287)) (node (lf 1941613) (lf 9445777875628221857800) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 1044923081459990560) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3375461) (lf 8781623044573571514400) (lf 286727)) (node (lf 2885984291) (lf 1035953267949748324) (lf 2885984291) (lf 2885984291)) (node (lf 8657575997) (lf 1116998268757803072) (lf 8657575997) (lf 8657575997)) (node (lf 13503584177088541540398) (lf 693631312992616460) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 756688309476966532) (lf 878294296783290396) (lf 972886377069330492) (lf 756688309476966532)) (node (lf 1044936279962468516) (lf 1116976278525575192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51133264076869) (lf 98415686483980) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040055) (lf 6272559595874242691086) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 107213658914856) (lf 1044957166320730204) (lf 1237015)) (node (lf 1071952929991475342) (lf 9298023790048298139676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 192422991355990) (lf 135805658841156) (lf 192422991355990) (lf 192422991355990)) (node (lf 9445881521099734106302) (lf 8191048004439824875540) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51131384569883) (lf 1026922978950807610) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 1144006672785145896) (lf 16711622837) (lf 16711622837)) (node (lf 9076843046387410583718) (lf 8191093033839028895752) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178785) (lf 1044919782925107226) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3424633) (lf 1062939679261163556) (lf 1597587)) (node (lf 99517413499043) (lf 136352529055856) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778593349) (lf 9372081002112122585152) (lf 6778593349) (lf 6778593349)) (node (lf 8657969261) (lf 7969732107153134878732) (lf 8657969261) (lf 8657969261))) (node (node (lf 1215997190170861574) (lf 963877533110681628) (lf 1071965570347876420) (lf 1215997190170861574)) (node (lf 6862972516324592599178) (lf 6862945485923151052828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232775721031) (lf 806229005224329230) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360920) (lf 6272613639069771235342) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 48930482233365) (lf 1026927928967725100) (lf 48930482233365) (lf 48930482233365)) (node (lf 1369155863667114024) (lf 9371972895929856196636) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 2105567) (lf 7969624018563054534664) (lf 2105567) (lf 2105567)) (node (lf 14167680482238421401664) (lf 8560027921910960783380) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 87971467575436) (lf 1035935129564659776) (lf 87971467575436) (lf 87971467575436)) (node (lf 1126004372998078618) (lf 783720900679024684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454227497) (lf 74772965261320) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326251) (lf 8560262112390119358490) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 9445732855025110859812) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 702645109585575960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1144050653250650184) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 972854491232108556) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 810734803673841694) (lf 1153043558988234820) (lf 10134659219)) (node (lf 3020201997) (lf 8486276978811053899804) (lf 3020201997) (lf 3020201997)) (node (lf 66526426882133) (lf 972875935735545876) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 7969759129850410778638) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307817394313) (lf 95666840666158) (lf 119307817394313) (lf 119307817394313)) (node (lf 1098979476296319124) (lf 864777997390446622) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 59930430971941) (lf 6051198663690790535176) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 891794096254402580) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 9329049672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221912093) (lf 94565516771372) (lf 35738221912093) (lf 35738221912093)) (node (lf 136355080093864) (lf 8707836055084459556872) (lf 136355080093864) (lf 136355080093864)) (node (lf 3359035) (lf 8191093047033168429088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 954870333587488792) (lf 8781623050071129653290) (lf 13355901063)) (node (lf 2751782921) (lf 7822194189957278826520) (lf 2751782921) (lf 2751782921)) (node (lf 128657491771530) (lf 806221308240166920) (lf 128657491771530) (lf 128657491771530)) (node (lf 7852433461) (lf 8707836057283482812428) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 1135014319085289502) (lf 8560289158177139441734) (lf 99516071190675)) (node (lf 1062944631225090188) (lf 6862999529118679597084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043033) (lf 98417699684394) (lf 136903762043033) (lf 136903762043033)) (node (lf 140754468946156) (lf 7969885230639977381902) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 120409073901723) (lf 963877534721294388) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023615) (lf 783718701655769128) (lf 2023615) (lf 2023615)) (node (lf 1099005867797004452) (lf 8707556831907562078216) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293455) (lf 8781713109969049321492) (lf 3293455) (lf 3293455))) (node (node (lf 10805829789) (lf 1117009268907638868) (lf 10805829789) (lf 10805829789)) (node (lf 8523341883) (lf 1144009971320029230) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 7969633027961332547596) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490121) (lf 972865486348386336) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1071944679627128864) (lf 1138821)) (node (lf 11476983971) (lf 1117018061242564708) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 9150539929242110165056) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203773452463) (lf 8191048000041778364428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1400971) (lf 878297595318222876) (lf 122052099670076) (lf 1400971)) (node (lf 1400875) (lf 6198817663272125448220) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 972875935198674956) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 666610816350584846) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 1135014319756378152) (lf 1062977062656868444) (lf 10268893331)) (node (lf 7583686701) (lf 1026906483658915868) (lf 7583686701) (lf 7583686701)) (node (lf 17114587355) (lf 1112516664597741638) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 720657308266528788) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477261) (lf 1135009370007896122) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416524441) (lf 9150620980841263448104) (lf 12416524441) (lf 12416524441)) (node (lf 62129454243941) (lf 765686709618032648) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293473) (lf 84668569911322) (lf 3293473) (lf 3293473)))) (node (node (node (lf 872488965) (lf 3539321) (lf 1044925280483311652) (lf 872488965)) (node (lf 95119098552453) (lf 139651063988336) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 117655261069384) (lf 56630687899719) (lf 56630687899719)) (node (lf 958563) (lf 765688907030675468) (lf 958563) (lf 958563))) (node (node (lf 783713206178758790) (lf 1035935127148740636) (lf 1044953867785797700) (lf 783713206178758790)) (node (lf 8633913991695749628042) (lf 8412471988117571960860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215052822) (lf 135799215980558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 7969714093854136991758) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054144109948558278664) (lf 1135014320024813612) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1532083) (lf 1144000075715706908) (lf 1532083) (lf 1532083)) (node (lf 1777825) (lf 5460875831733246869512) (lf 1777825) (lf 1777825)) (node (lf 17249067257) (lf 81370034962452) (lf 17249067257) (lf 17249067257))) (node (node (lf 18144022454287) (lf 1116999922857476160) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642313) (lf 1071931485487398920) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260721) (lf 1044919782925369370) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006706695) (lf 702645114081869848) (lf 1062942977796046890) (lf 1006706695)) (node (lf 6912598055) (lf 9150287705672744402968) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964745) (lf 1144030862041284692) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 1062926485121695756) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 86870747316254) (lf 1071986461069115460) (lf 14161240211)) (node (lf 7315234829) (lf 9371720694350722990108) (lf 7315234829) (lf 7315234829)) (node (lf 66526426882073) (lf 135800424005664) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727732019293) (lf 972855590743670798) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7969822190145161576596) (lf 1135002772938129454) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 319511) (lf 1116979577060130846) (lf 319511) (lf 319511)) (node (lf 107598678076773038304280612) (lf 7969660047360073564168) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 8191327227616722354196) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 138551552344136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810925) (lf 1144008871808729132) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 1062924286098636808) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 765699902146953248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 1026927927625547800) (lf 8560289142783976652842) (lf 40134926082057)) (node (lf 57727112224777) (lf 7084360455804573614104) (lf 57727112224777) (lf 57727112224777)) (node (lf 893021) (lf 972875934930239496) (lf 893021) (lf 893021)) (node (lf 16712114357) (lf 1044912086343974924) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339658901) (lf 837761898996252712) (lf 1044953867785830488) (lf 99516339658901)) (node (lf 3154468879) (lf 7084387479601361141788) (lf 3154468879) (lf 3154468879)) (node (lf 16711884953) (lf 12013043772) (lf 16711884953) (lf 16711884953)) (node (lf 70927023726687) (lf 8781623034677966864398) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8043618171440365453450) (lf 98965375549492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 7822284270745919422504) (lf 4362543157) (lf 4362543157)) (node (lf 61029942616135) (lf 720650711196762120) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227925) (lf 720660608948895770) (lf 3227925) (lf 3227925))) (node (node (lf 12953329823) (lf 1144030866671910996) (lf 12953329823) (lf 12953329823)) (node (lf 12953575599) (lf 9297996781644673400884) (lf 12953575599) (lf 12953575599)) (node (lf 138554371817700) (lf 5903624713299868942348) (lf 138554371817700) (lf 138554371817700)) (node (lf 3539285) (lf 1062937480237973536) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8707908125872637149216) (lf 1138823)) (node (lf 55528894308389) (lf 1144039659006836836) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119008) (lf 1026926275673751616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139654017630382) (lf 720652910756888588) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10537246853) (lf 878304192388087836) (lf 140746079043644) (lf 10537246853)) (node (lf 1342104577880973346) (lf 7084261378811794538524) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 119311307530389) (lf 135799082024972) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950812216) (lf 6051225688587089690638) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 1153052355081388124) (lf 10671546515)) (node (lf 4362444841) (lf 1134992876326420508) (lf 4362444841) (lf 4362444841)) (node (lf 17114587295) (lf 1112516665805701208) (lf 17114587295) (lf 17114587295)) (node (lf 70927023808625) (lf 720657310414012436) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 51129237020685) (lf 107215269199936) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064422427) (lf 9298275998224501112872) (lf 33539064422427) (lf 33539064422427)) (node (lf 66528037642343) (lf 74771354583048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 1071941381092048922) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 972867685640241188) (lf 1409392645)) (node (lf 99517413499013) (lf 1144050657881211000) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 1117018059967332424) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2056437) (lf 9445498654650347634700) (lf 2056437) (lf 2056437))) (node (node (lf 1319055) (lf 1116999920441557020) (lf 122052099670084) (lf 1319055)) (node (lf 3020251149) (lf 9297915703657241051164) (lf 3020251149) (lf 3020251149)) (node (lf 122609976533143) (lf 135799216242702) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523833403) (lf 9445453619753585475598) (lf 8523833403) (lf 8523833403))) (node (node (lf 84628054252200188107194376) (lf 864786795295408174) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661720085) (lf 6420223629252828135454) (lf 33538661720085) (lf 33538661720085)) (node (lf 15504023779) (lf 6272532570977943535624) (lf 15504023779) (lf 15504023779)) (node (lf 17249050817) (lf 972858889278619668) (lf 17249050817) (lf 17249050817))) (node (node (lf 52228882915343) (lf 1144021520621748288) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 7822284272944942678060) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835916005) (lf 8191246156226359771144) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 8560289133987883630618) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 878294296514854936) (lf 1044928579018194986) (lf 4764852231)) (node (lf 15503532199) (lf 9150296712871999160344) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121131109) (lf 891789698207891468) (lf 8121131109) (lf 8121131109))) (node (node (lf 29139004497941) (lf 963857191004717086) (lf 8560262136579375169606) (lf 29139004497941)) (node (lf 95119232770189) (lf 7822203199355556839452) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426767385) (lf 98417028857888) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 891790796243107854) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 32437673631771) (lf 878304193998700596) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 6641602578033813061672) (lf 1515687) (lf 1515687)) (node (lf 130307497681061) (lf 8781316786604770230280) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 1044916484390486036) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749209) (lf 963886881576763476) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 864786790799114286) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040943787) (lf 8707863076682223829000) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 9445498665645463912480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869319544422404) (lf 1116976279800709144) (lf 108856349327420) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 864774698855563288) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 1112511162878771208) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 8707863078881247084556) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 107213658587176) (lf 8560289168072744091736) (lf 117110136316053)) (node (lf 96218744414351) (lf 9297996768450533867548) (lf 96218744414351) (lf 96218744414351)) (node (lf 14967070875) (lf 135804182265916) (lf 14967070875) (lf 14967070875)) (node (lf 115457101795695841518534718) (lf 1071934784022478862) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18143888236557) (lf 1135006071473012788) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 9150449844055423057960) (lf 4362543145) (lf 4362543145)) (node (lf 128108608643271) (lf 720650713344245768) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490073) (lf 738675005847797786) (lf 3490073) (lf 3490073))) (node (node (lf 12953329821) (lf 117657073221718) (lf 12953329821) (lf 12953329821)) (node (lf 12819325087) (lf 1144013269854912564) (lf 12819325087) (lf 12819325087)) (node (lf 138554371768492) (lf 7969660049559096819724) (lf 138554371768492) (lf 138554371768492)) (node (lf 3227993) (lf 891800693324169248) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8191327234213792120864) (lf 155653)) (node (lf 12953329817) (lf 1135024766928781398) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 954868679756546112) (lf 1581121) (lf 1581121)) (node (lf 69826438291503) (lf 9445399575458545303564) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268778629) (lf 711654512359882780) (lf 129749620391996) (lf 10268778629)) (node (lf 128104447385737) (lf 1143997876692123672) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569875) (lf 806237801183264780) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 5682263785514463297550) (lf 1040503) (lf 1040503))) (node (node (lf 7822230218758660702340) (lf 1026927928699289640) (lf 9445777919608686968920) (lf 7822230218758660702340)) (node (lf 131404458745999) (lf 8486367050803601473564) (lf 131404458745999) (lf 131404458745999)) (node (lf 1567320846287667228) (lf 122057803939908) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 140204578824383) (lf 693635711039127572) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 51129237069845) (lf 878307492936286266) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 1035920280117641256) (lf 12953526453) (lf 12953526453)) (node (lf 131407143297191) (lf 7305649318299359805448) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277083) (lf 84666959233050) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3252619) (lf 90164517371940) (lf 1335435)) (node (lf 88255274414894044227608580) (lf 1135033563021803622) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1728707) (lf 1144019866925006912) (lf 1728707) (lf 1728707)) (node (lf 7584211049) (lf 6272631652368769122316) (lf 7584211049) (lf 7584211049))) (node (node (lf 148436083138566) (lf 954848892238331932) (lf 999907975236206660) (lf 148436083138566)) (node (lf 129205167038635) (lf 9150296715071022415900) (lf 129205167038635) (lf 129205167038635)) (node (lf 134154714497172) (lf 1153019920293822476) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905641107641) (lf 693632414114856974) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7895918115861830975622) (lf 954870334929666092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1369155862459154472) (lf 1026906484464451612) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1827033) (lf 5460866824533992112136) (lf 1827033) (lf 1827033)) (node (lf 70926889525313) (lf 738671707312914452) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 720662262378037388) (lf 1026926277485690944) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001260044443) (lf 783720897994670124) (lf 138001260044443) (lf 138001260044443)) (node (lf 57731273269289) (lf 1071931485487333384) (lf 57731273269289) (lf 57731273269289)) (node (lf 3195179) (lf 8781541976481743814682) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 1071946878650384420) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 6641530511643681980440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457193447558) (lf 136347495825480) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 1044912086343712780) (lf 2023635) (lf 2023635))) (node (node (lf 87970460827784) (lf 878294296917508126) (lf 1044957166320730180) (lf 87970460827784)) (node (lf 33538124898317) (lf 7084324429206577840156) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 1153019920428040206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816747) (lf 8191093037137563779086) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715094446217) (lf 1026916381881040942) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 8634112179769926238370) (lf 8707502788712033533960) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 1071938082557165588) (lf 3318163) (lf 3318163))) (node (node (lf 122608365592731) (lf 125353654517832) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977645) (lf 9371810775139363586092) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117020816129425576) (lf 972852292477452296) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473719) (lf 7305649331493499338784) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134610055) (lf 83572212432920) (lf 972870984175124522) (lf 10134610055)) (node (lf 15503515783) (lf 9371702677753190219800) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 1144050653250650224) (lf 1925339) (lf 1925339)) (node (lf 8389566517) (lf 972854491500707852) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980732527781374738436) (lf 1116979578335592478) (lf 1044943972181180486) (lf 83418980732527781374738436)) (node (lf 129753983303844) (lf 9150368772665060474908) (lf 129753983303844) (lf 129753983303844)) (node (lf 119311441764505) (lf 972875936809287716) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719085) (lf 1062927584633323534) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1270046982769172498) (lf 954862086377865268) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1466519) (lf 8412490009113151242280) (lf 1466519) (lf 1466519)) (node (lf 1099008067021611234) (lf 693629115579973640) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211535) (lf 8707863083279293595668) (lf 3211535) (lf 3211535))) (node (node (lf 1297071879269629976) (lf 116557561593940) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523358271) (lf 9298023799943902789678) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930661) (lf 8781713103371979554824) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 1062937480237908000) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 999887084515459104) (lf 286739)) (node (lf 11208532131) (lf 1035953271707844708) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 1135012667535720512) (lf 70922862567457) (lf 70922862567457)) (node (lf 140203773485287) (lf 7305604284502109274124) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1155211) (lf 774704907143184412) (lf 118753430536252) (lf 1155211)) (node (lf 1044928033423917192) (lf 1134990677303492632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133264076821) (lf 135799081828364) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089207) (lf 666610814203101198) (lf 2089207) (lf 2089207))) (node (node (lf 2080579607) (lf 1116985075893731368) (lf 1062971565098647644) (lf 2080579607)) (node (lf 1071961176664260750) (lf 9371810766343270563868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 192420910907422) (lf 140749501890628) (lf 192420910907422) (lf 192420910907422)) (node (lf 9445881521099733975230) (lf 8559982885914686996500) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143888187405) (lf 102263910432826) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 1026913081534218280) (lf 12953526441) (lf 12953526441)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211553) (lf 1153006175592611866) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3449251) (lf 972867685371641892) (lf 1597603)) (node (lf 125905692565667) (lf 138547794247792) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1035944469373550664) (lf 55531042054213) (lf 55531042054213)) (node (lf 8657969257) (lf 738667310877016076) (lf 8657969257) (lf 8657969257))) (node (node (lf 10671480967) (lf 1026906486276390940) (lf 1153030364848504900) (lf 10671480967)) (node (lf 8633859947400709554314) (lf 7084306414808068325404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 806232303759261710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 720654009731645454) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945329673) (lf 107213927350316) (lf 48929945329673) (lf 48929945329673)) (node (lf 434227) (lf 9150620974244193681436) (lf 434227) (lf 434227)) (node (lf 1826977) (lf 630578720796672008) (lf 1826977) (lf 1826977)) (node (lf 141304359002361) (lf 81368424349716) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 86321998758028) (lf 105562445316160) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126002723126591642) (lf 6862999537914772619308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500738633) (lf 999873890375729160) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178801) (lf 8707836064980064206874) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 93463052255274) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 7822122132363240767512) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729259987013) (lf 1144052852273938504) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056371) (lf 76971988516876) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 878300893987373086) (lf 1062977062656868420) (lf 10403094675)) (node (lf 7315234853) (lf 774704905331245084) (lf 7315234853) (lf 7315234853)) (node (lf 48934106603545) (lf 98416223551508) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846119099) (lf 765690008152915982) (lf 16846119099) (lf 16846119099))) (node (node (lf 119309428072601) (lf 107214061568046) (lf 119309428072601) (lf 119309428072601)) (node (lf 1098977826827436180) (lf 9298023791147809767454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57731139018789) (lf 666607515668217864) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 8781541973183208931348) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 13087146056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 1116987273641525292) (lf 68723839311917) (lf 68723839311917)) (node (lf 136355080077480) (lf 9445705818034183798792) (lf 136355080077480) (lf 136355080077480)) (node (lf 3178813) (lf 8560027928508030550048) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13356032135) (lf 963853892469833752) (lf 9445705836725881471018) (lf 13356032135)) (node (lf 57727112241161) (lf 783709902878392344) (lf 57727112241161) (lf 57727112241161)) (node (lf 761925) (lf 806222407751811080) (lf 761925) (lf 761925)) (node (lf 16980582645) (lf 8781623033578455236620) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108257235091) (lf 878296496611885096) (lf 9445732873716808532038) (lf 117108257235091)) (node (lf 129753983254668) (lf 7084360458003596869660) (lf 129753983254668) (lf 129753983254668)) (node (lf 16711885013) (lf 98417699749930) (lf 16711885013) (lf 16711885013)) (node (lf 139105000128748) (lf 8560181040999756775438) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6862900449933387776138) (lf 1026919680415924276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1368215) (lf 7084360464600666636328) (lf 1368215) (lf 1368215)) (node (lf 1099008066820260004) (lf 8781343808202534502408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326223) (lf 720660606801412122) (lf 3326223) (lf 3326223))) (node (node (lf 10805829785) (lf 1135023663659057236) (lf 10805829785) (lf 10805829785)) (node (lf 8523341871) (lf 954858786031042606) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639781) (lf 639588119074684940) (lf 139104127639781) (lf 139104127639781)) (node (lf 3391829) (lf 87967104794656) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1153009474127757344) (lf 1204357)) (node (lf 15235113123) (lf 1117018065000661092) (lf 15235113123) (lf 15235113123)) (node (lf 141300197695649) (lf 9298113881832055013440) (lf 141300197695649) (lf 141300197695649)) (node (lf 139654017663206) (lf 8781343810401557757964) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1155085) (lf 810733704162213916) (lf 127550328897596) (lf 1155085)) (node (lf 10994520702001000833058) (lf 6420178592157042720796) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 102762974726248130400632900) (lf 76971988377612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621024345) (lf 8559955861018387841038) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10671562903) (lf 1144006673658003496) (lf 1153049056546455644) (lf 10671562903)) (node (lf 4362461225) (lf 1035913683047874588) (lf 4362461225) (lf 4362461225)) (node (lf 14967070879) (lf 118759269040216) (lf 14967070879) (lf 14967070879)) (node (lf 70927023841401) (lf 720657308803399700) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 51129505521677) (lf 1135014320964337722) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622825) (lf 1116985074618597416) (lf 16711622825) (lf 16711622825)) (node (lf 66527500755045) (lf 8191120055436793167880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 999883785980379162) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1062939679261229092) (lf 1409359877)) (node (lf 125905692598437) (lf 1135043454868357240) (lf 125905692598437) (lf 125905692598437)) (node (lf 47833655336967) (lf 1144031961552699464) (lf 47833655336967) (lf 47833655336967)) (node (lf 958547) (lf 7969759128750899150860) (lf 958547) (lf 958547))) (node (node (lf 10805698701) (lf 85771236016156) (lf 1062968266563715140) (lf 10805698701)) (node (lf 1417261) (lf 8486258964412544385052) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 98415820701710) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 720654011879129102) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 1144021519279570988) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466531) (lf 9298275991627431346204) (lf 1466531) (lf 1466531)) (node (lf 2105505) (lf 5682236760618164142088) (lf 2105505) (lf 2105505)) (node (lf 141304358969537) (lf 1044916484390223892) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 52229017165851) (lf 1135012668542779456) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026781) (lf 7084387488397454164012) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642281) (lf 1152996279988027400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 1062934181703286810) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 878287699444989976) (lf 972870983906525226) (lf 1543577607)) (node (lf 11342766243) (lf 7084261376612771282968) (lf 11342766243) (lf 11342766243)) (node (lf 57729259986953) (lf 9372081013107238862932) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056518695862450) (lf 1071933684510654476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 107212987498526) (lf 1153051255569743940) (lf 7748434236364146507923)) (node (lf 33538124849165) (lf 6862972507520915324956) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526426865737) (lf 891811143248035872) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926889492573) (lf 78071500079118) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7969822190145161576584) (lf 1135014320159031342) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93696104730989123072213014) (lf 1144001175227007006) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 107598382910851810972958756) (lf 666607517815701512) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260681) (lf 8560262109091584475156) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 139647305891912) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 9298276000423524368428) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726059) (lf 1071931485487595528) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 7969759139746015428640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098481635332) (lf 1035911486507892760) (lf 9445732858323645743146) (lf 9740061028098481635332)) (node (lf 3825541129) (lf 810731500642664472) (lf 3825541129) (lf 3825541129)) (node (lf 761869) (lf 1112507864343838728) (lf 761869) (lf 761869)) (node (lf 16980549861) (lf 1062926485121892364) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525703317) (lf 878304193193394216) (lf 1062968266563747928) (lf 117108525703317)) (node (lf 7449468971) (lf 8412553052910864777244) (lf 7449468971) (lf 7449468971)) (node (lf 1117012018962530456) (lf 16576446524) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 115457138711704186634747998) (lf 999877188910809102) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8043618172539877081226) (lf 107214464221236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 7896071247040891846696) (lf 3825639465) (lf 3825639465)) (node (lf 108203214782563847118798886) (lf 720650711733633032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 8560009910810986151962) (lf 3277077) (lf 3277077))) (node (node (lf 10805813401) (lf 1026938372113596502) (lf 10805813401) (lf 10805813401)) (node (lf 12953575583) (lf 7822284277342989189172) (lf 12953575583) (lf 12953575583)) (node (lf 130307833233580) (lf 666609714691473420) (lf 130307833233580) (lf 130307833233580)) (node (lf 3359063) (lf 1071944679626932256) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 765702100633337892) (lf 1204359)) (node (lf 55528894341157) (lf 1144039662764933220) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922720) (lf 9150611986836148224064) (lf 140750441922720) (lf 140750441922720)) (node (lf 1144045712696983726) (lf 7305631306099873546252) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11611119757) (lf 864776899690758172) (lf 1153043558988234812) (lf 11611119757)) (node (lf 96218878664867) (lf 711654507863588892) (lf 96218878664867) (lf 96218878664867)) (node (lf 134704738771093) (lf 999897532962947084) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643491687329514818043960) (lf 6272586617472006963214) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 878304193461829676) (lf 9445777922907221852254) (lf 14429642899)) (node (lf 7583670313) (lf 1144000075715379228) (lf 7583670313) (lf 7583670313)) (node (lf 140202699612375) (lf 122057803939932) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808577) (lf 8191075026037589147668) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51131384569877) (lf 954868683447631936) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 9372080988917983051816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454243913) (lf 891787497708158984) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260709) (lf 1153006175592677402) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8191327236412815376420) (lf 2483134469)) (node (lf 125906229502117) (lf 1144052853146370172) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229559387742214) (lf 1144039658134208584) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2007267) (lf 76970377838604) (lf 2007267) (lf 2007267))) (node (node (lf 10805682313) (lf 1134992877333479452) (lf 127550328897604) (lf 10805682313)) (node (lf 7315234859) (lf 9371702679952213475356) (lf 7315234859) (lf 7315234859)) (node (lf 9076798002144061571270) (lf 999897533097164814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114833147) (lf 6272631653468280750094) (lf 17114833147) (lf 17114833147))) (node (node (lf 84122774184073) (lf 878307492130979886) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337380) (lf 7084306415907579953182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15369789603) (lf 639585917903945736) (lf 15369789603) (lf 15369789603)) (node (lf 17249018049) (lf 81370035027988) (lf 17249018049) (lf 17249018049))) (node (node (lf 86440483642843358226989070) (lf 116557561364552) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570860085) (lf 7896071249239915102252) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608659625) (lf 8560181037701221892104) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473717) (lf 8707863086577828479002) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 1062942977796112426) (lf 9597689991)) (node (lf 11745419427) (lf 7084306412609045069848) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745161) (lf 1117018059967430756) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121131093) (lf 8191246158425383026700) (lf 8121131093) (lf 8121131093))) (node (node (lf 46731190542357) (lf 963877533244899358) (lf 8707836089169320017990) (lf 46731190542357)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 12691760790363645214744) (lf 135800424202272) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 114852675792889672658419804) (lf 972855590743736334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10404224882845128286226) (lf 864790093830291508) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515671) (lf 6862963506918730334248) (lf 1515671) (lf 1515671)) (node (lf 134706081112293) (lf 9445399573259522048008) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244301) (lf 1062930883168403476) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732825) (lf 1026937272601968724) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 7822284274044454305838) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772442795) (lf 8781650052977196253192) (lf 15772442795) (lf 15772442795)) (node (lf 3547567) (lf 87965494116384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170950) (lf 1116999920173121560) (lf 118753161936956) (lf 9740205152083657170950)) (node (lf 128104447402149) (lf 9298023787849274884120) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 1112516660436992008) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8781650055176219508748) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136348821) (lf 954855489308098600) (lf 8707863120662688940120) (lf 117110136348821)) (node (lf 105015105904783) (lf 864776895194464284) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569883) (lf 118759269007428) (lf 14698569883) (lf 14698569883)) (node (lf 141304358985967) (lf 1152999578523107342) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537319477275) (lf 1135014320561684532) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 9298023796645367906344) (lf 4362543129) (lf 4362543129)) (node (lf 131407277777095) (lf 8191075019440519381000) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522841) (lf 7969732114849716273178) (lf 3522841) (lf 3522841))) (node (node (lf 1319069) (lf 117660831318102) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 864793387868880954) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 666609716838957068) (lf 1957999) (lf 1957999)) (node (lf 3195229) (lf 8191246169420499304480) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 8560262115688654241824) (lf 286725)) (node (lf 1581217) (lf 1144031962425442390) (lf 1581217) (lf 1581217)) (node (lf 4362592289) (lf 963875879145504832) (lf 4362592289) (lf 4362592289)) (node (lf 1648379043718676526) (lf 5903651734897633214476) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 92919001325701) (lf 878288799225069596) (lf 130849266237500) (lf 92919001325701)) (node (lf 128105521160329) (lf 954846691403137048) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 1112482575844458508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 5903624714399380570126) (lf 974951) (lf 974951))) (node (node (lf 7822230220957683957892) (lf 1035935127954047016) (lf 8781713147352444665944) (lf 7822230220957683957892)) (node (lf 855780147877691534) (lf 864776897878818844) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826911) (lf 127555362160708) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 7305604288900155785236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33537051025421) (lf 107214866546746) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 92366493515816) (lf 12416622761) (lf 12416622761)) (node (lf 9076870068535266394310) (lf 7969732104954111623176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293467) (lf 972862187813437466) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3375481) (lf 972867685371576356) (lf 1597579)) (node (lf 95119098552483) (lf 1144040758518464614) (lf 95119098552483) (lf 95119098552483)) (node (lf 1859779) (lf 9298276011418640646208) (lf 1859779) (lf 1859779)) (node (lf 8657969263) (lf 738667308729532428) (lf 8657969263) (lf 8657969263))) (node (node (lf 148437156880390) (lf 954870333855924252) (lf 1044943972181000260) (lf 148437156880390)) (node (lf 102816082649251) (lf 6346436651858344083484) (lf 102816082649251) (lf 102816082649251)) (node (lf 134154915848340) (lf 806225706689396750) (lf 134154915848340) (lf 134154915848340)) (node (lf 141303956185305) (lf 9445426598155821203470) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1253401) (lf 963877534184423468) (lf 1253401) (lf 1253401)) (node (lf 1369155863667130412) (lf 9150611967044938924060) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 17248805081) (lf 630578719186059272) (lf 17248805081) (lf 17248805081)) (node (lf 70926621089857) (lf 7969732111551181389844) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 720662262378037388) (lf 1026927930309902400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 7822203208151649861676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642341) (lf 891787497708224520) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 972862188082102298) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1153011673151012900) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 6862891440528599253016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 138546787516488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023603) (lf 1062926485121630220) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1062971565098647620) (lf 1204243)) (node (lf 59927477723179) (lf 7822194192156302082076) (lf 59927477723179) (lf 59927477723179)) (node (lf 1777753) (lf 806232304161914900) (lf 1777753) (lf 1777753)) (node (lf 17114816731) (lf 765690006005432334) (lf 17114816731) (lf 17114816731))) (node (node (lf 119307280490633) (lf 1026927929101942830) (lf 119307280490633) (lf 119307280490633)) (node (lf 828761849185206420) (lf 783713204097630238) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1153002877057794068) (lf 3416479) (lf 3416479))) (node (node (lf 122608365592719) (lf 125357412614216) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977629) (lf 954857684640268332) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108541542568) (lf 8191327221019652587528) (lf 128108541542568) (lf 128108541542568)) (node (lf 3506487) (lf 7969732118148251156512) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 107212584845336) (lf 8191327239711350259754) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 6420241640352802766872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 1144052852273938544) (lf 1794187) (lf 1794187)) (node (lf 7852564565) (lf 8191327223218675843084) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980840616371656237074) (lf 1116999920575774750) (lf 1071965570348056646) (lf 83418980840616371656237074)) (node (lf 1062944631225090188) (lf 9297942725255005323292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711885015) (lf 1112507866222886948) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975724) (lf 1071934784022282254) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 102815008792731) (lf 954870335466537012) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 774711502401011752) (lf 1564839) (lf 1564839)) (node (lf 9003074085041039229092) (lf 8191047997842755108872) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 8781650059574266019860) (lf 3244303) (lf 3244303))) (node (node (lf 1297071879269613592) (lf 116561319690324) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4228341807) (lf 954858784151896110) (lf 4228341807) (lf 4228341807)) (node (lf 62129722662957) (lf 9445795890026731372552) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342663) (lf 1153009474127495200) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1161947396767268868) (lf 3457381) (lf 1044923081460252704) (lf 1161947396767268868)) (node (lf 11476967587) (lf 125353654616164) (lf 11476967587) (lf 11476967587)) (node (lf 8657575969) (lf 1144019866924679232) (lf 8657575969) (lf 8657575969)) (node (lf 131407411994799) (lf 7969687071156861091852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1171595) (lf 878296495806578716) (lf 1044953867785797692) (lf 1171595)) (node (lf 1044936279962468488) (lf 1143997876692451352) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327403610181) (lf 891811141905858572) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023655) (lf 666610814739972110) (lf 2023655) (lf 2023655))) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 1071978764487606364) (lf 5838675991)) (node (lf 1071961176664227982) (lf 954848888547246108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 192422991355934) (lf 108863664390214) (lf 192422991355934) (lf 192422991355934)) (node (lf 9445881518900173848766) (lf 8781343814799604269076) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 33537319477269) (lf 107214866874426) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526425) (lf 9150611973642008690728) (lf 12953526425) (lf 12953526425)) (node (lf 9076870067985174806694) (lf 9445471630853560107016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244321) (lf 891797393312874522) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 90166128050212) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 138551552344176) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910847266820) (lf 116555749425224) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13577380161132323242088) (lf 8707601870102859120652) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 1026927927893983260) (lf 118753430536260) (lf 11745222791)) (node (lf 8633913991695816810634) (lf 756690504137375772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 103367511432038939215151126) (lf 1112477078420455438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 720654010268516366) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31338296188937) (lf 1116987274916986924) (lf 31338296188937) (lf 31338296188937)) (node (lf 483379) (lf 1116978477548830748) (lf 483379) (lf 483379)) (node (lf 17248805025) (lf 8559919828922833928200) (lf 17248805025) (lf 17248805025)) (node (lf 17249067261) (lf 891794094777925652) (lf 17249067261) (lf 17249067261))) (node (node (lf 87971467526284) (lf 107215269527616) (lf 87971467526284) (lf 87971467526284)) (node (lf 9224227823600260169882) (lf 7084360466799689891884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500738601) (lf 1044909887320522760) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 8781623041275036631066) (lf 3211569) (lf 3211569)))) (node (node (node (lf 738671712145571973) (lf 3277185) (lf 972870983906459690) (lf 738671712145571973)) (node (lf 3154452519) (lf 7895909108658213191704) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 1117009263874408532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 999876089398984716) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 864777999202385950) (lf 1071984262045827140) (lf 14161191059)) (node (lf 4094009357) (lf 9150359765465805717532) (lf 4094009357) (lf 4094009357)) (node (lf 66526426882121) (lf 1153019920830693396) (lf 66526426882121) (lf 66526426882121)) (node (lf 9372081034554964132026) (lf 8560054940210190172174) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6789122479188201341064) (lf 1116988374428614702) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466983) (lf 954849988058873886) (lf 466983) (lf 466983)) (node (lf 59930162274341) (lf 666607516205088776) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178761) (lf 9445624759837960749076) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 136348770959432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 1144008871808401452) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040960235) (lf 999873890375925768) (lf 16040960235) (lf 16040960235)) (node (lf 3195197) (lf 8707601881097975398432) (lf 3195197) (lf 3195197)))) (node (node (node (lf 7305658333200028598407) (lf 963877532842246168) (lf 1071950177185267754) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 7822203197156533583896) (lf 2751766537) (lf 2751766537)) (node (lf 892997) (lf 891811141637423112) (lf 892997) (lf 892997)) (node (lf 16712114405) (lf 9445705820233207054348) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516339626131) (lf 878297596123529256) (lf 8707908146763358076998) (lf 99516339626131)) (node (lf 1433647) (lf 810733699665920028) (lf 1433647) (lf 1433647)) (node (lf 14564368537) (lf 891811143919124522) (lf 14564368537) (lf 14564368537)) (node (lf 140754468897004) (lf 8191327224318187470862) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 8043492070650799079562) (lf 1026927929504596020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023591) (lf 7084387486198430908456) (lf 2023591) (lf 2023591)) (node (lf 1099008067021611172) (lf 9445426594857286320136) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178773) (lf 720660607338283034) (lf 3178773) (lf 3178773))) (node (node (lf 10805829785) (lf 1135023667417153620) (lf 10805829785) (lf 10805829785)) (node (lf 8523341855) (lf 1144009971320356910) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639725) (lf 9445372553860781031436) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473749) (lf 999887084515262496) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 8707863089876363362336) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1135032459752079460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624272032) (lf 9371900858127027437632) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407344877742) (lf 9445426597056309575692) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020136461) (lf 878300893853155356) (lf 129749620588604) (lf 3020136461)) (node (lf 1342097980676988962) (lf 6641539521041959993372) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 102762974726248130400632852) (lf 98415686680588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943320) (lf 8781316789903305113614) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 1071986461069115484) (lf 10268893319)) (node (lf 7583686697) (lf 85769423749148) (lf 7583686697) (lf 7583686697)) (node (lf 17114587351) (lf 135804182298712) (lf 17114587351) (lf 17114587351)) (node (lf 70927023841393) (lf 7305631310497920057364) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 51131384602653) (lf 1144016569262653498) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622809) (lf 1134999473396514856) (lf 16711622809) (lf 16711622809)) (node (lf 57731273498697) (lf 8560054936911655288840) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178789) (lf 1044919782925172762) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 1153011673150816292) (lf 2483101701)) (node (lf 125906229469349) (lf 1135043458626453624) (lf 125906229469349) (lf 125906229469349)) (node (lf 56629748359175) (lf 1035953265466703944) (lf 56629748359175) (lf 56629748359175)) (node (lf 1007699) (lf 765688908641288204) (lf 1007699) (lf 1007699))) (node (node (lf 1171597) (lf 107212853608476) (lf 1071975465952673860) (lf 1171597)) (node (lf 3020251173) (lf 756690506821730332) (lf 3020251173) (lf 3020251173)) (node (lf 122610110881991) (lf 972875935332892686) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523849851) (lf 8191075022739054264334) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252196339615170568) (lf 878300895061114926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466515) (lf 9372080982320913285148) (lf 1466515) (lf 1466515)) (node (lf 140752388292768) (lf 5903597689503081414664) (lf 140752388292768) (lf 140752388292768)) (node (lf 17249067201) (lf 1071938082557100052) (lf 17249067201) (lf 17249067201))) (node (node (lf 52229017165839) (lf 1135014321366990912) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311931) (lf 9297996777246626889772) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129453998121) (lf 7969885227341442498568) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375413) (lf 1071941381092245530) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 878288798956634136) (lf 93464662933546) (lf 2617319431)) (node (lf 11745435815) (lf 7822131139562495524888) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745221) (lf 1117010363386036310) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007157) (lf 1152998479011282956) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 954849991749959710) (lf 972886377337913414) (lf 1220629)) (node (lf 59927477723173) (lf 7084333436405832597532) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972287513) (lf 972875936540852256) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889492541) (lf 1044913185855340558) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7969822190145161560200) (lf 1144009972192886830) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515699) (lf 9150539910550412492830) (lf 1515699) (lf 1515699)) (node (lf 107598678076773038304034852) (lf 8191020976244990836744) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293449) (lf 8781623037976501747732) (lf 3293449) (lf 3293449))) (node (node (lf 18144022470681) (lf 139651063988296) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570745373) (lf 9372062976718496792620) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943843) (lf 1152996279988224008) (lf 16040943843) (lf 16040943843)) (node (lf 3408193) (lf 765699903757565984) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143286557491204) (lf 83572212760600) (lf 8781695107665167712298) (lf 9740205143286557491204)) (node (lf 7046766601) (lf 864774696171208728) (lf 7046766601) (lf 7046766601)) (node (lf 892941) (lf 98415418245128) (lf 892941) (lf 892941)) (node (lf 16980549845) (lf 1071933684510851084) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190661) (lf 864783496760524840) (lf 1071975465952706648) (lf 99516071190661)) (node (lf 7449468943) (lf 837755300114546716) (lf 7449468943) (lf 7449468943)) (node (lf 14967070931) (lf 135802974158908) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 1044913185855602702) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1286173) (lf 1116991672963498036) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 8412580081105698816040) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118569510) (lf 7305631303900850290696) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375385) (lf 8707583863400931000346) (lf 3375385) (lf 3375385))) (node (node (lf 106113677893785) (lf 1026938375871692886) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 864790092018352180) (lf 17114341567) (lf 17114341567)) (node (lf 138554371817644) (lf 666609715228344332) (lf 138554371817644) (lf 138554371817644)) (node (lf 3473751) (lf 1153009474127560736) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 765702101170208804) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 126456924340326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231119008) (lf 9371972915721065496640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084202605) (lf 7969714092754625363980) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 774704907278172292) (lf 878307490923020316) (lf 1153051255569743932) (lf 774704907278172292)) (node (lf 102816082665643) (lf 7822131141761518780444) (lf 102816082665643) (lf 102816082665643)) (node (lf 134154915848402) (lf 1044933529236733964) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445145505848) (lf 693632411967373326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671546503) (lf 864785695783780396) (lf 8781713150650979549278) (lf 10671546503)) (node (lf 7583834157) (lf 8412670146501176623132) (lf 7583834157) (lf 7583834157)) (node (lf 140202699612319) (lf 129754385449052) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023743041) (lf 8560009907512451268628) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 51131384569869) (lf 954870336271843392) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 6641611587432091074604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243881) (lf 972852292208787464) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 7969885237237047148570) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 8707836070477622345764) (lf 2483200005)) (node (lf 125905692565637) (lf 1144052856904466556) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 126451354222664) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007251) (lf 891789696731414540) (lf 2007251) (lf 2007251))) (node (node (lf 1155209) (lf 1135014318951071772) (lf 129749620588612) (lf 1155209)) (node (lf 33538124898341) (lf 6420241642551826022428) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571222) (lf 1044933529370951694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 738668408241160206) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307280507029) (lf 107214061240366) (lf 119307280507029) (lf 119307280507029)) (node (lf 93091568025198314593337364) (lf 756691606333358110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15772475619) (lf 639585918440816648) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410560) (lf 999880487445495828) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 87421577519247) (lf 116561319460936) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 864785693971841068) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835915945) (lf 8707754990291166740488) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506485) (lf 8781650062872800903194) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 810731505138958360) (lf 1071950177185071146) (lf 10134560903)) (node (lf 15503515811) (lf 8412471985918548705304) (lf 15503515811) (lf 15503515811)) (node (lf 12101532535098123517960) (lf 1117019159479058534) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121131061) (lf 8560181039900245147660) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801155093) (lf 1026907585788018718) (lf 8781623065464292442182) (lf 46732801155093)) (node (lf 130303739125901) (lf 8412499009715336232988) (lf 130303739125901) (lf 130303739125901)) (node (lf 12691900403601495359512) (lf 1112518861070893088) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672658419772) (lf 78071500144654) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1270031589472165906) (lf 878307492533633076) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023609) (lf 7084324435803647606824) (lf 2023609) (lf 2023609)) (node (lf 130307766132901) (lf 693629113432489992) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 1071938082557362196) (lf 3260685) (lf 3260685))) (node (node (lf 10625612834976808796184) (lf 1026937276360065108) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 8412580084404233699374) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 9445732839631948070920) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 972865486348320800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152083657170948) (lf 1134990678310223896) (lf 6174572604) (lf 9740205152083657170948)) (node (lf 128104447402121) (lf 9371810764144247308312) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698586323) (lf 1071955126732570632) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 8781695091172493295628) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 954870334661230632) (lf 8781650096957661364312) (lf 6641530511650192507012)) (node (lf 131404458746027) (lf 7822284264148849655836) (lf 131404458746027) (lf 131404458746027)) (node (lf 16846119067) (lf 135804182265924) (lf 16846119067) (lf 16846119067)) (node (lf 141304358887647) (lf 8781695092272004923406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129505521691) (lf 1144013270727770164) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 9371810772940340330536) (lf 8120705081) (lf 8120705081)) (node (lf 131407277777063) (lf 8560009900915381501960) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162395) (lf 8191093043734633545754) (lf 3162395) (lf 3162395))) (node (node (lf 12953329821) (lf 1117010364661170262) (lf 12953329821) (lf 12953329821)) (node (lf 12819226783) (lf 864793390553235514) (lf 12819226783) (lf 12819226783)) (node (lf 69826572574823) (lf 8191020978444014092300) (lf 69826572574823) (lf 69826572574823)) (node (lf 3162463) (lf 8560181050895361425440) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 8707836068278599090208) (lf 155655)) (node (lf 1335331) (lf 1144031966183538774) (lf 1335331) (lf 1335331)) (node (lf 4362575905) (lf 105560633049152) (lf 4362575905) (lf 4362575905)) (node (lf 1648386740367253550) (lf 693631312455745548) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 11342651529) (lf 756690508633669660) (lf 140746078847036) (lf 11342651529)) (node (lf 828755251310133384) (lf 963853890657894424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1744981) (lf 98415686418444) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 6051198666989325418510) (lf 974935) (lf 974935))) (node (node (lf 7822230220957885309060) (lf 92368305782824) (lf 9445795934007196483672) (lf 7822230220957885309060)) (node (lf 1071961176664260774) (lf 9150449837458353291292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 69825364418591) (lf 130853897093188) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 693635712649740308) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069837) (lf 954865384912748602) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 1116985074618269736) (lf 12416622745) (lf 12416622745)) (node (lf 9076870068535266394278) (lf 738665111853760520) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359007) (lf 84668569845786) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3408249) (lf 90166127984676) (lf 1335443)) (node (lf 99517145063587) (lf 136348770959472) (lf 99517145063587) (lf 99517145063587)) (node (lf 5704851525) (lf 9372062987713613070400) (lf 5704851525) (lf 5704851525)) (node (lf 7584194665) (lf 738667309266403340) (lf 7584194665) (lf 7584194665))) (node (node (lf 148437157003279) (lf 963856091493089308) (lf 1062958370958917700) (lf 148437157003279)) (node (lf 129205167055019) (lf 6420223628153316507676) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 1112470481350590478) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 6051252710184853962766) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619751945) (lf 1026915282369413164) (lf 18143619751945) (lf 18143619751945)) (node (lf 1369155863667130408) (lf 9298185919634883772444) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14967054497) (lf 7305541231908302716936) (lf 14967054497) (lf 14967054497)) (node (lf 14167680482238421467200) (lf 738671708923527188) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 87971467575444) (lf 1035933476740448320) (lf 87971467575444) (lf 87971467575444)) (node (lf 1126004372998078634) (lf 8412499018511429255212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454227529) (lf 972852292208853000) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309867) (lf 8191327230915257237530) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 8707863092075386617892) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 7084252369413516525592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 139646433361992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056419) (lf 891789696731480076) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 878297595452440606) (lf 1071978764487606340) (lf 1812111379)) (node (lf 4094009381) (lf 8412490002516081475612) (lf 4094009381) (lf 4094009381)) (node (lf 48934106603593) (lf 98416223354900) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114816699) (lf 765690006542303246) (lf 17114816699) (lf 17114816699))) (node (node (lf 119309428007061) (lf 1035923581135798318) (lf 119309428007061) (lf 119309428007061)) (node (lf 1098979476296319140) (lf 864777994706092062) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930430971973) (lf 5903624711100845686792) (lf 59930430971973) (lf 59930430971973)) (node (lf 3514795) (lf 7969885233938512265236) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 126456924258376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 963864884029227052) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117020816129425576) (lf 8560262102494514708488) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522871) (lf 738678305993293856) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 954846693215076376) (lf 8560262121186212380714) (lf 13355835527)) (node (lf 1384489) (lf 7084324427007554584600) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 9372081032898448162936) (lf 1925259) (lf 1925259)) (node (lf 7852564533) (lf 8560262104693537964044) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840616371656237060) (lf 1134993976845107230) (lf 1153030364848685126) (lf 83418980840616371656237060)) (node (lf 129753983303820) (lf 9371729701549977747484) (lf 129753983303820) (lf 129753983303820)) (node (lf 14564384921) (lf 1153057305299779620) (lf 14564384921) (lf 14564384921)) (node (lf 140754468946164) (lf 1152999578522910734) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 120409073885339) (lf 963869285632622644) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564823) (lf 783718698971414568) (lf 1564823) (lf 1564823)) (node (lf 1062977070778040484) (lf 8559982879317617229832) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260687) (lf 9445777882225291624468) (lf 3260687) (lf 3260687))) (node (node (lf 10805829789) (lf 1117009265149542484) (lf 10805829789) (lf 10805829789)) (node (lf 4228341791) (lf 95665028399150) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930605) (lf 639588117464072204) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457353) (lf 891800691847757856) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1062937480238170144) (lf 1106053)) (node (lf 15235063971) (lf 125357412712548) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 954868681635692608) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203773485231) (lf 693631314603229196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 783712106397941788) (lf 1071975465952673852) (lf 1269899)) (node (lf 1044936279962452104) (lf 9372080980121890029592) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933972254741) (lf 1112497969007476748) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 7305577264003856629774) (lf 2023639) (lf 2023639))) (node (node (lf 5838725143) (lf 1134999474403246120) (lf 1153043558988234844) (lf 5838725143)) (node (lf 3154485289) (lf 963856087936204828) (lf 3154485289) (lf 3154485289)) (node (lf 14967070935) (lf 135802974339142) (lf 14967070935) (lf 14967070935)) (node (lf 9408965512754617893054) (lf 9445426601454356086804) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 51129505521685) (lf 1116994971498381370) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711688377) (lf 1035920280788975656) (lf 16711688377) (lf 16711688377)) (node (lf 1908841) (lf 7969759126551875895304) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 972862187813503002) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3506553) (lf 999889283538518052) (lf 1089541)) (node (lf 99517413531813) (lf 139647305891952) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1144030862041055304) (lf 1630279) (lf 1630279)) (node (lf 1007733) (lf 765688906493804556) (lf 1007733) (lf 1007733))) (node (node (lf 11745353871) (lf 1035913685531148316) (lf 999917870841004100) (lf 11745353871)) (node (lf 8633913990596238000266) (lf 7822176177757792567324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511405016791359471638) (lf 1112479277443743758) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9187586568371679461560) (lf 7305631307199385174030) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48930482233353) (lf 1116999921515298860) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482931) (lf 1134992876326748188) (lf 1482931) (lf 1482931)) (node (lf 2105561) (lf 8707493781512778776584) (lf 2105561) (lf 2105561)) (node (lf 141304359002305) (lf 972858889278554132) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 810742495758942252) (lf 35738222026805) (lf 35738222026805)) (node (lf 57731139051561) (lf 1062924286098440200) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244337) (lf 999883785980575770) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3309953) (lf 1044928579018129450) (lf 1105927)) (node (lf 6912548903) (lf 702645112269930520) (lf 6912548903) (lf 6912548903)) (node (lf 57730333745223) (lf 1135023662652325972) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 1044912086343778316) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 878307491057238046) (lf 1153049056546455620) (lf 10403111059)) (node (lf 7315365933) (lf 9297933718055750565916) (lf 7315365933) (lf 7315365933)) (node (lf 48934106505241) (lf 98417028661280) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 78069889466382) (lf 2072701) (lf 2072701))) (node (node (lf 7969714099905612644488) (lf 1116999921649516590) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 466967) (lf 963857187447832606) (lf 466967) (lf 466967)) (node (lf 107598678076773038304280644) (lf 7305577260705321746440) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 972858889547218964) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 136352529055816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33538661785629) (lf 1135001672419770412) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726115) (lf 1044909887320719368) (lf 15906726115) (lf 15906726115)) (node (lf 3277117) (lf 765699901610082336) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 1026904287253135384) (lf 1153014971685896234) (lf 1122313)) (node (lf 7046766629) (lf 783709905562746904) (lf 7046766629) (lf 7046766629)) (node (lf 565261) (lf 1112497968739041288) (lf 565261) (lf 565261)) (node (lf 16712114389) (lf 999876089399181324) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136283283) (lf 878300894658461736) (lf 999917870841036888) (lf 117110136283283)) (node (lf 3154468903) (lf 9297969746852769595420) (lf 3154468903) (lf 3154468903)) (node (lf 136903762026649) (lf 98417699946538) (lf 136903762026649) (lf 136903762026649)) (node (lf 2089087) (lf 8560262105793049591822) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539944263818) (lf 1035926879670681652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 864783492264230952) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1892455) (lf 6272613635771236352008) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157))) (node (node (lf 1319071) (lf 1144030862913814612) (lf 1319071) (lf 1319071)) (node (lf 12953575611) (lf 7084387492795500675124) (lf 12953575611) (lf 12953575611)) (node (lf 139104127590573) (lf 5682263784414951669772) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490133) (lf 1044923081460056096) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 9445732852826087604256) (lf 1597573)) (node (lf 1351717) (lf 1135032463510175844) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 963875880890449984) (lf 140750441922744) (lf 140750441922744)) (node (lf 139654017663150) (lf 720652910220017676) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1206988891270258692) (lf 837755301926486044) (lf 130849266434108) (lf 1206988891270258692)) (node (lf 1342104577880981547) (lf 6862900449926877265948) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 102762974708232082422267924) (lf 76973800652812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 113643749955258445950943288) (lf 5903651735997144842254) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429659287) (lf 878297596391964716) (lf 1153051255569743964) (lf 14429659287)) (node (lf 7583834159) (lf 1116978477548503068) (lf 7583834159) (lf 7583834159)) (node (lf 14967038111) (lf 1044953872819093592) (lf 14967038111) (lf 14967038111)) (node (lf 70927023841345) (lf 7969714097152671875092) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 33537050976269) (lf 105562444988480) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 1144006672785473576) (lf 1531963) (lf 1531963)) (node (lf 57731273498665) (lf 8781415865796572561416) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 1062934181703090202) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 125905424130181) (lf 1144050654123114616) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762355195910) (lf 125351842578504) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2023669) (lf 8707628891700623392780) (lf 2023669) (lf 2023669))) (node (node (lf 1171593) (lf 1116978478823964700) (lf 1153040260453302340) (lf 1171593)) (node (lf 4094009387) (lf 9150341751067296202780) (lf 4094009387) (lf 4094009387)) (node (lf 122609976631495) (lf 98415820898318) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615675) (lf 8560009904213916385294) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210760) (lf 878304193596047406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 6346436652957855711262) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 6051171642093026263048) (lf 6913040483) (lf 6913040483)) (node (lf 17249050873) (lf 891794094777991188) (lf 17249050873) (lf 17249050873))) (node (node (lf 52228882915351) (lf 1144019867797536832) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504365) (lf 864785691287486508) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500509225) (lf 891787499184635912) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 1153006175592874010) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 756688309610414104) (lf 999892582073401386) (lf 4764803079)) (node (lf 11342766215) (lf 7895918115857467949080) (lf 11342766215) (lf 11342766215)) (node (lf 48933166948361) (lf 1035953266137808996) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389599349) (lf 7969885229540465754124) (lf 8389599349) (lf 8389599349))) (node (node (lf 29138736029715) (lf 954870333990141982) (lf 8191327255104513048646) (lf 29138736029715)) (node (lf 59927477723149) (lf 783712101901647900) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526426865689) (lf 1112507865954451488) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889361469) (lf 1152999578522845198) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1269787) (lf 1144021519413788718) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 6420241649148895789096) (lf 1564857) (lf 1564857)) (node (lf 130307766132963) (lf 8559955857719852957704) (lf 130307766132963) (lf 130307766132963)) (node (lf 3178765) (lf 999880487445692436) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 963886877818667092) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 9372080991117006307372) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846282987) (lf 8560289124092278980616) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 8191120068630932701216) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 107212585173016) (lf 9445795908718429044778) (lf 9740205152082650513412)) (node (lf 89464347826474012186542088) (lf 7822284261949826400280) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1728595) (lf 135798813589512) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1152998479011479564) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108257235077) (lf 878307491728326696) (lf 1153040260453335128) (lf 117108257235077)) (node (lf 61026049810447) (lf 9150422815860589019164) (lf 61026049810447) (lf 61026049810447)) (node (lf 16846151899) (lf 118759269007420) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 1062927584633520142) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18143888236565) (lf 1116999922052169780) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639541) (lf 864783494948585512) (lf 8120639541) (lf 8120639541)) (node (lf 131407277777123) (lf 7969714090555602108424) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408153) (lf 9445453626350655242266) (lf 3408153) (lf 3408153))) (node (node (lf 10805813401) (lf 1035945575126450262) (lf 10805813401) (lf 10805813401)) (node (lf 12819325103) (lf 9298023803242437673012) (lf 12819325103) (lf 12819325103)) (node (lf 1135037413930598572) (lf 7305577262904345001996) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490135) (lf 7969885240535582031904) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 7969759141945038684196) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 1117019160754192486) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441873568) (lf 1116998268758130752) (lf 140750441873568) (lf 140750441873568)) (node (lf 7584211053) (lf 720652912367501324) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171471) (lf 85771235688476) (lf 972886377069330500) (lf 1171471)) (node (lf 102815948431523) (lf 7895918118056491204636) (lf 102815948431523) (lf 102815948431523)) (node (lf 118761551708308) (lf 1062947927746248716) (lf 118761551708308) (lf 118761551708308)) (node (lf 141303956283625) (lf 693632412504244238) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429708439) (lf 878307491996762156) (lf 9445795937305731367006) (lf 14429708439)) (node (lf 7583834153) (lf 954848890426392604) (lf 7583834153) (lf 7583834153)) (node (lf 140202699579551) (lf 130853897093212) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590897) (lf 8781370836397368541204) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88521223397525) (lf 963875882702389312) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124557991190806554) (lf 6862972516317008347180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755017) (lf 74772965195784) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457321) (lf 891797394789285914) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 999889283538714660) (lf 4630683653)) (node (lf 125906229436549) (lf 5829873772398985314328) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121538) (lf 1117019159478976584) (lf 126458200121538) (lf 126458200121538)) (node (lf 2007219) (lf 972854491232043020) (lf 2007219) (lf 2007219))) (node (node (lf 1319053) (lf 1144000076588236828) (lf 130849266434116) (lf 1319053)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076770979996205891734) (lf 1062947927880466446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980599003) (lf 738668408778031118) (lf 16980599003) (lf 16980599003))) (node (node (lf 119307817394327) (lf 954858787842981934) (lf 119307817394327) (lf 119307817394327)) (node (lf 93091568007182266614972436) (lf 6420241643651337650206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15504007331) (lf 639585920051429384) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 1044916484390289428) (lf 3219847) (lf 3219847))) (node (node (lf 105014032031887) (lf 117657073008712) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835899561) (lf 8781541966586139164680) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 8781713113267584204826) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 864774700667502616) (lf 1153014971685699626) (lf 11208302727)) (node (lf 11745419399) (lf 8486258962213521129496) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 1144040757645934694) (lf 1794243) (lf 1794243)) (node (lf 8389566565) (lf 8707754992490189996044) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801187861) (lf 86870747643934) (lf 9445705852119044259910) (lf 46732801187861)) (node (lf 130303739076749) (lf 8486285986010308657180) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384981) (lf 98417297096740) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 999877188910612494) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270046982769180699) (lf 98965375221812) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564851) (lf 774711499716657192) (lf 1564851) (lf 1564851)) (node (lf 134705812644005) (lf 693629113969360904) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 1153002877057990676) (lf 3293453) (lf 3293453))) (node (node (lf 1297054836638056472) (lf 1035944471856726100) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4362592315) (lf 864786793483468846) (lf 4362592315) (lf 4362592315)) (node (lf 9224444023324234498218) (lf 8707908112678497615880) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3162439) (lf 87967104729120) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268778631) (lf 1135014318682636312) (lf 122052099473468) (lf 10268778631)) (node (lf 101716168319113) (lf 954846689523990552) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698602707) (lf 806225706555179020) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 8781713105571002810380) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822122132367603810436) (lf 963877533915988008) (lf 8707908156658962727000) (lf 7822122132367603810436)) (node (lf 131403384971407) (lf 7896071240443822080028) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126021967331868826) (lf 12013240388) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887615) (lf 5903651739295679725588) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15944730714125) (lf 1144021519816441908) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 954855485617012776) (lf 8120639529) (lf 8120639529)) (node (lf 128108608413863) (lf 8707583853505326350344) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195163) (lf 7969759136447480545306) (lf 3195163) (lf 3195163))) (node (node (lf 12953329817) (lf 1117010368419266646) (lf 12953329817) (lf 12953329817)) (node (lf 17114325167) (lf 9298023806540972556346) (lf 17114325167) (lf 17114325167)) (node (lf 62129856897071) (lf 8559955859918876213260) (lf 62129856897071) (lf 62129856897071)) (node (lf 3244383) (lf 8707755003485306273824) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p30799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23561358857121623546ca88791ace05248ca838713ce0cbc047808b034a289c45b85b5237e14048e18a329acf235413588571216365443c8d671b16022c04681410185362e1c3832f1b1647048e1c6770691470645b89e7011e022c5198501237e11647c88e4b02fe3cea8dfc08f01163d647d8817f1ce1362e047808b03e707cc0d24d67870e279c1978d8b142219ec6b38348a37b26bc5198723144d35f629c85629acf050407888b712ce023c0458d671a5a05e46be4d95802202440478019024a01c404489671ace36546e78da10dae0e648ce48d5865e09ac48588570032004433e84ed10f22734044807111aa0e0c1a480fb116e259c8d551b587de0e928d5c08f0116359c69681871b9d259e2da8a2691ab09ac4d788d5146e1c7451348d590ae242c13584ed10f2273426f8019004a11044fe8011011201c446a8a1f135e259c3468a270e4628cc35d91918a461c2a4b3c3ff129a0c54513451f811e023408f851e84d713ac42b826b12ce464448548179042205a8c8c86712c6129c0128019002213c4044844110ba257c03888d512de3ca46c5896a9e531a24336893f06b21aaa6c5c5af085636b2433c6890ce20e24355426b92ce129c344890b10ae009401180210032004419b826b0d5619b4337824709e2040c044844110ce3ca44378d8b13853ca610c919110c6037479485a9139146462d7842b206145264c381328eef20ec3bb4d4fa31e1dd24c3c58b0eed09ae275826a927f14e42c448d58b4610c46dd426b92ce0064008839501121a8c1c7890b066e1a2442b8021020609ac42f88750e3a46d4440458b90761eda0e8c35b06ae023c04681c70a4e0742135c025094e0064220835906ae0dcc1958687098a043413589bb133601c42c5893f026e1dd43a587c106a60f8c1ef83e113de261c46a851913e71b1c385493f86b60d5c047808d03a607640e388d48b17093c12689df127e162c30889e30e3a27ba135c10d094e0064012844106b60d5c1b98687011e0234262866901ba353c4cb89f30a46074446883e104d63d8474981b91e1509ae1b9832b04e209ac8a4833e9a8b1d2c3e0835293e704341ad83570d0e023c04681351a6235143ba874b0fe644ec28281b903a223424b3c6891216215c0128021003200444f986ab072a0e2427584e50206275c4b3886b088226fc0448d8b81ba353a409c841102527ce33889f309ca259a4f9c4e513e5219e43389db1376086403885af1b1527ce485866d13e6086433789d7004619c4008824700420064278810310d602244df80dd00e235226a7c0711aae35342258d4e9217215c48589070d12148c8c888f5071e1aac31c866b22fe243c38a8912a3231a24391871d121e244c33586bb0d560d5c38548fb8cd61aaa42bd19110ae242a40fc821103d215e047808b0a6213c4275885711f646b40d291ab110d46ee0c98efea373469c78651b78032004404451b590be1c8c8d8887ca367023c0468d311aaa06e46a251b18d761b9a8c8d1910a6246cc8da91b1063e26ba8d8c08d0116006400883f523620e3420e51b5a32246cc2e485cb0a721a342988467004a006451b871d135e46d4273838d088210741b283f10c2e16328dac08d0116006400891b0a36714c4046808b0032004427891b18112030a8d7c32f069146b6047808b004200440d480fea357036c8d38f0723533bfc0c98deea34f46946f8817d1bf546960c381791e314686047808b1a8a46846a351a388623d2a8d0c1791a45467e3a38778a33b28cc8c5898e8a3f147c0e8519b86621a2c3638652a3330cbc1a3519793e610ac4eb5195803200448c9c14501110e6e196839aa32300640088a27232202340458531018546462788088a31f21043f9430b8d761c22184c30906ca0c2a8c6c5d30ee7024410682aa84cb082c13246ed90321dca1a2c32f06891ba637686390dd1462e19886c107552dae1be837716d54626347811708f612f28c3c6890cda45ca8c2c3310749460e33a86eaa2df1a248b74b738d1a097429f85868adb2dcc59d850716f9159e5bc8b7309922dc220fc5670c7615b20aac489091e3a420a7c15506b6053a20dc41f06ae106a630cc1f18c21c5c63151818cf2158a8bfc73507ea1c2a8bec391051945ee25a8440a2f30d9420b44b18d0e12c28bbc38f0d61110e2108442894b1a241c986b0893f127c31e84a4a2eb18e4324849c851f045c0a9428b85160d64147517387261aba250c0f9094145c61ca86b0a2df0e54357516d8cda1aa28b5c759106a1eb28a7c453229d1e8e41987a08e7f1cfc3d18294a2d30e0c20c516783621e9e02c80a28e871d0c3d351658b9a11a23cec8030f39458e27a8652a2c317342f9515fa27a0a528aec8350f45456e02880a4a2b301648abc2f501494556052913da27a1e8a8a9c4f908d14546020826d089a453e02b8076a29b0bcc14a514b8cd61ab23efc8330fbd45261a987b510821f0286fc44d21bd451e015801d0af6110a8a2c059014944e620086bb2271450e4198760a28320cc3be513f8efe44f641a87628f33208c3cc513b88f212b289cc68b0a321cb438551378d1a09641b7513587f61b1c1d45133871a07fc0a951318d161844897c2610b1944b62c88595188544ae2c885370aa144a604d81f30359449e04d82eaa24b045c25e51238a6e15ca34ac6810d29) (ReplayFast.packedGroup 6 0x1c24256c3050c2912ae340865b22761a6c1d6c9b30fe509ae087913a83ab0674799414b8336383a09fc1d51b1504de09b814b027d07461fd83ac829707dc48541498e921efa0a0c32b067904fe09b84e709da09ac34084c503a2221c451889f114e0dfc32d85b70d3620943a587f3027e1414293913b0eea043c441413f82961314256813709da074445184e7114e09ac32d888706fe1a0444f85b70d3620943a587f3029204fc0a088c8827f139c45384ed114604fc43e414b84d60744443837f026e13b4451865b0d02131444f85b70d3620943a587f309ce229c0a5838d0956147a09fc4c5021204fc089913b11061d1c500487d90fa22ba0a4c26b026e13b40e888a30cb6131427388a7110e0dfc340889f0b6e1a6c412874b0fe60524464c4ab121d22be0a691b303da220a43ec06f0a6205320e8c137040212b409b84e709da09ac0108011098a074420d8d8b020a19dc43e88c9127226041bf91b1021e1a04457865b0d3620943a587f32276141c4db8725145d239e34586bb0e0d23264cf872513f121f6135852310f922be4f7871b133521f6047808d0392386a3e0c08f011628043a38dfd02f23c223a3c08f011a06d40d98e8283a312b409b84ed04d625e4135899104d604dc6c588e709ce13143a381d10cb60dfc3408a3b13a6281428085b708f21a6c24a88270ef320ec3f54747826e051c51944ad826e12b43a38886895b04dc27384ed04d61a04262837f095a1d1c451889f114e196c2db869b104a1d2c3f98201095711e434084ab086222bc34687751106043c89d85050a0e22fc35d917f11361c944594775811e02340e481130a32071c45f83f30e36226a255c08f011a12bc255810f0a0a0724441474784020752256c13704d60804256451f91761c8444d44ad921e075606a808f0116359c047808b03a90f960c18f6c826f09ac1f28137095a28ec38f8a2e895b09ac09b81d18e321c4c515413787ca09ac09b88810e3221d20e6c1fd121504de09b83e504d63c6c03889c8826f09ac1c087c10042004426284ad0e8e242c09b80d501fa03fc09a838309be10641f9851e826f1f04262826b070212b43a3890b011e02343198137026a042408581d1039a220a0e8c019002202248d041378f8213141358381095a1d1c48583e5026e07441f9841883ab062c0bb818f1c1d04de1c084c5026e22fc38c88b2826f0364464810b03aa04da3a3c1d303fa07c409c813701aa042c319888301b22322256c26b07020f9434084c50ef21d1c41784ad0cb61a6c3ba87190b66244a3bac981120d12b63e08eff095a242c010801101fe228c319887d12c518ce1978383238512b677f8f1b0ef21d1c417826b07021f041f286910d02006400884c50cea022448584ad0e3216cc45f869b235619742e5897d065e0e0c1a3855d0dd112b651784df098a1de43a3882f0eea1d2c3f983810d02023c046898113f21a6c0868633095a141428381c911bd3c6e1f2826b12261c644834eff840a1f024e4c9d30e3227224c0c5b30b6e27223e0c5310f8123d6047808b01b606ac44d47c187ca09ac3e080d5235a23d4392871b145d23d64db885f11ea0e04340808f011a131426f8997133e16dc038810d026a1dd43bc874b0e8e1fcc417869b0c6612b42828507039223323e0c08f011a1f0442f8981119a252629181c88f83022c04781a50e36220445f81db12910f9613583e5098a148c3e04981811e022c0d2889b03aa25266b38d8a8f831aec345917f0e160f741fd840107fe386c49c87c110be1c9443a493991ea1c9448347c182160e048ce868112921c942d989811272268c196824d0f812526340898b12922834196824d0b5a1f0632c87c09c37233439288de9403023c0468e851e3606e477f49eb8d1646423e0c3530d361f044d9c84110490f961f2826b13232644390871f13552646515872513651e7e410879e92f327ac38f89e292a3023c046851903910eb6048808f06621b1c1d6490f91761c7c459487d81b2362a1f2c26b10fa0f94473c90f0e3e241a43ec87d0e3e21d21f2c26b07ea254426283e511b30e0c3dac2050831147e086810b11b10f963da824d07ca043408588e70e3e27e428f88de92a30244046830506b2105a3dac9490e3e25421f2c37f1c361a04047808b13220cb41f283530f821d2c3da8825040a06a44bc8a2b12e222cc32b83bb01b20cf24bcc37f0d021c7c2d989790cba1a6a473c10d0216280428f88e6905320ac414499193221c7c4c5519d8ce61b9a710d19f105d0d2e197834a9c37024404783312369259e34d833b11ab162c41341cd87e6071a0e4c1c906ce073242bce1b1c42112c70c426b84d623544ba808f0116467442b8967034a22dc6c580d909da21e26b3cd67033236560c18e049b17023c0458d951b15259e42b919d11aa0084008890b09da03f2485c08f011606a242bc26b11aa46744858857139a259c008897513ce023c0458021234e06a408251a7811e022c0d288b701be469c785519d84d623548ce451f8802147a8cec1fb040222dc4ba8091011e47141e983b92339471645b8975011e022c010801110f203f406c8df323833c040c38f30a37f07ec0d251a98cee1b9a8cac7490fb1235613588d51399362e047808b1b1536568d391a89b17469c7834d67811e022c70f8f1902fe3dc2519c3f50839)) (q (ReplayFast.packedGroup 6 0x238e4c891bc91a3028c466c0750ec31d84419874c917f0fe41d2488180ee21ce41187508d631a24358485f860a0984309485d8a52106a41fc9b3107d20f6344914a8f6f023c048808d0f6d20ae1ca914a873b0cb41ce41c786b60d5c0e347f3908220fa3ecc68907261aaa3e4c1b902b91f061b3841c8f7307e420d47b787fa0c141b581c68e971f8441187648e93028c003815c8e8b1f643ed883c8c3b20ac3dc451f81ba050219ec8410f9109ae1fe830483e7061c78141d18122023c8c541cd84b2162209fc13703a207344d5813f09d619d40f9413f811e022c09f81ab027e04dc23380210022242c0fb81030dd20cbc1c28677068e08bc11a85f2827f074409b81cd1356008400888b30a6204fc07f810509e219dc0f9ca270e3646c451741cd8122023c0108011039a22cc0f989e32316262c135820303e221d407f88df01b618cc0ac897107723c02135c6e90716119c0108011083204fc1af81050cee09aa0f9c4ed0cea0734233802100220cf20e8c13708ce008400881d1039a07cc33a84ed067b1b9c37486490c9609ac07e833c888f0fc4483426b871609ac1a3822f0be50cf633a84a283e704dc0e8838b03e61a2c35d83f522fe149c20e41f3826e07440e68021002207cc30e833d0c660afc07f433d804200440e68105067a14c409f41f383a2073409b8021002207cc2df826b020a073419e8205027d0cf645b8719117d09ae339838b065e08d41a341f38b1e04dc0e881cd098a07cc38c826b057f080c20d426b93de196c45f86810122023c010801101fe2204319838101b625f434d832b104e1d143db833d0772462c4ca41f3839a119c2328091011a0084008826b035e111c309851f061203fc31982bf09ca14843a5874913b627bc4dd81f313ad1d2e2338613039a22ac44f88bf03e6229a3a4c7490a621f023a4c0db01be217215fc021002203fc047808d146e279c45b8879057e1d2406d8f0d1d2a06e47b2444780220734047808d004216f44f38a11116e2734215844701fe21e415f80db1e7a3c0c0dc8e8c888f28dc0d78465011e022c273820313fa14842838f931c9a05e47f6426b811e023413585bd11c607c41f981c9038e044c15f426b802207342338091011a008430983090a3e03fc319874b12aa22044be89ef143228942ff80dd04d6111a3a5c1cd0042004428f80ff0c6600643a4844708861704272874b03e625ac50489db10de03748d1474b8042004407f886b114e275c8cb80db1e851d2630085fd128d147e27885c0888f0734010801101fe18cc010801101fe023c045895f1376227c468886301ba07c48dc41f3804a006425384470022073401085c109e203fc319851f086217f40f9451f928e25bc4ef88730c020374135c42b1e8507ce047808b1cc242a47d18f4b085605fc45141d183a204dc2338025003209ac0f988cd227226dc38c89af0b7a13ac27285bf132e11044d386131336267c4d184310bfa10ac85441f384d6074409b846708ca024404680250046008400c81af03e626bc2de84eb09ca16fc4cb8441134e266c4cf851f134610c44db85210856141c85141f384d6074409b8719136e1aec0f9842f8cea1b9a0f9c6bb0b1e13144cd842f133e043c0f9850509560ddc8d4895a88ef155c32941f3933610bc4cf8479004a008423284850cb61a44340858f011e022c2628749121e16ec33b89a3132e13cc4ad842b06ee1a6c41387450fd6125c06a80df03e6226a217c65b0d761a2c340858f098a139c28a899710be1c2c473874907020d9c2bd85bb0d36130c4d1882708ee10ac3a287eb092e035447a426b83a204dc0108011098a18744d786810e3226dc34586bb227223348d8863b0caa19d433b86731336256c4d183770b4a1a6c412874b0fe609ac385874906ca1624217892d133e139c4cb885f020610ac49cc0dd1e7d24b60878479095d09ae282851504d6267a47dc8d50281187634488fa83a304dc39281d10c390afe047808b0a4e46b449c41d18d160afc47d86bb125a09640e885270e16100447186e7139a023c04686750ce6279c50885a708563e5477081b92185074649689cd03a2263c35d868b004a008400c801112a2238c4a6917b08821c2c47384df09ce12cc1af858113ce21e432981d90cee25d408180dd14012536047893f1422169c48588b703ae05647b9492d8e92149c28a8519125923ee1c988fa925b0064221808f011a273450f89fd11c6166c2188ffd1f4206c477542bf8d761a2c232808f011600940108019129a19cc2df85bb139a287c22187490a4e145437289fd0bde15742ab8431125a0afc3298485093224e609f8938857f02440458ce1191a0afc67647498d761a2c2338748929b119c2328091011a009401180210032147c2de894d22f615ec473494da36218ec8988317129924e60d288b6922703648a48140921f1aec345870b11ce0d7c2bb86528a3f1aec2e0866b09d61394242851e8c3b1c74392813708ce00642628a370d120e4c33586ab0b7a13c427584e51192163c4e984430c26289444089ef140a286434285370cca11e4218810d085612bc85487f30c3a1d2c404854e920f095418248c98d1216fc35548af8d1223ea43ec391010e05323dfc68106ee259a3bac6490dcd1d2638588e70e8f0ffc30a451f8d160e4c35585bd0b7e150c329835f06c2) (ReplayFast.packedGroup 6 0x483a8c9c04323254856035836ea42706c40515211818e038a907c1b5014548362e69153811e454a905c12700e9482615582af04aa481e1fb830c81af0bc4052400d84120ad410e80d70019481616f920380920272900c7710f0147fe33883890d5947f60dc80a6a3f703f433e80fea3f317448fbc5cf0ca547d607e80ff0cfa46628f9c67b069547c61098568a3df09041228561235d47b621c82ed0ade18528f5c4a9086d47a601080fea3cf16ac55b51e585fe0ac28f1d1230ec201ca8f0c0cd0909041e21c874b2289040608380130201477e2f58468a3bb13ec329481585fe46322a8c815100615428edc6e30ca5471617891d50ec61d648ae91c5012d146e23f851b097947661fd86c70e1d11de2ad8476a3af14e42c351d585e245123a0c8170e81474e2ae85f2a3a3083415751cf87ee33828e6c50b10021f8a8e5c16709f613f415791c98426194a8e3c7df0e9947160028294a387031c0c1815ca37b1b2c1d451b986de046608c811d005946d68a180a28f071e0c3b380a2a2bf031c0ae40a9a2be02a28d9c209052946c6326856aa34b15ec21f515584da088289dc74d0fbe10da896c2f122aa2132891c05122ad1c16382836e93c7067c4a845658a7215924dbc0c702c1269e2b8843892a3032c0b6494780a2028a487c0670161213e2ec896f12a20ab2426c2f1052d21060dc87c9000e028a41dc57b08851efe32e87be895713242554839812226da41ac091125920ce021894690471a14487482182fe4692250c67d0941206634291228aeb1a142ba45738d0a15ca1cfc32d073d1a1e343913a8d331a0434c469d8d021a7234bc6810d2d1a6e340869a895f1a1c25746f78d061bda379c6830de51be634186f88deb1a0c37a48078b2644b219dc32b06750cfe195833e8fb70cc44d347d18122278a3bdc7db0ef51ea63e887a88ed71f443b54797906a1e5a3fbc8070fed1fbe40387ee8fd3201c3f4480d904220323f3c8210fcd202e41d8838900720ec405478790821e1a3fec803109d1fe640c884c801b208c00647e190461fe23e2c8230fc11f0e41987fc86a71f141a947418f860d4a006c741001920ae344882a920f0fac48341cd8d1a0732385c4810e150c2e345830a91930e4c4644f298b723ca249fc68d127d2dae1bf8b6aa2e31a248b8516d8d1245b28bbc68922ed45ce344917282df023c0b7416b811e05aa0b8c08f02e105ce0478172855f024415742a981220aa221fc421087d02c604680b08e0f1a2c38343ab86620eaa387c68b0e1d1c263458708874f0cc41d342ad81220ab2158c09105610aae04882aa82db023c0b644858846121204ec08b01391abe34486ae8d571a2435546a98d121aa2386c68b0e19034e19a80d28d5b1a2435645898d1a1622897c68d225d1636346858c8b0b1a342c245878d1a161a222c4210889110621084408a8710942a1421586660852892c68f224912ee34784ba89871a3c26144bd8d1e12f2260c68f098104fe388813e826f1c4409b518989c646228c6c2db2319461e2df91869003206440051ad811e009c14f8170a35715e432951a7808a0834016481b9006206a8d1c6f10c0d468602e805f06dd25be048896ea32f00cc09580749e37015c78d424b85020dba121c24b002a090a8c8c6730dd545fe0de836ea2971e240f05149850a0dba517c7430f091f1e1a987db0f8d1dfe41a877e940b0bfc517478f940a1e3a89ac38b082944ce2e585c90a7216327d1cf6b1c2e381c0be8e409ed73dac0bc81931f0d3dae7ef81871ed501ee13a807a8eb320d43ac4f6584660a2a7a5c40d0da6308278dc12f08a201d2784d07d0da6421a741cf090312066c7414f099d2206047514967811e259a780c33122693bfe36283489d2b0bec1b74e1b81362eda702c38d1b1727cc0a643a986620fe41d44d67825e01d2676cced032205ec0ca8e0e99db33b40ce81891c0933b670f81851ee1245e475891f0626245a670c331075112fe34784be947725c40ee4a37880e0c92519c08b05b208341574a25801e2892209c08d05d60b9c17f85d90825257e4af8b08945f176430b4a2b808e0684513c0cb0209289600e8240936f0bfc2ec89b6943f134457f4a09a2821f2a502c8190ea52806097807a8edf1d3c3a8c8350edd01f6411875100f701f4000807a93f344cc1c689f386ce10524d7c051135d27be33f86528ee3208c3b849e7841a091a4f1c4250bb611a24efc5dd0bb6194a4edc1dd0efb1df441987888f271f443c945d58bae175432949d79766026c57849c9880e07824dbc2b1003a02c23f5c2e715851dde3bb87ea9367031c07049af84ea01da4d5c08b00920b6404e49a78d820e9a4cfc4250ca5266e2ec8468932f0b643b94995825e07924c8c20d048125f63d687cd906a1f324bcc38d082925d6024820d05b209023e7c8190f9d25c640c878e8f431e8441987aa8ff720d43fd496f8bb20ac24b3c0cb09f205b24b1c07103c9257e04d8bc092b71a3c345852092ab09fc044478390321e0a4a8c20d05d5104e10682b088231044209836e929b0cd4199802c8f67200c3d94947850a050c044492d8ba611a2487c24f2245242e1c881528e17046c25e43a58d160fec4f943498d161c2a1a3c33106920d1c1d2804b0452032c01649078d6a1a0c38a86010de923d619780f1070e0d2245fc331117d))) (q (q (ReplayFast.packedGroup 6 0x223e178888e9ddb4c4475881b31dd94c460dc81b12005471615c91c4a61f10842118e2ca61b1cac41e4d8b871a07d46c5516b864a45ac04b530b817a36ba984c26106191d2e8ac80590e96269a96ed2dd0a151dae3b58804a60f420c1668e50a60b0b1c51b530384124532980c26d05920ca297fd2fd1ca129de2068a76a5fb11cc85e52fba2460bd497cc95506454bde37886068c37118430d52f5824e101c0f2517b884245ea96dc40925b54bce1c88286a5e306bc977c4a70a154bb61b58286a2bf05dc8af4345870e0d120a1c04502854bae10483230e7e1eb2303c60701492a3e5cd8071151d4ba6230802ca5cf19c447a52e589e245c24f1c0cb13c613ec8fd849d01fd181e3b4881b0c0d4b8e00e8b730885207630287a98f522072970c06108854b7e29c8584a5bb20143b580a28edf11cc728407980f21dbc07051c78362057a8a7c05708a6453c8e389a6a5b71b5c1ec52d9873206240b0523b836248ec0f052d7870a0d1296ac19513914b4e033883a841709e41058240a5a3032409d8102a59f15842ac86528f8f0ddc19f43e7865a0f9c3e352cd836a2e32965c5152349474616d91d0a4ab157416f9160a3db01648a187df23da02923f2d2a900b249543f2443788a2015c25491cd086d49460c88096809f1f0c8a1920f036a013c928443980ae10e2964c40d03c94afe10682a8a447137c25e46878aba17e21a7c0d1090904e60878686826304e41a781308de71ad4379521586ee1a62034c0692429488608080cb0ce20e2491080fe94e310245384d2f838205ca60dc46f1a5d3046608842b183501d602b844d00e947ae01380150205279e17389e705d53f8e20d8afa97e711e424a4a71881a3f8a232c46514e2036c06c8bf294e329c452351b5884211a2810c12714870ce45214a77824e0792538ca7101be29da722c06708812c0657d8afd08562c02716c117097d388e1b3835702a52ed602b91ea9767003c9114bab91aa0cfa55fce8108de434a232ca4715d6037457e43cf8372251a1e4c4d70cb61a6207bc4f1105503ae07b80eb0059017e105845f08ca011402f802c877b0f241e783bd17dd0b5e16b8b87157e0ebc5614b8785ae0ecc1dc8bac97074afc5c3859917052e3602891b500ed0b5e5608bab078a2eca16ace4517190b4e5d882d505a638b415e8e3685a70b0c169902085ab2ec416a82c505ae388a5d8d2c917822ec41d78bb4a5934b245d983bb17594b261da83c71755406e16782bb0596406a963d0b321b611346e452c59e02185a961c10f0955045622b84512149044608a81110059233602888cd01492e2e1378b8a9c8b0b4472251a788be11948d34841a282450c42052c186723a326abc26f04da355a958d1fd25621d8c0018759012d40a608d802c992333ec2378c909c8b0b341649028971b389472282c71c592e065c68b809c4b0b4416582cf1c49493632e924ca57f16cc2ce8c3e9723166c2d885b517214af623192bb8d1a1a2c30952b980a201da95bc06908854ad622f846506c601b44a652b3864a25548a252b1a3fa1f2689f87c8a4c3012c08080ff065e49825c6d2b1256616d42d38b8ca5674ac45c985af18b54ac62d885b70b562e2a5c0cb81256230dc2d68c42a56316a42d98c3897032e145c385a5170145ee033917aa55f101c19052ad80c211024cdc0911335490617a924087470e841d18708a4ef05c493b816ca5571bc428652a989524a9e02c8436a54b174c157503188d640c2951c12702ee031c071876d228648f24c3c33f130e04d2950c24f0b2e09da94fc6590d294a7627c816e89c711ec27184bea5371af435f8468a53307ac05781ce87d70fac37a529785e60a5a94ac06110754a4e35d872d0dc94a4632e869aa51f0fbc67041fd83fa1062946c6b50de94a2e330837b078e147a944cfeb0da63fc2710c65b09ae04cc7108698a50f0f8c207528587c2103a941c67711e90ea60b283a8a50317342fa527f8d760d2293ec6c1055d49ee200870ea4f317342f85247a48e254293bc3f90fb549d623185f2a4e713e4938c1a112a146d68da874ca4df1a242e151f78bf217cc35e91f6a4db18cc121526b841208824aad1430f55050e0a18954a4d306d405352678afe0dba932c4f9039d21362ec915281430aec028884d05e21d0c3b480a0a25b0aec896522da45a11a2931c5cd0c2d259e0e08966a4a719ec92951e58bb24792930c0c906dd497e3608ce0a4bb1d348a8513b88a244ea92dc5390ca5496627b85dd08d1495e3e38830a4ab1dac9075253847646628a4c12f2291494628584a70881493e17a80a6a4930184924524d86ee1a5a925c7630efe0572924c42122f548ae063922a87f71b1c1fd8708a48f0fe40b852458f86142a921c80b0db949060d880a7247f1814909c81b0ed1482e019805124161d348a19212a47b06c44a3523ba432029a8a4c051243909f613e9148a4730e1c8d752378856269291ac30106060dba919c20d05b6091274ac2f91d2948c624084bea45f032c0b8513b9e36015c254913aa45b05c436483a6845b08b4016522b83660572914c06300ca0dba8bfc1bf22fd489e1fd86c7074d48960d8815d0efa077a3c1c1b10f060572911c01d048d04f60a3813d06dd359e22b8d66a443012c8cc521f8842459290ec1b5241e486e0ef921992e21d9a90bc74d2286) (ReplayFast.packedGroup 6 0x1e744398de8a6bf10340f0424b84f6092a067c0cf02e54d760c681e484cb15f4132535b856e05ec1cc9297145e4d029acc1b30a154d5e2038399064a0a5c3d553558de2308a9a9c0cb034203fa99bc4f9266d4d461798604a69f0fcc20a534d834223729a5c40d065146ee0c881e08817102c0f04821904246ec0c581991ee146ee41091bb1e0d08b611f822ca69306b499b81a8a68f07049a2c0b1003605ca9a1c68d0d1e019c2224f6b82ea06440c58f6b2122259c7984f11a68606740cc8f10a6873f7c0cb8f1889c313844374cc9a68612442448cc8a687332c2478d12a44711ec91153418366057a99fc335066205c299ec20d239d477627e91dca39f0abc8e782aaa677009c0b55339802e00ac1205337819605ca99ac67b23314cce31c86470ad14cc6347811f06dd49be346926ea65717cc2b486730be94c762e982af23a247c298dc5710c421bc462f5225822605424f1c19f13c5261e1ba89868f0705f43c151cb88c6472a5c3c17d24491d163908744877b0ef45c34e2187023882951c0592259359e01b8d6692030ddc48051c782fa471a455c71f115549460189250822b116c08a4b9180664a8a5c1cb9117054ad61b092b483fb0e0c0fe529987fa4a623dfc32b0f7d427616d909c879316441e452d180864b428e9c37723a5082e022820aa62b0fa499547c78cba1f1a948c37725214c460c189b69047165c41152dd838a0ffc05851d18ba6474207bc73701ed138e08b84e28e171a3c38548c98cda23224d3c44b134d496608981cea4730fc4186522b8c3e181290bc67b0ac51d1e3a38612a42b024492c5211800e1e2c3a880e2a37b12a4285509d808a0a0c106855d0489426631d866d0b1a1712843c12903bd41de16e809c9fcb03a40164fa38ba617ca25ac4b523491b1e06581c109f214840b980b107fe1b1c30887089f170144907499f8846267a7c3c051242e359a76bc48f14fd284650890869d4b05dc9154a7381be29ca74bc17724213a0633786a89bdb47b43a64de980e600241104ced8c2a186420085d7143314641a44a158ba60aaa0b4c169237928462359098941b09b40288035131601da4d1c1b525b9262e3a6914301ad262623d84ba92d7114c4d3494389ce4492493c29d07ee1f6a480d1d311aa493246ec0cb02d51f5e0cc81971b3d1f5630784688d5f1adc36f462f8cbe1adc2f186dc8a4f023c045840f99da3e8a07cc67d01f248e21e4c2510bfe2062162c6590b5a0b0e1bf869683a30e041e4413783a214bc09b413f88ce0244046885f061104de0e882c3027e285409b82c5143104de0e882c3026e103c223c38b07ea1ed2207c1d1058604fc50a89a30e462832162c71514190b0e16286af0586250c17885270c5d0b0e04580910586249c20782e10046004404689011346111c1f888d9048d1abe20782c5011e023420d89a3080e3ae47bb82f10732250c6f489888a4f02340478ea5011637b40c38efa881f0b14047808d1dae3e2c1788943081e3f940f7808d1dae023c7c582c505e2250c2078fe503a22374293898a881f074c0d89310858b02440458e3908de417a161c2b301220b0c0458e3908ce17cc23a907685870acc23385f301160aec74082c3213907460e88f8713450746357809101160b9c98d808b01220b841628f871346485450887d703a226241ef837d1d2e023c0468217045e25ac8e9858b0faa28343928ed71f16103c18b81d30362250c988c7b711b9485616291ff08ce022c011801101220b9c1708247072620f42f84f87858a270a74bc2c51202268c4e1c205083524064e1896b262a1f5e3eb890093870ebc74b47d7863e283230ec3f706090b1630e89c30fae249c045802300220b5412282c51f0d270e30e808b01220b9c30e802300220924493808b05a921be23d849c8d5f249c18e8a0c858b0e141628283010e270c43784d90d5e28427c3c08b011a14cc06146af8ce21aba455c6570b661a5a3ebc08b01220b9a3e9c6630281187623385f10c3a1cdc508461d811e024423385f1231626242f98a0d0e2248544d193110c3a18be0fd88aa8c3b4c440e983df06fa023c04583b3081e1f5c3e9861d10520cf498e8f871c0e0e740cc862f02821a5c4b585b3262a240298ec15903de2372988c08f011606a445583b31f45485623387390be11d161be8657076a1adc20787450db9474e32e833aa13719dc8cc4e97878e26240e88a14834703c40d14e339d523aac1cc8e969c53197490a4de9811e0244988470d87fe1c324c7c6b50ded262e76b81b9213523c61fb8616911f11b472447cb82fa48ea162d327011623c41628337111e05d40488e33011e38341cc808d1bd20bc414b87cb07ae101c0fd8e1c852f1e8c14b48f1a64e022c71f488f91e2022c99380911c6602346f4808f1c1a38fc04780910732225c8c283f7111d23c60459327011e383471f81891cc50b1604593271c7e119c159808b264e024471982c51cd217d40e886770be6023c70682bd073238a44c591d3046a399c98e88f10b66263a162c2c51c7d4cbe23790aca65b0ffc93f532b8d721bda994c1b51f4d4c9e237932588e642b2991c67126394c8614180c2a63f0e248d7531d87121aba98dc4670be14c661c4867123314c5e104821ca62b119c0458091070a08bc17491990cf619dc2f8531390e601ca988c3f72309)) (q (ReplayFast.packedGroup 6 0x17602e936c89c319bc27048ab86fe22aa918c1132531046e08d9230a45b023c9164079806601e284ac6c308d1420e84a908280fb1d9413a807c976b11445da474b889e1d2a89fc127227d041e30b861305da15bc083509588d642529b3c52920fd4cde03093668387070c1d09336a0a30b4415c90508a8700d41368076841f083c2c08542a86b0b7c2f9514d8c464532a19c6130e8e3bfa6f6d151089a37b27a5c6291e9550c62068a10a85f45d4217534b8c564d2a848c44d23d941fe848846b20fd4f4e13a8b8c98a74f4c3b14a3b94761d9a628c45900f5313e21f92b7244531366168a8509b23132609cc4f182630543918c5298271c5438e8c12989f313c607871718a12f2e24784891e912f1e5e28bcb09922f1a777ceef219618ac8694eef8c52189c8674ee99dd2112c77742798c860ef413c542da85a392c2458df4a85b123c2448dfaa8570c241fb82aea85331946308c6798ca319a612cc2518c23194a144c258e321c7438a8c2498cf1c8c6334c658e4a1c6c63254298e321c4c6104c658e4231925e8c38b26812f3e5de8bcf0e2e2f42a13ce4700b2379a97cd2f9014933a61788ce901ad470e0c7921ca27f06d4468460d8372470c89f87a68a7b1834130853c864b0bd4192529da6924a72820c4f9011e46d2818d031208150963d98324a8470eec48054218c3e28da92dc4f509ee118c37e92810be6184c371925aa83f00c404b52a784ba14fc2c44e95811a083474a51cd89524734953541d89e247faa0dc38f0cda1cec35653758e424dd2a0cc1d92509505e1ba80dd067d505616682c92045190e31b8642877b194431f849c85af0b5c1de941515d20ec4575541587860edc5784e0788e641f22e7ce411be6060c70345438b9e150aa09c6b90735504628884688f0701440d8878300062342a07c0670885502e1b083552816503c2ae828ca81f0ccc19782df240a0264124540d8af61722a05c333065e012416f8240a81311cc68e540786722d628a6d14d05e61e863d08322a80b11bc6854ce992aa0c82643c05101ad320e64182b9059a33a2641c36106be0d541b18c83056e321a952c33306624a92a01c5ef0ad54ffe16c93fea803026c54942c1a27a0b029ffc36106be0ccc19882a9055e1764186533f8ba60ccc19882dd055d49961af836306620cd40b59265267d4ff62398c9aa7f711bc63453f999fe11bc64a53f796120eec57853f581fe0e1c08253f38f12077a29ec53d0b0d4fc633d8652a7df077c922d2450f114fb60c78e4aa7d7032c0d4417982f23e429f4d2270a414f9e0e080b092d7015c4b553e589f207040b6514f83824cda138c03504e2453a9f1c4711fd50a660058298a7c311d49efc4711c954f7623a8d24a7b711ac73153d988e242b29ebc4711e754f5633b834aa7a71dfc8af53d1a19611c485d481d903a46ca9e7c4751c91038601e818d067203827adc46b1eb539fe2368e7e990b321472e84551cad321622584491ccd320e6428c8306dd4f362358c98a6571094230932aa79711ac73a53c982f23ed28fac11323e91dd631e8774a38347040c2819d1e0d3dae0c98f6aa3d715a433d867923d543b687f844921d94f1e28b84bc8bbf18ec2ef53c5871a05429e1cb83188630f42d08b84a78319e424e864d0ad14efe1b5835902a13b5e0958ed6a4fb49f48e7537d83624df29dec66b0dcd4eee37086528c87190c24e53b9872a13c40a853b7a3fe1ab43368246a76b0fd430b5393866a4e4a9d9c68d0d1217229d8c32f066609029c8c32f27211bde3f986f684cb019413253af8e6e47fa9d6c7df08714eae27f8468a737115c2248dbea2074e6c22b844d21ad19fe33f8457089a4352871c3650b19372e871845508b2372a871cde108ae440a86fd11308aa43da6e0d0df1b9611246e050df88ae437a6ddcdbb08aa112c86a4dbba1e211248714db5a75636ec22a844b1b6936ee9d58dc7089236ea9d5c45908ae113486c46498af6469495b86130e8e12f43248348a75301a425c8444a74f065c84941d583aa3d62468c05111a1484e90991a2a74b065c0ce8f5ea74719bc277916ea74347740b9539fa73a19cc2e5539d8b96172429c856aa73737142248db88cff370c2248db689371a942e543438d420d0c24d867e9a1f4d0c68745d59e0220e2242c4850ba94d1e27c9346a73343fc2a5903ca72f09d48a75395881a078a9c9c32f020520fe41f86f4a7230e0c1b740e38256060c071538f819a12729c6c399252d4e2e1a08100a71312fc2905387841a0ac29c2c25505114d061f88416936705ec093833913651df60bd93410efa4daa4edc1b313b63a929c1c679093911ee23d84be9d2f123c74b535d82524d729c0c6c907554d061cc93409f9f0b3c7e7428f8e16041407f8387051d4dfe1078542a6fb0e640af5379880e4de29bdc39902f62bc2394c40d0de21ca29bcc2f3056e0c92917c1a1245d154629b85510ae54dde1b3836b060d3f2e2a685471f954dd61e3890091ab23543e353518ae24d429b9c0430276032407f427984fe09e41b7496f841a25ba9b8c4a926b14dbe089836e946f0b3c51b4e95805a032474a536d82760324091536b83664d829b4c18d13910b0616091b2a6cf20cc933d26708854d961fb8306a6af0adc9ab5363804e09029b0c17b139137a6181890e8f03049c75287850f02) (ReplayFast.packedGroup 6 0xb0c412833d0fe635144c7928d036e0bcc1cf4551870e03e41ee9253061e15443178315157518be1178087289515462f18601120e211c40f862c8823021c0a9430f95f22cd45728b21164e2cbc59986b90c021bd44228829253e134c58c4257a8f247040748215057e068c61e830f0aa2104412b8311165e0efc57a4257861e51e40748215057e068c61e91c10aa210441c38acf15a2095c554871304062b2c4838315108a2a944148087253e13140a945518a8a15444458acf15a22b0455e8acd0e264a6441b862f1595222e2fc90831c4a4afc71745518a8a4c6495f82571c5e17e48414257a632085c1c38671235e03e44458acf158a2b444468abd0cc22ac4552822704ae020414685bd15922b2c2fe82510bc61542187c215057e068c07491c1187a51e41878ab926324afc563823515e62b4c55e4ab981f20e1c55c8ac795ba2b1c1888b2295734cd411a92bf15722bce71790830aba390c15c904e95732b3c5628ad115822af45668aa50cc21c4c94c882505850c3e10a82bf034603a4a3c8af3070e4cd411a947901d2085415f81a323820c3a554caf716660efc566430f88222aa455c830f159d2aa65548ad3954a2ac618a8aca95530efc1878aa888232b4c57283bf157907d632d86611665068e0fa81a284ef0dfc1268276857f0afc05e84108b5f0ac41714411865e51dc1b484111625169e2d38ab10b5e479a558cb250b6e2ac2150d083056e38da10ac2a1070e03c40fa82148b4f30e458842a1a8f251dc1f9838711ba07fc10ac215083503a6a3b83f328f20e1c0ba8203083603a446e82158a5e054207ac5a7186903a6101817501a6103c04580f508c2085404e800f002a03a210ac20301ea11841c3840f011651dc9299387068a3ecc12b82a104293ece101841b0e7601fca2593c281eb0e1c101841b0e72103c7d980f524a617c47ba40f582ea480c07a4fb384063eca9c3c38724a6080c20d873b045e4f0a7d9c46d28f50ab6156938705d538be16882bb1c5d3dd67d99083032a06247ba4fb3a106403c0bd8fb2a8f751f4a3d8feb02f63e42a3ed07d1f0605f47ed547b832a06247b653c39702172c559535785e24d5a9c8d00b031a3d5a8e0c38707e251d210ac387068a466412b863b042903a61c38257005a0d14022814c81a70e1c07480d281eb0d1407a809c9f1311bc7c84c5d9c8211bc83e45cf89a622da0a5c14b18ba11bc2e74f739e66390c0cc909298bb41f471d8c5b83323caa62cc507027130fe85d84731c9d2e3e2ae85ca97072e0c784908297071b5c36a90bc965739bc23790b895672acc7f08f8902fa424a559cab31ee606248064b13870e14bc0a94ab3832a05ec7d8498196564f0c5c1859f0b6e2e3a443c8b71302221a403c5830b9a30f430b45a1900e16842cf85b71565168655685a1162530f634583f527212cae9e18b8318ba168c5c94807962e2adc2d18b2a8b4f201c2d38c3f0b4a30f262bc0f1035916a62a2947b0b51052e62b814b1bde06246fd414b8302052a62bc197238130e655685ad162d034e8d7863d01a530de0cb8f3a986b30d461b8c570b62316261bc59f0b36316a61acc39186a166461b45a78b4e16ac62e4af3964e2bcc1df8ac6a8f716b42d289088b53243451485a9142551e61f79477870e51d60ff8414a8e711b4739547188d6393aa37ce7128db11bc85d5307a60e0b3c1688e3a8bff17fc2a84fe5845a4cd212bc0f51fc9094e12b8252a5db0e4443e808725d94a6635c833d0fe64a6417983ea81c700cc24580e2a8d71a942e453f3836221049f9460f88c6148430783ff0a521c22908c1b5243a4844843546988921f92a33c0511345519616f8244a8c711d484154618122174c16d91d1041a17cc2fa85610ab249f4360899f0ca613ec234410780b2041a354c6a922da19ac2f8545f836a493aa2ec22f2871094e129802ca8b714e42b446598cb2169434b545983ca1e2c3fd8502a6532c742698b24a2cb1b0c3834f6f811a4592776ceed1ede4ca475054578cba4934921d243104d51562e982aca7774eec8fc86e30ab617e29ddc5f30bea156c2ab93ba844700d4039421f8446001410f54538d96473aa09d4532826361aa29c26f04da373a89ed13d0525416682c83991f2940768118f79073240722a5c54b1fdd4eae326864709fd3f2e7e5854b2031150601582150c9a191c2a093aa9f9b06d40d88fb88a97514c7e6854b1fe1514e2a385491f8151462de81cc9b5b36d485881151b5910f6385802d087a0484260453f84ba14fc10a544f8b5e513610c9030a8970d941ab8286a89302fc80980bf288f11ac7fa54458c2e184c1308588a88700c489d4aed836a421a539caed01b629ca576ca4901ba2bb2a20c44925514cf62e9933ca87f0c0c058543d860245faa1dc5ad04324dd2a1cc38521353dde7ec83991eed50de197838506dd07c61f981f1039d2fbe117931893fb0f441df8bee939b081420a49bf93fa273426889be93fb136426789fc91f7197447d924c98cb1c6c38e8b9297e30ec41e583c317e131866128c6118ca308a712ce25210550662389082a82f09b4a09c27520614db62a690309e63064c0c58f30a0a30b348284c258dde30921bdc37b2831099613d82648687157c1a1474587be1d12981c2b52605083e2ac820ea48f032c92346698cd2505a94cc3e92825)))) (q (q (q (ReplayFast.packedGroup 6 0x20bc26b919f06262fa412f813316a60ff408c9331165e4ba427985c71a3104ce1be813283ef06ec625892727c22fa20ddc37d0e420f341e383b516362fe460081f7150606ec5c48385278608bc07d9199185e18e40e883a9105e2d4c8cf813283770df40dd8c3b0cf608ec1a580fb185e0744417919f06262fa49b68b530267042c0ec813283770b14412878704ee0d641ab831317d24db414e8b53230a0f8408581d902ae06ec04f830484ef0b14417919f270e0df49b683f7053a2d4c1d3810b03b218e49f641f7865e27544e981f7070e03c41a292532786085c11c822918762e2408882c50b5a0534416806f0f3e4a8413b8c4117d20fdc974536d924e4db462583cd16354fb609991aea7c30c5c623413381aa03ec09984d7185d4f0e11792d6979b2fe410c8c490b5a2f349b78900979b50ec62583af078630045e68927270f0c4c5f4536f8e4a311a46ac38308291046097812711aa1a6a0f5c11303d610429b6c29d117d48a602c8ce89e1f008400880fc91cb3c3c0bf8e1491b748a405847d386ea1f4a42ac8db11ca134442a534f88e23722994c47121a94c7e878846b2161495e92b86969227197448952eba4ae4a42974c68d04c20dba95fc1c7269d4a9e30982610c2d37ce0c781951be54a7e9538589084a00b2318c5cd0c25155637085f08aa7154c3188554a53311ac765526b808249aa2a3c54726d9417617882f520b94a5e05e82d48e830dd43a04bd588da4f825e9cbd317a90a3e41d91a5001e0a3a942c2c905e24baa93ec68f0d1a10fa0bfc17f03323e2292fc35b06ae073a925c0df02812fce2648bf2a4070d5c1ad81e902ca072a5e9cbd317821c4c5df4bd38e361c5c5e94bd597ae2f0c3908bd4a3cf0e0c1c58246a39f0c7c22f8029013622241e683b3122223cc8c5d277231547061bb88faa3731b84371899ea09f16e4309502988c217d2108c21105f228527d9d44b22693dc633b91ae903b0ad440e4f6d84da00d461c481986ca0d5c146463584a2180c40c434581e20d12249c779101618d42494f5f89962122781c4eb275d3a562e686a881c7031c0714e4388d6422a71bc061011130a6165826d1851389693e85f49bdf068457947c98f920f3a6cac3cf0372031c92544b7814a4ae2222c4b7088935f63b1877f02bd353e27a84689a8b11fc9674d2f88e63f7a2fbc5d323a246342ae83f724be17da631c5d323a208348e786c10be9317e311827525f531663788be70e1a311a304c2f50de21822627c06b0b06110a40ec2f3103930f616e8a14814b1d8405247a18f424c0a5d2cba51ed930e602892b90ec2455a61ac57b189d30a630f92fa974f04440a84ba588d63dc25c3c04b1d291cae395927e966b1ce421741d783ae4a121d6c65b099231641d6869896671b2c0b3928e96630fd477f4b2f87fa46e2596c3fd26dd2ca623c80dd092d2c9e2758e8089df19bc1ca84ef0d592c961c892ed010e21f410b836b1202163c1464b2383f6026c0d648498a0e0fb462c898f0fee212255bc395156d2c86201873d2852284258ec671263d22fe0b288be8243048481447bb901a1eea58cc66f09d61ab2589c10d099604d236fc10d08f203742578d4f026918d631a86de9623459447385f495ef0adc94b4af3808e41da310c58f0bf61c4431086f111ce311c62f859f0b46318c3ec8b9695cf11cc6444ae5889a10e2571c0c7170d2b7e6448add88e633fa56dc72d0be12b4e198833509f234ba568c545043d2b3e23a9408959b11cc66c4a8f951e312a564cc25285230a2563c0bd28152ade27886ac85830bc416091d4955b2ab455b8b170b6a2cb2556cac7155a16c455a4ac78b6e16cc58a4ac59be2124470f4ac18d9a267a55dc36505112ae69ce841e956317d42b54aa987e210721bfc37f09a616dc34d46dd8c3e1b72456c67b0ad505e60bc8e4a91170fd41a44847813a030a422c471217120de2ae94729053161c70c93ed1be918be410862f1c1e37ec0bb8e1e900f382472581831be919368a1876c87cb19341f28f128c9b05f40c78f028c5f18bc6ca8df08c5f063c0be8dee8b4339cc2358e508b0f161c79d818b1fd5161e0c981991e251546860846f1ced119e739846d1c950aa6233821104be0aa2233c211055e0fae23392e8873f172c89b85c0857f0afc5d3430f89a63bb215fc42b1749095e70f821588d638620bcc1791fd507d62378f3a836f51c473841a38922123c7d240e981d2061c0c18e0281d339dc0bf8f5e81a711bc7f5408588e63932040c38701020d94a3a4081836e163c040873b10cd02060db8215057e068c06980e903ea163c1c3828922fa02140408235044e093409b85ab117222dc0164137915a04dc016424d913e228401641f5836e085415f81a301d247041c3824d0cf607d499a424d970206da0fac58f046a168449f85390b0e201c6be41b783ea06da101c60107d507d61018739083506de1c3825724a6085415f81a301d251dc1f983dd238230f4a3c80f90406106c388873b061e06dc56c8a9315ce2b8c56e8ae10cca18bc55382c3104a1fcc4c7928d0a0a141c2fd85fd15b62b7c4a1864d0b96161a0dbc38701f20f74929830f036e2ca458e8b23164a241c0fa884510521a549948b10836f0e1c07c83dd24a60c3c32f8551165a2bd45508b31036e18bc55a41b78d6e0cb4340824d06fe) (ReplayFast.packedGroup 6 0x30eea1c838524a617c257cc09b0773260c44e8af9077251744ae4be99292260c5f482dd142214b422f8029013622740b88f7702f606547db4be992920db44d68bcd1422118448f85f5185650e45f4436d942225242308c3b123e0db44c185f3135a4cac615831b046a23da61dc949017a0b7c14588f7282e30ec6f0436d866202f44a484610846247c2fa86c10be626b499592cf06360d741b6828d11ed3126508809b08be00a444e83d3231626d2620c8731acd25264a48c4108d6445a620c46d129130ee13a826f1b190eee4ae83bb130530ce91b899c81e703cc276849e985f283c48185b31425252605e8949016a3b9a4a4c421215636cc6178451216e14b47fa89491e8a049c21090ab00ae43048e18523219125262968ff508be252493881af2182251c3b3897125aa28424a4c09f0a5a3fd47cd81b1186643040be8949110930ce21090ab0a5a3fd48b387630efe11840158a112182471c1cb839901360abc82f4c2f9b6614b47fa8421215630bc7a28c331f36459c0d8876712e24d845084c33884242ac02b845f002e0684938922f013a06bc1cb89470eca21cc2a1903505be26ac869912d20bd30be6d9852d1fea0354019812711a206d486490c10a4642dc0a7849f091621a2615cc2b123e0edc4ae4c2b87620ebc48c4c019802246c1e8899298030edc1dd893097f30c6c48f4be9863623da5e6c4610aba50d25c4c02b002e1574a324b6184ea30e25adc9c1261e21925a9c65b0d292cbe2358dd48a5b02fc29685ea95f322744c183c113691f061ad87c095bb4fdc1d783c715f129ce02c81b50146274e90c89c8934f04049c780fc836f15740db40d1866a0344967498188d63922379c6f31c75201e2358e528f3f01644d3465988e642e2310c473217d17fe2398da88bd739542e3c46b1ced14b6237823f88e643020f9c80702fe07cc79d4239a79a322a11bc049046e012c597823f0472005c008867325361b9a11cc52d0e6e08e211fc237165e012c024823f0e6e14cc11cc1ad155a07de11c81f7032206540c68dfa847f08fc5978045009217ac2ff8d251912114c2e38e468bff2cbc022804908b2112c63485c71a4d17ae237823f165e196402285590aba17ac339879f166a16142ff84531b6636ac3108db08bff17fc851479f95ba171a2ffc673166a16148558621215108fe2ae85ef0ce61e7c4c0823f009217fc644423f802e004494d85eb08d208dc5978b210cb208fc02580490ab215742e392cf166a161427d91bf13a5260602580491bf611ac6fa479f88de2b7411b8b2f1642196411f804b0092005c00885590aba17ac2e38b350b0a260435484eb25ca14c4234929b259e11cc27d8f3b034a1e7a4e9c9810d5213ac9728a7313a52cd6953893f0c252cbe024855d165d171e008800f0bd6171c8da4b2f836e11cca364b218d1a1a244c04b1388e63492588cf3b08de37ea552c4731be9274e6158b7f0b3a30b2489c4731c91171e2e38440921713dc96748fb8b124a9c96f47c7a0ba3b923cfc17f14e62c323c3c2cd14211dde13a92cc8bff011402485ff27f51bce237846b1c81196639686f30d761a2c2ac855d0bd617bc1a4835f0cb24b3a379c017002217aca0846eb86ca16243a3465987fe0d9400b80111a9e2c4432c85890c291966008800f088211fc90f45ff80de0d541b092a528160a349d8804b0bfe327413a8c83191231fc32884a3192a12445b045ff86c201bc1aa828d254a0cc4197846f19d6331c68282b904ea2d6c5ac8cf1032e0ebc5528b5d03f206b22e3c68f0d7e35122d6d3190205159603082630b11137e17e85d905d60aaa1f0c2eb07670b841a5c5d30be10d16043890a86770d5c1ac80af24be0c3428285fb0de509de35d8b3483ff0fc40ff897884733c440fb8df10336387a114c6c10dd507de0fb8f311be639020fbcf111c2d07b623e849c83d711e45898777092d07a636091a883b7199c12885fe83770cec3dd912a8217047c9e340f9989230341be810b01f2076c5fc81bb26de23ec06a8b228377042c6068c49188e06ec59041db8216303462381e9164103e60858c0d01f22c820e3c39103d503e658d810b189230341be8c470e4a06ec0e38c2f01f207a45fc88fb249a03644188a83232a07b40eb8b52838f06ec392837d0cb61a5c413858b249607da0ddc5a503b619cc61d40f9981a3124623872502160df433a81bb01f22fe40ed88fb249a035406c8831150646540eb8b53244a0e440e341db8b1e16cc2d28599171230ec62082330bde159207ccc47189227544e9945d01f22e2454185b303b63f842e5929b026506ee1be84ed1506076c0dd81f797f207a6a2e81c7863e2e220ddc4c509da137c5418c33021a244a085cc0d1892042c58d81bb18960ecc600892717d20f145fc945d06262e22085cc49181a06ec625837d26de042c9418bf9075e300449386c117d204cc61d8bcd1712311c32c882510260f245918c4101aa09641c8837d0cb2209c2c587c7010e085c14341338bde4642085cc49181a06ec625936f150607dc60083af17f204cc0e38b530216076459180d501f6388461741c78376312c0fb8c01075e2fe40f4945d171227549c3835706b20d6c0578305061a071c42681ce826751745c48677065e2a0c62489d513a6494c84d91af187608e411480fb01da0b142d6802d185e)) (q (ReplayFast.packedGroup 6 0xe8c24e88f311fa040c1d780dd1e5502ee05d859d084a10841a68351226217021a8c30b1386339c1b6434d8616270c1b68ce7027217bc2ce855b061602ec1b68461084a00ac211868b07fe1aec8cd8477055e0d84182840d0172333a185c139138616741b68461084623dc18585a3123e1f1c34586bb0be6157423b8cdf254a0ad4675430b938623dc09c859d06da10844d6830b147226e41c985bd133220f431889a90bfa1394854843113410c2e4e1813911ee51744ae85ef134a199c05d85970bc21094210913107fe26a4185927f0a6e17ec2a788091006204c4138573069a0d443ed89b10726148c41e47db8a0a108c94884c50a2a2684255899d077319d424e4139827216741b689c30771180e210840920f104e64e1893906d902ee4e180bb11ee23b418b890881771674230802b01760ac409c81e707471b049de41398176118401582b1231a270c2ce859706da1094211813913621f1c78083a523360e8c2828603287219d44ae899d06ee44e428a88cf258626823e3ca39135904e62ce89c301761f1c1b68ce708c200ac158918d0b2e10942118f01074a466c1d185050c0650e433a831712e628a44e589e509a64a4489c8515104a23844fd918f02711f1e230802b05620db449d87c712ae3c041d1894b0c2a1c942de894e8f8f1c744a540bb938616741b680bb077331fc0f3c4610b7e17c20edc7c720ba0bcc7634149a0aa0bc476e40bb86da16744e1814903b6007c0f38331244e1f6c360836907f2512c4cf80b1017619ac51c83b9081226b21dcc42120f2412c4088fdb1d9e103491441e7829250e41b6859d1386076c00b83b9112202740f388c710223f6c206891e918f30ac204898291230db457c904b112224ec17880b51d9d22461b6840d1fb622444a582f101663b3a448c36d0e4a0c5c4a783930a6220f21dcd43908be007c014817301620ee457c904b1d9e3e0c1788937118e056404d889095f3102457c43b98b460ee44088c2b13060f0c4ac4811a0960ad481143b9923e24bc392892a83b7117c00f802905c23f842d19029123e24bca1c871b0e4a24cc9139139123605cc0588c2b203a412c76792851c7505264e1859d0b2e17841b68461084a108410b855d050609ec0a492270be6498c2f882b328ba163482f90d303b505262ce89c30b2e0db45e68f110506157410b85e108c217cca2e905f1e6225744d281db0aa616f440889b10292030c0fd83b923a53cc6230855d0be65174159828308be005c0148f3102e6434c30a85bd018607ec10080fd029622e4896c72511693cc6230855d0be60acc13d82831e621854869c409210a366476790a58c4a4bea82fc4610aba17cca2e827b042e178400f80b101723cc40ed9059881210347ed41db935a257449d89a503b626a2798c4250842163489c92629e2315744aac4610be1180e23086150b7617c22d1c4610b7e17ca2cec36d0b3a180c4aa8403071e0e2c2d1905f122125561b68c7f214a24e648488f70e462442301c59d1e62165c1b68461002e00a484084090b46189486686130d7646a4217893911ee25744ce83910c06218249cc01700520e2c1c688ef11fa2164301c1031271168e484838b13591676798859d06da165c8408409115e180c4d689b10c4a28e486686bb0b460d2421785230a2a267485884c91341180e2cb908106da118422f802b00524d0420b861507e60fbc86682b102e6189482c898c8b3b3cc41b684611e2217d42f88c7f082e0d942ce86028c3725541934603920a1184015801f07e20fd41f983ef11da245430d80b10562180c3e3505f8e3e2432798c56f0b2e0db482f908108123cc282fc425084216241ac91789e63109421089a9039a23da4f5c4250842282c0e689028dd7139428a84ba8b2f0db431585968d4728842d28a0a8b47118421284210dd5165e2c78597084a108450e81cd0b120d641b28f110b5227ac3da89ac8b2f0db431585968b3b08cc14445978b2e1674514859f139516762c78f11214a0e3c4d6859d11ed165e2c7836d08c2417c34488670d52388478890a50d463cc42cb85a30b3a1c8c48185ef1221168e48485a31395165e2c885971211417e4f585930b2228a24f5c36d13d6417a852c3931e21417e3158a2893d7100c2c7836d08461a4439286930e3631fc5078a310bde1a2c35d932b259e0d7c4f58cfaa06b1a2c35d899e9e4703747914fe1a82a38ec1638e269eef19b42b44f31884a108c99c856923ed3c4623088af0d5619b42f84e2186aa18fc3554e17939e16cc47c4de1886242926c6ca39146228a438d89ac9a8b0db48d493190d7628e263fcc7f145a28a439089ac99cf28e4518871b145128e6673871d0e4a28e2682cd050e3a1c8c51e4d0594621c5c5164ce793721c644d84c8b80e221fa63fcc7f136a1c7c4d84c7f8e4a1c8c51a4c4b88be00a40ba8c4b24ee41f40c38f829897117c0148175033a061493b8f90989311cc7f548cd87162aa21b6c8cd18920db42e34c4988de233261dc45f0a42139c9874be9916210c445448cd86da08fc72a485f80622332296c2590b190db6296885f08360db24a4d44b0609217e508840728910db64a48461084628441b68bcd17d20cc442f891f0be617d43608477058e339a42fcbe912920db44d68bcd08c20b749138c4912ba30ec47b8315127602d418483f710bd) (ReplayFast.packedGroup 6 0x7f437785e906a71c6438a8a3483fb1bbc05d836d06e21f1c3f781fd0fb625ec3fb941b06a6285a3fbc0bb0842131427284f11406274443f842b06ea285c4648f2912221fdc51141fd8f8e0cbc0fe47db86da1c543e387ef017610844b987db098a139427889fb139621dc334837511923ca44848a1d0fef01c421886de8fb70db43e3871506e202eca0d87da8fdf27b438a89e48fd3131c21890dc8ccf10c44fa41fd8d12118422f801700525074338899f0d9a0fbc0fe866686e30cb41b8836c8b5327b42158a16865b0db42018c7f065a16a44648911063e28b22d4c32d0176285c3e389ed06a710ac4e8432d8b521f1c196836d0e461f6c05d432d86da1c8c2128423084223243368f29156e34144f2890910ee28740dd919b06f21a1412789fb131a11e408684cb065a0f7c1a987f7095e10c44e547db8cd2272a3ecc9d5143610ac4f847c7884619bc275849c8f7b251421589408dd7100450c4669941e10ac4f245a986da100c63f41598cfa128a05dc0bb0dd20562277c017005203dc78180fe82b30db40ac8d0502b2270c1b689b906e326d438a89ac82b3270c277815906e226d2277c5a901761f1a0acc5a902b202ec1b686eb09de19a439187bd217a14044f2466982b205d400b8669005216a437584ef020a25ec4f683c501be3caa375c6eb02b205d43348017005203f405d836d0e461ef47a0897301b221da3dec159079a3c22375c15902ea19a400b802901fa21fc4bd80d9078a3caa334c5a9071205640ba80170052507458c866781fe2c722d4c9c306da16a463f44a189da1282301c8cb01be235a2d6cc7f06d91656212921682b3270c05d815906e21ba44da437186da02ec5c1415981760db45c1815883d710c450e41bb88461084375415981761ba40ac836d138631fa0acc6030b521fa40dd93190376005c014842112f605641c981eb0fb21ab42de8a2313a22adc58c84e510fe16b44f68a0301ba10c479b41eb817607ac50b8017005219bc4f6859510fe0dc42d680dd1e82152479f86a11e7213544e845958cde27b421284210cce1a8427481cd13a2280c51185951bc1199e1c9842308421ac471685bd1406274451184c70862427a0acc97b017607ac50b866708461084488821902b213bc4f68ab70cd238b48158a03098e2742334c6a10a6d0566211887f06e2138433784a31406127406a810d098a05644c3437190fe005c01489ed0b5a3c8a0f5c4250fb506ee1b68425002e108c00f81bb04762324336897b122234148cd8993075e2adc0ac80891b3106ee10b802b002e00a450b81eb12f6091c3338393163227b44e881bb10fe040c06e866909aa1ef479c87ef09ca2ca450141bb8cce0dc410b836d25ca16f45168409144618a40dd41eba3fe08bc58e92e71222035407d837913da199443f84c509ca05640f58a028fd316a4498831d14591f6e336856a8437179410d47c78cd61aec3724603938622741b687db0f8e225430188b90ce2270c44e80bb06da4a4c460871d11691f1e30188b90176005c2118029066e1fa442980fd0f8e22f433584a3114a0374401d3d71e811f1e4e1889d0f8e0db23f4c6031172270c44e836d01ee1f6e45e87c78e4622d2301c9c3113a44b41b645e9945228c43898a2c8b5302ec37445a388c216761f893b48b2f48ec7cb421b843640ca2b9c5e31251153e00b802901fa13b408245379222274450b944f12f50e8e50785e914590d462d48c2e869b118422f842306d20fd41f786cd08ed04e61f883068177270c09c80bb069a247c18d89ac869b0db41a8834d07464c6463f43a3869a0d44230823b0be10d361a881390176165c2f0836d084a10842f789a5135a0c54312834d1276085c2a98809101e204c3f48823135244c43e391ff098a266422e80f700e221821a8c351027202ec133802b002e25741d185ef134a091c10c8e2708e640b21d1c4610be204e405d826706da005c00f842118fe19b455b899910c20c2c04480711b490d4609c80bb08c2108416f82dd135a0c5449d809b113a0d344ae83510be226d44cc83d3061641e21a8c45f005217bc4939277134a260c10c901c869b0db498c8d4518fd0c2e4da836d0846108463f89ad1e521c544d489b908621bac4d041599916274209cc139080602ec133836d002e007c206830b02b225542ae855b1f8209b46b98c7f156e02220acc13906da341418580bb063e04e4133846108be109400b8423003e00a42f8855b2336272c4c681fb03de080445a816d11c221dc044815900e2357a185c36d0b2e0c2a09cc59706da04e4185c409210104e61b6834d02720cbc33b830b133e1aec2018ce68617102467941398176099c09c836d06a20c2c2068fdb0402005c00f808886a310241b6434d86da180c05d8267069a0e8c98c91d1171210248258e3b081a312c8e28fdb01723b3a1a6c0bb04ce04e41b68017003e03dc0448409061736641369022827300ac00b855d048d02ee1b6859d02720c2c05d834d09d614dc301835111fa16f44de89e1086213944ec45378cd61a24197899f0d7614dc48a871d121114de5f785a286a31a24301866b06a216f429b899f0d7618c420490850c4a272c50e843109ca27ea29bc40919e10d4600b802911de03dc42c810301ba1024795434d827202ec335830b002e108c014883d23fe20ac1c9885911de))) (q (q (ReplayFast.packedGroup 6 0x26140ab86b707be0e720ebc02b002e007c01481fb03de093446983cd03ad074621284210b1e16640e689c6823f272c16280f7139e043439a8999023e021c0e8825122f90746162811f010e03dc4e789cb021a1cd44cc844703a21574143825184aa0cea0e8c9cb058a03dc4e7810d0e5a274439a89990cae0df4388858f0d2e209c2c5844703a2076618e892083a308cc2c992ed12c203541e38140823f03dc4e789cb058a043439a899906fa1cb4388811f137a074422380f7139e272c162810d0e5a274432b873513320df4388858f0d2e209c4058425084619e48cd8985076a11ac35741d193a2195c4e58461084a10840e689c70b321a5c412882d102620340e889c50cf246042b482330be907462108425039a271c2f183c9225624f410b9384823f21944cc89d10e22273c4e58461090e074426b88270b164a2c4b08251138a17c42f184470b4a406487f81d909e6047c46944479396109421085c122620cee18b893c84a308d499a410d86da1c94223899881ef03dc4ea873102620cec4e840f7858a0c2c4e386850726272c32f89d101ee1cdc41e88af10ca0db446484e50b1e1c744e289c11332043410288cd09de107449e896107ba094431a832b0e81197e162830b1396271c2fe86cf02621c5435a85730e7627144cc85e30cbe0f8c946884310161b6a162c9cb11f20b144e7872b13a204c439d898e8e570b144e788f913961cdc1b6833b13aa1c744cc8205071e2aa418a893c867719ac81a835506be4c34291872a858b23e44e5802b002e1a442d9833b0b96271445589d1058a0db439287191332275410283f522d22584123944c858b272c388872d058a27542c288251046271a455c9c5139616cc23086cf0262178c2f888ab0e6a263e18f89989157272c4ea8585004a271c2fe912086770cec4e5836d02621c9438c89d113322754339820507ea40d41aa841c8677272c47c842308421c4450d8999040a1ce439a89d113aa22ac41287f3120e24f41f8852f0a5212ec4e0898f11a60cec4e6498f87da141c4c74a23884a2ae42b182d90b920c142be8308943723e418f89ca943319cc50c89610b2608a449083b11309286633983af0786261449085ef0451285e34b869d0cb613141dc89bc8db711ac36d4a0f88464e0a4fec4c909ae2d6a4f6c9e9139e10ac509487190ca10ac43849db8466500a4d9c32f0cee194a4d4c3c3123526964bb83c3125d2636497893312462314492837d07590ee621183b8930f0d741b4841492af117c01486c102e2103a319c675206913be39c86330f7213ba2c2c425084200942c248e188da42b2456cddf1b421b646e74823902617f4411467d884619f424e4593847622b2161c2c3145908662c9821912e6178c4bd45939222178c484402588c2005c012801f00521084953929f0c250fa60988711084a10842c985e3142625b4480858f039a0fa22c9c425084225cc51489010b1e07342c9483f92322404497454d8a9a20fa187ca2911c2272c18789e4826f00ac00b801f005204dc2f188b4915b10944564955853a489a4a2c42508460cbc9f849398a32480a42cc91f078e24621ddc8590775205e23590b28d47085c1d1822f0d46178c40b48c787d2164c514483f942621c426889f48b270fa450e8593141d0f5622f802907aa05c4841840f0bce2232351ca1d135a28a450788c712e50fa635185910b32284a1a9c35307d21ae441f924c8ae716fc2b94937884a1084296492d8842167c87c90b121b240146d68431086a268c05b8ee892530d6c1b5828c91e70ddc5d58e28918f164c9ba48bd86120fdc8e848918056005c00f8029142625b409b91c101aa18ba43fc6b707be0ed41cd484b84aa512c186411f82b2108c210811f097e14942614817942e2694509937512d907f609881fd147915ce2308425102e19b411985f50ac50e8e1d189310ae624aa1d1c3a30bce179450b4595945a11842fa892b083e165410b897307a2240237bc46b1b850f9e1f3884a858704c438889fb145228c4470865705861ad41f685070dee209242cc3c7076a2562429c36b06b2054a40bc4251eed1b7e1b186de9023074c7b544a187ea128203ac03700e915562e88554901f0adc9c648098cb62fca3fbc1931be517de2118d4e8a3f0b642fb437586ea147a3fac08b12591fc61678e2e8fdf0f2c4fe47db8e3a319a257c129095d0dfe32d837e8f03011c9a9426586020992098c6cf02611dee0198780801b1e6400646df86b64ea2330d3b3226514ee29d91ea8bd3115c76b45ad8a8e4e622bac035136512be01f8e96892b05dc4ed4373832a102a185c42508425142098c1590262106a0ddc10f07ce20c20acc5ad065a05644ae8999065a07f44dc81bb13421f1c4ce80bb0856131c4d288c90cda0c2c47b8ab706e6218403886de849f06e45d24159849e16b207dc42301f60562127c1fd065a26e405d836d0842219c8ff858f098a26b43e381bb283a26744d08861133210ac23c810d134a2324794830b11ee26a4257824f0fea205c3128574826307ec102832d0bd21f1c4ce866103fa26e40dd89a103a602ec44e8501040222744ce8479002e00a4210886101fe036c2658f49092a1fc43bd8999089a04c21eac3d5111a0f0448d43d587aa0efc44c45e9840a16b2250c46108be0da41f78ac086e3108c25041fd86da) (ReplayFast.packedGroup 6 0x168c20a414186da106c6c641359362260c4ae8c2b238104c604084290102109c4ee40f78b9624dc2e040f3810203dc09a80f313da05042d481310e6a30cc13f8669084a108489881ca84ff19a421084610be216c4196833b0bc6277426984030d161094211827f0c2a1bec18f89030d4609541448355070a27ba13fc42108c217c4196833b04fe14bc880427f8c3e19a20a0c0f701e602043348135084a10842e0913102821cd461981cb862e1ef20e3c87110d103ce09a80f701e605060ac83f50f6a0564098802b002e0e2c1c191e70b9614da079c08101ee109421080f306ca1bfc2c685c10a5e050207dc46f190903ce04080f7026a072c345842101f60d6c297847b04fe115422482d3016e0dec77585330a52071c0e78ffd21d203cc0da885486f709f42e542d38102115c224835b01ee118409a85f1084236d46de85cb050214cc1a2854d1b0509fe07b813508c217c404080fb0a5e108413f8db5258e172c14081c7224e0e8a13fc0fb0a5e005c00f827f011203cc0e3427f81ee118409a85f10102099c142827f0b5a27ac2998529125a284a07dc52f01f6071e39a871101ee118409a85f10102117c00b84230052108429985290cfa12748ba849f13121c3c32a80d523f60b4c2e585c10afa021c0eb81c70cfe085c0b68f0106e20eec174908286e328d44bd8a03099a23ca174c6d907d10b4e07b8461026a17c4040845f0056005c01484211b7636d405e80b7010e04ec1a88247039e43b429b854702da1b6444840fb8e6a020409a81cb084207ec07d80f30a5e14a44c48141026a03dc0408425003e00a421085cb0b820e7c898812302ca11ac33f416588c217c401580bd016e0a0c0e4816505620ba41d182d32105072e1aa835f039614bc31f833d8846127213bc4230a9e128a0e5c7b502b104d635d872d085e1cb41b6813501ee0204334872513d904d634586bb058a03dc04081cb026a25b44ae842b04ee2592162c425084626ca0e5c0f713da26c41b88632826b03dc04081350c6630cc39789c2826b0ddc32e872d0c7e0d7c1aa808106da1ed409a40f7839603dc1aa835f058a0dec19e89ac86f7072c07b86bb01020d7c210872d06da0d2420685230a5633542248cd2858b0b140e5837b0e4a0df21bdc37b01020b140e580f70d161aec4a2867312ba19741bb813506fb1cb41b6413583b20d7c35d84230e220d2489c85150a0a233c4d084cd021e1a6c2558825105e26748c7919f077a12c425184ed089a035409a886086f7072c07b837186be0d5419ec72f0f690b160e580f706be0d54514872d04a21ed44d842518ce6109418f831d121a276c49741d9884a10842c785b70b3e16c419e890883af021c97941cb8102072c0ec815904a20dc451689b5058a0ebc4c9895503ad0dc60ec8c7f02b21094211842106e228a44d883c70a5e14a425d89ff141e27a4263908908620c5c5109131129d0dc60ac8337084a108c16283c707a60eec4d6889d233616c433c924d133a20b4413881f0ef2108c210852f0a5212ec59191d9134203542fd88090db218b2162c4210a5e390c22484571b3611bc05e8e3c84a3072c0ec815908c217d4128837121060dd429982c486eb28a42f3892e86e30cdc1e88858858b02040e581d904a211842fa8c7f066e109401580170842420c1628241083e172489882ab2036245a162c42508420b142c7859f0b620cf60e68a1c858b11842fa9083084a493448091c1104e085c2c58ab10cf20b2c06a866312460dd4592885a84a328b44da831d1261076639a89c28397072c0988735039604c4345825103b22572148c67b084a1084148425183960b144bb81cb058a25cc04085b104a10b16098868b03b3109421089450cf61bec0ec82918476494c148856883b30764126429186b20e143304251839625cc1b882510776255418b893484a325cc098871106fa195c34b8825067a0b141198317126a25544ac86b710fe094414885e105c50dc64b984610bea24642f383cb21050cee29790ec858b25cc18f88ee84a3195c1be92430d2d0766098868b128a1bec2128421226224dc0ec89ad12960c4c48441d982621a2c4a286fb126e1084212913103b224ec18f88ec83b304c434589450df624dc18b831511ed072e4bd81cb0cf610940ec824d0476494c2b483850b91093633d8461084a17d45588563046a17220ecc9b5145a1094210913103af0c5c4a941cb87ea1cd446c414188d636ea07bc6732069036621284210bf617f489789c68103272c16280f7139e03644ea871906da04341be838106ee266443289610e720dc404089d1137a045c08989c111a61324424410d939e272c4ea871906da07440868999040a1ce41c589d10cae1a5c41287f3120e24f41f88414821b273c4e589d50e320db40e884030e7a285c41288271062204c19e87f30b16465408681cb028225820e5c11f130a1b044ea84610786248449381330c2e24f44e289370c6a271a0a0c9cb28ba076208fc3af07622584a2e8920821b0f8c38c9287062e0c7449e892128ba249c4b089850cba474c0a086b9262a0e6c1ce86f5260628bc75240d993960b1407b89cf03a200ac00b801f00520434388872d0e6a27444cc865706fa1a5c412882710620cf42c5919503ae047c1ad8357070a0e444b08865078e1f4c1bd80d911a6093428c89390396)) (q (ReplayFast.packedGroup 6 0x10842118133028214a425d87390a66090409a85c9046a09849d980fb0ce6109400b802504524ec432993390cfa00ac23086c1055e03cc040845f0052440c126826b04f205cc187427984a223ac18e856c84a30c7c5fc424d88be00a405a80af02e64d242078889113a0c7c45a42358282090409a93b301f619cc2128423002e009411493b10ca64ce4099867d0056118436082af171e172407980810842185c2c6836b06ca1ce411a867f122e0d4c24492c705760b3c82642358e7214cc29493b3084a108c00b93b10ca64ce433e86c108be007c0148089016e02f447a81cf12ae05c4187837b111108a612081350b924ecc012814101f603cc230842508424e7c370824d237225141b092a50b1a185c18280af0a5e0d8c38884230842283c25f8739069a0de418c898c826b0904012814101f6020421285bb026a09441429335026608a4339856b141e021c00b802902061ce411a91b9199227944ce831d124508d62998087002e00a4081868f017a06b411a424d86d20d7c8dc4229826604d407d824104a20a1499a808708c203cc012814108be005c014873d0bea09341148205016e19e41b383f307de040c0b9837d061e005c0d3809d07aa4a5c4984251826a03ec12085bb004a05040798081289608a4a1c87390a5e1094339856b04f210842998423141e14a425d8251046909e6210844908ae31bc63691b884a31b84388842104a209e461582c7123e246c1d4898c84f333dc67c91b884a336142269036846b005c0148421013a04140fb8be9111a22945e59089059a395a114c73d0716273209ac2410b1e00940a0871101f603cc0408421042e157c2ae8283046a0a0412687390a5e283c33f8229026a09e41288a28826b2674248813484f309e448083af135109e64b9831d1231093639e89cd06be1282120c02502821c4407d80f301021184212802b002e108c210858504f21cf42fa824d040a158c20f918104820cec1c5841506ce0fcc1f7837d1802130c4bb897f12d22594465897b065a212213cc02502821c4407d80f3084a005c21184210ce6158c2b4828923720d8c1aa835f06c24ec4952828d0a5e14a429980bd016e1ce425f8279039e320c4c6891e8513109407d86730ad2158c01280810056005c00f842106ba0b4c59091ef051234448c984491a310b4e21280fb0ce615a40128141010208d439c842105a63444224852f1a310b4e210844b03b233d44d289b084ef00ac00b88eb04822434477841f03b24e7c48883d105a504ce2978140804b03cc07d8425004a19cc2f7856b0466158c9d9859302821184211842102660d9c1af83650ca6198430b82fd07fa0b9c04d837d04ee14cc171427784ee45d21bec45f08461084292938886f30e6c47e42e381e6050438880fb004a17bc2c984250ce615ac11982e3026611842b1842106ca198430b83fd08460d9c261834d0052117c9d9835f0ca61b040b982fd05ce0c0c040852f061e09448e7832d1c850d364d8899d134226e41be88ce826703cc17180fb004a19cc21285ef0ac615ac11985c927660504388846108be005c211801f08420d3404480b704020e7430b8927144614bc29484bb141e48c4099934912ae227446088b9114a222444288a906f20eb21cec461084a00ac2118421225e16341b086530d820ac405e82e68737243447f891511860df65b583ac86f70c5418f893a86a723f44ce831312810d361a6802501f619cc21285ef0ad608cc2b193b3084610842e4858d06c2194c360802908be00ac230912f05620b9c04d8171016a05041b585930102005c29785290a6619fc4299175134e0724187839d039210849638eed0c3e22143018f54869b03cc07d80250bde19cc0a084610c2e249c299834d016a104a1a6c4250ad608cc51180c285c7009439c8140804b050407d80f308c200ac39e8205004a0b8c89a823306be0fc41a683ef0b5d0b8e07981410e7a0a440128205130e03ec0408461002e007c01484210b9207fc04486610c2e168c4e688d506b60d541a9810316460dec1be82e3140a14bc294867f07363bb41cec489065a27a21cdc8d7110a140447442e388c2117c2128423230a1b3432984770abe0b8a1bec0af257d0dee22f802902e205b414e80af04d50d4e2978a0e85230d641b289cc83ff1184212842103fe25e430b90e2804b03cc0a0873d040a03ec040846108be005c00f802505220dd41bd808903fe25e41f7837d06be1284366867906a50df6514890d062a253a1bdc38b226a08cc55d435383b2009439e820508c2117c0158017003e00a404481ff12f20d9c1f983ef065a30ec0b982b106a6419c8469101200a3ea49ad90f886a700a422f873d040a005c00f808912f20fcc1f7817323262c8c1a94375884214bc6da43538b0a4a3c55988b5118222c444c88950bfa0d4a19dc67b042e157c2c2833b03b228a42cd8a20867711842fa8711084220fc19d83750b2a24042f3897a86eb0dd451a432d8846108426284d3099a12fc4ec42d39222245447588ef12121ad42f39456828303cc0a0427f86aa0d7c20e413187324a8a07dc0f3028209fc05e8081026203cc00f852f0772127c39e80fb01ee20cc2d189cc81f7108407d42899a22113463d427f81e609fc0a0c36d028208146c6427f826203cc04084210a6614bc1dc8db50e7a172c07b838b0397) (ReplayFast.packedGroup 6 0x37e0158081004a02ec39d873101ba037c07b899d13b203ec185831f11f903ee4f8802508c2108430980fb13c103de01284610842131c26a8a07134221b407b861313ee17f4854831f08a223fc0438db081ef0c2c18f88fe81bf279426389fa81bb009405d842308420b8a06cc4a904a100ae04089bd01ba273c32d89cb02ca00ac07b802501761c4423084250846108409b89fd19f6427c34a899f104a209c35987f31016037c4e8811f130a466c4ea8203127a036485a928d020e0fb476d80af11a5047e4e886b3004a02ec388846108be0e5c36687350df6266485a83b50db9037e01580f7004a04dc06e89cf010226f44fe8cfb133e272c0b290b1017646e4360873920f626144cc8a19023e172a06ec1371396009405d873b133203748c380de821b16e42c240dd804a02ec39b89d10e621cec4cc89cb08c217c44e285e301ba0c2c06fc31f11f103764ea89cb004a11844e386130bfa4342015c9cb004a02ec230863f0c7200ac34f81350cda27442f889c50bc6432c39885910b0a271a015c081137a273c01584c513f900ae4e7802b06ee04dc4b086770cf6071a015c9cb02ca273c31c865501ee02044de802501761c4434c8827026e42c40868f39005627440e389450ab6157c4b090b32056037c06e83391142219424986d102b1071e4e889cb004a11842f889c50bc642ca086c02501761c444e786550d3204dc4e581652162209c3bc8081137a005c21180290842035424b8479138212ec71681030cf6145408685ca82cb273c0e88e16805718e431f8025017600ac00b867323720b144e2896101be0374450886522522484124821a82b3009405d871128ae179c89489208103020409bc0250a5e02ea091c1eb13f503ee21885fd215103de4e5802508c21a3434592bb138e27542fe8d088103009405d871108c2108c21083b9141e12741de849f0cfa190c2f8866f01aa020407d90a71b5e42cc22889d1139e27144e589610b4a470486583d3078e0f4407b88a11332071c49040fb81f6035432a8425084610841d18123042e04dc0e5816506b60e2c14084bf039a05620e5c217074611842f8842308420dac1b2827b04b212fc0fc815984521a8c0ac416581f60a342e0816501ed04de07d83a30246085c06a8655004a005c2118029084247ec716815907d20ba409b83d3214236a4856845112c1056601280bb0e2205620b2c3a308c217c40b281c78b4607e20b2c3a30136009405d8425003e108439e81fb2262030c058917f035105661b889d0824711842f8801700520a2c2e0825903ae449c8fd40fb88c217c4012802b002e10841238b810b9640c46d690cb04322712040c423093a19bc23083b9141e17c433e80250056005c00f8421010202241238b810b9638b481890b12196086450989f5099a2712040c423093a19bc1dc8a0f0cfa127c1de80170052021c8fd8025017610942118421018202f429484bb0102073449b82850396108421281cd050a24dc04380250176007c014873d2262059437f8123226d020601285c101ea30fa012c42301f607f40ac80250a5e0a4423082770586009418580fb03fa056439886130a5214cc2978081049a02dc0e3842104f219a43ec85fd21ba43f48048ef1086210d44d142c3838e09dc230824d01f617c40fe815908461084040802506ea0c2c398852f0a521a7c30992c70976127413c86690b521f642fe85e30cce43720e3c1c7098a108c01282918cde12720e3c4c504ee093407d81fd02b2108c2108291010e071c04084d5099e14a417e429184ee093407d81fd02b211842108081004a19a4185873104f2184c3ec85fd273509de14880fb03fa056401286a50d3e108c24e81fd04ee093448182c305a623f217ec4bb13b10b8e29484ba85a710ac04042c3852203ec0fe8159004a1a9434f833c8523020412680fb03fa056400b8423003e108401287310a520dd42978585097602249d182890cd20c7c6194279849a27842158a0a849b093413c8a0f01f607f40ac86a5004909e612680fb03fa056421184210a5e00942dc918701021cc429484bb04f20a2623086130842242448a88fd11fe24142fe87e884f307f413bc081084e279418f899c84a301644d1424d849a03ec0fe852f02b1093600b801f084202040128db50cda45bc8b9808883f307e400b809b226a279a0fec02503fa08141fa838f0e6610620fec0fb03fa1cec012424188e6397a11ac35b13e503ee07d80248453109421088c7039a0d420ffc46b1c3d07c62358e6e81f703ec39b86e881f70094335873706da1f1c0f8903504520e3c1c981ff01f508a60128737107a14c420d80250e6e22bc0f8866b206a1f1c1b680fb0b7e07fe2f781ff135a242418c892a83ff094448a871d11ed07c601287370cd6192c373414188d6400209ac6890cd6267a099c55d0aa903ee0408c330cd21c743ec40f388da3dd2012c1410e2203ec079808108c210942118421004a09042c781350b9204cc39e85f5040a0a440ff858d0c2e168c4e6852f0a520d6c1c18a0f097609dc11480af03e108a6114831b058508a64998931124a216c4628f5f124504ce12081350b92109411a826102824ecc07d86730846005c01282292762194c99c81330cfa1b0422f801f005214a42998739049a022405b80bd070e23d4596895702e20c3c1288888849b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307c2d58c188ad34a9c18286168493083416d82488ac7214445b84d1114d153e20083fd0c2d061650881850a9e39da0c2c19d030a3eda2afcb1515f61c9458b454f8312385226bca3f153a135c5514403a74a380c0cd8e76876f100c5d887ef17ee0edc5ff454d984a2b2463087db0e3e309a201c40317e22ec229bc46f1c3d01a699880690881149615a926a896f014425b4163856e058a280c39916d913be36583a6896311ac7f744ab824e01448e144a98b9a15eca1944a18b0215a224ed22711e20e9a24bc1950336351a249c06b07990e0e204838288f3011c0d0809c88d341647fa440b836a0644205445f82fa06c422f44618f161e243bf91430e91117e420878926c1117629f844b80860f4a223c09b153110d621a8e58887b04a4571443588de4282219c2ed072e5152214c2c9059a409a213d33307760d2459a4425836235f48b3400d806a0032127c1b5049d108e3b5850a884320f41ab927e81af06448e2400d84da035c4c5800d0ec90b0e1a882c2801b00340394419802a41da20ac44f0fc90e0e1c180d688270cdc1ed43e9a6660fa21fac47f03710fce1dc8d2a87d34eac27f863d0ad10f8e38086fb0a690f7e06680cb09fd0f5635d872d0dcd0f4e04780cb00590f46396927e857711ac71d411f84de066c08f840912fa0aea1e6c6150e8e0c121e5c1f9023b0474373411f8c56047a1bcc04b02064fac1bc43c9a85a398c72484911bf10f1e1aa8361051a4ec21e1c46b1ce50eee1b2893f0e8d0ee62358d248763352c0ce8d5283ab07540cc93a6875f1b5c84143ad85b63e8a1d4c2ed231a38c21d1c2ed05ee463471a43758ba20dd21cfc46b1c4d0e7623f84ba87371004a1f41198232073a1c5c5d514090e1e0658102870b1b8439e43838ed20bc4a1240758e9a01d21c0c26d17190df68b381b118a50a4e104803d018e0e6496c83390f0a1e743a1821d062a0a4a1bdc17b0362459c1cc8d7c82bf06c41cc817b02bd0de69c5926086eb13dc0dc437188da42fa1b6cb8321810da62368edc86a7453c27c81c127d10d4627b85d703710d360ca840713290d1e15b908284fb1a242de874704f90cf6203849486770b1c5b2432d880e4d72194c2f326061ea48d143198bb2079c161430f819607ae92381ea86171d9c4b892d485fb00d489d42e98ba60b742f9428985124432171c40728610b4e18a8ba08597459c0d882c5a4320dca161d2bb22c606e215dc2c706721b5c1ed42b1832a05f46ae42918f0228ac1c3909a851306bc0d892731f6909ee0fc84fe802f005c8ef4119802e0462090c017024109e600b8ba684ef005c3fa4253802e094a088c0170221098e00b8fe484bb005c7b74251802e10f2126c0172419091e00b9410845b005c5c34229802e08b210dc0170fa903ae00b80ea8433005c4cd4203802e21320fec017129907e600b929a83d7005c91641e7802e48520ecc01722a5073600b88348373005c234402d802e00b20b1c2f1073206e48fe87630efe45740e6816283a313d423b41cd80160a4a0e5d453055d071e2358d7283031b2c1d54165901e2e920acc5d31c4904de0c08d94826b0fd4397927e82470aec7e7411f88120ca208ec63d09fd04362358ff881f70bcc13682b50f4103de0cf88dc81cf039c59d8b43062a2d22073c0e716720c5c59e40e786260c7c5a240e5802e032c023922f02da491c0e7925f0226046408e91fb01fa46b41a340df81ce000c07240dd894e4ab206dd25f23ea073a05dc01704ba098c0164089802e3bfc84a834881034cec158402b85561dcc8f84029817e3fa2012c52f093d007e16582cf2045005e09b802b0102009405d80df01ba00a43988737215a005c6d38025003e11c4859401f804a108484f84532162007c67d8cfd01761a7c4cf84610be204cc086902b04da0a2200fc421004a427c230830b03ce184c07b8122802f036c01280bb00521cdc39880dd0842037c84f802b08c2005c00f8089061615cc30981230be203de85a861f2165036e06f80f7004a02ec294802504023fa409290af004a036c85640f7804a08047f481250176108484f8da70a52015c85680f7215d00a6210802501be427c05d8029024a08047f48529215a42bc06d8da700ae03de07d921d01ed03ee012819520f5036e2108025213e02dc05e8edb1c9201640c9921c805300ac04080df01ba036c07d8421004a427c05d87110a5214cc85690af1fd200a4436887b10d211e4219865b16a6209c3bc8497238603da07dc4250842163c0ec859b0b6a28840e6890c8053108401280df213e02ec85680810056037406d8711005227a44ec838108621a744f0882d0fce207c22e807111fa24dc2fd84710c5900a606f80250842427c05d85331fd242b4040802b01ba036c07d89ff08f210c451080291b4e02f44894029804a42c405d8711002e00a40378071024e243479c8259126e16ec08185fb14260e1433284970fda207c31685e5050e08bc49740fb81be009405d8529215e42b42998fe900561c4432d8b53105a209c3f3877908ba049c24b847928ce03de76d80b51225036e01280bb0e22279451489fb10ee076432d8b5308f220b441387e70ef2125c06d88b503f63fa4093845c81bf00ac04084230842037c07b8e2d01f627a426c886881f7134c26a887a81ef03dc26984c713fd03de4f484cd13b1) (ReplayFast.packedGroup 6 0x517c90c908680fb1164905404582ca074c2fd8c991bd6398c64a874308ce0e8c03e855d1c9602946958045050642742e285cb06121d0409985290d4e1a7c73781b528be1d943b387c512e2510472c8e37255a15fc35c8125022e4ee41b7847f0e66077a3a0c1d31cee1034342c6250e8101f67388deb0e86119c1d18e6302ca17ec3a586231cb21a143e3807d1a551a169708e4b0d0a11545f340a580a202946b3462d80a218b23a1cdeb1cc6059471584670e8639bc0da945f0eca1d9c3e288011c961fbca208d2b1cb24bbc95647439bd60bd471581d30bf6392c3f78d2b0a5239dc20686250e86112472c92ad25c2143c2b7881d039a38d23a1cbe70e86301a3f2c7e51cb1186e206861a8feb484ca2f462d8c5a448a3f8c11102a51fb65f38b67063e2f623f3c1b5036238423dec8750c062a323a1c743155119363a58e4e8c5b31043b244af836212bc32680a682b70e640ad80a680fb448c097807c82cb1ef43f387ed1d6640047f587f1009202f46bc912308ae00dc3b1862d1872457478c82671fbe1fcc902855d246606840b28fd48fe711b480747f19fd640047e387ef017a35e23f7c4571ed91fb605f87e68fd31e046d447e78bf637ac70f8e63018234ac17a8e4b0a5614cc22b8e6f1cee1f6e3128c58885b392ca16842c8fb311347f447d78fae35d422b8fe68faf11242288d728fab1f4c6948e49089a395a3e9c7d308a2115c72347d39a4e112469247958f2a39523dec7bd201a387c80087d308aa3faa3e9d00d1d6602f46bc8275187200dc7f547bd8f7a030405f87c79ce2398c22d8d2a8f7b030405f8deb1ce234ac13a8c39006e392a3d4c7a908b611647f447a99aee11546b947a18f42115422c8d288f43392422d8d248f2b102471d478788b239223c2cd2d08ae393a316c0510c5a448a3c0c46d1ba11de62368d7e8ee74d0c647476185da46340ed432da15a3cec196907c8a4b1e542924749a8022cfa1fec3fd27411d0e1ac92388e83106c5ef473f88d63fca39dd3cb1ca51cd675f92c11d9d1cce0ba9247081d1c4e13787128e5f081c39f472b838a0bec48746678516199a38dc4f903711c4e10482b522991a5e34b82f505e241d2386c28b16c91c06380812f02563c7a380cf55024e402237ecedd20aa42e483e81631f211bd61cc8b9e8dbf2e944078fda8c8f191c8f745e38de2178a36ecfdb058e3f0236dc47f2775198e2bd91a5256e12f2035c2dd00d50926204803880d7174c00e806b055e481c50a421185b647448c69233049208441fb9436853311ac6e8415b8ec61dfc8ae829902b50ac63318d7b1aca06c46a041898312367c6bc817b1ac506260c482b11ae11b462358d2a845b012c8c68249068208b20e8c08b06ea0ba40e882768d9b012c1e946cb88360b8c53c46c98362486c91e46bb825e37c2300ca8314d6180454046b9a4de46ac2e246b7849e251a359c3f70b5d06260ca818917491abe38584bd09f605b217bc2f72345125e24b8d71031e352a331c24f0cc516be1d386c90b5d07ae27c81ea8d4b3b8c9028ebe89cf139c72246a39742026c56a41c3a55a12e49708061266e112c0e1853e8d37065434d469d89f24a7234dc1b513a6517a34cc2cd0572412a34bcecd05e63bf2319c2cd05a2420a150c7f120a20a820cbd1fb03da03fa01cc2cd0072065c8b543b38766133c319469585e20bd4836468fa3b617c2342c8bd2611197e022865e8cfb1764962884e8cf319e461b907c8cf3067462d4677831a421a337c0371f0d19a6093812f1e71199ea0b8b848ccb3ab4767817b1d3d198e69a81b31a65195e2bd85d90cad028e12780a28cbf0a0c71b465d82f611849b0448186c60d8403681fc82e311fc24081708cb74a5473845498c4e152232bd4330431191e1ac830c8c873914978890e8c77049c24a463580da00b2303c70b0c0e04122a4c549171518ce2668a888c5b1d848cb44db825e136a304c18d1485094e12982868c0f462407e452d8b8214b42e543b398622a1c26c8c54830f430c2a4902e83070ecc2fc417f82fe061c700417f82fe39d40c18e128c07459438386c503710f5e50483d68bcb151417445e385ea014430345d5a3b21c34a2a45bf94fa01c45be45b796ee31945cb43cb879606e22dacc0718861c6c62341879eba061c78645b18ba60b6c2fa45af89de461404781b88b174e042c5442582fa10921d8c7d7076116b631193508a830b6c631412d8cba04b2252d16d0949072e23181ca8047008c2a044118a7223ea096c12d082116ae3888b828b531894304454b9f96152a2d2c6ad0c7a12fa2d1c46f1cb5167e31d86470dcd166e0d583b4888b1a2c362865308fe11f427943d18242130a125c57b0c621aec2e687472576157410783d1096a1b7c37e824b0b8647fc3358bb3088a194a1e8c5cd0af61d1c1e886308ad316742b444a590ce129412145998b323b7c7f681b11f2516661278ead03663a7a27ac4f5121503a607488e481db09d425b401381da004c9b1440388d6430a0eac403142101a6627806883373dcc0ea8dff033639c22caca47143e2c1a2c9cb0b16121c4c58345918b222c1455a831315c116462c88317062a2aaa2c8caa7063e2b522c5d22711e246121dacadd15d22bbc1da8aea8b0b1004044457394221e1c15b8e388adb032c8ee8170870b0e148ed873c8ad7)) (q (ReplayFast.packedGroup 6 0x36444078d9e8dbf02f46b141eb8cbe1a6431680d7065a2bcc0ba82f5017a358c0f58d9e8d3318b406b802f098a027c342cdef08f202f40e1816d8196068402380e5032e388c92c816c8c5b035c316832d0cbe02f46e8465f88d600e2316c46d0071035e01c84c5013e20fc2378039805e0cb406b80390cbe18b405e84c5093e04a40a78da9091614a454286251b65197e05e8d4c8c5b00e419680bd089736a42118daa8073027c262844b008a035c01788291e7604cc85c8f3b05ea14a4860840d0c4a00e483e444b8c5a035c2fd84c5013e127c17a844b0252122c211847315c63934704808f09f206e42e983090a522fac326c6251ca9112e06b8aa48847122c0c78129238600041e9c129242105e69df830d06ce0d5c0a840d78ea2035c0bc81c305ea0cb4017947b017a36646af81eb880e48ea0e1c1a1019637bc0f5417981ae0cb436f80bd1b321a6c6d540d78c9a035c3a585fb10ee010c32680d725c201842b78b7321760f4c31192411f21035e04f84c50c9a01143a8802f0bf605e441988750386428482a80d720f9070e34c82f500c2197c092905520fa119c20381911f220794225872f0f1505e604f84c50c9a011417a802f10ee05e40e190b90a5240b485090c1059210343ed41c38c9a06d4a2f8767100246f4850417985ea4ab493e84a7084642e42948cff2182070c2068f9102f248ea326c751005e17ec04f864d106617ec04f830905ea11cc71d84070d36393429486851ca919363a882f50bf61314424804310fe11cc7138e4f0c9a1c4c7238e3125c24ab404885d316e609448208529110921fe424875105ea027c44684731c4e509c72391570ec61d9c8ae8801260638c404885d31122393429481b91caa13e443f4891836a46f2446c2f5255a49f425384731912108c72685290386221672a887f9c1221ee20687ca884706d4211945e90e302442e991b490930cb45894751865a18b498584710c5a0cb436fc0bd1b5118b6262862d217a027c23a8044807700ec816462d88e21dba196c62d065a131404f88488c5b18b4196c06f005e17ec262809f10e20cb40b28e1919a2333c17a91230ec61d4443d86df029e3c4c24f812b0916038c5368743174a0c2413b8fc105b220b236fc87b005e0cb4891876322ba21c470c85fb013e21fc90281a10dbe20cc7e8487f90f600bc19691230ed21ecc3b1915d10e2386417a8ccf19a201bc2fd809f1f821b747b6826d2606317c19087d71fa23fbc82c82dd00d609dc7fa86db088121ee017832d10e2027c2628165077311c47f8432d825e131443d91230ece25c4442888d05be0ee4196847920fa119c7c843b9910a21ec44682df22461d9c4b8812f00a20ee41a6887f08f23e0a446d1230ece25c40978743205a0d348114885a2461da43d9888505ea222685e942120f92216891876712e20d34a0c487f9e56063c8e192c9073d21ee0378877805e21d604f80c282db0684065816d09de4d32438c06f005e027c436c093018521a623a92fc90cb19fc6d4486188de41521d6c55d0759217e0c8907c90b711bc32c485988de431242ac46f1b51213e8ee91b4909b11bc2ff483588e62092418cbcb2141068e7c881a31e0d20b627d84fd259e49d2364c08f10620f4a1dcc17d0d910e7e9b38a10805f0e7c239839f109a027c2fd83b9105a02fc41a802f106611ac718884f1c750bde31282f6909f448c3b1915d02c62bdc7048397033e032c0f7816a9067012c8e8918d041a0fdc186825f07a61502017c39f013e02fc1dc85fb098a50b424f802f06120bd42358df502560804536402f905a213416d85d3013e02fc1dc85fb0c8e00bc41981b70be520d605f839f0a56204a1dcc0bf073e03041dc482d83a6027c05f882c8ec311ac6d5439f813e13140e9816508de074c04f84c502ca024c1cf884d0a561d840258d0119fe07bc100946113c61bf23edc62525651d8606081d3013e13140b28093073e21342fd884f0ec220d42ae8da91e760144018915b02561da43b2881b10e601cc299826721821f6c2e24835813e074c2628165018236a441a90ba909f14ac85c46478ba60b6c8e8918d041a48241fb8646909b074c04f884d098a21262378848909b02fc97f847103a6027c262847502c92126235816483cf02442e981e70e36210a072c1a101c91fbe8b887ee90870b6c99e484188c650ca1a7c4fb069d039604780e4823f0b1c08f47298c4a1ca2149c2b705250c6604883188e9742ec3a590a0907f11ac0224785898a1e843c24835806220ce13a845b18711b960fc86e490630444036482f85da12da416c39f098a085402244cf88e6034a1cfc52b073e11cc23784ce8fb715bc2d444cf899e0b240608da90a6609b485290c0899f0bd42fd903f205a03042998d87208a115c3ed439f898a01141cf80c108d6349472691230e863db43b384cf1002142429986f11ca9209e23b85f2903f11cc40f482588de42f2411c46f2059207e2378475217920767ab8dcd0256217a409c46b1c992036235880b88e23942404c06f01851fbe4338e8102011f1e23784751fe11d2620382c706411d0e01a805104da478a3a0c1b503623592399c12f02523522304c1290c111ae60e981b102f61d2495f86a288cf101c0d8817b08cd1a9e01b845916c11a7e01b88d088cf28ec927436f825e04a46984133836a) (ReplayFast.packedGroup 6 0x116c22b90ce819304bc0378c0714ea3bbc972917d08d630245b785b3222501fe04f880900bb04c442e805d017a04c401f83b90a52062437482e301161414262807f01d60324432814312be30841888629247635a20a1c4af075d032660380c9181503ae5978db280ff0b8c0c3807f0af61864176923b1ad211c46b1407f8dd2131407581430a9a2c9c9728c1309aa29e403f8a7a830f091c28a860b087d050e6e58db281d71ba46038c0b00ff01fc45640c98c52420c36b8dd080ff189c3158de480c3023c29381a911350176098803f013e018404f80c302622174098803f098a027c29482e300fe0b541758187177e0a6498c891d06a21ba45e0850509f2080c1878bbd0192420c1db88bf074e489c02e83570b4a1482064c4af0c520b0203fc4c50a52010c10581a9081e0fc412085d900fe0834075801b01921fbc13e8143276d090615087ea81d72c1c44d84c500fe083400d811b15fe165426684c901d62c32105c4c5019613e410182a105ce061c5df84a523fe0a0c1058bbd16ba09ac1694187976e133426984d917762ee42718a6680c3061c16a82eb01864b84030852905c6106c12082998352103c5614241840611720c3c241104a420c203804b098a4b849568061252a1a342c184b9028614a435886e908362afc0c381a9081e0fc438285928483030c26292e1255a018494a81430a521ac437482e30836090450882cf05320b9c2878218853328443748bc1176e1b6486f836c848318a40c381a9081e2c120c3c20303b20a84173860b17a504c63f4907f080e090414c812f00de00fc262809f0dbe061c14f8131101a0bf40d8817b08c2077214fc047019606840b6809d0432065c711885324b21b2414f934c830f0a643f486df20fe101c120812f00de00fc262809f0a8e1fd44068219030e0a3c8a3809b0395061e03781868feb101c097806f098a211c147817503ca1e3443981331089151e023806f034205b404e828f05b2061e145841f282e061c2a346df80de431423587f4826304c409986df0e9a06c48a18c871f0104c67c990570262428a2a3cb7513f229720c3c547030d211e2368f932186415c31393568fd300fc14c812f00de13140da866f1f1645243b2876702ea21cc3e28971176a078c203807b20f20a3c840407b88b601ea14cc241017a1fa414c8dae8fd3090405e84710fd109065ea8240810b11ac042483f88d6442a412cc1b1b5d090641f872f104a0364120483fa1061cbc40f882590b239e240fc1b5009e1e2496a480d85b208344d582190342072a401c1b10cb905b60d0816d108d1d46239875080ff012c10c819700fe469a3facdd1217a19bc88542fd88da3de47c982fd1f191f6e22d87828ea311ac3a5ce4d01b2391a3a0c74108e620343a044159f5e3e7c20a8fb08e832f54397c8251ce5113e2378598889311247ca844f1f19112622a84491f411ace7048e1128d2382a2f3c78f03b9104e209824280bb017427092d087e30cd419783bd020904ee021813b26e647ec437429b820a4fd484d403f853600fc40143479e7a06d405e8d4d025e3e2c3b3897103c6101c795429b8d6604a4571848b031e179c1f8829b007e131424f8f97017a080c0a7905b1496026c1a38a688d670fc401f90bc8bcf0fc401f92fe87f3131452684cd14a2506c8c38a47063e2902160d06f21ce0b0482243f1853604a401f84c5093e2f5405e814f07e2063c2458a4b01362a14534831d0bce51621f8c129013e36a401983f12142114478d920b0e9a3e448a1820323aa41521f8cda90a52430420686291502116c62790bb0af64b2c53c86130c320fc42ec8304853700fc14d90bd0846431214dc03f05360fe2225c1b5229218b46db43f9889604a41fc90b9031e122c18d907e87f3108c8a4818d20f90a6e05e8bd484d709ac30e817282e3026c5324069a1464fcc7c6403f807e11b47ad403f898a04a4247829b029e127c3978457089211543a5803f1ba236f42118ae30af6469441d8dd91ad2145c28785150036080c0b986b30c3100fe094848f150a115c314803f00d214a46ea8ae31ad901a604f81c90e82295201fc129091e2a143148457007e14a46ea818f0636284201fc129091e2a143148457007e131404f8751036a108c1e98a550cfe31d463b817524be4694331817107f201a23a8cdcd031e0c6c1cf474b8252373c6ef818f08462a1418d8dd70a5218a4508472f891e04a453f431b880e1b64a2c429b817a1c0213cc46b1e91020e53f89bb185a4efc041808716fe0c5418d831f17ca2f14601838d07e209e414d83048e0311bc1e1c46d07851b7e09784570d3d1b6e40f802f1ca600bc73f428f986a0a3a32fca5914aa132452b465b8892115432d8e588c5b486c3d344af8db21b4c1cf43b989f20684101830e826701446b34039898a1c040948d58805f00bc01c8133013e13140698164865b01ac43882dd03a2110436d853483d711ac1dc4133826600e4196802f017a071a099c039005e035e2398214807304cc06b82f50cbe07ac01c832d017a354c2578d628267035c17a865f03d600e4196802f0bf6131404f849f02660c243168129091e29b405e814e8c5b02f46a9413381ae18b4045865f03d60cb42e9871b017a37346a98d9f031a04ca34cc6250fe907ae19680d70d32197c0f586df0362493c3b1915d017a))) (q (q (ReplayFast.packedGroup 6 0x53c90285cd011617dc1a881b9257617c42ad847723e62174171835508ca1ab466685110a99068e29481a2847b19cca2d41a3817a481414584c5029e2174171828503122acc097827514b5029602e81a7098a14d4262809f007e000405e814f093e01740e485cd011606e405281a30aaa13fc23f823d147e2a7c2658a9c847b017404f805e834700fc11e80a50b9a068c398904e814b000405e805d0149068e262809f000202f40a7849f00ba07240d1423d80ba069c262849f013e01740e4803f0b9a000404581b9240a02f41f4814f051617c40fc84ff0eea08f4052c18928f611ac33780a520fd08f639b823c850b0a2c262814f148e2aac0948d570e650546451889f09aa2142000c4c5013e00fc02e81a50c5e127c000852905d605440614283876a28420a8c5cd098a4a540a882830be220ac41e866b06aa0a142e28577236e0b0a141c5cd0aae156c79486ad0c2a1d1c1aa835906320c120a8c5cd05ae06e41a885f70a1e05448ce85cb08360a0c976836c82a3173495d84c50be211dc1b1835506be054420b836d85c61652175c875007e01740d2862f000213142948e9505d6127c2e682d70372091c28792a70c264ab41a3c59f0b110bae01f809f098a017400085291d2a18bc0d285cd0be2030c262849f0b9a0b5c0dc82470a1e184c956841085af228c2e7889e80031314000853484a309ec0dc423d89ae169c7e6420b8aba17bc8f982d68003027c00080c28347135c02fc1b1036a16642358fae8003017c94a800080bf027c02e81c9098a127c31781a5007e173402f820b045606e445188830362166423581a284571b842e693ab09fe11fc956872d2889082e04f805d039218bc0d284c5029e082c39b84d6841706c40da87e708e63eba02fc09f00ba131401f85cd250217c4175823d0b621564115820b00be030a105c09f00ba0724262849f0c5e0694105405f8372094459a83bb0df613fc241802d00be15942564251a55a094497040018ea20002175c09f00ba0724262849f0c5e069401f85cd07d206e4105c8a31106113ca1641dd966a0eec93f40d9966a0d244208365127d01760ee803f098a027c34281dd00ba00fc01784c5013e082c0a78039093e036427c827706120bac2358f4303b604c453642eb813e0c24262849f005e3d74098869514d9036601782eb031611ac06c418b805e062c85f431b9eba12247a142eb805e35646ed84231ba50a660178db11bb651a46df428988b64332105c0bd03bb017406ec02f01b9062e337910c821700bc85f910d28d2439206ec29901b700bc39d40d9a18e108c7a140a788de3d0a041c5cd011e06e427e824d019637bc0d0849d01b1017602e8083007e173404781b925760934262809f0d0a127c0528195017a053c053846b1e7a340c094848b1496026c4168a69058e40ba053c1952292108c2358d4c814b131424f803f017a053c05390b91b9a4e447ab848f025e292c542809b014a0c4453440a7836a02143c486771aa619bc79d405d807e0934041805d08e6204c239846b103e1d2a02ec083007e093402e8b2b014e06448a48854814f34ac3378e4a80bb00fc12685cd011e06e427d8083165600fc0da805d032202143c489c8810b450c3e180a70a1a0bb4377926280bb1314725865b00ba4ab425e810b080e08d45a34083807e131404f80830d0a021206cd34d0a9e036a042cc5d08e60aea041c083007e0934042842320fd02160428083007e09342358346810700fc126907f0106367c337907c810b21d4041c03f0b9a023c0dc84fb049a02f4000808501b2108c04184731bed020e0da84c5093e4a54956810b08e650b46fa8dff08aa2d32000cb2b1622131424f809f025200040c58829285a196c0414001825206d4576921d0c5a1e2400087c307a6142c06e883080bb1f94737403f805e00fc175820b00ba0efc1d7831b03ba11c425741dd8a0a101c0178dd31f6a0a24097817b03ba1e344398133217d0c6e203831b08e21292105c2eb0116017402381a1013a082c27c871b061e0a8c917420b875e0f04203803f005e12942388de306da447202ec03f005e082c01f802f00ba4454257c46b21a101761e0803f005e01741b844a5805e374c1b6910c877f00bc1df445d813e0c242038d6b1b2e0bc435c43c1805e00fc1dfd08308da42121d7c0bd05d50db609781b51f1648640f1431b805e420c4018fbe85fb00bc40342eb807e1b6a169c46b1f310b06160817d0326384a160d3c91ce90a66239827c85232bf4557831f163d09ae0c781771f6905fe262849f0262292a0bcc4c502fe06940618179098a09ac9e285290f8109f623790be84d7131424f813115b22bf41898087155d082e7ae84711ed1061e5b88bdb062a303a098c48b091e42fa075c02f1cf6394ca348e60819306c40da8fbc80ff460c148405d832a04a4245831a807f04c442e803f00ba1314098806f0a5201fc1dc808b06a21ba4171812f0192061c22b8c0701d618a484141878b5651ec4af8c21062218a42cb40c9807e0174262813100de14a403f83b901160d4437482e3025e14141cf80c901d6114422b90aa81d7302c53a8e2319c22fec1df83c11c363f8a064c03f00ba027c262813100de14a403f83b901160b8c0978c4f030e03242bd91a50c26186428b85d9060a388c53a8a5308ae06c47cd40c98192) (ReplayFast.packedGroup 6 0x32631e91b080bb0304000c02f0002017439f901080bb0004262805d012217640648cd1199e037406b821901b60b74174928103f2038c7f781d101d611dc7f687d71fce13ec12791cc81c7000406480dd1ae601747f580d701b6038c7e0803504da0ba416e92810ce61764262858f0f5220bc01540db8002032406d40eb8af610fc30992b70a35038e10c85d9146626ac406839702ce3c4c5d293112402038a06bc001020a032602e80d7019203ac23582e905ba4a0433980bd267e08642ec92bb000235e48068457006e074492a855720163f1c8ee824f070103ae06b805d01920ba416e92810ce602f42ec80010b1e115401582ed08d603ac6bc405d8002131404f805d011603b47e881330b9a06e406e8d7302763fbc92a810b1f821f5c506413b9ae60bc46678cd10f5209d45068fc105be4814a1a882d02ea13d45d28fed0f92000c25b4133800203b4082d3e31fe103b602e80ed01ae11ac082410b8af6124c41d4105817a00047ea8d79201a115c92a8a0d1f8d03be23587f281db000422a80dd08d63f546bc82f101d700dc07640dd817a017206dcc491c31035e23580010fe50326237800103fd017602e800101ad029e047882d002d0176000803f8a6e3faa011cbb717920c5c5d140018046017401f802f013e0004053817101ba036c0648d091a0e42fc84281d1080e076c3e540db82e200bc0648db1217e433409787da819311ac0d8802f1ba6425c097813302f6101c2f340a7817a0372000c02300ba0324000846b0215000606e803f00ba008c04f8001017a00bc06484c524fa03ac63e832d014d032601780c90275000601f805d0002008c04f80dd017a036c01780ef07d248144198175014e4524034818a81bb008c06e40db807e0174011802f0192036c05e817f05320414097939b0d3d05fe01780c910e2029c075813b9f32197484240eb88d6062a06dc02300ba036c075846f020b00bc0648f992152431c3d3876b26e1036e01f805d004600bc064809f039221c418482c101b606a423781db152503be01f805d004600bc17480bd014e04bc0b8818b0f0611ac144406988d6431a011c023007e14a407785cd0002131404f80690276022c02381b906a217dc12392b524c64a9c08285cd257611dc59a417990c621e4266886a80d3008c01f852901de1734000805d098a027c09d808b03720d44123885d0a1e498c95386130af601a4082d16105d217c4182842f2352388c04d810080d3131474a926305da0b8c8ce92810a9a0b7c7b293c10ace504ca0b87cb1ad9017e8ce9280804700fc2e6813b011606e4000804701de0174262809f0a6a05fc0829255032e1cb43709263254e0f7c01182e9007e173409d808b0372131400080ef0a6a027c02e817f020a065c39c92bb008e120439b93ab0e5a0e1423f847d039217bc04e817500be068c0bc812500d1068e04f81b522061662034c4c503be18b43c48069010a440a02fc03f02760004023809f098a0174077817f020a065c2f7809d02ea173404581b90a6a1ce495d84810e6e4eac396838508fe11f4083805f024a01a4235844b21c1008e182802306ce18d20cbd2550a6a173404581b9008e4a042f882dd0136068c2dc853f04560f8c27f83df08fa065c9fa87f0845715a439e41a38c2618541e683e304be096c1ef802c820b173404581b927560414a2282df286a15841ea928082ff00fc2e6813b011606e4262817f0cc611fc8d2417f898a00fc00080ef027614d42e6808b0372011c04f8c4f02fe458417485f101361cb4370926307be0c14711819682ff017401f85cd0276022c0dc84c5000203bc9d58535008e027c0e492bb07d20b7c1e3880d25021ce439b872d24c60e14182847d08fe388c02f8179036206d42cc84571ac905e632f84d509b22d5202fc09f00ba072402f8b510cbe13445a7413b813e030c077c0bd01dd04162e6808b03724eac1f4853515b65112077c0ef0002010c01f85cd257601742628529020a103c0d4885d05c60fc40308afb06a217dc0dc84770a1e17c457f842f098e2bf2082c03f00ba03bc294813b0352103c42e82e3020a2a640d8844915f504ee956850f10ba0b8c030921e820b1734289851903721edc93140ef898a00fc04f805d0392103c0d485350002010c2e68105252a03bc8b085f10e6e1b8c2e5945d010e269a077c05d0352103c04f81c9007e1734000855b027606c44418a9b037203bc31693f30b4601a2077c4c5024a13544d3819701de2a7209dc05d0d661d447c441058b9a04ec262804307e24aec0bc81b1110606e49d594450df61bfc27f83df08fa4fd4082822b2342098c2f8413b80861314956870b0c0e04ec9919223097a0b5c1fa41798d6611cc20a403984320f32000c05d000200e4017817102f200bc098843d1722374a0b8c02f05a63ed2053cda31b2e0adc22e40a5856e05c201cc0bd00ba0694000805d005e131405280bd029e00e4053826b02f33d742358f42814f131424f817f0636292a052c00100ba0294317802f013e068c053817902ff04a40bf41a3805e384c700843d1ce9029602e8001005e027c0e480c9098a18bc24f8a9d02620c6a000c05d034e131401f80010116029424f835100ba068c2948285277a02f490285cd01160d440dc809f0a22498c953919d05d20c14161d44b0b950a162628529017a)) (q (ReplayFast.packedGroup 6 0x42bc09dc4ab215904d62978471026342e47f580f7218104767268e190956392a07ec0fd08da000429180ff88d643ca07ec46d1eb611b40088701017e000407e900721f612ac87940fd8a5e11ac885900f01ee445a03ad09100e903e67fc90e701ef049c0da8f8b24324e5207ac1b5241e1d9c4b8846b01db4da46cf40e98a464312071c1ad03ee037620d8b04814f111c5a0404d836a4d7a017cc4f0a5e022c2bd91a5096a139432b940d28960c14044861880230044434846f00230044017846b08e236ba017c0111b521e04008c01108d602f44054011802211b405e8e4a802302f47394001809a004401790bf08de0044000802f017e39d202ec46b1b61013600080bf08e6004417e402182623d72008c001017e0004262804d00ba029c010801101ba19ac07140dd814e0044010805d009a03742e68001098a17c433680e38a662adc8ff81fb01f9029e02e804d01ba173400084c50372038c0fc866b0a5614cc55b93af03da029c08040e38b9a06e42f885cd0a5614cc35485b910810176000852b00b9020609a856880bb0174040801910760044010804d000213140fd820101fe26244df81788103037404081f9098a17340dc8001009a14cc07480a7040246a408040a7833e0472040c4c501ba17340dc805d01d60e7402e80dd0b9a17c42ad8557257606e40008533108207ec26281ed009a0804080832f23ba07bc10285bb250203ac92983571dfe15340c284d70522029c26a83f907650176000852b000207ec06e80010a6601342e684c5013e01748b085f1040207bc07180811e1e04040dc80e98cea07b2040c1e901ee0202071c04b285e040407f91a9004207e2040c2e10eea024413d821880bb131429985cd0402017421393c1189e040401c867b094101760258561134e08ec940919d22ea47a40fc404d800214ac06e85cd098a027c09d8081009a017407184210be1038e2e686490ab63ca43568359007101762e692630c6216e42f8883d0cd60d5c09f81f90dcd013600080dd01020304262813b0b9a192402e81d3013e038c10281fb040207bc02685c10c2203a4076846f0cf103b6262849f285a1f4c6268be5062e300a074c473098a127ca1687d31619013626285cd0c924aec2f0855d0ab6155c02680ed07aa0e9407492b523ba052a074c1b902de238c07440ed81da18442dd85908073210401c40ed874a21043a381b924fe22ec44b88b70e8a226a071c0dd010204ec93180ed01c62f442e540e3800207ec262813b01ba1734040864901da17c402e80010eea12ec8b080c1093e08040f780e303aa03d43e9819d03320ec42288f2c81eb03e42da871d0e323022071c0dd0b9a038a076c08101ba498c262813b0b9a1924000855d03de08140fd820101da4a043ba919d09761afc0fc86c102de052c2b140eda3e617bc170829d01e9038e26b80a708e61f4a053cb1b020e2c3c2af850721d5020609d80dd0b9a131474a8081014e17c4071927f06ca0d1c3a340e381ba173409d84c51d2a020405385f10b3e5112053c5cd084e2cd41dd81dd042e16c40449281047608cc0764081800207ec06e85cd01c604ec04085f124fe000406084c510323a540b3805c8103038c00080dd018204ec2628e9500ba173495d8081250249fc1af8747103208f405381fb02e20542040c4c501ba04ec071800101823d9474a817f03f602020bfc5ef0b9a222c2ce8b312666022446c8871042e03b2040c3a51d2a17340bf933305c20d2410c840107fe02041f4417f8bde173495d8217041e158411d82db01da06e4044835f07fe47740a5859081c7062c09d80e300ba1dd406e817f22c217349539263000203042628e95013e065c14581679702066c0b34197898a0b6c182836706ae206425e8f71176611020bfc0e301ba0174000817f031707ec000417f8b9a4aec309823d0bde030411b83c7014e059c0b8c46b03e5059e23984c5093e50b43c28b0c82a32ab423981b681c703742e686130b02498c000813b098a3a5404f92810be2038c17091f3053a07ec10280f58a9a075414140e38b9a17c494092a724c64aec10b8561047608cc16d80ed0c3a15a418281b90a9a0d7c8ee81d50b36284202ec0dd0b9a0004262849f01c604ec02e8649018205440b391610a8a04cc21a91ed020e1f7493f80f506ce0d5c41182c9098220f45e34133898a19fc09990a082cf0544262813b01ba173402e86490002030407185ef086a04cc083927f06ae512c41e85ca82a3131409d80dd0b9a017432480010182038c2f88545086a016409991ed0e9a1f7407a882308de150c2ff405d8276038c06e84c51d2a0174145946f28261544349862b172504ee299800081eb38ac72580410859038e06e85cd00021314299805d01c619242ae916105b610d407a82f123aa1d943e28133255220747374133898a114443240f590c238d2071c09f098a000406e853300ba04cc24f85cd25763a54a3781fb040204ec8b08b8101ea0b6c40c825924fe038a09dc5ef233a192c0fc80a702960542099c2170b9a4aec94085f10b6215742b08559047608cc8b680ed037208140fd81ef0266477419a810a8267162c0a583b5155a424a085d1dd066205aa076c08f0356162c0a588bb1166225c45b8893110e1c7ca1140e3860a498a06ec741017e000206dd381030206e206bd3df1ca1) (ReplayFast.packedGroup 6 0x1de2e6808b0372210401b805105c603cc07b844d2122041c603874d0c2201dc18a8bd881ef11ac87040f385c601bc04f81b51f16021403a8b470ece1e240ba880103c62bcc28680710dde2cec4a4926281df00e40378874809f03bc1e1803901e603dc7c5876510e611b42358037009e444207bc46d107d03ce037800d013e14bc20d82e30dd203cc83f8083039203dc7dd911f221606c40a18b4a81ef03dc0ca86d9059e257a07bcfaf221e06c436a8b4a810714bc02381a124ca027404180e5028e13c427684fb257a210427e8a2b0afa15dc3299253027a0d0c16140f385c6011c04f81b51f161d9c4b881e303c204940ba809d01e6020e02380cb24ca03948fd92bd108215dc8ee404f88b226ba01cc00d013e00e42e6804f011602f403081c9010635ec127852f1ae235e420d8d810dae10241e58b4a8107003404f8061017a06240e480831aca14bc83f84070362106c5a48a99013648ec1888b40810714bc03ac2e300e90186023847905be020a027c0390da207fc006852f013e106c171804f03921f9c20781a91531013e29785cd05c6106c03081b91082051402192bb013e013c0ba807503e1017e02f916080eb06d4042914a809f13f4065926523f6477437385390be100e61e180bd0ef202f42368dd11bb2420c0ca8a73103e36f2006c03900ea0034008c00126490036008800d049a00e400080751f1e3ce40278e49017e42b47f4866915c501d6291800d8072000400693250072000400690af1e72013c72480bf02763fa2006c531007201d400640f588e63cea006c04f0072003479e8f131f1606d43b389711e764b54795400d809e00e400885cd2576047404581b901ee3fb47f5800d1fce14bc2548ff51fde03d40a583e51b2903d666780f51f82047c7ed400d999e0144037860d174a13ec27e80f51f8209b40068fd105ba0ba441391f31fb61b74145940681ef013c01c80110b9a022c0dc803300a24aec09380f70956063c07c90a30a5e12a486490c3259209d4989878c81f3340c093803300a20df47c980f5205e09b4006807320ae41fc3a782e906720b1c3cb8ad081ef14bc098404f8072000407b85230072000402780f79b4e00e400080bd01db4c94724404f807200440278d4d1e7a030429780bd1e2620a40748f44809f00e402780ed018217fa076c04f007201d62978c490072161c2398039002242e407490c0809f00e402780c1017e3492027c0f7007214bc07680bd1b4a36ac6b98da91b66013c0c7807481ef016401c852f01da02f46d58d731b5236cc907818f24320132076c0110072393470c88291caa03a607680758f12013201cc00100ea00e4291818480eb11bc01c852b002203a401c8523049a17340008135011606e403a81410002482c2358fa480eb173422c844d02de03ac23590f0807311bc03a80e9006e00442e6800100723d446fc808b017e06e478b8f8b036a1d943b387c51002143437786130ade2b947a380eb1ea601f622c8776807314c403a803908d63d5a01cc07501d200dc03780110b9a4aec04f807d0a5e313c0618039011615ec0dc80f70d6e093c3b3897101f211649e940f99eb23c747b3818b1e1503de01b806f01ee116413a92cd198a3c8407a819a81ef3d6478e881f1e6501f603e86b7049e1d9c4b880f704f200dc1278b8d0d6e1d94439827522a211ac6fd8f5924aa3c9a07bc44d0a5e3d2478a8f0503163d3203ec46b0b9a023c0dc92bb199637ec7a480f5089a47b492e8f2680eb11bc03e8075017e04d203ac07d01d200442e68001026a022c0dc81410b9a0004093807501ee03ac0b88037000212ac89f845921e103de00090d70956435203ec53102ce03a403e8ba508d6402c09b8fde80fb059c07480110b9a049c03a852f01fa11ac04580f9037212a407b8faf00fa44220b3c16701d200440cb81990b9a023c0dc92bb0a5e0434254846b00de3364809817f2019066e31586668333059c0ff41978b9a023c0dc92bb089a47b43a6846b19b2387c07a91511f8d059e00885cd011e06e4074806f2576049c03a852f02ce11ac07c84a901ee346c887910902ff03d431584590ccd03de01b913f01ee116488940f981f243820b3c0e9024e01440fb921d03e101d62e6807481d303a40bf846f0002148c0b3418b82fa4d7a0bfc0e902fe11bc06080bf1a4505fe23780e9000205fc0c2c46b1e9d05fe074817f1aa600440748d471aaa06d404287890a5e356c24b935e82ff004429780bd1bfa37c46fd8e03036a02143c487f726bd059e6a880bd1bf103a6237816701d105e605f93da82cf030405f86d081d303a40b3417188d643ba0b7c46b21a9059e23780010dee02f409ac00127b503a629180e881db06d404240e988de004407480fd017a11ac6e68d79036a02143c480ec81fb11ac04f80c30a5e387c72c8e77252a1034738862b01c503d616f882c81d3016407480bd08d6373407a8d7881d30164074914308d639bc9078e1e81d31e242358e6f1c3e06d49b48e40802303f409a92ff01fa04d47a080012166004405f8ff101d212ac85e4135826a054605f8bd4826b004409a80fd00de00040a88fe9029e19a40008fe90a5242dc31486ca82a3148c09a414b974a03dc7cd413581fa4f5c07e8001026a052c05f93ce829714c409a413fa1723e2c7f54135802203f400081351fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x15bca3590c081cb039407a411da31a083445e802d805a097c18641198a5e4302086d3090885033e93e8173019e006c19a926681cb0034237847300721884297907d21820bd4072408f811e213a083d45f207d04163de80ff80e22e5a07ec00d1fe503e6239800d04f903ce17a862301e501360269219241d03de990849a81e745142b8923e81db003431040e9800242d2072c6250491030e88e8625223d029e1cc80db148902862b7922a81070b34928407d90a6075a02cc2dd034e10640e5402f84ea00bc002914c805f0bcc3118275064645343d780091101007e0bb81b3147d0066025822d00c60842006c0190002007c00680bf01d9003600f800100324c9400c801f000200bc041800d00b242c41268f8f1fd217342f08cfd19f6392403e808b1b4e487c1a885f720f6217413a80a9093a013c203905305161402006c01f003200040768019003e00048578fe90106003404f80a08107007c00c800127b242ca00cc46f003e00040bc846f003101662bd80828033000400f846d005e003400c805900fa029c0458351018617340e1921f257617dc42e80a901ca33546bb90051fa6013c22c8a0d1f8903962e6800101ca03a401b827508b24ae43aa874d0f66450c91e80ef80023dfc7c282f1056e4aba074c3ab18e235846ce8d8f009e101c1cc828b00ea2db2072c0011b8e345c846906700a2013c20382b7282e33a2061c01f000211b407f40a790ea01f6000801f005e4ab405e8e691c3a399c12685291c1a39b42878517036218ac46f921e80b30064000801f08da003404f8059014e030c3428eed00fa35dc80280370f524f4a03ec0d708d600dc00090f100fa43ba06bc0011b8a35846ce845f1b85030e00090071b9243ec87f803700f9029e0008e1d1a52399473380370f421dda02cc001003e00bc05e8e1d1cca398c40f8e3e8033000400f846d005e003404f92950af6006406180590a524b2c3188619200e43cc7d5910705da21ea041d2cb0c6100660178001003e4694253883b00324a54331847f243e401c6e4946721f501d6a0b8dc704de361202cc1a1051e469428b9272805f000400f802f264a11bc017c02f017e029a01cc001264d00be017846f003e0042017c083005e016400f8001014e022c1a88039200e3fdc66a8cd7174a17340dc85f71fba02a40278fd31f8a47541788399056e082489e403980b2029c0458351003e020c01780010072086406b80a900ea436a054c5d9267e0b7495d80a880eb00047d590830a5206c403a910681af43cc6898d1505ba02a692d805e8073007c00080a921aa3e748309089036205f401c40a9803e000405480d7036205f4212846126be03941cc852920d50396282839e81af007c000846b1f1d02a60008fa520c60dec84540a7803e0004051d3db1c91020e0178059003e0034000824d077239a2017c01f000200bc2368fe8805f003400f8059005e0ee4000852926520004470846d1f1e41ec16590b680eb0b143d3405980ea016400f800d0002027c04190071fd2400c7fb85cd0d0a02f45d28fdd1aee058c6f68fd3101a3f12041c01f001a000404f8083216642bc050c685036a3e3c32e907a8107007c0068001013e020c2ec880d0146028486b903b017a37b46e240a1801a007c00080a715e605d405090d51f3a117c84440a194e60282053c00121e6420c22f8faa814702f414f4083803e0034000809f0106028c84490d721aa117c7ce40a38002007c04f8eed0f4e1d8c3bf80a320ca41fc0af8fa68147000400f809f1dda1e9c3b3897101424b540008fa502c6418a050c0011c85020e02380bd02d901d600f80011cca387472b81b50f4e1d9c4b88e6325aa38fa02cc01f000211b49ec402f8002223c00fc5310a46007c2398059005e007c09f876712e242e47f5852f014e430202cc01f00b200bc2ff4059810600bc02c9249003e312400f8473003e42f485c907d0a5e064403a40598a62028c0508523018214bc00f846f00b242847f390ab2146064c07440598a46007c2398059018214bc00f90b91fd64304907876712e2029e205907c8147027c436801e8077025c239803a8143007c01792fd010711d400f402f88de007e2988523003e00bc006809f01063fb470c8061017a3f6c5d28d73079e1d8c0b187971fa20b74174854102b215147e086dd040e00d48aa4083803e00bc006809f010601842cc81c900ee51ec92a852f00ea41fc8178085858e0282041c01f005e39340da8e4b010a1e2496a8e3a80ff14bc72a401f8a4600bc051810500fe007c8628f972106117c85e401f813e01fc0e48599001a51ec041880d003e14bc050c41b05c6029a041c09f08e21bf203fc105017a01fc8628daf217a420c0da830b1f1501fe006809f008e068404e80e509fa02f4050880d00fe020c238828b083e40b42a490ba8143003404f80bd008e068404e80e508c60acc238800d013e011c04590b9029236a482a81b500a202841cb80a9269a081c2a78118814700bc06b404fa59e50d2017c523005d00e6178815a805f003404f8039009e03bc030802f00ef1734045807705be4a04128852f0ee901de2e6808b0372011c1f491610be20944066849901360a6a017c5cd011606e404f8061039201bc92a852f005e106c420856f0afa01dc0518fc91bda3fea051c05101461d943e28ae50219) (ReplayFast.packedGroup 6 0x27c001800d017a01d4891876510e6148c03480e901864324824915121d5030e01d80310026000c17a80bd00ea448c3b487b30a4601a420686250f960c9c1368f7c812f00ec04f80310026000c00682f50a4601a418481d305c641fc20d81950d46034415b907280eb01a400185230ec10176036803b05ea004c034800d0062027c03a91590ed21d943d9881b0f8a017404b80bd0186188c4b585ad18f2364c04a907f260a3622061c05d00d2100a04bc05d0076004c03a91590ece25c417a80690062025c88d840d0c4a1f2c9598fb9056611e405e8f611bae063c53b4097807603cc03ac0030a4601d4036803b002601a4001800d0062027c87480bd0a5e375c971911b224601ac312876920e21ecc9bc907e80eb000c297805d0076188c17a801300d201d489186a704ea1da43d98327081a432203ac05d00da00ec17a801300d20034018809f00ea02f46ee92e3081a01ac1848d930e26362490281750f7241fc15b86a280eb02f46dc406d800614bc238805d00760bd40098069001a00c488f80c3081a1f2c7dd80971bb2448c3b487670f6625c41928327056609b48238049013a05d40d092c9024e3d8a034c013036a00ec927869b0ece2004955806d142100ee02e800d00d200ec009800d036a3e2c3b3897125aa11ac842406d8a5e000a02ec523000500ee006809700b900a62e9871b0bee47240ac400380da00ec00981b102fa055c01480310002493c3b1877f22be03bc001845f08ce4df4092807519ca338c792901f20760b740ac82e903a214ea03ac0130006101c0008031005200ec0d8924f01de1da43d982f5012e055c2fd809f058e1d2435c807504da0c246388c7303a2035a001c001006200a4009803b02fa06c4230935f249e1d8c8ae877f22be03bc0ae8003001603148e383970f2e025c0ab85fb03a6027c6ce90251e5e28441369303008e4134174852905ba515415485450392212c91c8221167a0c7459d40ef812e11c40008dc901fa420a01dc03b005203bc07e8001210630a481240fda2461da43d982f5002600a40008471207a03e6136874881df00ec00080ee807700ec018800101f203f408680bd1b1d04360098031011600042e980bd1b3a1c6c34d8dc481fb02f46b040f9807603e417a801300620004891874304da1da409387b30e923e140008f2f1bde413207cc029002600c404580011ef6407c6f785d3017a3c9438d8d85095640ea01dc029000211ac01d91230ec64574981902a81df025c9a7403b88d600c400080bd1b4d00a60098031000200ec04b80f900523e3c6b08f850d4e448c0ca840708e23ea43b187691f56157428f87cd0f660b7c3438f7f01de1b3c15b8267082500a62388001102e03f400980f90362493c3b1877f238e0e5c00091d1005103f600980f90362493c3b1877f238e00041cc846b20f503e6018800d0076004c0458001013e3eb4847845f21fa03e416f837503ce0eac1849069056e0bc437a40f980020034238910481eb13dc36181b8807711ac23880310092004c0e98001013e003483d803b21660bd490286850c8e02f479c90530612053c6d380a5824e0292072c2f1080e0adc6748ba104ce49b2036c46b007500a62359052802711ac0098031000200a2009c031017e004a035c2dd0ba630f4035942b0219004e04b81c7002612c407291230ed21ecc17a86a70c4609d4193852f08d1004e0f580e50026148c03680970a5e03e42358d731f8203d47fa40f985ea35bc7eb8fd900a2189497b40f58c4a03ea076c46b199d01b6036800d0062027c16e933f0ba60ba42fa855b01da1c4400886e7055e1904a2a8027002a00b2036c0e505ea2e94036824f23fa1d9c40092ab01db11ac2978ff481d3174c045806b088212cc128406d8a4611ac7f6401383d601b42828031013e0034009830901ca0b7c2ae85f30a5e459417a9447019b18943788bec80db14bc0728031019a0b7c00980970a4601b2066c031013e003400983090092039404e852305ea41fc29787b901a2405a036cd7b202a41fc7eb901700a2187c0918382802700c44d5800d013e012400981a10c8e07aa009c0311356027c04b800d0a3e03340d3851f041a26ac16c93ff0092022c074834300da265c904942b12ea0914009830d04be08a2036c06d13bd0336668846d19b901b62ee81cb093203348f083eb024212cc036836519c20aa2074c52f0dd1039623580fc81a318942048bde812f02f4018407f9ca615c47274031801a001403f88130a4600c203fc00500022604298807e812318949aa402d805a0abc154821307fa0c32016c09107420a9401640958ba602448c691d105b616c445e85f30dc2338411b80d1023901fe04a846b000a025c70c945f036a1d9c40092ab00fd025e00280011c9102560028806807300347354031800a00044c040118d821b9a002c039000a148c018400588de004400285230cb100ee00680e8800b03046248505006211d407280ed05ea517c3b1875922ba00ec15c829508e6001442f8096807711cc85e847328be1d8c3ac82f50086003404f809520aa41f40488191256200ec7c880cb0239025623980f4806303e4426846f22461d8c3ac803108e6025404b80f5859a41f204ac47301f200e4426885b08de448c3b4881b00a2025462f90bb01ea189408c40f585ea4be430291a304ce)) (q (ReplayFast.packedGroup 6 0x5e2114c4710009088e05f803084271a0419592ea8423000454041c38b9a4a0411985f082b7070c0ad420f806a0d343c78f1a838711ac0e140e1857a4c5a06fc7a30f5603e2039c339031a00f4163826d024e001c06f821d0dda00243a98072800f049c3cd879d0dda1d5407080070445082e06d937a840b145c220400180020dba100c0010e6907ee000929883e7000435241f1800219920f7c0011c6507b60008e8282ab00040aa41eb800232fa0f4c001196107860008cba83bf000475041dd8002350a0eac0011ded071e0008ea2838700046f541b7800232ca0dac001194906c60008e908357000474241a380023a2a0d0c001194d067e0008e9c833b000474f419b80023a6a0ccc0011a65065e0008ca88327000474c419180023b4a0c7c0011d89062e0008ec683130004765418580023a3a0bfc0011a7d05f60008d3a82f3000475f417180023aea0b7c0011d7905b60008d3682cf00047434165800232ba0b1c0011d7105860008eb082bf000477a415d80023bea0adc0011bcd055e0008e8c82970004749414980023be20a3c0011da105160008ed482870004767414180023aaa09fc0011d6504ee0008ee6826f00047724135800234f2098c0011d99048e0008ea882430004744411f80023ad208ec0011de504660008eae821b000469c410780023b2207ec0011dc103de0008eb681e7000475340ef80023b02074c0011db903960008ec281af000463540d1800232e2062c0011959030e0008cb68183000465e409f8002330a04bc001198101d60008caa80db000465a406b87ae0582034cc1d181a10ac60a405d8c4a0ca2028c46b000501165ab8fb30d4500c60008eac805b000476f401380023b6a008c0011db100360008ee2800b00041b440038002000c05b80bd1bd611bc76e4003800234fc42a80b51a55000600180310002017400285231b9900160018011001a0dc403491230ed21ecc17a801300a20042000c0010006422c0028011001a000c00090f505ea187c0168a370f56450c8ad804480a302fc2f0800311123faa018c0510062004c0088003017e02f403590131af2187c2f14051806214bc002c00d00060014000809f02ca43d2018c06d0022187c018945f05ea1da43d98a3700060004028908a80db0044001800d06e101a62368010809b063419c8aeb01362eb2008c013017a01340088013000602fc6bc404d809a0034008800300ba374c0348dcd006214bc6ea40698a460136008801300060004022c0bd1b850046006806d00d201347c587690f66011400880030002422c17a80f880db01a40268f8b0ed21ecc022801105ea00c407c80518a5e2842026c04500d2004402682f522461da43d980f90a4641fa026c003000243bc03480110006000429490f704da0bd489186250c3501160088003002609b400090f500d201440228523221a3e2c3b487650f6621cc111852f024e44647ae804d02ea425c579869501f101a60098069017e01ae001800d202101a600180130022448c3b1915d260601a405f8fd480d300447b6809f000600140b285fb008a004c16e85d3267e02fc66d80690a4617cc7f585f50aae156c2268ff9011e03a2034c011002601142fd809f017e000c01a900d272e3fe4971806a808b0044001800d222a0bd402e8dd122461da43d98069008a403a034c0f92105017605e8012808b02fc009402d80060014000809f0059004e00180050002027c0168531002500ee72c844d1c9500e6727844d1cb900c601c945e8027004c0068005000639d2009c003000a387c001800505ea14bc2918e770d3239ba008c011002600ec022805d017a02fc00182f500d235e42918dcd0a5e517c0188dd480d3017417a80bf0006448c3b487b300d2188c13a86a7064e3fac206811880d301748918769103602fc0018069201a148c1d6900b0a5e3f5417b901280d30174891876712e21da43d982f5001a48140ba8003013e148c29780692212443c1d68625081a0c245f38963064d01a602881b5009a2724508405d801a48140ba80bd017e000c6e9901100a2148c886852f009a4462022c00d0006000487a8003017a00046e1804521e21a9c856404580060004845800300020eb4831809f0bf60c2416f86870aba02f46e191230ec6457402880bf2002039440786851f4900ee001800121e6000c01d8dd1001a445489182f50a5e445c31292130a46442a01dc0bd002500c631292128027004c01840398ed2206c31282f5234500c600280031ce5004e00180050002027c009802d808a00e2009c003000a392c0068e75074600b47388523075a39bc71a80311a56448c3b4881b05ee004a018c09f001a00140018e750746392c0168e71075a0c240db80c101ee39dc20d80d11c8100b60068003000a39d43538d2b0182148c70f8e6f24d21da43b2881b0f8a1e7c72c92e10a5e15bc2d48e76802714bc73b40118026148c0084013802600140018e2a8027000c81f800d20860bd400880bf017a3f1c6c38107036a1da43b387b312e2410c81f808b0a5e180c82286f1081a18949ca8c4700e20c9a008c003000240e2001c0030a5e01b402e80030a4601a4006801303a600c404f809705ba174c99f82e90bea156c01d8def002241fc20d919d04160abca2a86410132009c016403b80da00c404b82dd00ba174c2fa83ad0076) (ReplayFast.packedGroup 6 0xae00085cd0be24584174808100160354008802500120acc02680298a5e0b8a012c0bf02c204fa008c5cd05be4f548f985f080170044000808b0b9a06e495d800b06ea09342fb80bf027e030c0e3804f01de064405482c7080e05ec0c4858b073221744eb400b8022002c08e40118016037c00880bf02c10046000808b0b9a06e4291802524aa02f4075802908d605e409a8011041e050a014c001017e173404585f7049a0dd495d81df00da0744413885d028e041c203809b0415009600080bf049a022c1ba85cd037211ac0ce80fd0152050c2c5885d0316101c1cc8bfd0c5614a409d40138b9a4aec563804e8003000409b846b0291002e000800b026e002c282802503a600a403081c9028607c42cc801300ee4954297808502f1004e28281d300c202f409a8599033a050c0db85cd011606e495d80130efa10dc0c5801128c20ba407583e88053002c0ab40258446002e235800b017e04fa005c46b001606c401280bd02fd009601480250322074c030817b038d00a628281d300c207242e6808b250207e40c881c7080e06cc01488430102062415b8b40805301bc07780cd04da0572012c1910136074c03082dd0b160b7c28281c9038e0056203806f03a606cc54c8a971f660e64548826d02e1002e0008148801300c40a14001804a000400a8041017a00d401680bf0bf60c24004814102de068c0c7826d056a049c1798b5725da2992004c5fb0612002417982b7001606ac079826d06722d5c96b8b9c8017101c5d08fb31c0a2d5c532826d024e059a004c037024604840b88127031a09b41638339000e01cc10f821d085600240058078804b005401681fb005a010401a8015017e11e401280290a8a000417982b7005607bc079829704da1492015c025056e0bcc0168041006a02f400a80bf008e02740ba80010bf60c24203804504da08ca012c0310059000600a8041017a00d401680bf000211e4012855d006200a62f993810bf60c240fd82f3056e2e7c1cc846b038d00960128123028203dc15b8236804b012401585fb061200bc02e802504ea00a2012cb57004a2da202ec81922690126203803188d60642017cba117be00963118145056e04c2000c041017e005405e802d006a00bc2ae85f30bf21af4012800100570bcc0fd40018bf60c2401880010a5e106c01582e317ba2f6c2158bd88003053c024815514da000409581aa8093041c15b814680630afc5d14025804a10ba017c041017e17ec00a8309005e048c0a080f705e60adc3118ba8805f00b40208035017a005405f92050bf60c240188d8b0092116431181fb05e600bc53782b7024e068a024c145029604c434b80a4806317ec1848031028a04c434b82b7080e2e82018c5fb06121164311827503f60bcc5b48bdf125200c443e82108057048c0a0816305e60adc2048ba0805311ac0af40158bf600a46f78049006a0174014808b0ba61c6c6f78015017e010405e94170516174c2fd85f30bea19cc11e931d00560e848ec830d06d60d6412f814d011e049c0a58443030a09c40b3408f94c6297c2fe8a60804f022c046815a802b00d42e980291bde4cfc01680410be6156c2ab83ad23e60054119826d011e0b1c0f48026811f37bc5ac808f02ca07a419c81a0811f4cfc013d1dd04ed00562e98041075a17cc2ad808b00524cfc05e85fb2412009c00a8253013a0d748e5827680bb00a46f780bf0ba64cfc01a802d0082050406281ab012a17cc2ad8557075a47cc047805d01e6046419c844d175d025605f80c5006a010405e85fb01ee188c13a80d1012a017438640d18c46174c04580290e3602fc08f8141008217ec20d85d502c610249aa4029805a11ac0144031880e0b8c2978146805300c405f85d3267e00d402080bd0116318c09f80d1032203bc203826d02b205742fa86e30dc200a20aec1c7027e04740e481b3166e3ecc5a04159827e0644203841b02ba18945de4031808200c463180cd83220b1c07740498092191a02ec141058e03ca01ac003006311ac016c0bd026a01042fd808b00ba02fc23c80350612076c0c580310286067415b935b073200b45cf8375075500d62e9804100ba011c04e817508f202fc0188143080e033407e851f0be617d40ac81790a8a1b3c103803504da0b1c110879b0f321f3c3d783d908660c82066c05d008211e42c7862304ea033400882710a8205e2066c143008211e405e8871039608340bc828b0675017606681f30412148c0c58179005a0174297813a84130334020820883e7033402081f30413174c05f80310be61514100c17904da055c0a18201058e001c10f41f38bf60c240668041017a055c0ed818b02f2004c15a812b14ca02fc0a740cd808202f42fd808b009202fc3238309019a053c018866903b6062c53282b7028503362fd830903b6148c297802d0c06033409d4041817e01020b0c46b0061037e235802c808302f402040518c4a308a020c2dd0082062423580de8083010402880de808307cc98187a30f561e943cc887304120bcc06f8041013617ec16e8309056609b407d8321043a1894114814102c60f142978ad708ae0582114c1f304da037c20382e30a5e051c22b8a0081bf07cc16e82b30bf604d40ed81430062062c06f91b283e7026c16f8229046607ca11bc459005d08ce23580ee845b001c070422b88d6))) (q (q (ReplayFast.packedGroup 6 0xc0c180883900be0de4012408b801a09d42038083059a1d7c3ae87b312e24d2c19082ed237606bc48790aa808300342298459080e09d4016808b01060b343af875b0eba1ecc439897106420bb48dd81af121e0102045c45b0f0d02167f8844d1ffd00862828e191c9206cc01040818166003203fc4e7001901e69a2800c80ef476446e856d0c7249ea03ac00d06b60d9c0de88da809b01fc7234031801a13f4026400b80163fb2010ce4d086e391a003c00d016a00340028021034a18bc00384c5016e00040a7803100e5009e013800c80e7131424f942d149500c6097812b1be1008600384c5005a00c2003c005099e11cc006846f0126131401081c109f2008c05b80070cf201cc099890f00da0a9c01ac00d0382503c01a890f0afe4d92039c00d000a024c05b8001025e06b40068005098a02dc0394021801a02dc00284c51042024c0d281f502520084039c14f1491008600680b7001a07d4094800501260694410846f098a00040a7845b08a2127c85090bb14964b4c010852921821894527406d801a00140e0869c80c7003427c800703821484017852907f64d1201ac00d00ce00d4a07403180624f6c00680310792127c05b8005029e0004019c45714fe17a435d4031801a0f24011849f016e00140a780011ca638643348a850a521932010c02121e9008e011800d281e0034033883b0069008e0068013004613e40e080330236003401182ff038213e40b983030b5d008e101800d038202c400d93e5016a018c0079347121e02dc294824d000a00c40d685af244e0b9c37483531c4611ec08191ff0a9a15cc01187d51b8208fa035c00d016e0002030c06f05ca107c14594170a962d8a016c0b500190056173802d0019004e046800d802603a4236800d03a9004e009801480bb04bc96440598a9a238c0444051980e0c4c5c2404f8c72177a026c5d1000d0126a0785791c8a02e48da847f097a01142dc8235070901162aa868e800f02340dc4001909a0fcc05a8001000e0772020d09f007b04bc03d4035811a1c6c29e93e68053001410a400d800200a2002c0b9000a004c00280b902a20032002c0b9006a02e40ad8001000a075201ac46f01d100ce10d852080630fbc59982190b5d006600c918d05f2475a017c08d08c6183c07a8520805311bc0ad400788da00a400385ff1a4900a60148134805b0bfc33e40299b5e02d49ee4027940a13e428e838a804b02d4170401f8a46009400f864b0c7e0d7c1aa852f0f6a0d2471094050dce1532012c0250172009405b8025016a007c2978c9d18d209d41b08355051a192c1af83491c421074651862b0b6d009600f836106be0d541b18331066a0784060815b000202fc05e81eb00ea073c06b828d0c4e09d459e81b3032e05cc29787b51dfe027c71085b6803f009431f835f06aa19441b1832f0052007c016802702b602fc05e852f00ea12043da809f008e026420681b509460534232402d805211cc06140298a5e02dc05c80b50ca20d8c01292d309860234325835f06aa0d2420e8029005a320464d8c9f194632346349263081a02bc644844d180a2d1c2838c0c805b023405a80b9016e00a456694050c960d7c1a4833106664794327863f0ca2191419a840d08e634746868cef18ea498c12e863105720bb405784ff021615bc0ba941f0ebe1d5c3ae87b30fbe25c41908963087100ae2f885b90a9900a631f85e10dca2b3c1aa835f083a320464a8f4b194500961af864b0e1e14c4297802903c2025c03a809f0de20092014c52f06be192c38780290056342c2358d20805714c401580ed19b100ae297853106be0d54206841d0122347c05a8473194100a668d80b527f9009613f840d00a1007e0f0835f06aa19441b18331107646942bd9295001e035c298852f2446250c03a81cf013e21049c9840d019e06d431d8196802b11c4006c46b0019004e000847302b500461ff808880173fbc7fa8fe726363fca004cf211e3a3c7c98d8f14800f02d4000c0090002022c2e681b9002213ec27e8013004a02f40058015019a05fc077803304da0ce400380e1043e17940c440158456009405e800b01aa00f419c846b026a08041368545000e0ba4070818a8023000404585cd0372002c06a801106ea02fc0d38059093a481400481ed002a04fc5d2812303de03cc1498af4802b002c05e8001017e035404585cd034e06e402c9205002a063419c801f033204340638407058e0e64035401f801602f400080bf01aa022c2e681a7037201649028015067200f400f819b04da08b200fc00b031a02f40008011017e035404585cd034e06e402c9205002a15d43b6877122821e344db839903120d342918106802b0354045816d032605bc0b8812702ee101c0538e050415004605e800b01aa00940e9802d002248142a291f3002a05b40c980e502de049c19e401583a6072406a8015031a0ce454a801f20420ac200fc1d31c0a053c0148aea802b074c0e4817d033e41fc136812702ee06cc3bd8495063a2a82008c02503a600b40e480010b9a02f400580d522c20ba4a1a8011002a053c015802f02fa067c83f8127003d00be0e981c9031a0ce43048eed152900b600580d5034d00ae0b8819301ca1df40b740158002022c2e681b905d206048b09435004a074c0e480bd0016026c015816d032603940b781770029) (ReplayFast.packedGroup 6 0xe5403a8041040a02e203ac00500d600dc03a840d0b7e00cc38a80f594f201c45bb40f1811203d438440e9871e1072065c0cb179e2f0c3918bd681c3131c83d40d98e22034682c82e3008d032e3778bcf0e2a1c745e0405b80b63fca064c7c704ad02fe2bc80cc817702a4053c013074a029a057c09b02d20ab2055c11300dd02863568043010d01ce08a931f08b201ca03ac0751fce115c7fb409580b2153420083ff01e61c0c05c85cd01ae036493c408d88de4162040c255021901f604884651e6901ee0898077872a01ba02dc46f03fd011e237801f800a07fa000c01f077a0014016806b00022b7c1aa836300de01dc22b846f14fe04bc6404001803e01ec023805b000202ba023c01f00f60ef41aa8363065e0cd403e806f0206011c0468c9080fb020403e808da7f21224573407d803e324203dccc919fe33ec2458cc680ef11bc051407588a21f62039c453213d015601682a080a72fd43df8c1e80a3045c1ca84e900dd013601080a2806b16f401a40378fda014418a831716dd00d612c8393021900ce53d807116f500a695d93a101a202fc05d8614804300a42358021032a38ea014c04d03a601ac2628e4b0066163c6498c971cde00dc89d8e590162031425380351c1e03342bc8457025e00a4029817503ca1e3443987e114021374133826d0d22172c41b8e2a80a739d464a806b00ee014c11a80950d5e017c300405394ea301c892861f08fe39cc0e6830e809b101c720403588ae04bc0d993590ffe201443987e10f26359c50084db09ba078c9ca805300aa09cc246840524ad00ce0e9806b006e13140978029047211ac737913b1cb20104085806b1ce231443a989710eaa1ecc2368e73192a390420381e303ca06bc0ba809f12a2237417683f701f213bca308e2a804301ac0978e4b0042393c03d875312e200ca010ce4d00d600d40108e08806b3934035812f00e602c401a804c80e739347258e47176a1f8c4b8834d0de5013605c80c5035e129c9f74021825e13140e9802103664fbc25380c4806b017c17681d31c9a394c7258c89098a01ac09780290472032c01a87910f12206c3ef87c3176a391c08380cd0142394201ac06b00670d3471d4029898a01ac24f942d022200cc41481ad00e5001e20d81f7035a001c42b82e316062bf457f804d086239642488df6800f106c0fb81ad161a2bec1718ac50f29000e035800300da028c001800709f202344ad8023000a00a4913803101d214a42d7841b006a0d5c25f863d0eea1ab42a685ea8053000c01482a703b100a600180e109f202344ad83a101ca028c0e6807507220e5400380ab01e2027c00783590172008c04d87d100c60a8c2c68e2d132200a203ac0030742028c00380750546076203ac003011a027c00e800f01c213e44ad80e506b201d405c80cb00460aac2ed80630b1a12fc23d8103286e0e241a0802985aa03242e18028800701ac00280031e0201f4085811908d6394c054858a8217028c09781a9081e3904725840708ae292404a8afa80fb001412b4003800a06a4207800304ae0014294807c812b08d408f407d88360b8c5784017802e17b412140298146505c08a8b5e8007001442e806b000a06a420780a30052000c7208e1f080e04bc52340298052000e001807d08d638ec70483991c6101f62358e53004e0862014c005000606a420783971c1e390473a83991c6a0254085807d0b21000e00281a9081e0e5c05180291c1e000c7208e1f073204bc2038e350242291c582861f1ce64744715807d04da2aaa090c00510b9047e1c6806e805300a408cc005081e06a42358e3b080e14a472a841b023104761ac8357060d04663128b0480df01bc0a9411180de053a086c06f0519010e03782868003010c000405b80b6000202cc71100b1021e84c866080ef1a2c03b403186c600c203ec08700f901d61b18074821702544b7410781720334062853504c2129c28486ef001a118c2e9936502e501260d681a900960e1a009c0130b0900360068013009100460098010805f00bc00640f5802603d207ed3e50019036e00980da81ef1cac00640f38026180a077c01307a103b66f4800c81d70e6c00640e986a60032044c013011102ee00980ba802f004c00b40e591b60032070cad30019037e009811081af097400640d1a87a0032067c013048d0336a07800c818f099400640c59c8a0032061d23500190306687800c817f45fc00640bd9022003205cc90f001902de96e800c816b004c10d40b38d8e0032058d2d3001902be00981fc815b004c0fc40ab92ce0032054ca050019029e41c800c814b06fc006409f8162003204ec0ad00190196032800c8137004c0dc40998606003204bc2f90019025617f800c811f0bec006405b80b60032046c1c10019022e0e2800c80cf02ac006405f815e0032020c067001900c69bb8074804b004c0eb887d044a08c40884019805a116422980410a5e022c00c8275080e39546fa862b031a4bd43c887b326960c9c15b83a91fc1006600684530b1e00b422c80410a5e022c3b9801f1c8e019c2218025056e3f84718881500310096006845908a60104297808b080e09d40168e551c8e45ec726877303a64d2c3d687ab0f621fec3e687c312e21fe49b58e090062392c0ca86d725b60dcc96483db0e52140c3218397035e049419b8e53090e)) (q (ReplayFast.packedGroup 6 0x1b9c31b800128c201ac315802d000a095c010804d0cd610bc17187750d9e39347188e4f04962e3c0638e4704ce0894118828100ae03bc2798125004a037c0f2813d01861e2c3c8878907ba498c3e687b30ffa1f7c3e186ef07b60c8421d850d0e4e0bbc08783770425002e03580070e221ba410b80ad0dce19ac32a842f23524674002802d04ae0b8c20d85e11832303c5fa8c1f01c6301c1bb80d5003210ac19f87bb0aa5002601682570146103429180911c99001e0028107005a001400480d90a46001c0168005081e06a400e871116122bec582871f0e2a2c1c585839311922c648ff8f010a2a2c0457e83b501c22bfa004c007005a001420781a9003a1c4429a800900164c1c02a802b0a9a23242758b0114e20b8c16882568017002401c8007005a001420781a90e22002c0798011005600541208abd062e2b2a005c711000a14d4003802d035200742a680cb09d613c411781010016102482c82e328c6007a005c007005a001420781a90e22038c58487151615002601c8711000a14d4003802d081e06a400e81c30b6203cc06d854d119213ac27885f9045e0ed4080907f01a201f2003c023003a1c440358005005a14d401c800f035e019c02f8013014a153401484e509d600d427886390d4219c40628c1319da006c91081f7000e0024319802f019602bc1734009803a153401a8711119217e41a582b3074e507c1da875d20fe25c49af8009001612447ef402f8a9a19c4027863301960a8c1da9462801f008c01c8711000a14d4016806b00020074007854d0d120e4c01486a1010204341b280e480531c4401180050a6a01ac2a684eb09ca0d3c00e803511921a2401c802d000200a404d89df23f20b9c02a80ca8053118c9bf91dc803706b402482270d99003e29a8001074a03cc044801100f203ac381836506ae118c420801b001e00bc086857700520d0c0d6403980d600743888039011201061b28357008500e6016801d0e22153446483e103060b540654023803a1c44002806b005a148c036802307f6018c2a68393006a138402891ff0d5a033431e811b097e03f41b58049008500be1d28707069205ac00d80ea803b00140358107003a00bc01c804117321c945ca40418e421c8c5c94039803a2de45bd871f16ed00be083801d0a9a00e438880130a6a145402080cf005e00dc04f807300ca198430585c880730074083854d0d161c4400980010a4601640798011074a1c0c076827304d209b407380370072172c2e4860b0136016c0238b8f08ee11fc23e8053081a3f0c2268fc080a7307c60b8bfd030e1a040dd837e808f0074083854d0e22148c07980390b92182c04d85770b96004402c80eb005600b400084c50d16014c33d8445273a477411d804680a7016c388854d074a00b402982e7076d016e18a831f17c21c7c5f1405384da00b413a8053081a0322023ca2518ae103c2c84039820e00742a687110022016400980f301da00dc13a8095005a00e2020c515018900ce0168bd480271c4428c80128057029c079401d80561c4400e85230176011a00ec711003a4b9401580050d6245dc02d401d805600b4002806b0e2201841a580710a6a0074074804100ea0e5405080330e461c74547407580561c4400280710a6a00b4030834b003a010405485c5000201d435692e9012e021c25c80c4803b47fc1b28357011e022c07b86ad013e021c00e8bb309bd01c601580050e2201c2030c02b000a1c4403080718a4602ec20d810280c31c443368ab700560014356941b00b714d41ab8041014203e4019404181e21764067402b800a01ac388804100b6042c01580610cda2adc07a80711e52103403b807b0a6a041428880d680f7000429184eb1082022404d80eb003601ea03bc66d22da1aac2918357011101c605880c509ca45b2030c041021600ac02d807101ae0154016800500d61c4404d80b50bae182c37585c5013e219c9728bb301ea103403040718082042c015805b000a01ac38884630d8a49e406786eb011214d400880ed09e201c407a8037081a4a24042844d0da63fe2015c0ab0216016c02085fb000a01ac38886170c26027402f8099014213c49728051022201dc29a802b016604242828105230a10345bb8c2118462ff45a4827304d21a0c35a83ed07ce1be2050c0a100d502ae085805b000a01ac3888463014213c41ca80510156148429a40a1806601c438b8c4701fe2a3201cc03908de4f4203dc4630d121a84272848480b70104388805b24f2035c2e6807b1e52184c288884080f7173405886a909ca031202dc629005a1cbc3b7802d0c5211ac39740418082011e08581028083044c03d835706ca0d9c002806b0e2214d403b86b10116028402080b9016e2aa4019802d000a01ac07c840d008e016c7e880fb1f81044e03d83570e220d9c016800500d6042c081853523fe01dc356866d176602dc06c8032820701ac388852309e203cc081410b800a041e388841a820b00b400280c880f71c44078800501d201ac03d853509e2040e01980f900e21c5c0828c4680e32a2c6228071172903e6391831f0e3a2e6a019c06b01ea03e42df8715006503e66058715181903d607a8c0680f71c4400280e90a4603e435686b10cda171403a8261060d01d62918711000a03a403580010d120394033820500f601d207cc523023a) (q (ReplayFast.packedGroup 5 0xb400140018012004423980c108de42b485080051fd6000485d803d0e9e1d64041907c8003001c00090ad218200147f5812f016202fc29480cd018a42e42bf80150172003c0e685d3002611fc00686c509fd003e00780010e1642e48568feb025e4ddc08e813926ca12f4037863d14a64e840d98f90802b003c25380051fd606bc92281e2802700040e685d323ba13ec2ad80448023001423980d3265e001ca21846f218214a485c4009906a00b42d0400380060022007c02d00160024001800f080e381a007c009001600b4237800380060132005c52f0016003c01680070b8d003e237800b800e002c0168e548017001c11f4009800a00b42678256800f002400380050119001e00a8013000e1c4437480ad233a0014035800901261b3c0078feb20fa42e4041875f0eba1ff44b88729001642fc8b080bb05c1003e23780088017001400480930e22001c05691a9085e003c10b86e70cd6106c035800b03ca0494024801115d5004e00280090126005401f80150a0a01ac00480bd002e004c214941f0ebe1d743d98971260201742919038802f002428280bd002a001c38886e9015a1b9c33580050836024c312801701ae09340d48b070e321444585401784fa002200ac4730011004e38880070dd202b421791a9000a106c0048093001e004c12681a91609004e00387110dd2079c05686e70c6e10bc8d480050012024c00981a90092076427c80310a460d1400b4013800a00240498711000e02b48d4842f001e0372005c00b0e22002400282e3081234ba005c0070e2202b4373866b233a18ac002841b0ad6301a004c0090016001c38886e9015a467401680d722c20b8401380ba80131c4401680070012004c4734009802a1c44002841b000e02b4373866b005a0064217919d04ae0b8c60c8c0f183e10ac26980091ca500660038711015a1b9c335842f233a0014016825705c6106c3128e5300d21c646084015805a004c00580070e2202b4373866b000a01ac12b82e30836301c6048719181a49fc9968041006d002e0038711015a1b9c335842f23524674002806b005a095c171841b001e002c7258015009a006473885c1160215bc024812500fe079401d8e59275a1e2200cc00500d600b412b800b1c821c44171841b000e1ba43158019180d00560168012801700140168711000e02b48d4842f001e002c009c5230005003e0ba840f03ee012c513400b805a0aec016800504ae01340038711015a1b9c335842f23524674171841b0b3e002c3158625001e39f47298b010a5a01fc024400f88d6003a008c12d160d003e0058711000e1ba406b88410ade02b48ce91610566) (ReplayFast.packedGroup 0 0x1ac019800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30799 : (runProg 6 (evenMask 217) (s30799,get4 s30799 0) p30799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h24 h38 h72 h94 h98 h104 h110 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have u40 := (R u104 Z2011 104)
  have u103 := (R u112 (R u104 (R u72 Z2046 72) 104) 112)
  have u100 := (R u112 (R u104 (R u72 Z2055 72) 104) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R Z7468 u110 110),(R u1 Z3 1)⟩,⟨(R u112 (R u72 Z821 72) 112),Z4642,(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨(R u91 Z1598 91),(R Z5671 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2815,Z6915,Z2815,Z2815⟩⟩,⟨⟨Z175,Z4118,(R (R Z7693 u94 94) u98 98),Z175⟩,⟨Z1030,(R (R Z5017 u100 100) u120 120),Z1030,Z1030⟩,⟨(R u121 Z2106 121),Z6042,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7035,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z508,Z4290,Z7828,Z508⟩,⟨Z1193,Z5142,Z1193,Z1193⟩,⟨Z2348,(R (R Z6548 u98 98) u110 110),Z2348,Z2348⟩,⟨Z3251,(R Z7177 u94 94),Z3251,Z3251⟩⟩,⟨⟨Z677,Z4470,Z677,Z677⟩,⟨(R u27 Z1404 27),(R Z5376 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2632,Z6792,Z2632,Z2632⟩,⟨Z3445,Z7327,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7498,(R u65 Z28 65)⟩,⟨Z906,Z4700,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5748 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2864,Z6942,Z2864,Z2864⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4152 u100 100),(R (R Z7735 u98 98) u110 110),(R (R Z321 u5 5) u8 8)⟩,⟨Z1075,(R Z5069 u120 120),Z1075,Z1075⟩,⟨(R Z2167 u98 98),Z6094,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3092,Z7061,Z3092,Z3092⟩⟩,⟨⟨(R u91 Z558 91),(R Z4332 u100 100),Z7849,(R u91 Z558 91)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5163,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2434 u103 103),(R Z6670 u110 110),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3277,Z7201,Z3277,Z3277⟩⟩,⟨⟨Z702,Z4524,Z702,Z702⟩,⟨Z1487,Z5420,Z1487,Z1487⟩,⟨Z2656,(R Z6835 u94 94),Z2656,Z2656⟩,⟨Z3517,Z7366,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7553 u110 110),(R u1 Z45 1)⟩,⟨Z930,Z4905,Z930,Z930⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5782 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2935 121),(R (R Z6986 u94 94) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4188,(R (R Z7758 u98 98) u110 110),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1102,Z5090,Z1102,Z1102⟩,⟨Z2221,Z6162,Z2221,Z2221⟩,⟨(R u121 Z3138 121),(R Z7089 u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z604,Z4388,Z604,Z604⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨(R u121 Z2532 121),Z6743,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3321,(R Z7254 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z765,(R Z4560 u100 100),Z765,Z765⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨(R (R Z2694 u100 100) u120 120),Z6855,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3572,(R Z7401 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,Z7598,(R u65 Z118 65)⟩,⟨(R u91 Z980 91),(R Z4948 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),(R Z5869 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2952 57),Z7007,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z480,(R Z4240 u120 120),(R Z7782 u110 110),Z480⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5111 u120 120),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2252,Z6366,Z2252,Z2252⟩,⟨Z3186,(R Z7133 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4432 u100 100),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1384 91),Z5318,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2585,Z6772,Z2585,Z2585⟩,⟨Z3382,Z7283,Z3382,Z3382⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4604,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u27 Z1559 27),Z5539,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2753,Z6880,Z2753,Z2753⟩,⟨Z3645,(R Z7440 u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,Z7472,(R u1 Z10 1)⟩,⟨(R u1 Z836 1),Z4674,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u24 Z1621 24),(R Z5714 u100 100),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2831 u39 39),(R Z6922 u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z191 u100 100),Z4128,(R Z7698 u94 94),(R Z191 u100 100)⟩,⟨(R Z1037 u88 88),(R Z5051 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2128,(R Z6062 u98 98),Z2128,Z2128⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7040,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z512,(R Z4300 u120 120),(R Z7833 u110 110),Z512⟩,⟨(R Z1197 u88 88),Z5146,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2403 u39 39) u45 45) u48 48),(R Z6564 u98 98),(R (R (R Z2403 u39 39) u45 45) u48 48),(R (R (R Z2403 u39 39) u45 45) u48 48)⟩,⟨Z3259,Z7183,Z3259,Z3259⟩⟩,⟨⟨Z681,Z4490,Z681,Z681⟩,⟨(R u91 Z1424 91),(R Z5381 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2644,Z6801,Z2644,Z2644⟩,⟨Z3469,(R Z7349 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R Z7519 u94 94),(R u65 Z32 65)⟩,⟨Z914,(R Z4712 u120 120),Z914,Z914⟩,⟨(R u38 Z1724 38),Z5752,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u24 Z2874 24),Z6952,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4160,(R Z7739 u98 98),(R (R Z326 u5 5) u39 39)⟩,⟨Z1089,Z5076,Z1089,Z1089⟩,⟨Z2175,Z6106,Z2175,Z2175⟩,⟨Z3099,Z7069,Z3099,Z3099⟩⟩,⟨⟨Z578,Z4348,Z578,Z578⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5182,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6724,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨(R Z3288 u48 48),Z7211,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4536,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1496 u94 94),(R Z5427 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2660,(R (R Z6842 u98 98) u110 110),Z2660,Z2660⟩,⟨Z3525,Z7379,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,Z7560,(R u65 Z67 65)⟩,⟨Z934,(R Z4911 u100 100),Z934,Z934⟩,⟨Z1820,(R Z5787 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2940 121),(R Z6994 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R Z7762 u98 98),(R u65 Z434 65)⟩,⟨(R u24 Z1107 24),Z5097,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2226,Z6206,Z2226,Z2226⟩,⟨(R u121 Z3149 121),Z7100,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z609,(R Z4406 u120 120),Z609,Z609⟩,⟨(R Z1356 u94 94),(R Z5264 u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2554,Z6750,Z2554,Z2554⟩,⟨Z3339,(R Z7259 u110 110),Z3339,Z3339⟩⟩,⟨⟨Z772,(R (R Z4574 u100 100) u120 120),Z772,Z772⟩,⟨Z1514,(R (R Z5469 u100 100) u120 120),Z1514,Z1514⟩,⟨(R (R Z2698 u100 100) u120 120),Z6866,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3589,Z7406,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,Z7616,(R u65 Z129 65)⟩,⟨(R u24 Z995 24),Z4957,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5954,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2956 57),Z7019,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z488,Z4248,Z7787,Z488⟩,⟨(R Z1146 u94 94),Z5115,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2259,(R Z6406 u94 94),Z2259,Z2259⟩,⟨(R (R Z3208 u94 94) u110 110),Z7138,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z660,Z4440,Z660,Z660⟩,⟨(R u91 Z1389 91),(R Z5336 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2591 u98 98),Z6776,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3388,Z7290,Z3388,Z3388⟩⟩,⟨⟨(R u112 Z807 112),Z4612,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u27 Z1566 27),(R Z5550 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,Z6894,Z2771,Z2771⟩,⟨Z3658,(R Z7446 u98 98),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7477 u110 110),(R u65 Z20 65)⟩,⟨(R u65 Z868 65),Z4682,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1642,Z5722,Z1642,Z1642⟩,⟨Z2850,Z6927,Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4136,(R (R Z7718 u94 94) u110 110),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1042,Z5057,Z1042,Z1042⟩,⟨Z2135,Z6074,Z2135,Z2135⟩,⟨Z3052,(R Z7047 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z541 91),Z4308,(R Z7837 u110 110),(R u91 Z541 91)⟩,⟨(R u24 Z1205 24),(R Z5151 u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u112 Z2411 112),Z6588,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3264,(R Z7191 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z685,Z4506,Z685,Z685⟩,⟨(R u91 Z1428 91),Z5409,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2648,(R Z6812 u110 110),Z2648,Z2648⟩,⟨Z3473,(R (R Z7356 u98 98) u110 110),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z7527 u98 98),(R u1 Z36 1)⟩,⟨Z921,(R Z4720 u120 120),Z921,Z921⟩,⟨Z1773,(R (R Z5764 u100 100) u120 120),Z1773,Z1773⟩,⟨(R u57 Z2916 57),(R Z6961 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4172,(R Z7750 u98 98),(R Z352 u103 103)⟩,⟨Z1094,Z5082,Z1094,Z1094⟩,⟨Z2195,(R Z6128 u94 94),Z2195,Z2195⟩,⟨Z3103,Z7075,Z3103,Z3103⟩⟩,⟨⟨Z587,Z4364,Z587,Z587⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5189 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 (R u104 Z2479 104) 112),Z6731,(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨(R u112 Z3296 112),(R (R Z7242 u94 94) u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z726,Z4544,Z726,Z726⟩,⟨Z1502,Z5441,Z1502,Z1502⟩,⟨Z2664,(R Z6846 u98 98),Z2664,Z2664⟩,⟨Z3548,(R Z7384 u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4050,(R Z7585 u94 94),(R u1 Z89 1)⟩,⟨(R u27 Z954 27),Z4918,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1827,(R Z5813 u120 120),Z1827,Z1827⟩,⟨(R u121 Z2944 121),(R Z6998 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4214 u100 100),(R Z7766 u98 98),(R u65 Z450 65)⟩,⟨(R u24 Z1111 24),Z5101,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2233,(R Z6312 u98 98),Z2233,Z2233⟩,⟨Z3166,(R Z7121 u94 94),Z3166,Z3166⟩⟩,⟨⟨Z614,Z4414,Z614,Z614⟩,⟨(R u27 Z1374 27),(R Z5274 u100 100),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2563,Z6757,Z2563,Z2563⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩,⟨⟨Z776,(R Z4584 u100 100),Z776,Z776⟩,⟨Z1518,(R Z5505 u120 120),Z1518,Z1518⟩,⟨(R u101 Z2734 101),(R Z6871 u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3613,(R Z7413 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z4100,Z7623,Z161⟩,⟨Z1005,Z4980,Z1005,Z1005⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6002,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2976 121),(R Z7023 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z497,Z4266,(R Z7819 u110 110),Z497⟩,⟨(R u24 Z1151 24),Z5127,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u112 Z2268 112),(R (R Z6494 u94 94) u98 98),(R u112 Z2268 112),(R u112 Z2268 112)⟩,⟨Z3219,Z7156,Z3219,Z3219⟩⟩,⟨⟨Z669,(R Z4454 u120 120),Z669,Z669⟩,⟨(R u27 Z1395 27),Z5364,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2600,(R Z6782 u94 94),Z2600,Z2600⟩,⟨Z3415,(R Z7301 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u112 Z813 112),Z4620,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u91 Z1584 91),Z5596,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6902,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3715,(R Z7450 u98 98),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7483,(R u65 Z24 65)⟩,⟨Z898,Z4690,Z898,Z898⟩,⟨(R Z1655 u94 94),(R Z5739 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6936 u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4144,(R (R Z7722 u94 94) u110 110),(R u72 Z284 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5062,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2147,(R Z6080 u110 110),Z2147,Z2147⟩,⟨Z3075,Z7054,Z3075,Z3075⟩⟩,⟨⟨(R u91 Z550 91),Z4320,(R Z7842 u110 110),(R u91 Z550 91)⟩,⟨(R u24 Z1212 24),(R Z5155 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u112 Z2418 112),Z6640,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3269,(R Z7196 u110 110),Z3269,Z3269⟩⟩,⟨⟨Z689,(R Z4516 u100 100),Z689,Z689⟩,⟨Z1455,Z5415,Z1455,Z1455⟩,⟨Z2652,(R (R Z6829 u94 94) u98 98),Z2652,Z2652⟩,⟨Z3491,(R Z7360 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7546 u110 110),(R u1 Z40 1)⟩,⟨Z926,Z4728,Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5776 u100 100),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2931 121),Z6970,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4180,(R (R Z7754 u98 98) u110 110),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u24 Z1098 24),Z5086,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2214,(R Z6148 u110 110),Z2214,Z2214⟩,⟨(R u57 Z3118 57),Z7081,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z591,Z4378,Z591,Z591⟩,⟨Z1324,Z5194,Z1324,Z1324⟩,⟨(R u121 Z2516 121),Z6735,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u112 Z3306 112),(R Z7250 u98 98),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z739,Z4552,Z739,Z739⟩,⟨Z1506,Z5455,Z1506,Z1506⟩,⟨Z2675,Z6851,Z2675,Z2675⟩,⟨Z3566,Z7388,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4060,(R Z7593 u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),Z4934,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1834,Z5854,Z1834,Z1834⟩,⟨(R u57 Z2948 57),(R Z7003 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z471,Z4222,Z7778,Z471⟩,⟨Z1127,Z5106,Z1127,Z1127⟩,⟨Z2243,(R Z6326 u110 110),Z2243,Z2243⟩,⟨Z3178,(R Z7128 u98 98),Z3178,Z3178⟩⟩,⟨⟨Z621,Z4424,Z621,Z621⟩,⟨(R u91 Z1380 91),Z5314,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2574,Z6762,Z2574,Z2574⟩,⟨Z3373,(R Z7279 u110 110),Z3373,Z3373⟩⟩,⟨⟨Z783,Z4592,Z783,Z783⟩,⟨Z1524,(R Z5532 u100 100),Z1524,Z1524⟩,⟨(R u101 Z2742 101),Z6875,(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3619,Z7422,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z165,Z4110,(R (R Z7688 u94 94) u98 98),Z165⟩,⟨Z1018,(R Z5008 u120 120),Z1018,Z1018⟩,⟨(R u57 Z2067 57),Z6012,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),Z7028,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z501,(R Z4276 u100 100),Z7823,Z501⟩,⟨Z1186,Z5136,Z1186,Z1186⟩,⟨(R u101 Z2317 101),(R Z6508 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3237,(R Z7161 u110 110),Z3237,Z3237⟩⟩,⟨⟨Z673,Z4462,Z673,Z673⟩,⟨(R u27 Z1399 27),Z5370,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2623,(R Z6787 u110 110),Z2623,Z2623⟩,⟨Z3437,(R Z7310 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u72 Z817 72),(R Z4634 u120 120),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1591 91),(R Z5616 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6910,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3727,(R Z7455 u110 110),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7469,(R u1 Z5 1)⟩,⟨(R u112 Z822 112),Z4644,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1606,(R Z5708 u100 100),Z1606,Z1606⟩,⟨Z2824,Z6916,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z178 72),Z4122,(R (R Z7694 u94 94) u98 98),(R u72 Z178 72)⟩,⟨Z1031,(R Z5020 u100 100),Z1031,Z1031⟩,⟨(R u121 Z2109 121),Z6050,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7037,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z509,Z4292,Z7829,Z509⟩,⟨Z1194,Z5143,Z1194,Z1194⟩,⟨(R (R Z2352 u45 45) u48 48),(R Z6550 u98 98),(R (R Z2352 u45 45) u48 48),(R (R Z2352 u45 45) u48 48)⟩,⟨Z3252,(R Z7178 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z678,Z4472,Z678,Z678⟩,⟨(R u91 Z1421 91),(R Z5377 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2639,Z6797,Z2639,Z2639⟩,⟨Z3446,(R (R Z7343 u94 94) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R (R Z7512 u94 94) u98 98),(R u65 Z29 65)⟩,⟨Z909,Z4704,Z909,Z909⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5749 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u24 Z2866 24),Z6946,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4154,(R Z7736 u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1077,Z5070,Z1077,Z1077⟩,⟨(R (R Z2168 u98 98) u110 110),Z6098,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3094,(R Z7062 u110 110),Z3094,Z3094⟩⟩,⟨⟨Z560,Z4336,Z560,Z560⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5179 u120 120),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u112 (R u104 Z2466 104) 112),Z6714,(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3279,(R Z7205 u98 98),Z3279,Z3279⟩⟩,⟨⟨(R Z718 u94 94),Z4530,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1493,(R Z5421 u100 100),Z1493,Z1493⟩,⟨Z2657,(R Z6837 u94 94),Z2657,Z2657⟩,⟨Z3519,Z7368,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7555 u110 110),(R u65 Z63 65)⟩,⟨Z931,Z4908,Z931,Z931⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5783 u100 100) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2937 121),(R Z6988 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4192,(R Z7759 u98 98),(R (R u72 Z400 72) u88 88)⟩,⟨Z1103,Z5091,Z1103,Z1103⟩,⟨Z2222,Z6166,Z2222,Z2222⟩,⟨(R u121 Z3142 121),Z7090,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z605,Z4398,Z605,Z605⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨Z2537,Z6745,Z2537,Z2537⟩,⟨Z3326,(R Z7255 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z766,(R Z4566 u100 100),Z766,Z766⟩,⟨Z1511,Z5463,Z1511,Z1511⟩,⟨(R Z2695 u120 120),(R Z6863 u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3577,Z7402,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4082 u100 100),(R Z7612 u110 110),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z4951,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),(R Z5870 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2953 57),(R Z7016 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z481,Z4242,(R Z7783 u110 110),Z481⟩,⟨(R (R Z1143 u88 88) u94 94),Z5112,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2253,Z6374,Z2253,Z2253⟩,⟨Z3195,(R Z7134 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4434,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1385 91),Z5321,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2588 u98 98),(R Z6773 u110 110),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4606 u120 120),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1560 27),Z5540,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2764,Z6881,Z2764,Z2764⟩,⟨Z3647,(R Z7441 u94 94),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7474 u110 110),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),Z4676,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,(R Z5715 u100 100),Z1622,Z1622⟩,⟨Z2843,Z6923,Z2843,Z2843⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4130,(R (R Z7712 u94 94) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1038 u88 88),(R Z5052 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2130,(R Z6064 u98 98),Z2130,Z2130⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7042 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4302,(R Z7834 u110 110),(R u27 Z518 27)⟩,⟨(R Z1198 u88 88),Z5147,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),(R Z6566 u98 98),(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨Z3260,Z7184,Z3260,Z3260⟩⟩,⟨⟨Z682,(R Z4498 u120 120),Z682,Z682⟩,⟨(R u91 Z1425 91),(R Z5404 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2645,Z6802,Z2645,Z2645⟩,⟨Z3470,(R Z7352 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R Z7524 u98 98),(R u65 Z33 65)⟩,⟨Z916,(R Z4714 u120 120),Z916,Z916⟩,⟨Z1726,(R Z5756 u100 100),Z1726,Z1726⟩,⟨(R u24 Z2877 24),(R Z6953 u110 110),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u72 Z331 72),Z4166,(R Z7740 u98 98),(R u72 Z331 72)⟩,⟨Z1091,Z5077,Z1091,Z1091⟩,⟨Z2191,Z6110,Z2191,Z2191⟩,⟨Z3100,(R Z7071 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z580,(R Z4356 u120 120),Z580,Z580⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5184,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 (R u104 Z2470 104) 112),(R Z6725 u110 110),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,⟨Z3291,(R (R Z7238 u94 94) u98 98),Z3291,Z3291⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4538 u120 120),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1498 u94 94),Z5431,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2661,(R Z6843 u98 98),Z2661,Z2661⟩,⟨Z3545,Z7380,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R (R Z7578 u94 94) u98 98),(R u65 Z69 65)⟩,⟨Z935,Z4912,Z935,Z935⟩,⟨Z1821,(R Z5788 u100 100),Z1821,Z1821⟩,⟨(R u121 Z2941 121),(R (R Z6995 u98 98) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4204,(R Z7763 u98 98),(R u65 Z437 65)⟩,⟨(R u24 Z1108 24),(R Z5098 u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2227,(R Z6210 u110 110),Z2227,Z2227⟩,⟨(R u121 Z3150 121),(R Z7101 u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z610,(R Z4408 u120 120),Z610,Z610⟩,⟨(R Z1358 u94 94),Z5266,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2557,(R Z6753 u94 94),Z2557,Z2557⟩,⟨Z3341,Z7263,Z3341,Z3341⟩⟩,⟨⟨Z773,(R (R Z4576 u100 100) u120 120),Z773,Z773⟩,⟨Z1515,(R Z5470 u100 100),Z1515,Z1515⟩,⟨(R (R Z2699 u100 100) u120 120),Z6868,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3598,Z7407,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,Z7617,(R u65 Z130 65)⟩,⟨Z999,(R Z4969 u100 100),Z999,Z999⟩,⟨(R u38 (R u37 Z1910 37) 38),Z5958,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u121 Z2973 121),Z7020,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z489,Z4256,Z7790,Z489⟩,⟨(R (R Z1147 u88 88) u94 94),Z5116,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u112 Z2261 112),(R Z6410 u98 98),(R u112 Z2261 112),(R u112 Z2261 112)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7141,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z665,Z4446,Z665,Z665⟩,⟨(R u91 Z1390 91),Z5341,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2592 u98 98),Z6777,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3390,(R Z7296 u94 94),Z3390,Z3390⟩⟩,⟨⟨(R u72 Z808 72),Z4614,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1571 27),(R Z5555 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2784,(R Z6895 u110 110),Z2784,Z2784⟩,⟨Z3708,(R (R Z7447 u98 98) u110 110),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7478 u110 110),(R u65 Z21 65)⟩,⟨(R u65 Z875 65),Z4684,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1651,Z5723,Z1651,Z1651⟩,⟨(R (R Z2853 u103 103) u120 120),Z6930,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z4138,(R (R Z7719 u94 94) u110 110),Z247⟩,⟨(R Z1063 u5 5),Z5059,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2138,(R Z6077 u110 110),Z2138,Z2138⟩,⟨Z3069,Z7049,Z3069,Z3069⟩⟩,⟨⟨(R u91 Z544 91),Z4310,(R Z7839 u110 110),(R u91 Z544 91)⟩,⟨(R u24 Z1206 24),(R Z5152 u100 100),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u112 Z2412 112),(R Z6630 u110 110),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3265,(R Z7192 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z686,Z4508,Z686,Z686⟩,⟨(R u91 Z1429 91),(R Z5412 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2649,Z6813,Z2649,Z2649⟩,⟨Z3475,(R Z7357 u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7528 u98 98),(R u1 Z37 1)⟩,⟨Z922,Z4722,Z922,Z922⟩,⟨Z1774,(R Z5767 u100 100),Z1774,Z1774⟩,⟨(R u57 Z2917 57),Z6964,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4174 u120 120),(R Z7751 u98 98),(R u72 Z381 72)⟩,⟨Z1095,Z5083,Z1095,Z1095⟩,⟨Z2198,(R Z6130 u98 98),Z2198,Z2198⟩,⟨Z3105,(R Z7076 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z588,Z4368,Z588,Z588⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5190,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z6732,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,⟨Z3297,(R Z7244 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z728,Z4546,Z728,Z728⟩,⟨Z1503,Z5443,Z1503,Z1503⟩,⟨Z2665,(R Z6847 u98 98),Z2665,Z2665⟩,⟨Z3550,(R Z7385 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R Z7590 u98 98),(R u1 Z90 1)⟩,⟨(R u91 Z964 91),Z4926,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1828,Z5816,Z1828,Z1828⟩,⟨(R u121 Z2945 121),(R Z6999 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z455,(R Z4216 u100 100),(R Z7767 u98 98),Z455⟩,⟨Z1112,Z5103,Z1112,Z1112⟩,⟨Z2237,Z6314,Z2237,Z2237⟩,⟨Z3172,(R (R Z7122 u94 94) u110 110),Z3172,Z3172⟩⟩,⟨⟨Z616,Z4416,Z616,Z616⟩,⟨(R u27 Z1377 27),(R Z5276 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2564,(R Z6758 u110 110),Z2564,Z2564⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨Z777,(R Z4586 u100 100),Z777,Z777⟩,⟨Z1519,Z5506,Z1519,Z1519⟩,⟨(R u101 Z2736 101),(R Z6872 u110 110),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3614,Z7416,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4102,Z7626,(R Z162 u8 8)⟩,⟨(R u24 Z1006 24),(R Z4981 u100 100),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6004,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2977 121),(R Z7024 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z498,Z4268,(R Z7820 u110 110),Z498⟩,⟨(R u24 Z1152 24),Z5132,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2273 u100 100),(R (R Z6496 u94 94) u98 98),(R Z2273 u100 100),(R Z2273 u100 100)⟩,⟨Z3232,(R Z7158 u110 110),Z3232,Z3232⟩⟩,⟨⟨Z670,(R Z4456 u120 120),Z670,Z670⟩,⟨(R u27 Z1396 27),Z5365,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2616,(R Z6783 u98 98),Z2616,Z2616⟩,⟨Z3417,Z7303,Z3417,Z3417⟩⟩,⟨⟨(R u72 Z814 72),Z4626,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1585 91),Z5599,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6906 u94 94),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3716,(R Z7451 u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R Z7490 u94 94),(R u65 Z25 65)⟩,⟨Z901,Z4692,Z901,Z901⟩,⟨(R (R Z1656 u88 88) u94 94),Z5740,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2858 u103 103),Z6937,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),Z4146,(R Z7726 u94 94),(R u72 Z287 72)⟩,⟨Z1069,(R Z5063 u100 100),Z1069,Z1069⟩,⟨Z2159,Z6082,Z2159,Z2159⟩,⟨Z3076,Z7055,Z3076,Z3076⟩⟩,⟨⟨(R u91 Z554 91),Z4324,Z7845,(R u91 Z554 91)⟩,⟨(R u24 Z1214 24),(R Z5156 u100 100),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2420,(R Z6654 u110 110),Z2420,Z2420⟩,⟨Z3271,Z7197,Z3271,Z3271⟩⟩,⟨⟨Z690,Z4518,Z690,Z690⟩,⟨Z1469,Z5417,Z1469,Z1469⟩,⟨Z2653,(R Z6830 u94 94),Z2653,Z2653⟩,⟨Z3493,(R Z7361 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7547,(R u1 Z41 1)⟩,⟨Z927,Z4730,Z927,Z927⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z5778 u100 100),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u121 Z2932 121),(R (R Z6982 u94 94) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z390 72),Z4182,(R (R Z7755 u98 98) u110 110),(R u72 Z390 72)⟩,⟨(R u24 Z1099 24),Z5087,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨(R u121 Z3132 121),Z7082,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z593,Z4380,Z593,Z593⟩,⟨Z1329,Z5197,Z1329,Z1329⟩,⟨(R u121 Z2523 121),(R Z6737 u94 94),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u112 Z3309 112),(R (R Z7251 u98 98) u110 110),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨Z745,(R Z4554 u100 100),Z745,Z745⟩,⟨Z1507,Z5456,Z1507,Z1507⟩,⟨Z2677,Z6852,Z2677,Z2677⟩,⟨Z3568,Z7389,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R Z7594 u98 98),(R u65 Z115 65)⟩,⟨(R u91 Z973 91),Z4941,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1838,(R Z5857 u120 120),Z1838,Z1838⟩,⟨(R u57 Z2949 57),Z7004,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z472,Z4224,Z7779,Z472⟩,⟨Z1128,Z5107,Z1128,Z1128⟩,⟨(R Z2245 u48 48),(R Z6328 u110 110),(R Z2245 u48 48),(R Z2245 u48 48)⟩,⟨Z3179,(R Z7130 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R Z639 u5 5),Z4426,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1381 91),Z5315,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2578,Z6763,Z2578,Z2578⟩,⟨Z3375,(R Z7280 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z789,Z4598,Z789,Z789⟩,⟨Z1526,Z5533,Z1526,Z1526⟩,⟨(R u101 Z2745 101),Z6876,(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3620,(R (R Z7434 u94 94) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4112,(R (R Z7690 u94 94) u98 98),(R Z166 u8 8)⟩,⟨Z1019,Z5010,Z1019,Z1019⟩,⟨(R u121 Z2093 121),Z6016,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),Z7029,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z504,Z4278,Z7824,Z504⟩,⟨Z1188,(R Z5138 u100 100),Z1188,Z1188⟩,⟨(R u101 Z2320 101),(R Z6542 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3239,(R Z7162 u110 110),Z3239,Z3239⟩⟩,⟨⟨Z674,Z4464,Z674,Z674⟩,⟨(R u27 Z1400 27),Z5371,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2626,Z6788,Z2626,Z2626⟩,⟨Z3439,Z7313,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u72 Z818 72) 112),(R Z4636 u120 120),(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨(R u91 Z1592 91),(R Z5653 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,(R Z6911 u110 110),Z2806,Z2806⟩,⟨Z3743,Z7456,Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,Z7470,(R u1 Z6 1)⟩,⟨(R u112 (R u72 Z823 72) 112),Z4646,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨(R u24 Z1614 24),(R Z5709 u100 100),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R (R Z2829 u39 39) u53 53),Z6917,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z181,Z4124,(R (R Z7695 u94 94) u98 98),Z181⟩,⟨Z1035,(R Z5025 u120 120),Z1035,Z1035⟩,⟨Z2112,Z6052,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7038,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z510,Z4296,Z7830,Z510⟩,⟨(R Z1195 u88 88),(R Z5144 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2382,(R Z6554 u98 98),Z2382,Z2382⟩,⟨Z3257,Z7179,Z3257,Z3257⟩⟩,⟨⟨Z679,(R Z4476 u100 100),Z679,Z679⟩,⟨(R u91 Z1422 91),(R (R Z5378 u100 100) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2641,Z6799,Z2641,Z2641⟩,⟨Z3447,(R Z7346 u94 94),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7515 u94 94),(R u65 Z30 65)⟩,⟨Z910,Z4706,Z910,Z910⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5750,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u24 Z2868 24),(R Z6948 u94 94),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4156,(R Z7737 u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1079,Z5073,Z1079,Z1079⟩,⟨(R (R Z2169 u98 98) u110 110),Z6102,(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨Z3095,Z7067,Z3095,Z3095⟩⟩,⟨⟨Z565,Z4340,Z565,Z565⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5180,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u112 Z2467 112),(R Z6721 u98 98),(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3282,Z7208,Z3282,Z3282⟩⟩,⟨⟨(R Z719 u110 110),Z4532,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1494 u94 94),Z5422,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2658,(R Z6839 u98 98),Z2658,Z2658⟩,⟨Z3521,(R Z7377 u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7556 u110 110),(R u65 Z64 65)⟩,⟨Z932,Z4909,Z932,Z932⟩,⟨(R Z1815 u100 100),(R (R Z5784 u100 100) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2938 121),(R Z6989 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z406,Z4196,(R Z7760 u98 98),Z406⟩,⟨Z1104,Z5093,Z1104,Z1104⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨(R u121 Z3143 121),(R Z7096 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z606,Z4400,Z606,Z606⟩,⟨(R Z1354 u94 94),(R Z5231 u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2541,Z6748,Z2541,Z2541⟩,⟨Z3331,(R Z7256 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z770,(R Z4568 u100 100),Z770,Z770⟩,⟨Z1512,(R Z5464 u100 100),Z1512,Z1512⟩,⟨(R (R Z2696 u100 100) u120 120),Z6864,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3578,Z7404,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4084 u100 100),Z7613,(R u65 Z126 65)⟩,⟨Z985,Z4952,Z985,Z985⟩,⟨(R u101 Z1902 101),(R Z5871 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2954 57),Z7017,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z482,Z4244,(R Z7785 u110 110),Z482⟩,⟨(R Z1144 u88 88),Z5113,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u112 Z2255 112),Z6376,(R u112 Z2255 112),(R u112 Z2255 112)⟩,⟨(R Z3205 u110 110),(R Z7135 u98 98),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z647,Z4436,Z647,Z647⟩,⟨(R u91 Z1387 91),(R Z5323 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2589,Z6774,Z2589,Z2589⟩,⟨Z3385,Z7285,Z3385,Z3385⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4608 u120 120),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1564 27),(R Z5542 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2766,Z6882,Z2766,Z2766⟩,⟨Z3651,(R Z7443 u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3780,(R Z7475 u110 110),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z862 65),(R Z4678 u120 120),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u24 Z1626 24),(R Z5716 u100 100),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2845,Z6925,Z2845,Z2845⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4132,(R Z7714 u94 94),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1040 u88 88),(R Z5053 u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2131,Z6066,Z2131,Z2131⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7043 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4304,(R Z7835 u110 110),(R u27 Z522 27)⟩,⟨(R Z1199 u88 88),(R Z5148 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),(R Z6578 u110 110),(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨Z3262,Z7186,Z3262,Z3262⟩⟩,⟨⟨Z683,(R Z4500 u120 120),Z683,Z683⟩,⟨(R u91 Z1426 91),Z5405,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2646,Z6805,Z2646,Z2646⟩,⟨Z3471,(R Z7353 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R (R Z7525 u98 98) u110 110),(R u65 Z34 65)⟩,⟨Z918,(R Z4716 u120 120),Z918,Z918⟩,⟨(R Z1736 u33 33),(R (R Z5757 u100 100) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2880 u40 40),Z6956,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u72 Z332 72),Z4168,(R (R Z7748 u98 98) u110 110),(R u72 Z332 72)⟩,⟨Z1092,(R Z5078 u100 100),Z1092,Z1092⟩,⟨Z2193,Z6112,Z2193,Z2193⟩,⟨Z3101,(R Z7072 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z582,Z4358,Z582,Z582⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5187 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 Z2471 112),Z6727,(R u112 Z2471 112),(R u112 Z2471 112)⟩,⟨(R u112 Z3293 112),(R Z7239 u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4540 u120 120),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1499,Z5432,Z1499,Z1499⟩,⟨Z2662,(R Z6844 u98 98),Z2662,Z2662⟩,⟨Z3546,Z7381,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3890,(R Z7581 u94 94),(R Z87 u98 98)⟩,⟨(R u27 Z941 27),Z4913,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1822,(R Z5811 u120 120),Z1822,Z1822⟩,⟨(R u121 Z2942 121),(R Z6996 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4210,(R Z7764 u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1109 24),Z5099,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2231,Z6230,Z2231,Z2231⟩,⟨Z3155,Z7103,Z3155,Z3155⟩⟩,⟨⟨Z612,Z4410,Z612,Z612⟩,⟨(R u27 Z1364 27),(R Z5268 u100 100),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2560,(R Z6754 u98 98),Z2560,Z2560⟩,⟨Z3351,Z7264,Z3351,Z3351⟩⟩,⟨⟨Z774,(R Z4578 u100 100),Z774,Z774⟩,⟨Z1516,(R Z5472 u100 100),Z1516,Z1516⟩,⟨(R u101 Z2729 101),(R Z6869 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3599,Z7408,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z139,Z4092,(R Z7621 u110 110),Z139⟩,⟨(R u24 Z1001 24),Z4970,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u38 (R u37 Z1911 37) 38),Z5994,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u121 Z2974 121),Z7021,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z491,Z4260,Z7791,Z491⟩,⟨Z1148,(R Z5117 u100 100),Z1148,Z1148⟩,⟨(R u112 Z2262 112),Z6414,(R u112 Z2262 112),(R u112 Z2262 112)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7153,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z666,Z4448,Z666,Z666⟩,⟨(R u91 Z1391 91),Z5352,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2593 u98 98),Z6778,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3412,(R Z7297 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u112 Z810 112),Z4616,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u27 Z1572 27),(R Z5583 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2788,Z6900,Z2788,Z2788⟩,⟨Z3712,(R Z7448 u98 98),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7480,(R u65 Z22 65)⟩,⟨Z878,Z4686,Z878,Z878⟩,⟨(R (R Z1653 u88 88) u94 94),Z5724,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6931,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4140,(R (R Z7720 u94 94) u110 110),(R u38 Z267 38)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5060,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2140,(R Z6078 u110 110),Z2140,Z2140⟩,⟨Z3073,Z7051,Z3073,Z3073⟩⟩,⟨⟨(R u91 Z546 91),Z4312,(R Z7840 u110 110),(R u91 Z546 91)⟩,⟨(R u24 Z1208 24),(R (R Z5153 u100 100) u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u112 Z2414 112),(R Z6632 u110 110),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3266,Z7193,Z3266,Z3266⟩⟩,⟨⟨Z687,Z4510,Z687,Z687⟩,⟨(R u91 Z1430 91),(R Z5413 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2650,Z6814,Z2650,Z2650⟩,⟨Z3488,(R Z7358 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7530 u98 98),(R u1 Z38 1)⟩,⟨Z924,Z4724,Z924,Z924⟩,⟨Z1775,(R Z5774 u100 100),Z1775,Z1775⟩,⟨(R u57 Z2924 57),(R Z6965 u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4176 u120 120),(R Z7752 u98 98),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u24 Z1096 24),(R Z5084 u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2201,Z6142,Z2201,Z2201⟩,⟨(R u57 Z3106 57),Z7077,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z589,Z4372,Z589,Z589⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5192,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 (R Z2484 u110 110) 112),Z6733,(R u112 (R Z2484 u110 110) 112),(R u112 (R Z2484 u110 110) 112)⟩,⟨(R u112 Z3300 112),(R Z7246 u94 94),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨Z733,Z4548,Z733,Z733⟩,⟨Z1504,Z5452,Z1504,Z1504⟩,⟨Z2666,Z6849,Z2666,Z2666⟩,⟨Z3563,(R Z7386 u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R (R Z7591 u98 98) u110 110),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z4928,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1832,(R Z5832 u120 120),Z1832,Z1832⟩,⟨Z2946,(R Z7000 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4218,(R Z7776 u110 110),Z459⟩,⟨Z1113,Z5104,Z1113,Z1113⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨Z3173,(R Z7124 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z617,Z4418,Z617,Z617⟩,⟨(R u91 Z1378 91),Z5282,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2567,Z6759,Z2567,Z2567⟩,⟨Z3357,Z7276,Z3357,Z3357⟩⟩,⟨⟨Z778,(R Z4588 u100 100),Z778,Z778⟩,⟨Z1520,Z5507,Z1520,Z1520⟩,⟨(R u101 Z2738 101),(R Z6873 u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3615,(R Z7417 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4106 u120 120),Z7628,(R Z163 u8 8)⟩,⟨(R u24 Z1008 24),(R Z5002 u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6006 u110 110),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2978 121),(R Z7025 u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z499,Z4270,(R Z7821 u110 110),Z499⟩,⟨(R u24 Z1158 24),(R Z5134 u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2313 101),(R Z6500 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,(R Z7159 u110 110),Z3233,Z3233⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨(R u27 Z1397 27),Z5367,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2619,Z6784,Z2619,Z2619⟩,⟨Z3432,Z7304,Z3432,Z3432⟩⟩,⟨⟨Z815,Z4628,Z815,Z815⟩,⟨(R u91 Z1586 91),(R Z5604 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6907 u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3721,(R Z7452 u98 98),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R Z7491 u98 98),(R u65 Z26 65)⟩,⟨Z904,(R Z4696 u120 120),Z904,Z904⟩,⟨(R Z1657 u88 88),Z5742,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2861,Z6939,Z2861,Z2861⟩⟩,⟨⟨(R Z298 u102 102),Z4148,(R Z7731 u94 94),(R Z298 u102 102)⟩,⟨Z1070,Z5064,Z1070,Z1070⟩,⟨(R (R Z2164 u98 98) u110 110),Z6086,(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨Z3077,(R Z7057 u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u91 Z555 91),Z4326,Z7846,(R u91 Z555 91)⟩,⟨(R u24 Z1216 24),Z5159,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2424,(R Z6662 u110 110),Z2424,Z2424⟩,⟨Z3273,Z7198,Z3273,Z3273⟩⟩,⟨⟨Z691,Z4520,Z691,Z691⟩,⟨Z1470,Z5418,Z1470,Z1470⟩,⟨Z2654,(R Z6832 u94 94),Z2654,Z2654⟩,⟨Z3495,Z7363,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,Z7549,(R u1 Z43 1)⟩,⟨Z928,Z4732,Z928,Z928⟩,⟨Z1811,(R (R Z5779 u100 100) u120 120),Z1811,Z1811⟩,⟨(R u121 Z2933 121),(R Z6983 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4184,(R (R Z7756 u98 98) u110 110),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1100,Z5088,Z1100,Z1100⟩,⟨Z2219,Z6154,Z2219,Z2219⟩,⟨(R u121 Z3136 121),(R Z7084 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z595,(R Z4384 u100 100),Z595,Z595⟩,⟨Z1330,(R Z5204 u120 120),Z1330,Z1330⟩,⟨(R u121 Z2525 121),(R Z6738 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3312 u120 120),(R Z7252 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z761,(R Z4556 u100 100),Z761,Z761⟩,⟨Z1508,(R Z5460 u120 120),Z1508,Z1508⟩,⟨Z2682,Z6853,Z2682,Z2682⟩,⟨Z3569,Z7390,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R Z7595 u98 98),(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z4946,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1844 u40 40),(R Z5863 u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2950 57),Z7005,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z475,Z4230,Z7780,Z475⟩,⟨Z1131,Z5109,Z1131,Z1131⟩,⟨(R Z2248 u48 48),Z6340,(R Z2248 u48 48),(R Z2248 u48 48)⟩,⟨Z3180,(R (R Z7131 u98 98) u110 110),Z3180,Z3180⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4428,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1382 91),Z5316,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2580,(R Z6768 u94 94),Z2580,Z2580⟩,⟨Z3376,(R Z7281 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R Z798 u8 8),Z4600,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨(R u101 Z2746 101),Z6877,(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3632,(R Z7437 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4114,(R (R (R Z7691 u94 94) u98 98) u110 110),(R Z167 u8 8)⟩,⟨Z1025,Z5011,Z1025,Z1025⟩,⟨(R u121 Z2096 121),Z6022,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2982 121),Z7032,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z506,Z4280,Z7825,Z506⟩,⟨Z1189,Z5139,Z1189,Z1189⟩,⟨(R u101 Z2322 101),(R Z6544 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3245,Z7168,Z3245,Z3245⟩⟩,⟨⟨Z675,Z4466,Z675,Z675⟩,⟨(R u27 Z1401 27),Z5372,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2627,Z6789,Z2627,Z2627⟩,⟨Z3441,Z7315,Z3441,Z3441⟩⟩,⟨⟨(R u112 Z819 112),Z4638,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u91 Z1596 91),(R Z5659 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2811,Z6912,Z2811,Z2811⟩,⟨Z3750,Z7457,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7471,(R u1 Z9 1)⟩,⟨Z830,Z4648,Z830,Z830⟩,⟨(R u24 Z1620 24),(R (R Z5713 u100 100) u120 120),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6921 u94 94),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u72 Z184 72),Z4126,(R (R Z7696 u94 94) u98 98),(R u72 Z184 72)⟩,⟨(R Z1036 u88 88),(R Z5032 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2117,(R Z6058 u94 94),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7039,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z511,(R Z4298 u120 120),Z7831,Z511⟩,⟨(R Z1196 u88 88),Z5145,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2401,(R Z6562 u98 98),Z2401,Z2401⟩,⟨Z3258,(R Z7182 u110 110),Z3258,Z3258⟩⟩,⟨⟨Z680,Z4478,Z680,Z680⟩,⟨(R u91 Z1423 91),(R Z5379 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2642,(R Z6800 u110 110),Z2642,Z2642⟩,⟨Z3460,(R (R Z7347 u94 94) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R (R Z7516 u94 94) u110 110),(R u65 Z31 65)⟩,⟨Z911,(R Z4710 u120 120),Z911,Z911⟩,⟨(R u38 Z1723 38),Z5751,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u24 Z2872 24),(R Z6949 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4158,(R Z7738 u98 98),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1083,Z5074,Z1083,Z1083⟩,⟨Z2170,Z6104,Z2170,Z2170⟩,⟨Z3096,Z7068,Z3096,Z3096⟩⟩,⟨⟨Z576,Z4346,Z576,Z576⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5181,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u112 Z2468 112),Z6722,(R u112 Z2468 112),(R u112 Z2468 112)⟩,⟨(R Z3287 u48 48),(R Z7209 u110 110),(R Z3287 u48 48),(R Z3287 u48 48)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4534,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1495 u94 94),Z5425,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2659,(R Z6841 u98 98),Z2659,Z2659⟩,⟨Z3524,Z7378,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,Z7558,(R u65 Z66 65)⟩,⟨Z933,Z4910,Z933,Z933⟩,⟨(R Z1817 u103 103),(R (R Z5785 u100 100) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2939 121),(R Z6992 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4200,(R Z7761 u98 98),(R u1 Z411 1)⟩,⟨(R u24 Z1106 24),Z5096,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2225,(R Z6194 u98 98),Z2225,Z2225⟩,⟨(R u121 Z3144 121),(R Z7097 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z607,Z4402,Z607,Z607⟩,⟨(R Z1355 u94 94),(R Z5258 u100 100),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2553,Z6749,Z2553,Z2553⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨Z771,(R Z4572 u100 100),Z771,Z771⟩,⟨Z1513,(R Z5465 u100 100),Z1513,Z1513⟩,⟨(R Z2697 u100 100),Z6865,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3579,(R Z7405 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,Z7614,(R u65 Z127 65)⟩,⟨Z989,Z4955,Z989,Z989⟩,⟨(R u101 Z1903 101),Z5872,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2955 57),Z7018,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z485,Z4246,(R Z7786 u110 110),Z485⟩,⟨(R (R Z1145 u88 88) u94 94),Z5114,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u112 Z2256 112),Z6400,(R u112 Z2256 112),(R u112 Z2256 112)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7136 u98 98),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z654,Z4438,Z654,Z654⟩,⟨(R u91 Z1388 91),(R Z5330 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2590 u98 98),Z6775,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3386,Z7289,Z3386,Z3386⟩⟩,⟨⟨(R u72 Z805 72),Z4610,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1565 27),(R (R Z5547 u100 100) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2768,(R Z6891 u98 98),Z2768,Z2768⟩,⟨Z3656,(R Z7444 u98 98),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7476 u110 110),(R u65 Z19 65)⟩,⟨(R u65 Z866 65),(R Z4680 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,(R Z5721 u120 120),Z1629,Z1629⟩,⟨Z2847,(R Z6926 u110 110),Z2847,Z2847⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4134,(R Z7716 u94 94),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1041 u88 88),Z5056,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2132,Z6068,Z2132,Z2132⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7044,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4306,(R Z7836 u110 110),(R u27 Z531 27)⟩,⟨(R u24 Z1202 24),(R Z5149 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u112 Z2409 112),(R Z6580 u110 110),(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3263,Z7187,Z3263,Z3263⟩⟩,⟨⟨Z684,Z4502,Z684,Z684⟩,⟨(R u91 Z1427 91),(R Z5408 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2647,Z6811,Z2647,Z2647⟩,⟨Z3472,(R Z7355 u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z7526 u98 98),Z35⟩,⟨Z920,(R Z4718 u120 120),Z920,Z920⟩,⟨Z1765,(R Z5760 u100 100),Z1765,Z1765⟩,⟨(R u57 Z2915 57),(R Z6960 u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4170,(R Z7749 u98 98),(R u72 Z334 72)⟩,⟨Z1093,Z5079,Z1093,Z1093⟩,⟨Z2194,Z6116,Z2194,Z2194⟩,⟨Z3102,Z7073,Z3102,Z3102⟩⟩,⟨⟨Z583,Z4360,Z583,Z583⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5188 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 (R u104 Z2478 104) 112),Z6728,(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨Z3294,(R Z7241 u94 94),Z3294,Z3294⟩⟩,⟨⟨Z724,Z4542,Z724,Z724⟩,⟨Z1501,(R Z5433 u100 100),Z1501,Z1501⟩,⟨Z2663,(R Z6845 u98 98),Z2663,Z2663⟩,⟨Z3547,(R Z7383 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3891,(R Z7584 u94 94),Z88⟩,⟨(R u27 Z945 27),(R Z4917 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1826,(R Z5812 u120 120),Z1826,Z1826⟩,⟨(R u121 Z2943 121),(R Z6997 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4212,(R Z7765 u98 98),(R u65 Z443 65)⟩,⟨(R u24 Z1110 24),Z5100,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2232,(R Z6310 u98 98),Z2232,Z2232⟩,⟨Z3158,(R (R Z7118 u94 94) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z613,Z4412,Z613,Z613⟩,⟨(R u27 Z1365 27),(R Z5269 u100 100),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2562,Z6755,Z2562,Z2562⟩,⟨Z3352,(R Z7272 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z775,(R Z4580 u100 100),Z775,Z775⟩,⟨Z1517,(R Z5504 u120 120),Z1517,Z1517⟩,⟨(R u101 Z2732 101),(R Z6870 u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3602,(R Z7412 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z4098,(R Z7622 u110 110),Z141⟩,⟨(R u24 Z1002 24),(R Z4975 u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u38 (R u37 Z1912 37) 38),Z5996,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R u121 Z2975 121),(R Z7022 u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z495,Z4264,(R Z7818 u110 110),Z495⟩,⟨(R u24 Z1149 24),Z5125,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2265,(R Z6426 u110 110),Z2265,Z2265⟩,⟨Z3211,Z7154,Z3211,Z3211⟩⟩,⟨⟨Z668,Z4450,Z668,Z668⟩,⟨(R u91 Z1393 91),(R Z5363 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2594,Z6780,Z2594,Z2594⟩,⟨Z3413,Z7300,Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u72 Z812 72) 112),Z4618,(R u112 (R u72 Z812 72) 112),(R u112 (R u72 Z812 72) 112)⟩,⟨(R u91 Z1580 91),Z5587,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2797,Z6901,Z2797,Z2797⟩,⟨Z3713,(R Z7449 u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7482,(R u65 Z23 65)⟩,⟨Z883,Z4688,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5728 u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6935 u94 94),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4142,(R (R Z7721 u94 94) u110 110),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5061,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2141,(R Z6079 u110 110),Z2141,Z2141⟩,⟨Z3074,Z7053,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z548 91),Z4316,(R Z7841 u110 110),(R u91 Z548 91)⟩,⟨(R u24 Z1210 24),(R Z5154 u100 100),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u112 Z2415 112),Z6638,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3268,Z7195,Z3268,Z3268⟩⟩,⟨⟨Z688,(R Z4514 u100 100),Z688,Z688⟩,⟨Z1447,(R Z5414 u120 120),Z1447,Z1447⟩,⟨Z2651,Z6816,Z2651,Z2651⟩,⟨Z3489,(R Z7359 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7532,(R u1 Z39 1)⟩,⟨Z925,Z4726,Z925,Z925⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5775 u100 100) u120 120),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2930 121),Z6968,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4178,(R Z7753 u98 98),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u24 Z1097 24),Z5085,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2207,(R Z6146 u110 110),Z2207,Z2207⟩,⟨(R u57 Z3112 57),Z7078,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z590,Z4376,Z590,Z590⟩,⟨Z1307,Z5193,Z1307,Z1307⟩,⟨(R u57 Z2490 57),Z6734,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u112 Z3302 112),(R Z7248 u98 98),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z737,Z4550,Z737,Z737⟩,⟨Z1505,(R Z5454 u100 100),Z1505,Z1505⟩,⟨Z2667,(R Z6850 u110 110),Z2667,Z2667⟩,⟨Z3564,(R Z7387 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R Z7592 u98 98),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),Z4929,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1833,(R Z5853 u120 120),Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z7002,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4220,Z7777,Z462⟩,⟨Z1115,(R Z5105 u100 100),Z1115,Z1115⟩,⟨Z2239,Z6324,Z2239,Z2239⟩,⟨Z3174,(R Z7127 u94 94),Z3174,Z3174⟩⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨(R u91 Z1379 91),Z5313,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2568,Z6760,Z2568,Z2568⟩,⟨Z3372,(R Z7278 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z780,Z4590,Z780,Z780⟩,⟨Z1521,Z5508,Z1521,Z1521⟩,⟨(R u101 Z2740 101),Z6874,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3616,Z7418,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4108 u120 120),Z7631,(R Z164 u8 8)⟩,⟨Z1013,Z5003,Z1013,Z1013⟩,⟨Z2064,(R Z6008 u110 110),Z2064,Z2064⟩,⟨(R u121 Z2979 121),(R Z7026 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z500,Z4272,(R Z7822 u110 110),Z500⟩,⟨Z1164,Z5135,Z1164,Z1164⟩,⟨(R u101 Z2316 101),(R Z6506 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,(R Z7160 u110 110),Z3234,Z3234⟩⟩,⟨⟨Z672,Z4460,Z672,Z672⟩,⟨(R u27 Z1398 27),(R Z5369 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2621,Z6786,Z2621,Z2621⟩,⟨Z3433,Z7306,Z3433,Z3433⟩⟩,⟨⟨(R u112 Z816 112),Z4632,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u91 Z1590 91),Z5606,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2804 u102 102),Z6908,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3722,Z7454,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,Z7494,(R u65 Z27 65)⟩,⟨Z905,Z4698,Z905,Z905⟩,⟨(R (R Z1658 u88 88) u94 94),(R Z5747 u120 120),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u24 Z2863 24),(R Z6940 u110 110),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z300,(R Z4150 u100 100),(R Z7734 u98 98),Z300⟩,⟨Z1073,Z5065,Z1073,Z1073⟩,⟨(R (R Z2165 u98 98) u110 110),Z6090,(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨Z3089,(R Z7058 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z557 91),Z4328,Z7847,(R u91 Z557 91)⟩,⟨(R u24 Z1219 24),(R Z5161 u120 120),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2427,(R Z6666 u110 110),Z2427,Z2427⟩,⟨Z3275,Z7200,Z3275,Z3275⟩⟩,⟨⟨Z698,Z4522,Z698,Z698⟩,⟨Z1473,Z5419,Z1473,Z1473⟩,⟨Z2655,(R (R Z6833 u94 94) u110 110),Z2655,Z2655⟩,⟨Z3512,(R Z7364 u110 110),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7552 u110 110),(R u1 Z44 1)⟩,⟨Z929,Z4904,Z929,Z929⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5780 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u121 Z2934 121),(R Z6985 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4186,(R (R Z7757 u98 98) u110 110),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1101,Z5089,Z1101,Z1101⟩,⟨Z2220,Z6158,Z2220,Z2220⟩,⟨(R u121 Z3137 121),(R Z7085 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z598,Z4386,Z598,Z598⟩,⟨Z1331,Z5208,Z1331,Z1331⟩,⟨(R u121 Z2529 121),(R Z6742 u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3320,(R Z7253 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z764,(R Z4558 u100 100),Z764,Z764⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨Z2688,Z6854,Z2688,Z2688⟩,⟨Z3570,Z7395,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R Z7596 u98 98),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z4947,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),(R Z5865 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2951 57),Z7006,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z478,(R Z4238 u120 120),Z7781,Z478⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨(R u112 Z2250 112),(R Z6362 u98 98),(R u112 Z2250 112),(R u112 Z2250 112)⟩,⟨Z3181,(R Z7132 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4430 u100 100),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1383 91),(R Z5317 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2582,(R Z6769 u98 98),Z2582,Z2582⟩,⟨Z3378,(R Z7282 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4602,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1554 27),(R Z5538 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2748,Z6878,Z2748,Z2748⟩,⟨Z3642,(R (R Z7438 u94 94) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4116,(R (R Z7692 u94 94) u98 98),(R u72 Z172 72)⟩,⟨Z1029,(R Z5012 u100 100),Z1029,Z1029⟩,⟨(R u121 Z2102 121),Z6034,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,Z7034,Z2998,Z2998⟩⟩,⟨⟨Z507,Z4284,Z7827,Z507⟩,⟨Z1190,Z5140,Z1190,Z1190⟩,⟨(R Z2325 u110 110),(R (R Z6546 u98 98) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3246,Z7173,Z3246,Z3246⟩⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨(R u27 Z1403 27),(R Z5373 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2630,Z6790,Z2630,Z2630⟩,⟨Z3443,Z7325,Z3443,Z3443⟩⟩,⟨⟨(R u72 Z820 72),Z4640,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1597 91),Z5661,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2813,Z6913,Z2813,Z2813⟩,⟨Z3753,Z7458,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30799 ok30799)
